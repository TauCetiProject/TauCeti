/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Lipschitz.ManifoldChartCurrent.Comass
public import TauCeti.AlgebraicTopology.Singular.Lipschitz.Volume.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.AreaFormula
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Convex.Measure
import TauCeti.Topology.EMetricSpace.Lipschitz

/-!
# Volume bounds for chart-local simplex evaluations

On the closed coordinate simplex, the inverse chart recovers the original simplex. Its
Riemannian Jacobian agrees almost everywhere with the pointwise chart Jacobian. The area
formula then bounds a unit-comass evaluation by the volume counted with multiplicity.
-/

public section

noncomputable section

open Bundle Manifold CategoryTheory Filter MeasureTheory Set TopologicalSpace
open scoped Bundle ContDiff ENNReal Manifold NNReal Simplicial Topology

namespace TauCeti.TopCat

section ExtendedMetric

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [EMetricSpace M] [MeasurableSpace M] [BorelSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun q : M ↦ TangentSpace I q)] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q)] {n : ℕ}

local notation "D" => EuclideanSpace ℝ (Fin n)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] [IsManifold I ∞ M]
  [RiemannianBundle (fun q : M ↦ TangentSpace I q)] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q)] in
private theorem extChartAt_symm_simplexInChart_of_mem
    {σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n⦌)} {x : M}
    (hx : range (simplexOnFull σ) ⊆ (extChartAt I x).source) {t : D} (ht : t ∈ fullSimplex n) :
    (extChartAt I x).symm (simplexInChart (I := I) σ x t) = simplexOnFull σ ⟨t, ht⟩ := by
  rw [simplexInChart_apply_of_mem _ _ ht]
  exact (extChartAt I x).left_inv (hx (mem_range_self _))

omit [MeasurableSpace M] [BorelSpace M] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q)] in
private theorem ae_simplexChartJacobian_eq
    {σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n⦌)} {x : M}
    (hx : range (simplexOnFull σ) ⊆ (extChartAt I x).source) {K : ℝ≥0}
    (hK : LipschitzOnWith K (simplexInChart (I := I) σ x) (fullSimplex n)) :
    ∀ᵐ t ∂(volume.restrict (fullSimplex n)),
      simplexChartJacobian (I := I) σ x t =
        TauCeti.riemannianJacobian (I := I) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
          ((extChartAt I x).symm ∘ simplexInChart (I := I) σ x) t := by
  let s := fullSimplex n
  have hs : IsClosed s := (isCompact_fullSimplex n).isClosed
  have hnull : volume (s \ interior s) = 0 := by
    simpa only [s, frontier, (isCompact_fullSimplex n).isClosed.closure_eq] using
      (convex_fullSimplex n).addHaar_frontier volume
  have hrestrict : (volume : Measure D).restrict s = volume.restrict (interior s) :=
    Measure.restrict_congr_set (ae_eq_set.mpr
      ⟨hnull, by rw [sdiff_eq_empty.mpr interior_subset, measure_empty]⟩)
  have hInt : ∀ᵐ t ∂(volume.restrict s), t ∈ interior s := by
    rw [hrestrict]
    exact ae_restrict_mem isOpen_interior.measurableSet
  filter_upwards [hInt, hK.ae_differentiableWithinAt hs.measurableSet] with t ht hd
  have ht' : t ∈ fullSimplex n := interior_subset ht
  have hnhds : fullSimplex n ∈ 𝓝 t := mem_interior_iff_mem_nhds.mp ht
  have htarget : simplexInChart (I := I) σ x t ∈ (extChartAt I x).target := by
    rw [simplexInChart_apply_of_mem _ _ ht']
    exact (extChartAt I x).map_source (hx (mem_range_self _))
  have hInv : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I x).symm
      (simplexInChart (I := I) σ x t) := by
    simpa only [I.range_eq_univ, mdifferentiableWithinAt_univ] using
      (mdifferentiableWithinAt_extChartAt_symm htarget)
  rw [simplexChartJacobian_def, TauCeti.riemannianJacobian_eq_normDet,
    mfderiv_comp t hInv (hd.differentiableAt hnhds).mdifferentiableAt]
  dsimp only
  have hderiv :
      fderivWithin ℝ (simplexInChart (I := I) σ x) (fullSimplex n) t =
        fderiv ℝ (simplexInChart (I := I) σ x) t := fderivWithin_of_mem_nhds hnhds
  rw [I.range_eq_univ, mfderivWithin_univ]
  apply congrArg LinearMap.normDet
  ext v
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv]
  exact congrArg _ (DFunLike.congr_fun hderiv v)

/-- The chart Jacobian integral is the geometric volume of the native simplex. -/
theorem lintegral_simplexChartJacobian_eq_lipschitzSimplexVolume
    {σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n⦌)} {x : M}
    (hx : range (simplexOnFull σ) ⊆ (extChartAt I x).source) {K : ℝ≥0}
    (hK : LipschitzOnWith K (simplexInChart (I := I) σ x) (fullSimplex n)) :
    (∫⁻ t in fullSimplex n, ENNReal.ofReal (simplexChartJacobian (I := I) σ x t)) =
      lipschitzSimplexVolume σ := by
  let g := (extChartAt I x).symm ∘ simplexInChart (I := I) σ x
  obtain ⟨L, hL⟩ := exists_lipschitzWith_simplexOnFull σ
  have hg : LipschitzOnWith L g (fullSimplex n) := by
    intro a ha b hb
    simpa only [g, Function.comp_apply, extChartAt_symm_simplexInChart_of_mem hx ha,
      extChartAt_symm_simplexInChart_of_mem hx hb, Subtype.edist_eq] using
      hL (⟨a, ha⟩ : fullSimplex n) ⟨b, hb⟩
  rw [lintegral_congr_ae ((ae_simplexChartJacobian_eq hx hK).mono fun _ ht ↦ congrArg _ ht),
    (EuclideanSpace.basisFun (Fin n) ℝ).lintegral_riemannianJacobian_eq_lintegral_encard_of_convex
      (I := I)
      (convex_fullSimplex n) hg.locallyLipschitzOn,
    finrank_euclideanSpace_fin, lipschitzSimplexVolume_def]
  apply lintegral_congr
  intro q
  let a := fullSimplexEquivStdSimplex n
  let f := (_root_.TopCat.of M).toSSetObjEquiv _ σ.val
  have hset : fullSimplex n ∩ g ⁻¹' {q} = Subtype.val '' (a ⁻¹' (f ⁻¹' {q})) := by
    ext t
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_image]
    constructor
    · rintro ⟨ht, htq⟩
      refine ⟨⟨t, ht⟩, ?_, rfl⟩
      rw [← simplexOnFull_apply, ← extChartAt_symm_simplexInChart_of_mem hx ht]
      exact htq
    · rintro ⟨v, hv, rfl⟩
      refine ⟨v.property, ?_⟩
      rw [show g v = (extChartAt I x).symm (simplexInChart (I := I) σ x v) from rfl,
        extChartAt_symm_simplexInChart_of_mem hx v.property, simplexOnFull_apply]
      exact hv
  rw [hset, Subtype.val_injective.encard_image, encard_preimage_of_bijective a.bijective]

/-- Whenever the coordinates are Lipschitz, unit-comass evaluation in the chart is bounded by
the geometric simplex volume. -/
theorem eNorm_simplexChartCurrent_apply_le_lipschitzSimplexVolume_of_lipschitzOnWith
    {σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n⦌)} {x : M}
    (hx : range (simplexOnFull σ) ⊆ (extChartAt I x).source) {K : ℝ≥0}
    (hK : LipschitzOnWith K (simplexInChart (I := I) σ x) (fullSimplex n))
    (η : TestForm I M n) (hη : ∀ q, ‖TestForm.formEquiv η q‖ ≤ 1) :
    ‖simplexChartCurrent (I := I) σ x hx η‖ₑ ≤ lipschitzSimplexVolume σ := by
  let c := (nonempty_simplexChartCutoff (I := I) hx).some
  rw [simplexChartCurrent_eq_with hx hK c]
  exact (eNorm_simplexChartCurrentWith_apply_le_lintegral_jacobian hx c hK η hη).trans_eq
    (lintegral_simplexChartJacobian_eq_lipschitzSimplexVolume hx hK)

end ExtendedMetric

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [MeasurableSpace M] [BorelSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun q : M ↦ TangentSpace I q)] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q)] {n : ℕ}

/-- Unit-comass evaluation of a chart-local Riemannian simplex is bounded by its volume. -/
theorem eNorm_simplexChartCurrent_apply_le_lipschitzSimplexVolume
    {σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n⦌)} {x : M}
    (hx : range (simplexOnFull σ) ⊆ (extChartAt I x).source)
    (η : TestForm I M n) (hη : ∀ q, ‖TestForm.formEquiv η q‖ ≤ 1) :
    ‖simplexChartCurrent (I := I) σ x hx η‖ₑ ≤ lipschitzSimplexVolume σ := by
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_simplexInChart_of_riemannian (I := I) hx
  exact eNorm_simplexChartCurrent_apply_le_lipschitzSimplexVolume_of_lipschitzOnWith hx hK η hη

end TauCeti.TopCat
