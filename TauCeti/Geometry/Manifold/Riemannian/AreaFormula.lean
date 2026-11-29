/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.FrozenChart
public import TauCeti.MeasureTheory.Function.AreaFormula.Multiplicity
public import TauCeti.Geometry.Manifold.Riemannian.Rademacher
import Mathlib.Analysis.Convex.Measure
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz
import TauCeti.Topology.EMetricSpace.Lipschitz

/-!
# The Riemannian area formula

The Riemannian Jacobian integrates to the normalized Hausdorff integral of the fiber
cardinality. Locally one compares both the Riemannian distance and the Jacobian to their
Euclidean counterparts using the tangent norm at the chart center.
-/

public section

open Bundle Filter Function Manifold MeasureTheory Set
open scoped Bundle ENNReal Manifold NNReal Topology

namespace TauCeti

private noncomputable def areaMultiplicity {X Y : Type*} (f : X → Y) (s : Set X) (y : Y) : ℝ≥0∞ :=
  ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞)

private theorem areaMultiplicity_iUnion {X Y ι : Type*} (f : X → Y) (D : ι → Set X)
    (hD : Pairwise (Disjoint on D)) (y : Y) :
    areaMultiplicity f (⋃ i, D i) y = ∑' i, areaMultiplicity f (D i) y := by
  unfold areaMultiplicity
  simp only [← ENNReal.tsum_set_one, iUnion_inter]
  exact _root_.tsum_iUnion (f := fun _ : X ↦ (1 : ℝ≥0∞))
    (fun _ _ _ _ h ↦ (hD h).mono inter_subset_left inter_subset_left)

private theorem areaMultiplicity_glue {F M : Type*} [TopologicalSpace F]
    [HereditarilyLindelofSpace F] [MeasurableSpace F] [OpensMeasurableSpace F]
    [MeasurableSpace M] {μ : Measure F} {ν : Measure M} {s : Set F} {f : F → M}
    {J : F → ℝ≥0∞} {k : ℝ≥0∞} (hs : MeasurableSet s)
    (hpatch : ∀ x ∈ s, ∃ P : Set F, IsOpen P ∧ x ∈ P ∧
      ∀ t ⊆ P, MeasurableSet t →
        AEMeasurable (areaMultiplicity f t) ν ∧
        (∫⁻ y, areaMultiplicity f t y ∂ν) ≤ k * (∫⁻ z in t, J z ∂μ) ∧
        (∫⁻ z in t, J z ∂μ) ≤ k * (∫⁻ y, areaMultiplicity f t y ∂ν)) :
    (∫⁻ y, areaMultiplicity f s y ∂ν) ≤ k * (∫⁻ z in s, J z ∂μ) ∧
    (∫⁻ z in s, J z ∂μ) ≤ k * (∫⁻ y, areaMultiplicity f s y ∂ν) := by
  classical
  choose P hPopen hxP hP using hpatch
  obtain ⟨S, hSc, hCover⟩ := (HereditarilyLindelofSpace.isLindelof s).elim_nhds_subcover'
    P (fun x hx ↦ (hPopen x hx).mem_nhds (hxP x hx))
  rcases S.eq_empty_or_nonempty with rfl | hS
  · have hse : s = ∅ := by simpa using hCover
    simp only [hse, empty_inter, areaMultiplicity, encard_empty, ENat.toENNReal_zero,
      lintegral_zero, Measure.restrict_empty, lintegral_zero_measure, mul_zero, le_refl, and_self]
  obtain ⟨p, rfl⟩ := hSc.exists_eq_range hS
  let C : ℕ → Set F := fun n ↦ s ∩ P (p n) (p n).property
  let D := disjointed C
  have hDcover : ⋃ n, D n = s := by
    rw [iUnion_disjointed, ← inter_iUnion]
    refine inter_eq_self_of_subset_left ?_
    simpa only [mem_range, iUnion_exists, iUnion_iUnion_eq'] using hCover
  have hDmeas (n : ℕ) : MeasurableSet (D n) :=
    MeasurableSet.disjointed (fun m ↦ hs.inter (hPopen (p m) (p m).property).measurableSet) n
  have hDpair : Pairwise (Disjoint on D) := disjoint_disjointed C
  have hEach (n : ℕ) :=
    hP (p n) (p n).property (D n) ((disjointed_subset C n).trans inter_subset_right) (hDmeas n)
  have hNsum (y : M) : areaMultiplicity f s y = ∑' n, areaMultiplicity f (D n) y := by
    exact (congrArg (fun t ↦ areaMultiplicity f t y) hDcover.symm).trans
      (areaMultiplicity_iUnion f D hDpair y)
  simp_rw [hNsum]
  rw [lintegral_tsum (fun n ↦ (hEach n).1), ← hDcover, lintegral_iUnion hDmeas hDpair]
  simp_rw [← ENNReal.tsum_mul_left]
  exact ⟨tsum_le_tsum fun n ↦ (hEach n).2.1,
    tsum_le_tsum fun n ↦ (hEach n).2.2⟩

private theorem le_of_le_pow_mul_of_one_lt {a b : ℝ≥0∞} (m : ℕ)
  (h : ∀ r : ℝ≥0, 1 < r → a ≤ (r : ℝ≥0∞) ^ m * b) : a ≤ b := by
  rcases eq_or_ne b ⊤ with rfl | hb
  · exact le_top
  have hpow : Tendsto (fun r : ℝ≥0 ↦ (r : ℝ≥0∞) ^ m) (𝓝[>] 1) (𝓝 1) := by
    simpa only [Function.comp_def, ENNReal.coe_pow, ENNReal.coe_one, one_pow] using
      ((ENNReal.continuous_coe.comp (continuous_pow m)).tendsto
        (1 : ℝ≥0)).mono_left nhdsWithin_le_nhds
  have ht : Tendsto (fun r : ℝ≥0 ↦ (r : ℝ≥0∞) ^ m * b) (𝓝[>] 1) (𝓝 b) := by
    simpa only [one_mul] using ENNReal.Tendsto.mul_const hpow (Or.inr hb)
  exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall h)

variable {E H M F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [EMetricSpace M] [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)] [IsRiemannianManifold I M]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

/-- On a sufficiently small coordinate neighborhood, the Hausdorff integral of each
fiber cardinality and the integral of the Riemannian Jacobian compare with constants
arbitrarily close to one. -/
theorem _root_.OrthonormalBasis.exists_open_riemannian_area_comparison {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ F) (p : M) {r : ℝ≥0} (hr : 1 < r) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∀ (f : F → M) (O s : Set F) (K : ℝ≥0),
      IsOpen O → MeasurableSet s → s ⊆ O → MapsTo f O U → LipschitzOnWith K f O →
      let d := Module.finrank ℝ F
      let J := fun x ↦ ENNReal.ofReal (riemannianJacobian (I := I) b.toBasis f x)
      let N := fun y ↦ ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞)
      AEMeasurable N μHE[d] ∧
      (∫⁻ y, N y ∂μHE[d]) ≤ (r : ℝ≥0∞) ^ (d + d) * (∫⁻ x in s, J x) ∧
      (∫⁻ x in s, J x) ≤ (r : ℝ≥0∞) ^ (d + d) * (∫⁻ y, N y ∂μHE[d]) := by
  let T := trivializationAt E (TangentSpace I) p
  have hpT : p ∈ T.baseSet := FiberBundle.mem_baseSet_trivializationAt' p
  let A := (T.continuousLinearEquivAt ℝ p hpT).symm
  let j : M → TangentSpace I p := A ∘ extChartAt I p
  let i : TangentSpace I p → M := (extChartAt I p).symm ∘ A.symm
  have hAeq : A.toContinuousLinearMap = T.symmL ℝ p :=
    Trivialization.symm_continuousLinearEquivAt_eq' T hpT
  obtain ⟨U₁, hU₁, hp₁, h₁⟩ :=
    Manifold.exists_open_lipschitzOnWith_extChartAt_tangentSpace (I := I) p hr
  obtain ⟨U₂, hU₂, hp₂, h₂⟩ :=
    Manifold.exists_open_edist_le_mul_edist_extChartAt_tangentSpace (I := I) p hr
  have hrReal : (1 : ℝ) < r := hr
  obtain ⟨U₃, hU₃, hp₃, h₃⟩ :=
    b.exists_open_riemannianJacobian_le_mul_normDet_extChartAt_tangentSpace
      (I := I) p hrReal
  let U := U₁ ∩ U₂ ∩ U₃ ∩ (extChartAt I p).source
  have hU : IsOpen U := ((hU₁.inter hU₂).inter hU₃).inter (isOpen_extChartAt_source p)
  have hpU : p ∈ U := ⟨⟨⟨hp₁, hp₂⟩, hp₃⟩, by simp⟩
  have hU₁' : U ⊆ U₁ := fun _ h ↦ h.1.1.1
  have hj : LipschitzOnWith r j U := by
    simpa only [j, ← ContinuousLinearEquiv.coe_coe A, hAeq, T, Function.comp_def] using
      h₁.mono hU₁'
  have hij : LeftInvOn i j U := by
    intro y hy
    simp only [i, j, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
    exact (extChartAt I p).left_inv hy.2
  have hi : LipschitzOnWith r i (j '' U) := by
    rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
    rw [hij hy, hij hz]
    simpa only [j, ← ContinuousLinearEquiv.coe_coe A, hAeq, T, Function.comp_def] using
      h₂ y hy.1.1.2 z hz.1.1.2
  refine ⟨U, hU, hpU, fun f O s K hO hs hsO hfU hf ↦ ?_⟩
  let d := Module.finrank ℝ F
  let k : ℝ≥0∞ := (r : ℝ≥0∞) ^ d
  let J := fun x ↦ ENNReal.ofReal (riemannianJacobian (I := I) b.toBasis f x)
  let _ : MeasurableSpace (TangentSpace I p) := borel _
  let _ : BorelSpace (TangentSpace I p) := ⟨rfl⟩
  have hL := hj.comp hf hfU
  obtain ⟨g, hg, hfg⟩ := hL.extend_finite_dimension
  have hDiff (x : F) (hx : x ∈ O) :
      fderiv ℝ g x = fderiv ℝ (j ∘ f) x :=
    Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_iff_exists_mem.2
      ⟨O, hO.mem_nhds hx, hfg.symm⟩)
  let Jg := fun x ↦ ENNReal.ofReal (fderiv ℝ g x).toLinearMap.normDet
  have hArea : (∫⁻ x in s, Jg x) = ∫⁻ y, areaMultiplicity g s y ∂μHE[d] :=
    hg.lintegral_normDet_fderiv_eq_lintegral_encard hs.nullMeasurableSet
  have hmultiplicity : AEMeasurable (areaMultiplicity g s) μHE[d] := by
    -- Expose the fiber function expected by the Euclidean measurability theorem.
    change AEMeasurable (fun y ↦ ((s ∩ g ⁻¹' {y}).encard : ℝ≥0∞)) μHE[d]
    simpa only [d, ENNReal.tsum_set_one] using
      hg.aemeasurable_tsum_fiber hs.nullMeasurableSet (g := fun _ ↦ 1) measurable_const
  obtain ⟨hameas, hN₁, hN₂⟩ :=
    MeasureTheory.fiberCardinality_comparison_of_comp_eqOn hU.measurableSet
      hj hi hij (hfU.mono hsO subset_rfl) (hfg.symm.mono hsO) d hmultiplicity
  have hJpoint (x : F) (hx : x ∈ s) : J x ≤ k * Jg x ∧ Jg x ≤ k * J x := by
    have hfc := (hf.continuousOn x (hsO hx)).continuousAt (hO.mem_nhds (hsO hx))
    obtain ⟨h₄, h₅⟩ := h₃ f x hfc (hfU (hsO hx)).1.2
    have hE : ENNReal.ofReal ((r : ℝ) ^ Module.finrank ℝ F) = k := by
      rw [ENNReal.ofReal_pow (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
    have hdeq : fderiv ℝ (j ∘ f) x =
        fderiv ℝ (T.symmL ℝ p ∘ extChartAt I p ∘ f) x := by
      simp only [j, ← ContinuousLinearEquiv.coe_coe A, hAeq, Function.comp_def]
    have hh : ENNReal.ofReal (fderiv ℝ (T.symmL ℝ p ∘ extChartAt I p ∘ f) x).toLinearMap.normDet =
        Jg x := by rw [← hdeq, ← hDiff x (hsO hx)]
    constructor
    · simpa only [J, T, ENNReal.ofReal_mul (pow_nonneg (NNReal.coe_nonneg r) _), hE, hh] using
        ENNReal.ofReal_le_ofReal h₄
    · simpa only [J, T, ENNReal.ofReal_mul (pow_nonneg (NNReal.coe_nonneg r) _), hE, hh] using
        ENNReal.ofReal_le_ofReal h₅
  have hJ₁ : (∫⁻ x in s, J x) ≤ k * ∫⁻ x in s, Jg x := by
    rw [← lintegral_const_mul' _ _ (by finiteness)]
    exact setLIntegral_mono' hs fun x hx ↦ (hJpoint x hx).1
  have hJ₂ : (∫⁻ x in s, Jg x) ≤ k * ∫⁻ x in s, J x := by
    rw [← lintegral_const_mul' _ _ (by finiteness)]
    exact setLIntegral_mono' hs fun x hx ↦ (hJpoint x hx).2
  -- Use local names for the Jacobian and multiplicity in the comparison.
  change AEMeasurable (areaMultiplicity f s) μHE[d] ∧
    (∫⁻ y, areaMultiplicity f s y ∂μHE[d]) ≤ (r : ℝ≥0∞) ^ (d + d) * (∫⁻ x in s, J x) ∧
    (∫⁻ x in s, J x) ≤ (r : ℝ≥0∞) ^ (d + d) * (∫⁻ y, areaMultiplicity f s y ∂μHE[d])
  rw [pow_add, mul_assoc, mul_assoc]
  refine ⟨hameas, hN₁.trans ?_, hJ₁.trans ?_⟩
  · have hArea' : (∫⁻ x in s, Jg x) =
        ∫⁻ z, ((s ∩ g ⁻¹' {z}).encard : ℝ≥0∞) ∂μHE[d] := hArea
    rw [← hArea']
    exact mul_le_mul' le_rfl hJ₂
  · rw [hArea]
    exact mul_le_mul' le_rfl hN₂

/-- **Riemannian area formula with multiplicity.** A locally Lipschitz map on an open subset
of a finite-dimensional inner product space has a Riemannian Jacobian integral on every Borel
subset of its domain. That integral equals the normalized Hausdorff integral of the extended
cardinalities of the corresponding fibers, in the dimension of the source. -/
theorem _root_.OrthonormalBasis.riemannian_area_formula {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ F) {f : F → M} {O s : Set F}
    (hO : IsOpen O) (hf : LocallyLipschitzOn O f) (hs : MeasurableSet s) (hsO : s ⊆ O) :
    (∫⁻ x in s, ENNReal.ofReal (riemannianJacobian (I := I) b.toBasis f x)) =
      ∫⁻ y, ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞) ∂μHE[Module.finrank ℝ F] := by
  classical
  let d := Module.finrank ℝ F
  let J := fun x ↦ ENNReal.ofReal (riemannianJacobian (I := I) b.toBasis f x)
  let ν : Measure M := μHE[d]
  -- Match the local Jacobian and fiber functions used in the gluing estimate.
  change (∫⁻ x in s, J x) = ∫⁻ y, areaMultiplicity f s y ∂ν
  have happrox (r : ℝ≥0) (hr : 1 < r) :
      let k := (r : ℝ≥0∞) ^ (d + d)
      (∫⁻ y, areaMultiplicity f s y ∂ν) ≤ k * (∫⁻ x in s, J x) ∧
      (∫⁻ x in s, J x) ≤ k * (∫⁻ y, areaMultiplicity f s y ∂ν) := by
    intro k
    have hpatch (x : F) (hx : x ∈ s) : ∃ P : Set F, IsOpen P ∧ x ∈ P ∧
        ∀ t ⊆ P, MeasurableSet t →
          AEMeasurable (areaMultiplicity f t) ν ∧
          (∫⁻ y, areaMultiplicity f t y ∂ν) ≤ k * (∫⁻ z in t, J z) ∧
          (∫⁻ z in t, J z) ≤ k * (∫⁻ y, areaMultiplicity f t y ∂ν) := by
      obtain ⟨U, hU, hxU, hchart⟩ := b.exists_open_riemannian_area_comparison
        (I := I) (f x) hr
      obtain ⟨K, W, hW, hK⟩ := hf (hsO hx)
      have hOmem : O ∈ 𝓝 x := hO.mem_nhds (hsO hx)
      rw [nhdsWithin_eq_nhds.mpr hOmem] at hW
      have hfc := (hf.continuousOn x (hsO hx)).continuousAt hOmem
      obtain ⟨P, hP, hPopen, hxP⟩ :=
        mem_nhds_iff.1 (inter_mem hW (hfc (hU.mem_nhds hxU)))
      exact ⟨P, hPopen, hxP, fun t htP ht ↦
        hchart f P t K hPopen ht htP (fun _ h ↦ (hP h).2) (hK.mono (fun _ h ↦ (hP h).1))⟩
    exact areaMultiplicity_glue (μ := volume) (ν := ν) (f := f) (J := J) hs hpatch
  exact le_antisymm
    (le_of_le_pow_mul_of_one_lt (d + d) fun r hr ↦ (happrox r hr).2)
    (le_of_le_pow_mul_of_one_lt (d + d) fun r hr ↦ (happrox r hr).1)

/-- The Riemannian area formula holds on a convex carrier, since its difference from its
interior is Haar-null and does not affect the fiber counts almost everywhere. -/
theorem _root_.OrthonormalBasis.riemannian_area_formula_of_convex {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : OrthonormalBasis ι ℝ F) {f : F → M} {s : Set F} {K : ℝ≥0}
    (hs : Convex ℝ s) (hf : LipschitzOnWith K f s) :
    (∫⁻ x in s, ENNReal.ofReal (riemannianJacobian (I := I) b.toBasis f x)) =
      ∫⁻ y, ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞) ∂μHE[Module.finrank ℝ F] := by
  have hnull : volume (s \ interior s) = 0 :=
    measure_mono_null (sdiff_subset_sdiff_left subset_closure) (hs.addHaar_frontier volume)
  have heq : s =ᵐ[volume] interior s := by
    refine ae_eq_set.mpr ⟨hnull, ?_⟩
    rw [sdiff_eq_empty.mpr interior_subset, measure_empty]
  rw [setLIntegral_congr heq, b.riemannian_area_formula (I := I) isOpen_interior
    (hf.mono interior_subset).locallyLipschitzOn isOpen_interior.measurableSet subset_rfl]
  apply lintegral_congr_ae
  have hset : interior s =ᵐ[μHE[Module.finrank ℝ F]] s := by
    simpa only [InnerProductSpace.euclideanHausdorffMeasure_eq_volume] using heq.symm
  simpa only [ENNReal.tsum_set_one] using hf.locallyLipschitzOn.tsum_fiber_congr_ae_set
    interior_subset subset_rfl hset (fun _ ↦ (1 : ℝ≥0∞))

end TauCeti
