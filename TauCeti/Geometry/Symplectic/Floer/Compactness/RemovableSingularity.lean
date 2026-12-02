/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Puncture
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Analysis.Calculus.FDeriv.CircleMap
import TauCeti.Analysis.Normed.Field.Inversion
import TauCeti.Analysis.RCLike.OperatorNorm
import TauCeti.Geometry.Manifold.ExtChartAt.Image
import TauCeti.Geometry.Symplectic.CompatibleMetric
import TauCeti.Geometry.Symplectic.PolarCompatible
import TauCeti.Geometry.Symplectic.Floer.Chart
import TauCeti.Geometry.Symplectic.Floer.Compactness.Infinity
import TauCeti.Geometry.Symplectic.Floer.Compactness.Manifold
import TauCeti.Geometry.Symplectic.Floer.Manifold.Germ
import TauCeti.Geometry.Symplectic.Floer.Manifold.Regularity
import TauCeti.Geometry.Symplectic.Floer.RemovableSingularity.Smooth
import TauCeti.Geometry.Symplectic.JHolomorphic.Energy.Neck
import TauCeti.Geometry.Symplectic.JHolomorphic.Line
import TauCeti.Geometry.Symplectic.JHolomorphic.RemovableSingularity
import TauCeti.MeasureTheory.Measure.InterBall
import TauCeti.Topology.MetricSpace.Annulus
import TauCeti.Topology.MetricSpace.Lebesgue

/-!
# Removal of finite-energy punctures of pseudoholomorphic maps in a closed manifold

Let `ω` be a nondegenerate two-form on a compact boundaryless manifold `M`, such as a closed
symplectic manifold, taming a smooth almost complex structure `J₀`, and let `u` be a
`J₀`-holomorphic map on a punctured disc `B_R(z₀) \ {z₀}` of `ℝ × ℝ`, written as the Floer
equation with zero perturbation, of finite energy `∫ ω(∂ₛu, ∂ₜu)`. This file proves that `u`
extends continuously across the puncture
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_continuousOn_update_of_finite_energy`). This is the
continuous part of the removal of singularities for pseudoholomorphic curves in a manifold, with no
condition on where the map takes its values; for a map into a symplectic vector space with compact
image it is `TauCeti.SymplecticForm.exists_continuousOn_update_of_finite_energy`.

As in `TauCeti.Geometry.Symplectic.Floer.Compactness.Puncture`, sizes in `M` are measured through
an injective differentiable map `e : M → F`, such as a Whitney embedding, with respect to which
`J₀` is uniformly tame.

The proof localizes the map in a single chart and then applies the vector-space theorem.

* **A chart in which `J₀` is tamed by a constant form.** Around a limit point `q` of `u` at the
  puncture, read `J₀` in the chart of `M` at `q` and then in linear coordinates `L` on a Euclidean
  space `W` in which its value at `q` is an orthogonal complex structure `J_c`. Then the constant
  form `ω₀ = ⟪J_c ·, ·⟫` satisfies `ω₀(v, J_c w) = ⟪v, w⟫`, and it tames the structure read in
  the chart, with constant `1 / 2`, on a closed ball `K` about the image of `q`.
* **Decay.** By `IsNondegenerate.tendsto_norm_sub_sq_mul_floerEnergyDensity_nhdsNE`,
  `|z - z₀|² ρ(z) → 0` for the energy density `ρ`. Where the map lies in the chart, `ρ` controls the
  derivative of its coordinate expression `v`, so `|w - w₀| ‖dv(w)‖ → 0` there, in the complex
  coordinate `w` of the domain; and the images of small circles about the puncture are small
  (`IsNondegenerate.tendsto_norm_sub_mul_norm_fderiv_comp_nhdsNE`).
* **Localization.** On an annulus about the puncture mapped into the chart ball `K`, the energy
  and the scaled derivative of `v` are small, so the whole annulus has small image
  (`TauCeti.SymplecticForm.exists_pos_forall_norm_sub_le_annulus_of_norm_sub_mul_norm_fderiv_le`).
  Starting from a small circle near `q`, an induction on the outer radius of the annulus
  (`TauCeti.mapsTo_setOf_le_norm_sub_le_of_forall_mapsTo`) keeps every annulus about the puncture
  inside the chart, so a whole punctured disc is mapped into the chart.

**Regularity of the filling.** The filling is smooth and `J₀`-holomorphic on the whole disc, the
puncture included, already for `u` of class `C¹`
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_contMDiffOn_update_of_finite_energy`). Off the
puncture `u` is smooth by elliptic regularity
(`TauCeti.SmoothTwoForm.contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv`), so the continuous
filling above applies. Being continuous, the filling maps a disc about the puncture into the chart
at its value `q` there, where the regularity of fillings in a vector space
(`TauCeti.Floer.exists_contDiffOn_update_of_finite_energy`) makes its coordinate expression `C²`
and holomorphic at the puncture. Then the filling is a `C¹` solution on the whole disc, hence
smooth by elliptic regularity again.

**The point at infinity.** A `C¹` map `u` that is `J₀`-holomorphic on the exterior `‖z‖ > T` of a
disc, with finite energy there, has a limit `q` at infinity, and its expression `y ↦ u(y⁻¹)` in
the chart at infinity, filled with `q` at `0`, is smooth and `J₀`-holomorphic on the disc
`‖y‖ < T⁻¹`
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_tendsto_cocompact_and_contMDiffOn_update_comp_inv`).
In the chart at infinity `y ↦ u(y⁻¹)` is holomorphic with finite energy off `0`
(`TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_zero_of_eq_comp_inv`,
`TauCeti.SmoothTwoForm.IsNondegenerate.integrableOn_and_setIntegral_le_of_eq_comp_inv`), so this
is the removal of the puncture `0`. For a finite-energy `J₀`-holomorphic plane in `M`, such as a
bubble of Gromov compactness, it extends the plane smoothly and `J₀`-holomorphically across the
point at infinity, in the chart at infinity.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.5
  (removal of singularities) and Appendix B.4 (elliptic bootstrapping).
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped Manifold Real RealInnerProductSpace

namespace TauCeti.SmoothTwoForm

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M}

/-- The structure `J₀` read in the chart of `M` at `q`, at the chart coordinate `L⁻¹ y`, and
written in the linear coordinates `L : E ≃L[ℝ] W`. -/
private def chartStructure (J₀ : SmoothAlmostComplexStructure I M) (q : M) {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : E ≃L[ℝ] W) (y : W) : W →L[ℝ] W :=
  (L : E →L[ℝ] W) ∘L Floer.almostComplexInChartAt I q
    (fun (_ : ℝ × ℝ) x ↦ J₀.almostComplexStructureAt x) (0, L.symm y) ∘L (L.symm : W →L[ℝ] E)

section ChartStructure

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  (J₀ : SmoothAlmostComplexStructure I M) (q : M) (L : E ≃L[ℝ] W)

private theorem chartStructure_apply (y v : W) :
    chartStructure J₀ q L y v = L (Floer.almostComplexInChartAt I q
      (fun (_ : ℝ × ℝ) x ↦ J₀.almostComplexStructureAt x) (0, L.symm y) (L.symm v)) :=
  (rfl)

private theorem chartStructure_apply_apply {y : W} (hy : L.symm y ∈ (extChartAt I q).target)
    (v : W) : chartStructure J₀ q L y (chartStructure J₀ q L y v) = -v := by
  simp only [chartStructure_apply, L.symm_apply_apply,
    Floer.almostComplexInChartAt_apply_apply hy, map_neg, L.apply_symm_apply]

private theorem contDiffOn_chartStructure :
    ContDiffOn ℝ 2 (chartStructure J₀ q L) (L.symm ⁻¹' (extChartAt I q).target) :=
  (contDiffOn_const.clm_comp (((Floer.contDiffOn_almostComplexInChartAt_const J₀ q
    (Q := ℝ × ℝ) (n := 2)).comp ((contDiff_const.prodMk contDiff_id).comp
      L.symm.contDiff).contDiffOn fun _ hy ↦ ⟨mem_univ _, hy⟩))).clm_comp contDiffOn_const

end ChartStructure

/-- **A chart in which `J₀` is tamed by a constant form.** Around every point `q` of a manifold,
the structure `J₀`, read in the chart at `q` and in suitable linear coordinates `L` on a Euclidean
space, is at the image of `q` an orthogonal complex structure `J_c`. On a closed ball about that
point, inside the chart, it is bounded and tamed with constant `1 / 2` by the constant form
`⟪J_c ·, ·⟫`. -/
private theorem exists_chartStructure_tames [I.Boundaryless]
    (J₀ : SmoothAlmostComplexStructure I M) (q : M) :
    ∃ (Jc : AlmostComplexStructure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
      (hJc : ∀ v w, ⟪Jc v, Jc w⟫ = ⟪v, w⟫)
      (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (r B : ℝ), 0 < r ∧
      closedBall (L (extChartAt I q q)) r ⊆ L.symm ⁻¹' (extChartAt I q).target ∧
      (∀ y ∈ closedBall (L (extChartAt I q q)) r, ‖chartStructure J₀ q L y‖ ≤ B) ∧
      ∀ y ∈ closedBall (L (extChartAt I q q)) r, ∀ v,
        1 / 2 * ‖v‖ ^ 2 ≤ Jc.symplecticForm hJc v (chartStructure J₀ q L y v) := by
  set φ := extChartAt I q
  have hq : φ q ∈ φ.target := mem_extChartAt_target q
  let A : AlmostComplexStructure E :=
    ⟨(Floer.almostComplexInChartAt I q (fun (_ : ℝ × ℝ) x ↦ J₀.almostComplexStructureAt x)
      (0, φ q)).toLinearMap, LinearMap.ext fun v ↦ by
        simpa only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, LinearMap.neg_apply,
          LinearMap.id_apply] using Floer.almostComplexInChartAt_apply_apply hq (0 : ℝ × ℝ) v⟩
  obtain ⟨Jc, hJc, L, hL⟩ := A.exists_continuousLinearEquiv_euclideanSpace_conj
  set f := chartStructure J₀ q L
  set y₀ := L (φ q)
  -- At `y₀` the structure in the chart is `J_c`.
  have hcenter (v) : f y₀ v = Jc v := by
    rw [chartStructure_apply, L.symm_apply_apply]
    -- `A` is, by definition, the structure read in the chart at `φ q`.
    exact (hL (L.symm v)).trans (by rw [L.apply_symm_apply])
  have hopen : IsOpen (L.symm ⁻¹' φ.target) :=
    (isOpen_extChartAt_target q).preimage L.symm.continuous
  have hy₀ : y₀ ∈ L.symm ⁻¹' φ.target := by simpa [y₀] using hq
  have hcont : ContinuousAt f y₀ :=
    (contDiffOn_chartStructure J₀ q L).continuousOn.continuousAt (hopen.mem_nhds hy₀)
  have hev : ∀ᶠ y in 𝓝 y₀, y ∈ L.symm ⁻¹' φ.target ∧ dist (f y) (f y₀) < 1 / 2 :=
    Filter.Eventually.and (hopen.mem_nhds hy₀) (Metric.tendsto_nhds.1 hcont (1 / 2) one_half_pos)
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hev
  refine ⟨Jc, hJc, L, r, ‖f y₀‖ + 1, hr, fun y hy ↦ (hsub hy).1, fun y hy ↦ ?_,
    fun y hy v ↦ ?_⟩
  · have h := (hsub hy).2
    rw [dist_eq_norm] at h
    linarith [norm_le_norm_add_norm_sub' (f y) (f y₀)]
  · -- `⟪J_c v, f y v⟫ = ‖v‖² + ⟪J_c v, (f y - f y₀) v⟫`, and the error term is at most `‖v‖² / 2`.
    have h := (hsub hy).2
    rw [dist_eq_norm] at h
    have hJv : ‖Jc v‖ = ‖v‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq, hJc]
    have herr : |⟪Jc v, (f y - f y₀) v⟫| ≤ ‖v‖ * (1 / 2 * ‖v‖) := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [hJv]
      gcongr
      exact ((f y - f y₀).le_opNorm v).trans (mul_le_mul_of_nonneg_right h.le (norm_nonneg _))
    have hsplit : Jc.symplecticForm hJc v (f y v) = ‖v‖ ^ 2 + ⟪Jc v, (f y - f y₀) v⟫ := by
      rw [AlmostComplexStructure.symplecticForm_apply, sub_apply, hcenter,
        inner_sub_right, hJc, real_inner_self_eq_norm_sq]
      ring
    rw [hsplit]
    nlinarith [neg_abs_le ⟪Jc v, (f y - f y₀) v⟫]

omit [FiniteDimensional ℝ E] in
/-- **A pseudoholomorphic map read in a chart, in the complex coordinate.** Let `u` be `C³` and
`J₀`-holomorphic on an open set `U` of `ℝ × ℝ`, and let `w ∈ ℂ` have real coordinates in `U`, with
`u` there in the source of the chart at `q`. Then the coordinate expression
`v = L ∘ φ ∘ u ∘ equivRealProdCLM` of `u`, for the chart `φ` at `q` and linear coordinates `L`, is
`C³` at `w` and solves `∂ₜv = J(v) ∂ₛv` there, for the structure `J = chartStructure J₀ q L`. -/
private theorem contDiffAt_and_fderiv_I_eq_chartStructure [FiniteDimensional ℝ E] {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] (ω : SmoothTwoForm I M)
    (J₀ : SmoothAlmostComplexStructure I M) (q : M) (L : E ≃L[ℝ] W) {u : ℝ × ℝ → M}
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u U)
    (hhol : ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J₀.almostComplexStructureAt (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) u z).toLinearMap)
    {w : ℂ} (hw : equivRealProdCLM w ∈ U) (hwq : u (equivRealProdCLM w) ∈ (extChartAt I q).source) :
    ContDiffAt ℝ 3 (fun w ↦ L (extChartAt I q (u (equivRealProdCLM w)))) w ∧
      fderiv ℝ (fun w ↦ L (extChartAt I q (u (equivRealProdCLM w)))) w Complex.I =
        chartStructure J₀ q L (L (extChartAt I q (u (equivRealProdCLM w))))
          (fderiv ℝ (fun w ↦ L (extChartAt I q (u (equivRealProdCLM w)))) w 1) := by
  set U' := U ∩ u ⁻¹' (extChartAt I q).source
  have hU' : IsOpen U' := hu.continuousOn.isOpen_inter_preimage hU (isOpen_extChartAt_source q)
  obtain ⟨hcd, heq⟩ := ω.contDiffOn_extChartAt_comp_and_fderiv_stdComplexLineImag_sub
    (Ks := fun _ _ ↦ 0) (Kt := fun _ _ ↦ 0) (J := fun _ x ↦ J₀.almostComplexStructureAt x) hU'
    (hu.mono inter_subset_left) (by norm_num) (fun _ hz ↦ hz.2) fun z hz ↦ hhol z hz.1
  have hzU' : equivRealProdCLM w ∈ U' := ⟨hw, hwq⟩
  have hcomp : (fun w ↦ L (extChartAt I q (u (equivRealProdCLM w)))) =
      (L ∘ (extChartAt I q ∘ u)) ∘ equivRealProdCLM := rfl
  refine ⟨?_, ?_⟩
  · rw [hcomp]
    exact (L.contDiff.contDiffAt.comp _ (hcd.contDiffAt (hU'.mem_nhds hzU'))).comp w
      equivRealProdCLM.contDiff.contDiffAt
  · have h := heq _ hzU'
    simp only [hamiltonianOneFormInChartAt_stdComplexLineReal,
      hamiltonianOneFormInChartAt_stdComplexLineImag, hamiltonianVectorFieldInChartAt_zero,
      Pi.zero_apply, sub_zero] at h
    rw [hcomp, fderiv_comp_equivRealProdCLM_I, fderiv_comp_equivRealProdCLM_one, L.comp_fderiv,
      chartStructure_apply]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, L.symm_apply_apply]
    -- The structure read in the chart does not depend on the domain point.
    rw [Function.comp_apply, Floer.almostComplexInChartAt_const _ _ (0 : ℝ × ℝ)] at h
    exact congrArg L h

/-- **The energy density bounds the derivative in a chart.** On a compact set `D` of the domain,
where a `J₀`-holomorphic map `u` lies in the chart `φ` at `q` with coordinates, in linear
coordinates `L`, in a compact set `K` inside the chart, its coordinate expression satisfies
`‖∂ₛ(L ∘ φ ∘ u)‖² ≤ A ρ + B` for the energy density `ρ`. -/
private theorem IsNondegenerate.exists_forall_norm_fderiv_chart_sq_le
    (hω : ω.IsNondegenerate) (J₀ : SmoothAlmostComplexStructure I M)
    (hJ₀ : ∀ x, (hω.symplecticFormAt x).Tames (J₀.almostComplexStructureAt x)) (q : M)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (L : E ≃L[ℝ] W) {K : Set W}
    (hK : IsCompact K) (hKt : K ⊆ L.symm ⁻¹' (extChartAt I q).target) {D : Set (ℝ × ℝ)}
    (hD : IsCompact D) :
    ∃ A ≥ 0, ∃ B ≥ 0, ∀ ⦃u : ℝ × ℝ → M⦄ ⦃z : ℝ × ℝ⦄, z ∈ D → u z ∈ (extChartAt I q).source →
      L (extChartAt I q (u z)) ∈ K → MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u z →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J₀.almostComplexStructureAt (u z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) u z).toLinearMap →
      ‖fderiv ℝ (fun z ↦ L (extChartAt I q (u z))) z stdComplexLineReal‖ ^ 2 ≤
        A * ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) u z + B := by
  set φ := extChartAt I q
  set KE := L.symm '' K
  have hKE : IsCompact KE := hK.image L.symm.continuous
  have hKEt : KE ⊆ φ.target := by
    rintro _ ⟨y, hy, rfl⟩
    exact hKt hy
  have hπ : MapsTo (fun p : (Unit × (ℝ × ℝ)) × E ↦ (p.1.2, p.2)) ((univ ×ˢ D) ×ˢ KE) (D ×ˢ KE) :=
    fun p hp ↦ ⟨hp.1.2, hp.2⟩
  have hX0 : ContinuousOn (ω.hamiltonianVectorFieldInChartAt q (fun (_ : ℝ × ℝ) (_ : M) ↦ 0))
      (D ×ˢ KE) := by
    rw [hamiltonianVectorFieldInChartAt_zero]
    exact continuousOn_const
  obtain ⟨Ac, hAc, Bc, hBc, hcmp⟩ := hω.exists_forall_norm_fderiv_extChartAt_comp_sq_le
    (J := fun (_ : Unit) (_ : ℝ × ℝ) x ↦ J₀.almostComplexStructureAt x)
    (Ks := fun _ _ _ ↦ 0) (Kt := fun _ _ _ ↦ 0) q isCompact_univ hD hKE
    hKEt (Floer.continuousOn_almostComplexInChartAt_uncurry_const
      ((Floer.contDiffOn_almostComplexInChartAt_const J₀ q (Q := ℝ × ℝ) (n := 0)).continuousOn.mono
        fun p (hp : p ∈ D ×ˢ KE) ↦ ⟨mem_univ _, hKEt hp.2⟩) hπ)
    (continuousOn_hamiltonianVectorFieldInChartAt_uncurry_const hX0 hπ) fun _ _ _ _ _ _ ↦ hJ₀ _
  set Lc : ℝ := ‖L.toContinuousLinearMap‖
  refine ⟨Lc ^ 2 * Ac, by positivity, Lc ^ 2 * Bc, by positivity,
    fun u z hz hus huK hmd hhol ↦ ?_⟩
  have h := hcmp (p := ()) (mem_univ _) hz hus ⟨L (φ (u z)), huK, L.symm_apply_apply _⟩ hmd hhol
  have hfd : fderiv ℝ (fun z ↦ L (φ (u z))) z stdComplexLineReal =
      L (fderiv ℝ (φ ∘ u) z stdComplexLineReal) := by
    rw [show (fun z ↦ L (φ (u z))) = L ∘ (φ ∘ u) from rfl, L.comp_fderiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  rw [hfd]
  calc ‖L (fderiv ℝ (φ ∘ u) z stdComplexLineReal)‖ ^ 2
      ≤ (Lc * ‖fderiv ℝ (φ ∘ u) z stdComplexLineReal‖) ^ 2 := by
        gcongr
        exact L.toContinuousLinearMap.le_opNorm _
    _ = Lc ^ 2 * ‖fderiv ℝ (φ ∘ u) z stdComplexLineReal‖ ^ 2 := by ring
    _ ≤ Lc ^ 2 * (Ac * ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) u z + Bc) :=
        mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = _ := by ring

/-- **Constants for the localization.** For `r > 0`, `B ≥ 0` and `δ > 0` there are `η > 0` and
`0 < ε ≤ δ` such that the bound of the neck estimate, with tameness constant `1 / 2`, bound `B` on
the structure, bound `η` on the scaled derivative and energy below `ε`, is at most `r / 4`. -/
private theorem exists_pos_neck_bound_le {r B δ : ℝ} (hr : 0 < r) (hB : 0 ≤ B) (hδ : 0 < δ) :
    ∃ η > 0, ∃ ε > 0, ε ≤ δ ∧ ∀ E' < ε, 6 * (π + 1) * η +
      2 * ((1 + B) * (2 * π + (1 + B) ^ 2 / (1 / 2)) * √(32 * E' / π)) ≤ r / 4 := by
  set C₁ : ℝ := (1 + B) * (2 * π + (1 + B) ^ 2 / (1 / 2))
  have hC₁ : 0 < C₁ := by positivity
  refine ⟨r / (48 * (π + 1)), by positivity, min δ (π / 32 * (r / (16 * C₁)) ^ 2),
    lt_min hδ (by positivity), min_le_left _ _, fun E' hE' ↦ ?_⟩
  have h1 : 6 * (π + 1) * (r / (48 * (π + 1))) = r / 8 := by
    field_simp
    ring
  have h3 : 32 * E' / π ≤ (r / (16 * C₁)) ^ 2 := by
    rw [div_le_iff₀ Real.pi_pos]
    nlinarith [min_le_right δ (π / 32 * (r / (16 * C₁)) ^ 2)]
  have h2 : C₁ * √(32 * E' / π) ≤ r / 16 := by
    calc C₁ * √(32 * E' / π) ≤ C₁ * (r / (16 * C₁)) := by
          gcongr
          exact (Real.sqrt_le_sqrt h3).trans_eq (Real.sqrt_sq (by positivity))
      _ = r / 16 := by field_simp
  linarith

/-- **Decay of the scaled derivative.** Let `v : ℂ → W` satisfy `‖dv(w)‖ ≤ C ‖∂ₛv(w)‖` and
`‖∂ₛv(w)‖² ≤ A ρ(z) + B` on a set `T`, where `z` has complex coordinate `w` and `ρ(z) ≥ 0`. If
`‖z - z₀‖² ρ(z) → 0` as `z → z₀`, then near the point `w₀` with real coordinates `z₀`,
`‖w - w₀‖ ‖dv(w)‖ ≤ η` on `T`. -/
private theorem eventually_norm_sub_mul_norm_fderiv_le {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {v : ℂ → W} {ρ : ℝ × ℝ → ℝ} {z₀ : ℝ × ℝ} {T : Set ℂ} {A B C η : ℝ}
    (hA : 0 ≤ A) (hC : 0 < C) (hη : 0 < η)
    (hdecay : Tendsto (fun z ↦ ‖z - z₀‖ ^ 2 * ρ z) (𝓝[≠] z₀) (𝓝 0))
    (hρ : ∀ w ∈ T, 0 ≤ ρ (equivRealProdCLM w))
    (hbound : ∀ w ∈ T, ‖fderiv ℝ v w 1‖ ^ 2 ≤ A * ρ (equivRealProdCLM w) + B)
    (hop : ∀ w ∈ T, ‖fderiv ℝ v w‖ ≤ C * ‖fderiv ℝ v w 1‖) :
    ∀ᶠ w in 𝓝[≠] equivRealProdCLM.symm z₀, w ∈ T →
      ‖w - equivRealProdCLM.symm z₀‖ * ‖fderiv ℝ v w‖ ≤ η := by
  rw [← map_equivRealProdCLM_nhdsNE] at hdecay
  set w₀ := equivRealProdCLM.symm z₀
  have hsq : Tendsto (fun w ↦ ‖w - w₀‖ ^ 2) (𝓝[≠] w₀) (𝓝 0) := by
    have h : Continuous fun w : ℂ ↦ ‖w - w₀‖ ^ 2 := by fun_prop
    simpa using (h.tendsto w₀).mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun w ↦ A * (4 * (‖equivRealProdCLM w - z₀‖ ^ 2 * ρ (equivRealProdCLM w))) +
      B * ‖w - w₀‖ ^ 2) (𝓝[≠] w₀) (𝓝 0) := by
    simpa using (((tendsto_map'_iff.1 hdecay).const_mul 4).const_mul A).add (hsq.const_mul B)
  filter_upwards [hlim.eventually (gt_mem_nhds (by positivity : 0 < (η / C) ^ 2))] with w hgw hw
  -- `‖w - w₀‖ ≤ 2 ‖z - z₀‖`, so `(‖w - w₀‖ ‖∂ₛv(w)‖)² < (η / C)²`.
  have h4 : ‖w - w₀‖ ^ 2 ≤ 4 * ‖equivRealProdCLM w - z₀‖ ^ 2 := by
    have h : ‖w - w₀‖ ≤ 2 * ‖equivRealProdCLM w - z₀‖ :=
      norm_sub_equivRealProdCLM_symm_le_two_mul w z₀
    nlinarith [norm_nonneg (w - w₀), norm_nonneg (equivRealProdCLM w - z₀)]
  have hsq' : (‖w - w₀‖ * ‖fderiv ℝ v w 1‖) ^ 2 < (η / C) ^ 2 := by
    calc (‖w - w₀‖ * ‖fderiv ℝ v w 1‖) ^ 2 = ‖w - w₀‖ ^ 2 * ‖fderiv ℝ v w 1‖ ^ 2 := by ring
      _ ≤ ‖w - w₀‖ ^ 2 * (A * ρ (equivRealProdCLM w) + B) := by gcongr; exact hbound w hw
      _ = A * (‖w - w₀‖ ^ 2 * ρ (equivRealProdCLM w)) + B * ‖w - w₀‖ ^ 2 := by ring
      _ ≤ A * (4 * (‖equivRealProdCLM w - z₀‖ ^ 2 * ρ (equivRealProdCLM w))) +
          B * ‖w - w₀‖ ^ 2 := by
          have := mul_le_mul_of_nonneg_right h4 (hρ w hw)
          exact add_le_add_left (mul_le_mul_of_nonneg_left (by linarith) hA) _
      _ < (η / C) ^ 2 := hgw
  have hlt : ‖w - w₀‖ * ‖fderiv ℝ v w 1‖ < η / C := lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq'
  calc ‖w - w₀‖ * ‖fderiv ℝ v w‖ ≤ ‖w - w₀‖ * (C * ‖fderiv ℝ v w 1‖) := by
        gcongr
        exact hop w hw
    _ = C * (‖w - w₀‖ * ‖fderiv ℝ v w 1‖) := by ring
    _ ≤ C * (η / C) := by gcongr
    _ = η := by field_simp

/-- **Small energy on small annuli.** Let `0 ≤ F ≤ g` on a set `T`, with `g` integrable on the disc
`B_R(w₀)` and nonnegative on the punctured disc. For every `ε > 0`, the integral of `F` over every
annulus about `w₀` contained in `T`, of outer radius small enough, is less than `ε`. -/
private theorem eventually_setIntegral_setOf_le_norm_sub_le_lt {F g : ℂ → ℝ} {w₀ : ℂ} {R : ℝ}
    {T : Set ℂ} (hR : 0 < R) (hg : IntegrableOn g (ball w₀ R))
    (hg0 : ∀ w ∈ ball w₀ R \ {w₀}, 0 ≤ g w) (hF0 : ∀ w, 0 ≤ F w) (hFg : ∀ w ∈ T, F w ≤ g w)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b in 𝓝[>] 0, ∀ a ρ, 0 < a → ρ < b → {z : ℂ | a ≤ ‖z - w₀‖ ∧ ‖z - w₀‖ ≤ ρ} ⊆ T →
      ∫ z in {z : ℂ | a ≤ ‖z - w₀‖ ∧ ‖z - w₀‖ ≤ ρ}, F z < ε := by
  -- The integral of `g` over small discs about `w₀` is small.
  obtain ⟨b₀, hb₀, hb₀s⟩ := Metric.eventually_nhds_iff.1
    ((hg.tendsto_setIntegral_ball_nhds_zero w₀).eventually (gt_mem_nhds hε))
  filter_upwards [Ioo_mem_nhdsGT (lt_min hR hb₀)] with b hb a ρ ha hρ hT
  have hbR : b ≤ R := hb.2.le.trans (min_le_left _ _)
  have hAsub : {z : ℂ | a ≤ ‖z - w₀‖ ∧ ‖z - w₀‖ ≤ ρ} ⊆ ball w₀ b \ {w₀} :=
    setOf_le_norm_sub_le_subset_ball_sdiff_singleton ha hρ
  have hAm : MeasurableSet {z : ℂ | a ≤ ‖z - w₀‖ ∧ ‖z - w₀‖ ≤ ρ} :=
    (isCompact_setOf_le_norm_sub_le w₀ a ρ).isClosed.measurableSet
  have hgb : IntegrableOn g (ball w₀ b) := hg.mono_set (ball_subset_ball hbR)
  have hg0b : ∀ᵐ w ∂volume.restrict (ball w₀ b), 0 ≤ g w := by
    have hne : ∀ᵐ w ∂(volume : Measure ℂ), w ∈ ({w₀} : Set ℂ)ᶜ :=
      compl_mem_ae_iff.2 (measure_singleton w₀)
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hne] with w hw hw'
    exact hg0 w ⟨ball_subset_ball hbR hw, hw'⟩
  have hgsmall : ∫ w in ball w₀ b, g w < ε := by
    have hbb₀ : b < b₀ := hb.2.trans_le (min_le_right _ _)
    have h := hb₀s (by rwa [Real.dist_eq, sub_zero, abs_of_pos hb.1] : dist b 0 < b₀)
    rwa [Measure.restrict_restrict measurableSet_ball, inter_eq_left.2 (ball_subset_ball hbR)] at h
  calc ∫ z in {z : ℂ | a ≤ ‖z - w₀‖ ∧ ‖z - w₀‖ ≤ ρ}, F z
      ≤ ∫ z in {z : ℂ | a ≤ ‖z - w₀‖ ∧ ‖z - w₀‖ ≤ ρ}, g z :=
        integral_mono_of_nonneg (Eventually.of_forall hF0)
          (hgb.mono_set (hAsub.trans sdiff_subset))
          ((ae_restrict_iff' hAm).2 (Eventually.of_forall fun z hz ↦ hFg z (hT hz)))
    _ ≤ ∫ w in ball w₀ b, g w :=
        setIntegral_mono_set hgb hg0b (hAsub.trans sdiff_subset).eventuallySubset
    _ < ε := hgsmall

/-- **Small annuli have small image.** Let `J` be `C²` on an open set `U` containing a compact set
`K`, with `J(x)² = -1`, `‖J(x)‖ ≤ B` and tameness constant `1 / 2` for `ω` on `K`. Let `v` solve
`∂ₜv = J(v) ∂ₛv`, be `C³` and take values in `K` at the points of a set `P` in the punctured disc
`B_R(w₀) \ {w₀}`, with `‖∂ₛv‖² ≤ g` there for `g` integrable on the disc and nonnegative on the
punctured disc. If the scaled derivative `‖w - w₀‖ ‖dv(w)‖` tends to `0` at `w₀` along `P`, then
for every `ε > 0` every small enough annulus about `w₀` contained in `P` has image under `v` of
diameter at most `ε`. -/
private theorem eventually_norm_sub_le_annulus {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {ω : SymplecticForm V}
    {J₀ : AlmostComplexStructure V} (hω : ∀ x y, ω x (J₀ y) = ⟪x, y⟫) {J : V → V →L[ℝ] V}
    {U K : Set V} (hU : IsOpen U) (hJ : ContDiffOn ℝ 2 J U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hJsq : ∀ y ∈ K, ∀ x, J y (J y x) = -x) {B : ℝ} (hB : 0 ≤ B) (hJB : ∀ y ∈ K, ‖J y‖ ≤ B)
    (htame : ∀ y ∈ K, ∀ x, 1 / 2 * ‖x‖ ^ 2 ≤ ω x (J y x)) {v : ℂ → V} {g : ℂ → ℝ} {w₀ : ℂ}
    {R : ℝ} {P : Set ℂ} (hR : 0 < R) (hg : IntegrableOn g (ball w₀ R))
    (hg0 : ∀ w ∈ ball w₀ R \ {w₀}, 0 ≤ g w)
    (hv : ∀ w ∈ (ball w₀ R \ {w₀}) ∩ P,
      ContDiffAt ℝ 3 v w ∧ fderiv ℝ v w Complex.I = J (v w) (fderiv ℝ v w 1))
    (hvK : ∀ w ∈ (ball w₀ R \ {w₀}) ∩ P, v w ∈ K)
    (hbound : ∀ w ∈ (ball w₀ R \ {w₀}) ∩ P, ‖fderiv ℝ v w 1‖ ^ 2 ≤ g w)
    (hscaled : ∀ η > 0, ∀ᶠ w in 𝓝[≠] w₀, w ∈ (ball w₀ R \ {w₀}) ∩ P →
      ‖w - w₀‖ * ‖fderiv ℝ v w‖ ≤ η)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b in 𝓝[>] 0, ∀ a ρ, 0 < a → ρ < b → {z : ℂ | a ≤ ‖z - w₀‖ ∧ ‖z - w₀‖ ≤ ρ} ⊆ P →
      ∀ z ∈ {z : ℂ | a ≤ ‖z - w₀‖ ∧ ‖z - w₀‖ ≤ ρ}, ∀ z' ∈ {z : ℂ | a ≤ ‖z - w₀‖ ∧ ‖z - w₀‖ ≤ ρ},
        ‖v z - v z'‖ ≤ ε := by
  obtain ⟨δ, hδ, hneck⟩ :=
    SymplecticForm.exists_pos_forall_norm_sub_le_annulus_of_norm_sub_mul_norm_fderiv_le hω hU hJ
      hK hKU hJsq
  obtain ⟨η₀, hη₀, εE, hεE, hεEδ, hdiam⟩ :=
    exists_pos_neck_bound_le (r := 4 * ε) (by positivity) hB hδ
  obtain ⟨b₂, hb₂, hb₂s⟩ := Metric.mem_nhdsWithin_iff.1 (hscaled η₀ hη₀)
  filter_upwards [eventually_setIntegral_setOf_le_norm_sub_le_lt
    (F := fun w ↦ ‖fderiv ℝ v w 1‖ ^ 2) hR hg hg0 (fun _ ↦ sq_nonneg _) hbound hεE,
    Ioo_mem_nhdsGT (lt_min hR hb₂)] with b hE hb a ρ ha hρ hP z hz z' hz'
  have hA {y : ℂ} (hy : y ∈ {z : ℂ | a ≤ ‖z - w₀‖ ∧ ‖z - w₀‖ ≤ ρ}) :
      y ∈ (ball w₀ R \ {w₀}) ∩ P :=
    ⟨setOf_le_norm_sub_le_subset_ball_sdiff_singleton ha
      (hρ.trans (hb.2.trans_le (min_le_left _ _))) hy, hP hy⟩
  have hE' := hE a ρ ha hρ fun y hy ↦ hA hy
  have hd := hneck (u := v) (z₀ := w₀) (a := a) (b := ρ) (c := 1 / 2) (M := B) (η := η₀) ha
    one_half_pos (fun y hy ↦ (hv y (hA hy)).1) (fun y hy ↦ (hv y (hA hy)).2)
    (fun y hy ↦ htame _ (hvK y (hA hy))) (fun y hy ↦ hJB _ (hvK y (hA hy)))
    (fun y hy ↦ hvK y (hA hy)) (hE'.trans_le hεEδ)
    (fun y hy ↦ hb₂s ⟨mem_ball_iff_norm.2 (hy.2.trans_lt
      (hρ.trans (hb.2.trans_le (min_le_right _ _)))), (hA hy).1.2⟩ (hA hy)) z hz z' hz'
  exact (hd.trans (hdiam _ hE')).trans_eq (by ring)

/-- **Finite energy from a pointwise bound.** If `v` is `C¹` on the punctured disc
`B_R(w₀) \ {w₀}`, with `‖∂ₛv‖² ≤ g` there for `g` integrable on the disc, then `‖∂ₛv‖²` is
integrable on the disc. -/
private theorem integrableOn_sq_norm_fderiv_one_ball {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {v : ℂ → W} {g : ℂ → ℝ} {w₀ : ℂ} {R : ℝ}
    (hv : ContDiffOn ℝ 1 v (ball w₀ R \ {w₀})) (hg : IntegrableOn g (ball w₀ R))
    (hvg : ∀ w ∈ ball w₀ R \ {w₀}, ‖fderiv ℝ v w 1‖ ^ 2 ≤ g w) :
    IntegrableOn (fun w ↦ ‖fderiv ℝ v w 1‖ ^ 2) (ball w₀ R) := by
  have hS : MeasurableSet (ball w₀ R \ {w₀}) := measurableSet_ball.diff (measurableSet_singleton _)
  refine (integrableOn_of_le_mul_add (A := 1) (B := 0) hS
    ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top).ne
    ((((hv.continuousOn_fderiv_of_isOpen (isOpen_ball.sdiff isClosed_singleton)
      le_rfl).clm_apply continuousOn_const).norm.pow 2).aestronglyMeasurable hS)
    (hg.mono_set sdiff_subset) (fun _ _ ↦ sq_nonneg _) fun w hw ↦ ?_).congr_set_ae
      (sdiff_null_ae_eq_self (measure_singleton _)).symm
  rw [one_mul, add_zero]
  exact hvg w hw

/-- **Localization.** Let `e` be a continuous injective map from a compact space `X` to a metric
space and `ψ` a map continuous on an open set `s ⊆ X`, such that the pieces
`S ρ = s ∩ ψ⁻¹ (closedBall y₀ ρ)` are closed for `ρ ≤ r`. Let `f` be continuous on a punctured disc
`B_R(w₀) \ {w₀}` of `ℂ`, and suppose that
* `f` takes values in `s ∩ ψ⁻¹ (ball y₀ (r / 8))` arbitrarily close to `w₀`,
* the images of the circles about `w₀` under `e ∘ f` have diameter tending to `0`, and
* below some radius, every annulus about `w₀` mapped by `f` into `S r` has image under `ψ ∘ f` of
  diameter at most `r / 4`.

Then `f` maps a whole punctured disc about `w₀` into `S (3 r / 8)`. -/
private theorem exists_pos_forall_mem_of_tendsto_diam {X Y W : Type*} [TopologicalSpace X]
    [CompactSpace X] [MetricSpace Y] [NormedAddCommGroup W] {e : X → Y} (he : Continuous e)
    (he_inj : Injective e) {s : Set X} (hs : IsOpen s) {ψ : X → W} (hψ : ContinuousOn ψ s)
    {y₀ : W} {r : ℝ} (hr : 0 < r) (hS : ∀ ρ ≤ r, IsClosed (s ∩ ψ ⁻¹' closedBall y₀ ρ))
    {f : ℂ → X} {w₀ : ℂ} {R : ℝ} (hR : 0 < R) (hf : ContinuousOn f (ball w₀ R \ {w₀}))
    (hfreq : ∃ᶠ w in 𝓝[≠] w₀, f w ∈ s ∩ ψ ⁻¹' ball y₀ (r / 8))
    (hcirc : Tendsto (fun ρ ↦ diam ((fun w ↦ e (f w)) '' sphere w₀ ρ)) (𝓝[>] 0) (𝓝 0))
    (hneck : ∀ᶠ b in 𝓝[>] 0, ∀ a ρ, 0 < a → ρ < b →
      MapsTo f {z : ℂ | a ≤ ‖z - w₀‖ ∧ ‖z - w₀‖ ≤ ρ} (s ∩ ψ ⁻¹' closedBall y₀ r) →
      ∀ z ∈ {z : ℂ | a ≤ ‖z - w₀‖ ∧ ‖z - w₀‖ ≤ ρ}, ∀ z' ∈ {z : ℂ | a ≤ ‖z - w₀‖ ∧ ‖z - w₀‖ ≤ ρ},
        ‖ψ (f z) - ψ (f z')‖ ≤ r / 4) :
    ∃ b, 0 < b ∧ b ≤ R ∧ ∀ w ∈ ball w₀ b \ {w₀}, f w ∈ s ∩ ψ ⁻¹' closedBall y₀ (3 * r / 8) := by
  set S : ℝ → Set X := fun ρ ↦ s ∩ ψ ⁻¹' closedBall y₀ ρ
  set O : ℝ → Set X := fun ρ ↦ s ∩ ψ ⁻¹' ball y₀ ρ
  have hO (ρ : ℝ) : IsOpen (O ρ) := hψ.isOpen_inter_preimage hs isOpen_ball
  have hSO {ρ ρ' : ℝ} (h : ρ < ρ') : S ρ ⊆ O ρ' := fun x hx ↦ ⟨hx.1, closedBall_subset_ball h hx.2⟩
  have hOS {ρ ρ' : ℝ} (h : ρ ≤ ρ') : O ρ ⊆ S ρ' :=
    fun x hx ↦ ⟨hx.1, ball_subset_closedBall.trans (closedBall_subset_closedBall h) hx.2⟩
  have hOO {ρ ρ' : ℝ} (h : ρ ≤ ρ') : O ρ ⊆ O ρ' := fun x hx ↦ ⟨hx.1, ball_subset_ball h hx.2⟩
  -- **Separation.** Points close, through `e`, to a point of `S (r / 8)` lie in `O (r / 4)`.
  obtain ⟨εe, hεe, hsep⟩ := exists_pos_forall_dist_lt_mem_of_subset he he_inj
    (hS (r / 8) (by linarith)) (hO (r / 4)) (hSO (by linarith))
  -- **The radius.** Below `b` the circles have small image through `e`, and the annuli small image
  -- through `ψ`.
  obtain ⟨b₃, hb₃, hb₃s⟩ :=
    mem_nhdsGT_iff_exists_Ioo_subset.1 (hcirc.eventually (gt_mem_nhds hεe))
  obtain ⟨b, hbn, hb⟩ := (hneck.and (Ioo_mem_nhdsGT (lt_min hR hb₃))).exists
  have hbR : b < R := hb.2.trans_le (min_le_left _ _)
  have hb₃' : b < b₃ := hb.2.trans_le (min_le_right _ _)
  refine ⟨b, hb.1, hbR.le, fun w hw ↦ ?_⟩
  /- Start from a point `w₁` closer to `w₀`, mapped into `O (r / 8)`, whose circle is mapped into
  `O (r / 4)`, and induct on the outer radius of the annulus about `w₀` from it. -/
  have hwpos : 0 < ‖w - w₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hw.2)
  have hwb : ‖w - w₀‖ < b := mem_ball_iff_norm.1 hw.1
  have hev : ∀ᶠ w' in 𝓝[≠] w₀, w' ∈ ball w₀ ‖w - w₀‖ ∧ w' ≠ w₀ :=
    Filter.Eventually.and (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds w₀ hwpos))
      self_mem_nhdsWithin
  obtain ⟨w₁, hw₁O, hw₁b, hw₁ne⟩ := (hfreq.and_eventually hev).exists
  set a := ‖w₁ - w₀‖
  have ha : 0 < a := norm_pos_iff.2 (sub_ne_zero.2 hw₁ne)
  have haw : a < ‖w - w₀‖ := mem_ball_iff_norm.1 hw₁b
  have hann {z : ℂ} (hz₁ : a ≤ ‖z - w₀‖) (hz₂ : ‖z - w₀‖ ≤ ‖w - w₀‖) : z ∈ ball w₀ R \ {w₀} :=
    setOf_le_norm_sub_le_subset_ball_sdiff_singleton ha (hwb.trans hbR) ⟨hz₁, hz₂⟩
  refine mapsTo_setOf_le_norm_sub_le_of_forall_mapsTo (O := O (r / 2)) (S := S (3 * r / 8)) ha.le
    (hO _) (hS _ (by linarith)) (hSO (by linarith)) (hf.mono fun z hz ↦ hann hz.1 hz.2)
    (fun z hz ↦ ?_) (fun ρ' hρ' hmapsO z hz ↦ ?_) ⟨haw.le, le_rfl⟩
  · -- The circle of radius `a` has small image through `e`, so it is mapped into `O (r / 4)`.
    have hcont : ContinuousOn (fun w ↦ e (f w)) (sphere w₀ a) :=
      he.comp_continuousOn (hf.mono fun z' hz' ↦
        hann (mem_sphere_iff_norm.1 hz').ge ((mem_sphere_iff_norm.1 hz').trans_le haw.le))
    refine hOO (by linarith) (hsep _ _ (hOS le_rfl hw₁O) ?_)
    exact (dist_le_diam_of_mem ((isCompact_sphere w₀ a).image_of_continuousOn
      hcont).isBounded (mem_image_of_mem _ (mem_sphere_iff_norm.2 hz))
      (mem_image_of_mem _ (mem_sphere_iff_norm.2 rfl))).trans_lt
      (hb₃s ⟨ha, (haw.trans hwb).trans hb₃'⟩)
  · -- An annulus mapped into `O (r / 2)` has image within `r / 4` of `ψ (f w₁)`.
    have hd := hbn a ρ' ha (hρ'.trans_lt hwb) (fun z' hz' ↦ hOS (by linarith) (hmapsO hz')) z hz
      w₁ ⟨le_rfl, hz.1.trans hz.2⟩
    have h2 : ‖ψ (f w₁) - y₀‖ < r / 8 := mem_ball_iff_norm.1 hw₁O.2
    refine ⟨(hmapsO hz).1, ?_⟩
    rw [mem_preimage, mem_closedBall_iff_norm]
    calc ‖ψ (f z) - y₀‖ ≤ ‖ψ (f z) - ψ (f w₁)‖ + ‖ψ (f w₁) - y₀‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 3 * r / 8 := by linarith

/-- **Finite energy in a chart.** Let `u` be `C³` and `J₀`-holomorphic on `B_R(z₀) \ {z₀}` with
integrable energy density, and let `b ≤ R`. If on the punctured disc `B_b(w₀) \ {w₀}` of the
complex coordinate `w`, `w₀` having real coordinates `z₀`, the map `u` takes values in the chart at
`q` with coordinates, in linear coordinates `L`, in a compact set `K` inside the chart, then the
coordinate expression `v = L ∘ φ ∘ u` read in `w` has `‖∂ₛv‖²` integrable on `B_b(w₀)`. -/
private theorem IsNondegenerate.integrableOn_sq_norm_fderiv_chart (hω : ω.IsNondegenerate)
    (J₀ : SmoothAlmostComplexStructure I M)
    (hJ₀ : ∀ x, (hω.symplecticFormAt x).Tames (J₀.almostComplexStructureAt x)) (q : M)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (L : E ≃L[ℝ] W) {K : Set W}
    (hK : IsCompact K) (hKt : K ⊆ L.symm ⁻¹' (extChartAt I q).target) {u : ℝ × ℝ → M}
    {z₀ : ℝ × ℝ} {R b : ℝ} (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u (ball z₀ R \ {z₀}))
    (hhol : ∀ z ∈ ball z₀ R \ {z₀}, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J₀.almostComplexStructureAt (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) u z).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) u) (ball z₀ R))
    (hbR : b ≤ R)
    (hv : ∀ w ∈ ball (equivRealProdCLM.symm z₀) b \ {equivRealProdCLM.symm z₀},
      ContDiffAt ℝ 1 (fun w ↦ L (extChartAt I q (u (equivRealProdCLM w)))) w)
    (hloc : ∀ w ∈ ball (equivRealProdCLM.symm z₀) b \ {equivRealProdCLM.symm z₀},
      u (equivRealProdCLM w) ∈ (extChartAt I q).source ∧
        L (extChartAt I q (u (equivRealProdCLM w))) ∈ K) :
    IntegrableOn
      (fun w ↦ ‖fderiv ℝ (fun w ↦ L (extChartAt I q (u (equivRealProdCLM w)))) w 1‖ ^ 2)
      (ball (equivRealProdCLM.symm z₀) b) := by
  set L' : ℂ ≃L[ℝ] ℝ × ℝ := equivRealProdCLM
  obtain ⟨Ac, -, Bc, -, hcmp⟩ := hω.exists_forall_norm_fderiv_chart_sq_le J₀ hJ₀ q L hK hKt
    (isCompact_closedBall z₀ R)
  have hsub (w : ℂ) (hw : w ∈ ball (L'.symm z₀) b) : L' w ∈ ball z₀ R :=
    mem_ball_iff_norm.2 ((norm_equivRealProdCLM_sub_le w z₀).trans_lt
      ((mem_ball_iff_norm.1 hw).trans_le hbR))
  have h1 : IntegrableOn (fun w ↦ ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) u (L' w))
      (ball (L'.symm z₀) b) :=
    ((volume_preserving_equiv_real_prod.integrableOn_comp_preimage
      measurableEquivRealProd.measurableEmbedding).2 hint).mono_set hsub
  -- The energy density bounds `‖∂ₛv‖²` in the chart.
  refine integrableOn_sq_norm_fderiv_one_ball (fun w hw ↦ (hv w hw).contDiffWithinAt)
    ((h1.const_mul Ac).add (integrableOn_const (C := Bc) measure_ball_lt_top.ne)) fun w hw ↦ ?_
  have hz : L' w ∈ ball z₀ R \ {z₀} := ⟨hsub w hw.1, fun h ↦ hw.2 <| by
    rw [mem_singleton_iff, ← mem_singleton_iff.1 h, L'.symm_apply_apply]⟩
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (L' w) :=
    (hu.mdifferentiableOn (by norm_num)).mdifferentiableAt
      ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hz)
  rw [show (fun w ↦ L (extChartAt I q (u (L' w)))) = (fun z ↦ L (extChartAt I q (u z))) ∘ L'
    from rfl, fderiv_comp_equivRealProdCLM_one]
  exact hcmp (ball_subset_closedBall hz.1) (hloc w hw).1 (hloc w hw).2 hmd (hhol _ hz)

/-- **Filling in a chart.** Let `u` be `C³` and `J₀`-holomorphic on `B_R(z₀) \ {z₀}` with
integrable energy density, and let `b ≤ R`. Let `L` be linear coordinates in which `J₀`, read in
the chart at `q`, is tamed with constant `1 / 2` by a constant form on a closed ball `K` about the
image of `q` inside the chart. If on the punctured disc `B_b(w₀) \ {w₀}` of the complex coordinate
`w`, `w₀` having real coordinates `z₀`, the map `u` takes values in the chart with coordinates in
`K`, then its coordinate expression `v` has a limit `q'` at `w₀`, and the filling of `v` by `q'`
is `C²` on `B_b(w₀)` and solves `∂ₜv = J(v) ∂ₛv` at `w₀`, for `J = chartStructure J₀ q L`. -/
private theorem IsNondegenerate.exists_contDiffOn_update_chart [I.Boundaryless]
    (hω : ω.IsNondegenerate)
    (J₀ : SmoothAlmostComplexStructure I M)
    (hJ₀ : ∀ x, (hω.symplecticFormAt x).Tames (J₀.almostComplexStructureAt x)) {q : M}
    {Jc : AlmostComplexStructure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (hJco : ∀ v w, ⟪Jc v, Jc w⟫ = ⟪v, w⟫)
    {L : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} {r : ℝ}
    (hrsub : closedBall (L (extChartAt I q q)) r ⊆ L.symm ⁻¹' (extChartAt I q).target)
    (htame : ∀ y ∈ closedBall (L (extChartAt I q q)) r, ∀ v,
      1 / 2 * ‖v‖ ^ 2 ≤ Jc.symplecticForm hJco v (chartStructure J₀ q L y v))
    {u : ℝ × ℝ → M} {z₀ : ℝ × ℝ} {R b : ℝ} (hb : 0 < b) (hbR : b ≤ R)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u (ball z₀ R \ {z₀}))
    (hhol : ∀ z ∈ ball z₀ R \ {z₀}, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J₀.almostComplexStructureAt (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) u z).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) u) (ball z₀ R))
    (hloc : ∀ w ∈ ball (equivRealProdCLM.symm z₀) b \ {equivRealProdCLM.symm z₀},
      u (equivRealProdCLM w) ∈ (extChartAt I q).source ∧
        L (extChartAt I q (u (equivRealProdCLM w))) ∈ closedBall (L (extChartAt I q q)) r) :
    ∃ q', Tendsto (fun w ↦ L (extChartAt I q (u (equivRealProdCLM w))))
        (𝓝[≠] equivRealProdCLM.symm z₀) (𝓝 q') ∧
      ContDiffOn ℝ 2 (Function.update (fun w ↦ L (extChartAt I q (u (equivRealProdCLM w))))
        (equivRealProdCLM.symm z₀) q') (ball (equivRealProdCLM.symm z₀) b) ∧
      fderiv ℝ (Function.update (fun w ↦ L (extChartAt I q (u (equivRealProdCLM w))))
          (equivRealProdCLM.symm z₀) q') (equivRealProdCLM.symm z₀) Complex.I =
        chartStructure J₀ q L q' (fderiv ℝ (Function.update
          (fun w ↦ L (extChartAt I q (u (equivRealProdCLM w)))) (equivRealProdCLM.symm z₀) q')
            (equivRealProdCLM.symm z₀) 1) := by
  classical
  set L' : ℂ ≃L[ℝ] ℝ × ℝ := equivRealProdCLM
  set w₀ := L'.symm z₀
  set φ := extChartAt I q
  set v : ℂ → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := fun w ↦ L (φ (u (L' w)))
  -- The punctured disc about `w₀` lies in the punctured disc about `z₀`.
  have hpunct {w : ℂ} (hw : w ∈ ball w₀ b \ {w₀}) : L' w ∈ ball z₀ R \ {z₀} :=
    ⟨mem_ball_iff_norm.2 ((norm_equivRealProdCLM_sub_le w z₀).trans_lt
      ((mem_ball_iff_norm.1 hw.1).trans_le hbR)), fun h ↦ hw.2 <| by
        rw [mem_singleton_iff, show w₀ = L'.symm z₀ from rfl, ← mem_singleton_iff.1 h,
          L'.symm_apply_apply]⟩
  have hvchart {w : ℂ} (hw : w ∈ ball w₀ b \ {w₀}) :
      ContDiffAt ℝ 3 v w ∧ fderiv ℝ v w Complex.I = chartStructure J₀ q L (v w) (fderiv ℝ v w 1) :=
    contDiffAt_and_fderiv_I_eq_chartStructure ω J₀ q L (isOpen_ball.sdiff isClosed_singleton) hu
      hhol (hpunct hw) (hloc w hw).1
  have hvint := hω.integrableOn_sq_norm_fderiv_chart J₀ hJ₀ q L (isCompact_closedBall _ r) hrsub
    hu hhol hint hbR (fun w hw ↦ (hvchart hw).1.of_le (by norm_num)) hloc
  -- The vector-space theorem fills `v` by its limit `q'` with a `C²` solution.
  obtain ⟨q', -, hlim, -, hv2, hCR⟩ := Floer.exists_contDiffOn_update_of_finite_energy (ℓ := 2)
    le_rfl (J := fun p ↦ chartStructure J₀ q L p.2) (X := fun _ ↦ 0)
    (fun v w ↦ by simp [hJco] : ∀ v w, Jc.symplecticForm hJco v (Jc w) = ⟪v, w⟫) one_half_pos hb
    (isOpen_univ.prod ((isOpen_extChartAt_target q).preimage L.symm.continuous))
    ((contDiffOn_chartStructure J₀ q L).comp contDiff_snd.contDiffOn fun p hp ↦ hp.2)
    contDiffOn_const (isCompact_closedBall _ r) (fun p hp ↦ ⟨mem_univ _, hrsub hp.2⟩)
    (fun p hp x ↦ chartStructure_apply_apply J₀ q L (hrsub hp.2) x)
    (fun w hw ↦ (hvchart hw).1.contDiffWithinAt) (fun w hw ↦ by simpa using (hvchart hw).2)
    (fun w hw ↦ (hloc w hw).2) (fun w hw x ↦ htame _ (hloc w hw).2 x) hvint
  have h := hCR w₀ (mem_ball_self hb)
  simp only [Function.update_self, zero_apply, sub_zero] at h
  exact ⟨q', hlim, hv2, h⟩

/-- **The filling read in a chart.** Let `u` be as in
`IsNondegenerate.exists_continuousOn_update_of_finite_energy`, and let its filling by `q` be
continuous on `B_R(z₀)`. Then for the chart at `q` and suitable linear coordinates `L`, a disc
`B_b(z₀)` is mapped by the filling into the chart source, and the coordinate expression of the
filling, read in the complex coordinate `w` of the domain, is `C²` on the disc about the puncture
and solves `∂ₜv = J(v) ∂ₛv` at the puncture, for the structure `J = chartStructure J₀ q L`. -/
private theorem IsNondegenerate.exists_contDiffOn_chart_update_of_finite_energy [I.Boundaryless]
    (hω : ω.IsNondegenerate) (J₀ : SmoothAlmostComplexStructure I M)
    (hJ₀ : ∀ x, (hω.symplecticFormAt x).Tames (J₀.almostComplexStructureAt x))
    {u : ℝ × ℝ → M} {z₀ : ℝ × ℝ} {R : ℝ} {q : M} (hR : 0 < R)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u (ball z₀ R \ {z₀}))
    (hhol : ∀ z ∈ ball z₀ R \ {z₀}, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J₀.almostComplexStructureAt (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) u z).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) u) (ball z₀ R))
    (hcont : ContinuousOn (Function.update u z₀ q) (ball z₀ R)) :
    ∃ (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (b : ℝ), 0 < b ∧
      (∀ z ∈ ball z₀ b, Function.update u z₀ q z ∈ (extChartAt I q).source) ∧
      ContDiffOn ℝ 2 (fun w ↦ L (extChartAt I q (Function.update u z₀ q (equivRealProdCLM w))))
        (ball (equivRealProdCLM.symm z₀) b) ∧
      fderiv ℝ (fun w ↦ L (extChartAt I q (Function.update u z₀ q (equivRealProdCLM w))))
          (equivRealProdCLM.symm z₀) Complex.I =
        chartStructure J₀ q L (L (extChartAt I q q))
          (fderiv ℝ (fun w ↦ L (extChartAt I q (Function.update u z₀ q (equivRealProdCLM w))))
            (equivRealProdCLM.symm z₀) 1) := by
  /- The filling `u₁` maps a disc about `z₀` into a chart ball about `q` on which `J₀` is tamed by
  a constant form. Read there, `u` is filled by a `C²` solution, which is the coordinate
  expression of `u₁`, since both are continuous at the puncture. -/
  classical
  set L' : ℂ ≃L[ℝ] ℝ × ℝ := equivRealProdCLM
  set w₀ := L'.symm z₀
  set u₁ := Function.update u z₀ q
  obtain ⟨Jc, hJco, L, r, -, hr, hrsub, -, htame⟩ := exists_chartStructure_tames J₀ q
  set φ := extChartAt I q
  -- **Localization.** By continuity of `u₁` at `z₀`, a disc about `z₀` is mapped near `q`.
  have hu₁ : ContinuousAt u₁ z₀ := hcont.continuousAt (ball_mem_nhds z₀ hR)
  have hO : φ.source ∩ (fun x ↦ L (φ x)) ⁻¹' ball (L (φ q)) r ∈ 𝓝 (u₁ z₀) := by
    rw [show u₁ z₀ = q from Function.update_self _ _ _]
    exact ((L.continuous.comp_continuousOn (continuousOn_extChartAt q)).isOpen_inter_preimage
      (isOpen_extChartAt_source q) isOpen_ball).mem_nhds
      ⟨mem_extChartAt_source q, mem_ball_self hr⟩
  obtain ⟨b₀, hb₀, hb₀s⟩ := Metric.mem_nhds_iff.1 (hu₁.preimage_mem_nhds hO)
  have hb : 0 < min b₀ R := lt_min hb₀ hR
  have hloc {z : ℝ × ℝ} (hz : z ∈ ball z₀ (min b₀ R)) :
      u₁ z ∈ φ.source ∧ L (φ (u₁ z)) ∈ closedBall (L (φ q)) r :=
    ⟨(hb₀s (ball_subset_ball (min_le_left _ _) hz)).1,
      ball_subset_closedBall (hb₀s (ball_subset_ball (min_le_left _ _) hz)).2⟩
  -- Off `w₀`, the filling `u₁` is `u` in the complex coordinate.
  have hu₁u {w : ℂ} (hw : w ≠ w₀) : u₁ (L' w) = u (L' w) := Function.update_of_ne (fun h ↦ hw <| by
    rw [show w₀ = L'.symm z₀ from rfl, ← h, L'.symm_apply_apply]) _ _
  have hball {w : ℂ} (hw : w ∈ ball w₀ (min b₀ R)) : L' w ∈ ball z₀ (min b₀ R) :=
    mem_ball_iff_norm.2 ((norm_equivRealProdCLM_sub_le w z₀).trans_lt (mem_ball_iff_norm.1 hw))
  obtain ⟨q', hlim, hv2, hCR⟩ := hω.exists_contDiffOn_update_chart J₀ hJ₀ hJco hrsub htame hb
    (min_le_right b₀ R) hu hhol hint fun w hw ↦ hu₁u hw.2 ▸ hloc (hball hw.1)
  /- The filling of `v` by `q'` is the coordinate expression of `u₁`: they agree off `w₀`, and at
  `w₀` both are the limit of `v`, by continuity of `u₁`. -/
  have h₀ : u₁ (L' w₀) = q := by
    rw [show L' w₀ = z₀ from L'.apply_symm_apply z₀]
    exact Function.update_self _ _ _
  have hcont₁ : ContinuousAt (fun w ↦ L (φ (u₁ (L' w)))) w₀ :=
    (L.continuous.continuousAt.comp (h₀ ▸ continuousAt_extChartAt q)).comp
      (hu₁.comp_of_eq L'.continuous.continuousAt (L'.apply_symm_apply z₀))
  have hq' : q' = L (φ q) := by
    have hlim₁ := hcont₁.tendsto.mono_left (nhdsWithin_le_nhds (s := {w₀}ᶜ))
    rw [h₀] at hlim₁
    refine tendsto_nhds_unique hlim (hlim₁.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact congrArg (fun x ↦ L (φ x)) (hu₁u hw)
  have heq : (fun w ↦ L (φ (u₁ (L' w)))) = Function.update (fun w ↦ L (φ (u (L' w)))) w₀ q' := by
    funext w
    rcases eq_or_ne w w₀ with rfl | hw
    · rw [Function.update_self, h₀, hq']
    · simp only [Function.update_of_ne hw, hu₁u hw]
  refine ⟨L, min b₀ R, hb, fun z hz ↦ (hloc hz).1, heq ▸ hv2, ?_⟩
  rw [heq, hCR, hq']

/-- **Regularity at a point from a chart.** Let `f` map a disc `B_b(z₀)` into the source of the
chart `φ` at `q = f z₀`, and let its coordinate expression `v = L ∘ φ ∘ f`, read in the complex
coordinate `w` of the domain, be `C²` on the disc about the point `w₀` with real coordinates `z₀`
and solve `∂ₜv = J(v) ∂ₛv` at `w₀`, for the structure `J = chartStructure J₀ q L`. Then `f` is `C¹`
at `z₀` and `J₀`-holomorphic there. -/
private theorem contMDiffAt_and_isComplexLinearMap_of_chart [I.Boundaryless] (ω : SmoothTwoForm I M)
    (J₀ : SmoothAlmostComplexStructure I M) {f : ℝ × ℝ → M} {z₀ : ℝ × ℝ} {q : M}
    (hf₀ : f z₀ = q) {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (L : E ≃L[ℝ] W)
    {b : ℝ} (hb : 0 < b) (hsrc : ∀ z ∈ ball z₀ b, f z ∈ (extChartAt I q).source)
    (hv : ContDiffOn ℝ 2 (fun w ↦ L (extChartAt I q (f (equivRealProdCLM w))))
      (ball (equivRealProdCLM.symm z₀) b))
    (hCR : fderiv ℝ (fun w ↦ L (extChartAt I q (f (equivRealProdCLM w))))
        (equivRealProdCLM.symm z₀) Complex.I =
      chartStructure J₀ q L (L (extChartAt I q q))
        (fderiv ℝ (fun w ↦ L (extChartAt I q (f (equivRealProdCLM w))))
          (equivRealProdCLM.symm z₀) 1)) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 1 f z₀ ∧ IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J₀.almostComplexStructureAt (f z₀))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) f z₀).toLinearMap := by
  set φ := extChartAt I q
  set v := fun w ↦ L (φ (f (equivRealProdCLM w)))
  -- Near `z₀`, `f` is `φ⁻¹` composed with the `C²` map `z ↦ L⁻¹ (v w)`, `w` the coordinate of `z`.
  have hcd : ContDiffAt ℝ 2 (fun z ↦ L.symm (v (equivRealProdCLM.symm z))) z₀ :=
    L.symm.contDiff.contDiffAt.comp z₀
      ((hv.contDiffAt (ball_mem_nhds _ hb)).comp z₀ equivRealProdCLM.symm.contDiff.contDiffAt)
  have hf : f =ᶠ[𝓝 z₀] fun z ↦ φ.symm (L.symm (v (equivRealProdCLM.symm z))) := by
    filter_upwards [ball_mem_nhds z₀ hb] with z hz
    simp only [v, L.symm_apply_apply, equivRealProdCLM.apply_symm_apply, φ.left_inv (hsrc z hz)]
  have hmem : L.symm (v (equivRealProdCLM.symm z₀)) ∈ φ.target := by
    simpa only [v, L.symm_apply_apply, equivRealProdCLM.apply_symm_apply, hf₀] using
      mem_extChartAt_target q
  have hcm : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 1 f z₀ :=
    (((contMDiffOn_extChartAt_symm q).contMDiffAt
      ((isOpen_extChartAt_target q).mem_nhds hmem)).comp z₀
        (hcd.of_le one_le_two).contMDiffAt).congr_of_eventuallyEq hf
  refine ⟨hcm, ?_⟩
  -- The Floer equation at `z₀` is the equation of `v` at `w₀`, read back in the real coordinates.
  rw [ω.isComplexLinearMap_perturbedMFDeriv_iff_fderiv_extChartAt_comp_stdComplexLineImag_sub
    (J := fun _ x ↦ J₀.almostComplexStructureAt x) (α := q)
    (hcm.mdifferentiableAt one_ne_zero) (by rw [hf₀]; exact mem_extChartAt_source q)]
  rw [show v = (L ∘ (φ ∘ f)) ∘ equivRealProdCLM from rfl, fderiv_comp_equivRealProdCLM_I,
    fderiv_comp_equivRealProdCLM_one, L.comp_fderiv, chartStructure_apply] at hCR
  simp only [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, L.symm_apply_apply, L.injective.eq_iff] at hCR
  simp only [hamiltonianVectorFieldInChartAt_zero, Pi.zero_apply, sub_zero, hf₀]
  -- The structure read in the chart does not depend on the domain point.
  rwa [Floer.almostComplexInChartAt_const _ z₀ 0]

/-- A `C¹` map that is `J₀`-holomorphic on an open set is smooth there, by elliptic regularity:
`J₀` and the zero perturbation are smooth in every chart. -/
private theorem contMDiffOn_top_of_isComplexLinearMap_zero [I.Boundaryless] (ω : SmoothTwoForm I M)
    (J₀ : SmoothAlmostComplexStructure I M) {U : Set (ℝ × ℝ)} {f : ℝ × ℝ → M} (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 f U)
    (hfl : ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J₀.almostComplexStructureAt (f z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) f z).toLinearMap) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) f U :=
  ω.contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv
    (J := fun _ x ↦ J₀.almostComplexStructureAt x) (ℓ := ⊤) hU
    (fun α ↦ (Floer.contDiffOn_almostComplexInChartAt_const J₀ α).mono
      (prod_mono (subset_univ U) subset_rfl))
    (fun α ↦ ω.contDiffOn_hamiltonianVectorFieldInChartAt_zero α)
    (fun α ↦ ω.contDiffOn_hamiltonianVectorFieldInChartAt_zero α) hf hfl

open TauCeti.Complex (realChart) in
/-- **The chart at infinity.** Let `u` be `C¹` and `J₀`-holomorphic on the exterior `‖z‖ > T` of a
disc, in complex coordinates, with integrable energy density there. Then its expression
`w(y) = u(y⁻¹)` in the chart at infinity is smooth and `J₀`-holomorphic on the punctured disc
`0 < ‖y‖ < T⁻¹`, with integrable energy density there. -/
private theorem IsNondegenerate.contMDiffOn_comp_inv_and_integrableOn [I.Boundaryless]
    (hω : ω.IsNondegenerate) (J₀ : SmoothAlmostComplexStructure I M)
    (hJ₀ : ∀ x, (hω.symplecticFormAt x).Tames (J₀.almostComplexStructureAt x))
    {u : ℝ × ℝ → M} {T : ℝ}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u (equivRealProdCLM.symm ⁻¹' (closedBall 0 T)ᶜ))
    (hhol : ∀ z ∈ equivRealProdCLM.symm ⁻¹' (closedBall 0 T)ᶜ, IsComplexLinearMap
      (AlmostComplexStructure.product ℝ) (J₀.almostComplexStructureAt (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) u z).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) u)
      (equivRealProdCLM.symm ⁻¹' (closedBall 0 T)ᶜ)) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (fun y ↦ u (realChart (·⁻¹) y))
        (equivRealProdCLM.symm ⁻¹' ball 0 T⁻¹ \ {0}) ∧
      (∀ y ∈ equivRealProdCLM.symm ⁻¹' ball 0 T⁻¹ \ {0}, IsComplexLinearMap
        (AlmostComplexStructure.product ℝ) (J₀.almostComplexStructureAt (u (realChart (·⁻¹) y)))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun y ↦ u (realChart (·⁻¹) y))
          y).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
        fun y ↦ u (realChart (·⁻¹) y)) (equivRealProdCLM.symm ⁻¹' ball 0 T⁻¹ \ {0}) := by
  set S : Set (ℝ × ℝ) := equivRealProdCLM.symm ⁻¹' (closedBall 0 T)ᶜ
  have hSo : IsOpen S :=
    isClosed_closedBall.isOpen_compl.preimage equivRealProdCLM.symm.continuous
  have hBo : IsOpen (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) T⁻¹ \ {0}) :=
    (isOpen_ball.preimage equivRealProdCLM.symm.continuous).sdiff isClosed_singleton
  have hud (z : ℝ × ℝ) (hz : z ∈ S) : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u z :=
    (hu.mdifferentiableOn (by norm_num)).mdifferentiableAt (hSo.mem_nhds hz)
  -- `u` is smooth on the exterior, and the inversion is smooth off `0` and maps the punctured
  -- disc into the exterior.
  have hws : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (fun y ↦ u (realChart (·⁻¹) y))
      (equivRealProdCLM.symm ⁻¹' ball 0 T⁻¹ \ {0}) := fun y hy ↦ by
    have hy0 : equivRealProdCLM.symm y ≠ 0 := by simpa using hy.2
    have hιS : realChart (·⁻¹) y ∈ S := by
      rw [mem_preimage, TauCeti.Complex.equivRealProdCLM_symm_realChart]
      exact mapsTo_inv_ball_diff_singleton_compl_closedBall T ⟨hy.1, hy0⟩
    exact (((contMDiffOn_top_of_isComplexLinearMap_zero ω J₀ hSo hu hhol).contMDiffAt
      (hSo.mem_nhds hιS)).comp y
        (TauCeti.Complex.contDiffAt_realChart_inv hy0).contMDiffAt).contMDiffWithinAt
  have hw1 := hws.of_le (WithTop.coe_le_coe.2 le_top : ((1 : ℕ∞) : WithTop ℕ∞) ≤ _)
  -- The energy of `w` on the punctured disc is at most that of `u` near infinity.
  obtain ⟨hwint, -⟩ := hω.integrableOn_and_setIntegral_le_of_eq_comp_inv hJ₀ hBo sdiff_subset hud
    hhol (hint.congr_fun (fun z _ ↦ ω.floerEnergyDensity_zero u z) hSo.measurableSet)
    (fun _ _ _ ↦ rfl)
  exact ⟨hws, fun y hy ↦ isComplexLinearMap_perturbedMFDeriv_zero_of_eq_comp_inv ω J₀ hBo
    sdiff_subset hud hhol hw1 (fun _ _ _ ↦ rfl) hy,
    hwint.congr_fun (fun y _ ↦ (ω.floerEnergyDensity_zero (fun y ↦ u (realChart (·⁻¹) y)) y).symm)
      hBo.measurableSet⟩

section Closed

variable [I.Boundaryless] [CompactSpace M] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The main step of `IsNondegenerate.exists_continuousOn_update_of_finite_energy`: the limit at
the puncture exists. -/
private theorem IsNondegenerate.exists_tendsto_nhdsNE_of_finite_energy
    (hω : ω.IsNondegenerate) (J₀ : SmoothAlmostComplexStructure I M)
    (hJ₀ : ∀ x, (hω.symplecticFormAt x).Tames (J₀.almostComplexStructureAt x)) {e : M → F}
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v (J₀.almostComplexStructureAt x v))
    {u : ℝ × ℝ → M} {z₀ : ℝ × ℝ} {R : ℝ} (hR : 0 < R)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u (ball z₀ R \ {z₀}))
    (hhol : ∀ z ∈ ball z₀ R \ {z₀}, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J₀.almostComplexStructureAt (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) u z).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) u) (ball z₀ R)) :
    ∃ q : M, Tendsto u (𝓝[≠] z₀) (𝓝 q) := by
  /- The proof chooses a chart at a limit point `q` of `u` in which `J₀` is tamed by a constant
  form, and reads `u` there as `v` in the complex coordinate `w`. Near the puncture, the scaled
  derivative of `v` decays (`eventually_norm_sub_mul_norm_fderiv_le`), the energy on small annuli
  is small (`eventually_setIntegral_setOf_le_norm_sub_le_lt`), so the neck estimate makes small
  annuli mapped into the chart have small image (`eventually_norm_sub_le_annulus`); and small
  circles have small image in `M`
  (`TauCeti.tendsto_diam_image_sphere_comp_equivRealProdCLM_nhdsGT_zero`). Then
  `exists_pos_forall_mem_of_tendsto_diam` maps a punctured disc into the chart, where the
  vector-space theorem gives the limit. -/
  /- **Setup.** The domain is read in the complex coordinate `w`, with `z = L' w` and
  `w₀ = L'⁻¹ z₀`; Euclidean discs about `w₀` lie in the sup-norm discs about `z₀`. -/
  have hecont : Continuous e := continuous_iff_continuousAt.2 fun x ↦ (he x).continuousAt
  have : T2Space M := T2Space.of_injective_continuous he_inj hecont
  set L' : ℂ ≃L[ℝ] ℝ × ℝ := equivRealProdCLM
  set w₀ := L'.symm z₀
  have hmap : map L' (𝓝[≠] w₀) = 𝓝[≠] z₀ := map_equivRealProdCLM_nhdsNE z₀
  have hle₁ (w : ℂ) : ‖L' w - z₀‖ ≤ ‖w - w₀‖ := norm_equivRealProdCLM_sub_le w z₀
  have hpunct {w : ℂ} (hw : w ∈ ball w₀ R \ {w₀}) : L' w ∈ ball z₀ R \ {z₀} := by
    refine ⟨?_, fun h ↦ hw.2 ?_⟩
    · rw [mem_ball, dist_eq_norm]
      exact (hle₁ w).trans_lt (mem_ball_iff_norm.1 hw.1)
    · simpa [w₀] using congrArg L'.symm (mem_singleton_iff.1 h)
  -- A limit point `q` of `u` at the puncture, and the chart at `q`.
  obtain ⟨q, hq⟩ := exists_clusterPt_of_compactSpace (map u (𝓝[≠] z₀))
  obtain ⟨Jc, hJco, L, r, B, hr, hrsub, hB, htame⟩ := exists_chartStructure_tames J₀ q
  set φ := extChartAt I q
  set ω₀ := Jc.symplecticForm hJco
  have hg : ∀ v w, ω₀ v (Jc w) = ⟪v, w⟫ := fun v w ↦ by simp [ω₀, hJco]
  set y₀ := L (φ q)
  set JW := chartStructure J₀ q L
  have hWo : IsOpen (L.symm ⁻¹' φ.target) :=
    (isOpen_extChartAt_target q).preimage L.symm.continuous
  have hJWsq : ∀ y ∈ closedBall y₀ r, ∀ v, JW y (JW y v) = -v :=
    fun y hy v ↦ chartStructure_apply_apply J₀ q L (hrsub hy) v
  /- **The chart pieces of `M`.** `S ρ` is the set of points of the chart source whose
  coordinates lie in the closed ball of radius `ρ` about `y₀`, the image under the inverse chart of
  a compact set. -/
  set ψ : M → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := fun x ↦ L (φ x)
  set S : ℝ → Set M := fun ρ ↦ φ.source ∩ ψ ⁻¹' closedBall y₀ ρ
  have hψ : ContinuousOn ψ φ.source := L.continuous.comp_continuousOn (continuousOn_extChartAt q)
  have hScl {ρ : ℝ} (hρ : ρ ≤ r) : IsClosed (S ρ) := by
    have hK : L.symm '' closedBall y₀ ρ ⊆ φ.target :=
      image_subset_iff.2 fun y hy ↦ hrsub (closedBall_subset_closedBall hρ hy)
    have h := ((isCompact_closedBall y₀ ρ).image L.symm.continuous).isClosed_extChartAt_symm_image
      q hK
    rwa [φ.symm_image_eq_source_inter_preimage hK, L.image_symm_eq_preimage] at h
  /- **The coordinate expression** `v = L ∘ φ ∘ u ∘ L'` is `C³` and `J`-holomorphic where `u`
  lies in the chart, for the structure `J = chartStructure J₀ q L` read in the chart. -/
  set v : ℂ → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := fun w ↦ L (φ (u (L' w)))
  have hvchart {w : ℂ} (hw : w ∈ ball w₀ R \ {w₀}) (hwS : u (L' w) ∈ φ.source) :
      ContDiffAt ℝ 3 v w ∧ fderiv ℝ v w Complex.I = JW (v w) (fderiv ℝ v w 1) :=
    contDiffAt_and_fderiv_I_eq_chartStructure ω J₀ q L (isOpen_ball.sdiff isClosed_singleton) hu
      hhol (hpunct hw) hwS
  /- **The energy density bounds the derivative of `v`.** In the chart, on the compact set of
  coordinates `L⁻¹ (closedBall y₀ r)`, `‖∂ₛ(φ ∘ u)‖² ≤ A ρ + B'` for the energy density `ρ`. -/
  set ρ := ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) u
  have hρ0 {z : ℝ × ℝ} (hz : z ∈ ball z₀ R \ {z₀}) : 0 ≤ ρ z :=
    floerEnergyDensity_nonneg hω (hJ₀ _) (hhol z hz)
  obtain ⟨Ac, hAc, Bc, hBc, hcmp⟩ := hω.exists_forall_norm_fderiv_chart_sq_le J₀ hJ₀ q L
    (isCompact_closedBall y₀ r) hrsub (isCompact_closedBall z₀ R)
  set g : ℂ → ℝ := fun w ↦ Ac * ρ (L' w) + Bc
  set T : Set ℂ := (ball w₀ R \ {w₀}) ∩ (fun w ↦ u (L' w)) ⁻¹' S r
  have hbound {w : ℂ} (hw : w ∈ T) : ‖fderiv ℝ v w 1‖ ^ 2 ≤ g w := by
    have hz := hpunct hw.1
    have hmd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (L' w) :=
      (hu.mdifferentiableOn (by norm_num)).mdifferentiableAt
        ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hz)
    have hv : v = (fun z ↦ L (φ (u z))) ∘ L' := rfl
    rw [hv, fderiv_comp_equivRealProdCLM_one]
    exact hcmp (ball_subset_closedBall hz.1) hw.2.1 hw.2.2 hmd (hhol _ hz)
  have hgint : IntegrableOn g (ball w₀ R) := by
    have h1 : IntegrableOn (fun w ↦ ρ (L' w)) (ball w₀ R) :=
      ((volume_preserving_equiv_real_prod.integrableOn_comp_preimage
        measurableEquivRealProd.measurableEmbedding).2 hint).mono_set fun w hw ↦
          (mem_ball_iff_norm.2 ((hle₁ w).trans_lt (mem_ball_iff_norm.1 hw)) : L' w ∈ ball z₀ R)
    exact (h1.const_mul Ac).add (integrableOn_const (C := Bc) measure_ball_lt_top.ne)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB y₀ (mem_closedBall_self hr.le))
  /- **Small annuli have small image in the chart.** Near `w₀` the scaled derivative of `v` and
  its energy on annuli in `T` are small, so the neck estimate bounds the image under `v` of every
  small annulus mapped into `S r` by `r / 4`. -/
  have hannulus := eventually_norm_sub_le_annulus hg hWo (contDiffOn_chartStructure J₀ q L)
    (isCompact_closedBall y₀ r) hrsub hJWsq hB0 hB htame (P := (fun w ↦ u (L' w)) ⁻¹' S r) hR hgint
    (fun w hw ↦ add_nonneg (mul_nonneg hAc (hρ0 (hpunct hw))) hBc)
    (fun w hw ↦ hvchart hw.1 hw.2.1) (fun w hw ↦ hw.2.2) (fun w hw ↦ hbound hw)
    (fun η hη ↦ eventually_norm_sub_mul_norm_fderiv_le hAc (by positivity : 0 < 1 + B) hη
      (hω.tendsto_norm_sub_sq_mul_floerEnergyDensity_nhdsNE J₀ hJ₀ he he_inj hc hJc hR hu hhol
        hint) (fun w hw ↦ hρ0 (hpunct hw.1)) (fun w hw ↦ hbound hw)
      fun w hw ↦ (fderiv ℝ v w).norm_le_of_apply_I_eq (hvchart hw.1 hw.2.1).2 (hB _ hw.2.2) le_rfl)
    (by positivity : 0 < r / 4)
  /- **Localization.** Small circles about `w₀` have small image in `M`, measured through `e`,
  and `u` comes back near `q` arbitrarily close to `z₀`, so a punctured disc is mapped into
  `S (3 r / 8)`. -/
  have hdiff : ∀ᶠ z in 𝓝[≠] z₀, DifferentiableAt ℝ (e ∘ u) z := by
    filter_upwards [sdiff_mem_nhdsWithin_compl (ball_mem_nhds z₀ hR) {z₀}] with z hz
    exact mdifferentiableAt_iff_differentiableAt.1 ((he _).comp _
      ((hu.mdifferentiableOn (by norm_num)).mdifferentiableAt
        ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hz)))
  have hcirc := tendsto_diam_image_sphere_comp_equivRealProdCLM_nhdsGT_zero hdiff
    (hω.tendsto_norm_sub_mul_norm_fderiv_comp_nhdsNE J₀ hJ₀ he he_inj hc hJc hR hu hhol hint)
  have hfreq : ∃ᶠ w in 𝓝[≠] w₀, u (L' w) ∈ φ.source ∩ ψ ⁻¹' ball y₀ (r / 8) := by
    have hO : IsOpen (φ.source ∩ ψ ⁻¹' ball y₀ (r / 8)) :=
      hψ.isOpen_inter_preimage (isOpen_extChartAt_source q) isOpen_ball
    have h1 := hq.frequently (hO.mem_nhds ⟨mem_extChartAt_source q, mem_ball_self (by positivity)⟩)
    rwa [Filter.frequently_map, ← hmap, Filter.frequently_map] at h1
  obtain ⟨b₁, hb₁, hb₁R, hloc⟩ := exists_pos_forall_mem_of_tendsto_diam (f := fun w ↦ u (L' w))
    hecont he_inj (isOpen_extChartAt_source q) hψ hr (fun ρ hρ ↦ hScl hρ) hR
    (hu.continuousOn.comp L'.continuous.continuousOn fun w hw ↦ hpunct hw) hfreq hcirc hannulus
  have hpw {w : ℂ} (hw : w ∈ ball w₀ b₁ \ {w₀}) : w ∈ ball w₀ R \ {w₀} :=
    ⟨ball_subset_ball hb₁R hw.1, hw.2⟩
  /- **Conclusion.** On the punctured disc of radius `b₁`, `v` is a finite-energy
  pseudoholomorphic map into the compact ball `closedBall y₀ r`, so it has a limit at `w₀` by the
  vector-space theorem, and so does `u`. -/
  have hlocS {w : ℂ} (hw : w ∈ ball w₀ b₁ \ {w₀}) : u (L' w) ∈ S r :=
    ⟨(hloc w hw).1, closedBall_subset_closedBall (by linarith) (hloc w hw).2⟩
  have hv3 : ContDiffOn ℝ 3 v (ball w₀ b₁ \ {w₀}) :=
    fun w hw ↦ (hvchart (hpw hw) (hloc w hw).1).1.contDiffWithinAt
  have hvint := integrableOn_sq_norm_fderiv_one_ball (hv3.of_le (by norm_num))
    (hgint.mono_set (ball_subset_ball hb₁R)) fun w hw ↦ hbound ⟨hpw hw, hlocS hw⟩
  obtain ⟨q', hq'K, hlim, -⟩ := SymplecticForm.exists_continuousOn_update_of_finite_energy hg
    one_half_pos hb₁ hWo (contDiffOn_chartStructure J₀ q L) (isCompact_closedBall y₀ r) hrsub
    hJWsq hv3 (fun w hw ↦ (hvchart (hpw hw) (hloc w hw).1).2) (fun w hw ↦ (hlocS hw).2)
    (fun w hw ↦ htame _ (hlocS hw).2) hvint
  refine ⟨φ.symm (L.symm q'), ?_⟩
  have hcont : ContinuousAt (fun y ↦ φ.symm (L.symm y)) q' :=
    (continuousAt_extChartAt_symm'' (hrsub hq'K)).comp L.symm.continuous.continuousAt
  rw [← hmap, tendsto_map'_iff]
  refine (hcont.tendsto.comp hlim).congr' ?_
  filter_upwards [sdiff_mem_nhdsWithin_compl (ball_mem_nhds w₀ hb₁) {w₀}] with w hw
  simp [v, φ.left_inv (hloc w hw).1]

open Classical in
/-- **Removal of a finite-energy puncture in a closed manifold.** Let `ω` be a nondegenerate
two-form on a compact boundaryless manifold `M` taming a smooth almost complex structure `J₀`,
uniformly tame with respect to an injective differentiable map `e : M → F` with constant `c > 0`.
Let `u` be `C³` and `J₀`-holomorphic on a punctured disc `B_R(z₀) \ {z₀}` of `ℝ × ℝ`, with
integrable energy density `ρ = ω(∂ₛu, ∂ₜu)` on `B_R(z₀)`. Then `u` has a limit `q ∈ M` at `z₀`, and
updating `u` at `z₀` to `q` gives a continuous map on `B_R(z₀)`.

No condition is put on where `u` takes its values. No regularity at `z₀` is concluded beyond
continuity. -/
theorem IsNondegenerate.exists_continuousOn_update_of_finite_energy
    (hω : ω.IsNondegenerate) (J₀ : SmoothAlmostComplexStructure I M)
    (hJ₀ : ∀ x, (hω.symplecticFormAt x).Tames (J₀.almostComplexStructureAt x)) {e : M → F}
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v (J₀.almostComplexStructureAt x v))
    {u : ℝ × ℝ → M} {z₀ : ℝ × ℝ} {R : ℝ} (hR : 0 < R)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u (ball z₀ R \ {z₀}))
    (hhol : ∀ z ∈ ball z₀ R \ {z₀}, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J₀.almostComplexStructureAt (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) u z).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) u) (ball z₀ R)) :
    ∃ q : M, Tendsto u (𝓝[≠] z₀) (𝓝 q) ∧ ContinuousOn (Function.update u z₀ q) (ball z₀ R) := by
  obtain ⟨q, hq⟩ := hω.exists_tendsto_nhdsNE_of_finite_energy J₀ hJ₀ he he_inj hc hJc hR hu hhol
    hint
  exact ⟨q, hq, continuousOn_update_iff.mpr ⟨hu.continuousOn, fun _ ↦
    hq.mono_left (nhdsWithin_mono _ (sdiff_subset_compl _ _))⟩⟩

open Classical in
/-- **Removal of a finite-energy puncture in a closed manifold, with regularity.** Let `ω` be a
nondegenerate two-form on a compact boundaryless manifold `M` taming a smooth almost complex
structure `J₀`, uniformly tame with respect to an injective differentiable map `e : M → F` with
constant `c > 0`. Let `u` be `C¹` and `J₀`-holomorphic on a punctured disc `B_R(z₀) \ {z₀}` of
`ℝ × ℝ`, with integrable energy density `ρ = ω(∂ₛu, ∂ₜu)` on `B_R(z₀)`. Then `u` has a limit
`q ∈ M` at `z₀`, and updating `u` at `z₀` to `q` gives a smooth map on `B_R(z₀)` which is
`J₀`-holomorphic at every point of `B_R(z₀)`, the puncture included. -/
theorem IsNondegenerate.exists_contMDiffOn_update_of_finite_energy
    (hω : ω.IsNondegenerate) (J₀ : SmoothAlmostComplexStructure I M)
    (hJ₀ : ∀ x, (hω.symplecticFormAt x).Tames (J₀.almostComplexStructureAt x)) {e : M → F}
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v (J₀.almostComplexStructureAt x v))
    {u : ℝ × ℝ → M} {z₀ : ℝ × ℝ} {R : ℝ} (hR : 0 < R)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u (ball z₀ R \ {z₀}))
    (hhol : ∀ z ∈ ball z₀ R \ {z₀}, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J₀.almostComplexStructureAt (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) u z).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) u) (ball z₀ R)) :
    ∃ q : M, Tendsto u (𝓝[≠] z₀) (𝓝 q) ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (Function.update u z₀ q) (ball z₀ R) ∧
      ∀ z ∈ ball z₀ R, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J₀.almostComplexStructureAt (Function.update u z₀ q z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) (Function.update u z₀ q)
          z).toLinearMap := by
  /- Off the puncture `u` is smooth by elliptic regularity, so it extends continuously. Read in
  the chart at the limit, the filling is `C²` and holomorphic at the puncture by the vector-space
  theorem, so it is a `C¹` solution on the whole disc, smooth by elliptic regularity again. -/
  have hU : IsOpen (ball z₀ R \ {z₀}) := isOpen_ball.sdiff isClosed_singleton
  have hu3 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u (ball z₀ R \ {z₀}) :=
    (contMDiffOn_top_of_isComplexLinearMap_zero ω J₀ hU hu hhol).of_le
      (WithTop.coe_le_coe.2 le_top)
  obtain ⟨q, hq, hcont⟩ :=
    hω.exists_continuousOn_update_of_finite_energy J₀ hJ₀ he he_inj hc hJc hR hu3 hhol hint
  obtain ⟨L, b, hb, hsrc, hv, hCR⟩ :=
    hω.exists_contDiffOn_chart_update_of_finite_energy J₀ hJ₀ hR hu3 hhol hint hcont
  obtain ⟨h₀, hhol₀⟩ :=
    contMDiffAt_and_isComplexLinearMap_of_chart ω J₀ (Function.update_self _ _ _) L hb hsrc hv hCR
  -- Off the puncture the filling agrees with `u` near each point.
  have hev {z : ℝ × ℝ} (hz : z ≠ z₀) : Function.update u z₀ q =ᶠ[𝓝 z] u := by
    filter_upwards [eventually_ne_nhds hz] with y hy using Function.update_of_ne hy _ _
  have hholu₁ (z : ℝ × ℝ) (hz : z ∈ ball z₀ R) : IsComplexLinearMap
      (AlmostComplexStructure.product ℝ) (J₀.almostComplexStructureAt (Function.update u z₀ q z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) (Function.update u z₀ q) z).toLinearMap := by
    rcases eq_or_ne z z₀ with rfl | hne
    · exact hhol₀
    · exact ω.isComplexLinearMap_perturbedMFDeriv_of_eventuallyEq _ _ (hev hne) (hhol z ⟨hz, hne⟩)
  refine ⟨q, hq, contMDiffOn_top_of_isComplexLinearMap_zero ω J₀ isOpen_ball (fun z hz ↦ ?_) hholu₁,
    hholu₁⟩
  rcases eq_or_ne z z₀ with rfl | hne
  · exact h₀.contMDiffWithinAt
  · exact ((hu.contMDiffAt (hU.mem_nhds ⟨hz, hne⟩)).congr_of_eventuallyEq
      (hev hne)).contMDiffWithinAt

open TauCeti.Complex (realChart) in
/-- **Removal of the singularity at infinity in a closed manifold.** Let `ω`, `J₀`, `e` and `c` be
as in `IsNondegenerate.exists_contMDiffOn_update_of_finite_energy`, and let `u` be `C¹` and
`J₀`-holomorphic on the exterior `‖z‖ > T` of a disc, in complex coordinates, with integrable
energy density there. Then `u` has a limit `q ∈ M` at infinity, and its expression `y ↦ u(y⁻¹)` in
the chart at infinity, filled with `q` at `0`, is smooth on the disc `‖y‖ < T⁻¹` and
`J₀`-holomorphic at every point of it, the point at infinity included. For a finite-energy
`J₀`-holomorphic plane in `M`, such as a bubble, this is the smooth, `J₀`-holomorphic extension
across the point at infinity, read in the chart at infinity. -/
theorem IsNondegenerate.exists_tendsto_cocompact_and_contMDiffOn_update_comp_inv
    (hω : ω.IsNondegenerate) (J₀ : SmoothAlmostComplexStructure I M)
    (hJ₀ : ∀ x, (hω.symplecticFormAt x).Tames (J₀.almostComplexStructureAt x)) {e : M → F}
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v (J₀.almostComplexStructureAt x v))
    {u : ℝ × ℝ → M} {T : ℝ}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u (equivRealProdCLM.symm ⁻¹' (closedBall 0 T)ᶜ))
    (hhol : ∀ z ∈ equivRealProdCLM.symm ⁻¹' (closedBall 0 T)ᶜ, IsComplexLinearMap
      (AlmostComplexStructure.product ℝ) (J₀.almostComplexStructureAt (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) u z).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) u)
      (equivRealProdCLM.symm ⁻¹' (closedBall 0 T)ᶜ)) :
    ∃ q : M, Tendsto u (cocompact (ℝ × ℝ)) (𝓝 q) ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (update (fun y ↦ u (realChart (·⁻¹) y)) 0 q)
        (equivRealProdCLM.symm ⁻¹' ball 0 T⁻¹) ∧
      ∀ y ∈ equivRealProdCLM.symm ⁻¹' ball 0 T⁻¹, IsComplexLinearMap
        (AlmostComplexStructure.product ℝ)
        (J₀.almostComplexStructureAt (update (fun y ↦ u (realChart (·⁻¹) y)) 0 q y))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0)
          (update (fun y ↦ u (realChart (·⁻¹) y)) 0 q) y).toLinearMap := by
  -- For `T ≤ 0` the disc `‖y‖ < T⁻¹` is empty, and the limit comes from the case `T = 1`.
  wlog hT : 0 < T generalizing T
  · have hS : equivRealProdCLM.symm ⁻¹' (closedBall (0 : ℂ) 1)ᶜ ⊆
        equivRealProdCLM.symm ⁻¹' (closedBall 0 T)ᶜ :=
      preimage_mono (compl_subset_compl.2 (closedBall_subset_closedBall (by linarith)))
    obtain ⟨q, hq, -⟩ := this (hu.mono hS) (fun z hz ↦ hhol z (hS hz)) (hint.mono_set hS) one_pos
    have hB : equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) T⁻¹ = ∅ := by
      rw [ball_eq_empty.2 (inv_nonpos.2 (not_lt.1 hT)), preimage_empty]
    exact ⟨q, hq, hB ▸ contMDiffOn_empty, by simp [hB]⟩
  /- Off `0`, `w = u ∘ ι` for the inversion `ι` is a smooth, finite-energy `J₀`-holomorphic map,
  so the puncture `0` of a small disc about it is removable. -/
  set ι : ℝ × ℝ → ℝ × ℝ := realChart (·⁻¹)
  set B : Set (ℝ × ℝ) := equivRealProdCLM.symm ⁻¹' ball 0 T⁻¹
  obtain ⟨hws, hwhol, hwint⟩ := hω.contMDiffOn_comp_inv_and_integrableOn J₀ hJ₀ hu hhol hint
  have hρ : 0 < T⁻¹ / 2 := half_pos (inv_pos.2 hT)
  have hρB : ball (0 : ℝ × ℝ) (T⁻¹ / 2) \ {0} ⊆ B \ {0} := sdiff_subset_sdiff_left fun y hy ↦ by
    rw [mem_preimage, mem_ball_zero_iff]
    linarith [norm_equivRealProdCLM_symm_le_two_mul y, mem_ball_zero_iff.1 hy]
  obtain ⟨q, hlim, hsm, -⟩ := hω.exists_contMDiffOn_update_of_finite_energy J₀ hJ₀ he he_inj hc
    hJc hρ ((hws.mono hρB).of_le (WithTop.coe_le_coe.2 le_top)) (fun y hy ↦ hwhol y (hρB hy))
    ((hwint.mono_set hρB).congr_set_ae (sdiff_null_ae_eq_self (measure_singleton _)).symm)
  -- Near every point of the disc other than `0`, the filling is `w`.
  have hsmB : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (update (fun y ↦ u (ι y)) 0 q) B := by
    intro y hy
    rcases eq_or_ne y 0 with rfl | hy0
    · exact (hsm.contMDiffAt (isOpen_ball.mem_nhds (mem_ball_self hρ))).contMDiffWithinAt
    · have hBo : IsOpen (B \ {0}) :=
        (isOpen_ball.preimage equivRealProdCLM.symm.continuous).sdiff isClosed_singleton
      refine (((hws y ⟨hy, hy0⟩).contMDiffAt (hBo.mem_nhds ⟨hy, hy0⟩)).congr_of_eventuallyEq
        ?_).contMDiffWithinAt
      filter_upwards [eventually_ne_nhds hy0] with y' hy' using update_of_ne hy' _ _
  -- `u = w ∘ ι`, and `ι` sends neighbourhoods of infinity to punctured neighbourhoods of `0`.
  have hι : Tendsto ι (cocompact (ℝ × ℝ)) (𝓝[≠] 0) := by
    have h₁ : Tendsto (fun ζ : ℂ ↦ ζ⁻¹) (cocompact ℂ) (𝓝[≠] 0) := by
      rw [← Metric.cobounded_eq_cocompact]
      exact tendsto_inv₀_cobounded'
    have h₂ : Tendsto equivRealProdCLM (𝓝[≠] (0 : ℂ)) (𝓝[≠] 0) := by
      simpa using tendsto_map.mono_right (map_equivRealProdCLM_nhdsNE (0 : ℝ × ℝ)).le
    rw [show ι = equivRealProdCLM ∘ (fun ζ : ℂ ↦ ζ⁻¹) ∘ equivRealProdCLM.symm from
      funext fun y ↦ TauCeti.Complex.realChart_apply _ y]
    exact h₂.comp (h₁.comp equivRealProdCLM.symm.toHomeomorph.isClosedEmbedding.tendsto_cocompact)
  refine ⟨q, ?_, hsmB, fun y hy ↦ isComplexLinearMap_perturbedMFDeriv_zero_of_eq_comp_inv ω J₀
    (isOpen_ball.preimage equivRealProdCLM.symm.continuous) subset_rfl
    (fun z hz ↦ (hu.mdifferentiableOn (by norm_num)).mdifferentiableAt
      ((isClosed_closedBall.isOpen_compl.preimage equivRealProdCLM.symm.continuous).mem_nhds hz))
    hhol (hsmB.of_le (WithTop.coe_le_coe.2 le_top)) (fun y _ hy0 ↦ update_of_ne hy0 _ _) hy⟩
  simpa [Function.comp_def, ι, TauCeti.Complex.realChart_inv_involutive _] using hlim.comp hι
end Closed

end TauCeti.SmoothTwoForm
