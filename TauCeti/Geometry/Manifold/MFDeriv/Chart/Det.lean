/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Jacobian determinants of extended coordinate changes

Continuity, nonvanishing, strict positivity, and the chain rule for the Jacobian determinant
of `C¹` extended coordinate changes `I.extendCoordChange e e'`, together with continuity of the
product of the Jacobian determinant with a continuous function whose topological support (the
closure of its nonzero locus) is contained in the target chart's source.

## Main results

* `ModelWithCorners.det_fderiv_extendCoordChange_ne_zero`: nonvanishing Jacobian determinant on
  the interior of a `C^n` (`n ≠ 0`) overlap.
* `ModelWithCorners.continuousOn_abs_det_fderivWithin_extendCoordChange`: continuity of the
  absolute Jacobian determinant on the overlap source.
* `ModelWithCorners.abs_det_fderivWithin_extendCoordChange_pos`: strict positivity of the absolute
  Jacobian determinant on the overlap source.
* `ModelWithCorners.abs_det_fderivWithin_extendCoordChange_comp`: chain rule on triple chart
  overlaps.
* `OpenPartialHomeomorph.continuousOn_indicator_abs_det_fderivWithin_extendCoordChange_mul`:
  continuity of the extension-by-zero product with a continuous function whose topological support
  (the closure of its nonzero locus) is contained in the target chart's source.
-/

public section

open Set
open scoped ContDiff Manifold Topology

section GeneralField

/-- Nonvanishing Jacobian `det` of `φ.extend I ∘ (φ'.extend I).symm` on the overlap interior. -/
theorem ModelWithCorners.det_fderiv_extendCoordChange_ne_zero
    {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) [TopologicalSpace M] [ChartedSpace H M]
    {n : ℕ∞ω} (hn : n ≠ 0) {φ' φ : OpenPartialHomeomorph M H}
    (hφ' : φ' ∈ IsManifold.maximalAtlas I n M) (hφ : φ ∈ IsManifold.maximalAtlas I n M)
    {w : E} (hw : w ∈ interior ((φ'.extend I).target ∩ (φ'.extend I).symm ⁻¹' φ.source)) :
    (fderiv 𝕜 (φ.extend I ∘ (φ'.extend I).symm) w).det ≠ 0 := by
  have hsrc : (I.extendCoordChange φ' φ).source =
      (φ'.extend I).target ∩ (φ'.extend I).symm ⁻¹' φ.source := by
    rw [ModelWithCorners.extendCoordChange, PartialEquiv.trans_source, PartialEquiv.symm_source,
      φ.extend_source]
  rcases I.isInvertible_fderivWithin_extendCoordChange hn hφ' hφ (hsrc ▸ interior_subset hw) with
    ⟨L, hL⟩
  rw [fderivWithin_of_mem_nhds (hsrc ▸ Filter.mem_of_superset (isOpen_interior.mem_nhds hw)
    interior_subset)] at hL
  rw [← PartialEquiv.coe_trans, ← hL]
  exact L.toLinearEquiv.isUnit_det'.ne_zero

end GeneralField

section ExtendCoordChangeDet

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

namespace ModelWithCorners

/-- The absolute Jacobian determinant of a `C¹` extended coordinate change is continuous on
its source. -/
theorem continuousOn_abs_det_fderivWithin_extendCoordChange
    {e e' : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I 1 M) (he' : e' ∈ IsManifold.maximalAtlas I 1 M) :
    ContinuousOn
      (fun y ↦ |(fderivWithin ℝ (I.extendCoordChange e e') (Set.range I) y).det|)
      (I.extendCoordChange e e').source := by
  set Φ := I.extendCoordChange e e'
  have hcont : ContinuousOn (fun y ↦ fderivWithin ℝ Φ Φ.source y) Φ.source :=
    (I.contDiffOn_extendCoordChange he he').continuousOn_fderivWithin
      I.uniqueDiffOn_extendCoordChange_source le_rfl
  have hdet : ContinuousOn (fun y ↦ |(fderivWithin ℝ Φ Φ.source y).det|) Φ.source :=
    (continuous_abs.comp ContinuousLinearMap.continuous_det).comp_continuousOn hcont
  exact hdet.congr fun y hy ↦ by
    rw [I.fderivWithin_extendCoordChange_range_eq_fderivWithin_source hy]

/-- The absolute Jacobian determinant of a `C¹` extended coordinate change is strictly
positive at every point of its source. -/
theorem abs_det_fderivWithin_extendCoordChange_pos
    {e e' : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I 1 M) (he' : e' ∈ IsManifold.maximalAtlas I 1 M)
    {y : E} (hy : y ∈ (I.extendCoordChange e e').source) :
    0 < |(fderivWithin ℝ (I.extendCoordChange e e') (Set.range I) y).det| := by
  rw [I.fderivWithin_extendCoordChange_range_eq_fderivWithin_source hy, abs_pos]
  obtain ⟨A, hA⟩ := I.isInvertible_fderivWithin_extendCoordChange one_ne_zero he he' hy
  rw [← hA]
  exact A.toLinearEquiv.isUnit_det'.ne_zero

/-- Chain rule for the absolute Jacobian determinants of `C¹` extended coordinate changes on a
triple chart overlap. -/
theorem abs_det_fderivWithin_extendCoordChange_comp
    {e e' e'' : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I 1 M) (he' : e' ∈ IsManifold.maximalAtlas I 1 M)
    (he'' : e'' ∈ IsManifold.maximalAtlas I 1 M) {x : M}
    (hxe : x ∈ e.source) (hxe' : x ∈ e'.source) (hxe'' : x ∈ e''.source) :
    |(fderivWithin ℝ (I.extendCoordChange e e'') (Set.range I) (e.extend I x)).det| =
      |(fderivWithin ℝ (I.extendCoordChange e' e'') (Set.range I) (e'.extend I x)).det| *
        |(fderivWithin ℝ (I.extendCoordChange e e') (Set.range I) (e.extend I x)).det| := by
  set y := e.extend I x
  set z := e'.extend I x
  have hy_ee' : y ∈ (I.extendCoordChange e e').source :=
    I.extend_mem_extendCoordChange_source hxe hxe'
  have hz_e'e'' : z ∈ (I.extendCoordChange e' e'').source :=
    I.extend_mem_extendCoordChange_source hxe' hxe''
  have hΦy : I.extendCoordChange e e' y = z := I.extendCoordChange_apply hxe
  have hd1 : DifferentiableWithinAt ℝ (I.extendCoordChange e e') (Set.range I) y :=
    (I.contDiffWithinAt_extendCoordChange he he' hy_ee').differentiableWithinAt one_ne_zero
  have hd2 : DifferentiableWithinAt ℝ (I.extendCoordChange e' e'') (Set.range I) z :=
    (I.contDiffWithinAt_extendCoordChange he' he'' hz_e'e'').differentiableWithinAt one_ne_zero
  have hU : UniqueDiffWithinAt ℝ (Set.range I) y :=
    I.uniqueDiffOn y
      (e.extend_target_subset_range (I.extendCoordChange_source_subset_extend_target _ _ hy_ee'))
  have hmaps : Set.MapsTo (I.extendCoordChange e e') (Set.range I) (Set.range I) := fun _ _ ↦
    Set.mem_range_self _
  have heq : I.extendCoordChange e e'' =ᶠ[𝓝[Set.range I] y]
      I.extendCoordChange e' e'' ∘ I.extendCoordChange e e' := by
    filter_upwards [I.extendCoordChange_source_mem_nhdsWithin' hxe hxe'] with w hw
    exact (I.extendCoordChange_comp_apply hw).symm
  have heq0 : I.extendCoordChange e e'' y =
      (I.extendCoordChange e' e'' ∘ I.extendCoordChange e e') y :=
    (I.extendCoordChange_comp_apply hy_ee').symm
  rw [heq.fderivWithin_eq heq0, fderivWithin_comp y (hΦy ▸ hd2) hd1 hmaps hU, hΦy]
  simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
    abs_mul]

end ModelWithCorners

open Classical in
/-- Multiplying the absolute Jacobian determinant of a `C¹` extended coordinate change by a
continuous function whose topological support (the closure of its nonzero locus) is contained in
the target chart's source and extending by zero outside the overlap gives a function continuous on
`(e₀.extend I).target`. -/
theorem OpenPartialHomeomorph.continuousOn_indicator_abs_det_fderivWithin_extendCoordChange_mul
    (e₀ e₁ : OpenPartialHomeomorph M H) (I : ModelWithCorners ℝ E H)
    (he₀ : e₀ ∈ IsManifold.maximalAtlas I 1 M) (he₁ : e₁ ∈ IsManifold.maximalAtlas I 1 M)
    {f : M → ℝ} (hf : Continuous f) (hsupp : tsupport f ⊆ e₁.source) :
    ContinuousOn
      ((I.extendCoordChange e₀ e₁).source.indicator fun y ↦
        |(fderivWithin ℝ (I.extendCoordChange e₀ e₁) (range I) y).det| *
          f ((e₀.extend I).symm y))
      (e₀.extend I).target := by
  set Φ := I.extendCoordChange e₀ e₁
  intro y hy
  by_cases hyΦ : y ∈ Φ.source
  · have hmem : Φ.source ∈ 𝓝[(e₀.extend I).target] y :=
      nhdsWithin_mono y e₀.extend_target_subset_range
        (I.extendCoordChange_source_mem_nhdsWithin hyΦ)
    have hcont : ContinuousOn
        (fun z ↦ |(fderivWithin ℝ Φ (range I) z).det| * f ((e₀.extend I).symm z)) Φ.source :=
      (I.continuousOn_abs_det_fderivWithin_extendCoordChange he₀ he₁).mul
        (hf.comp_continuousOn (e₀.continuousOn_extend_symm.mono
          (I.extendCoordChange_source_subset_extend_target e₀ e₁)))
    refine ((hcont y hyΦ).mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem hmem fun z hz ↦ Set.indicator_of_mem hz _)
      (Set.indicator_of_mem hyΦ _)
  · have hnotSupp : (e₀.extend I).symm y ∉ tsupport f := fun hmem ↦
      hyΦ (I.mem_extendCoordChange_source_iff.2 ⟨hy, hsupp hmem⟩)
    have hmem : (e₀.extend I).symm ⁻¹' (tsupport f)ᶜ ∈ 𝓝[(e₀.extend I).target] y :=
      (e₀.continuousOn_extend_symm y hy).preimage_mem_nhdsWithin
        ((isClosed_tsupport f).isOpen_compl.mem_nhds hnotSupp)
    refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem hmem fun z hz ↦ ?_) (Set.indicator_of_notMem hyΦ _)
    have hf0 : f ((e₀.extend I).symm z) = 0 :=
      (notMem_tsupport_iff_eventuallyEq.1 hz).self_of_nhds
    by_cases hzΦ : z ∈ Φ.source
    · rw [Set.indicator_of_mem hzΦ, hf0, mul_zero]
    · exact Set.indicator_of_notMem hzΦ _

end ExtendCoordChangeDet
