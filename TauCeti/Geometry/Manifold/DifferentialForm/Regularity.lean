/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import TauCeti.Geometry.Manifold.DifferentialForm.Continuity
public import TauCeti.Geometry.Manifold.DifferentialForm.Support
public import TauCeti.Geometry.Manifold.DifferentialForm.Chart
public import TauCeti.Analysis.Calculus.DifferentialForm.Regularity
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
import Mathlib.Analysis.Calculus.ContDiff.Comp
import TauCeti.Analysis.Calculus.ContDiff.ContinuousAlternatingMap
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Chart
import TauCeti.Geometry.Manifold.ContMDiffMap.Basic
import TauCeti.Geometry.Manifold.ExtChartAt
public import TauCeti.Geometry.Manifold.IsManifold.Basic

/-!
# Regularity of differential forms in charts

The fibre coordinate of a fixed-coefficient form in the alternating-map bundle is its pullback
along the inverse extended chart. This transfers smooth-section regularity to the flat
regularity needed for exterior differentiation, including within subsets at boundary points.

Conversely, flat regularity of a coordinate expression gives regularity of the section. The
manifold exterior derivative takes
`C^p` sections to `C^n` sections whenever `n + 1 ≤ p`, on any manifold of class `C²` over any
model with corners.
In particular it maps smooth `k`-forms to smooth `(k+1)`-forms. A form supported compactly inside
a chart extends by zero with the same regularity within the model range, and exterior
differentiation commutes with this extension.

## Main declarations

* `TauCeti.RoughForm.contDiffWithinAt_inChartAt`: a `C^n` section has `C^n` chart expressions.
* `TauCeti.RoughForm.contDiffWithinAt_of_contMDiffWithinAt_modelSpace`: over the model space, a
  `C^n` section within a set is a `C^n` function within that set.
* `TauCeti.RoughForm.contDiffWithinAt_inChartAt_of_contDiffWithinAt_inChartAt`: on a `C^(n+1)`
  manifold, `C^n` regularity of chart expressions transfers between overlapping charts;
  `TauCeti.RoughForm.contDiffOn_inChartAt_of_contMDiffOn` (for forms `C^n` on an open set),
  `TauCeti.IsSmoothForm.contDiffOn_inChartAt_interior_target` and
  `TauCeti.IsSmoothForm.inChartAt_mextDeriv_eq_extDeriv` deduce `ContDiffOn` and ordinary flat
  `extDeriv` on the interior of any preferred chart target.
* `TauCeti.contMDiffAt_mpullback_extChartAt`: a flat form that is `C^n` within the model range
  pulls back along a chart to a `C^n` section.
* `TauCeti.contMDiffOn_mextDerivWithin`, `TauCeti.isSmoothBundleForm_mextDeriv`,
  `TauCeti.isSmoothForm_mextDeriv`: the exterior derivative lowers regularity by one.
* `TauCeti.mextDeriv_mem_smoothBundleForms`: the exterior derivative preserves smooth forms.
* `TauCeti.isSmoothForm_ofFunction_and_mextDeriv_eq_of_forall_eventuallyEq_add_const`: a global
  function which near every point differs by a constant from a local `C^r` primitive of a `1`-form
  is itself a `C^r` primitive.
* `TauCeti.mextDerivₗ`: the exterior derivative as a linear map on smooth fixed-coefficient forms,
  which vanishes in degrees at least the dimension (`TauCeti.mem_ker_mextDerivₗ_of_finrank_le`),
  and at the points near which the form vanishes
  (`TauCeti.mextDerivₗ_apply_eq_zero_of_eventually_eq_zero`).
* `TauCeti.SmoothForm.exists_forall_norm_le`: a smooth form on a finite-dimensional space which
  vanishes outside a ball is bounded.
* `TauCeti.contMDiffAt_ofFunction_iff`, `TauCeti.isSmoothForm_ofFunction_iff`: the `0`-form of a
  function is as regular as the function, pointwise and globally.
* `TauCeti.mdifferentiableAt_ofFunction`: the `0`-form of a differentiable function is a
  differentiable section.
* `TauCeti.mdifferentiableAt_form_of_differentiableWithinAt_inChartAt_self`: a form whose
  coordinate expression in its own preferred chart is differentiable is a differentiable section.
* `TauCeti.mextDeriv_sum`, `TauCeti.IsSmoothForm.mextDeriv_add`: exterior differentiation
  commutes with finite sums of `C¹` forms.
* `TauCeti.isSmoothForm_zeroDim`, `TauCeti.isSmoothForm_modelSpace_iff`: over a zero-dimensional
  model every form is smooth, and over the model space a form is a `C^n` section exactly when it
  is a `C^n` function.
* `TauCeti.SmoothForm.ofFunction`: the `0`-form of a smooth function as a smooth form, which is
  linear in the function (`TauCeti.SmoothForm.ofFunction_add`,
  `TauCeti.SmoothForm.ofFunction_smul`), and for a real function `u` is `u` times the constant
  `0`-form `1` (`TauCeti.SmoothForm.ofFunction_eq_funSMulₗ_one`),
  `TauCeti.SmoothForm.isSmoothForm_const` (constant smooth forms are `C^n` for every `n`,
  including `ω`), and conversely
  `TauCeti.SmoothForm.contMDiff_apply_zero`: the function underlying a smooth `0`-form is smooth,
  and every smooth `0`-form is the `0`-form of that function (`TauCeti.SmoothForm.eq_ofFunction`);
  `TauCeti.SmoothForm.mextDerivₗ_cast` shows `mextDerivₗ` commutes with casts of the degree,
  `TauCeti.SmoothForm.mextDerivₗ_sub_apply` evaluates `mextDerivₗ` of a difference pointwise, and
  `TauCeti.SmoothForm.mextDeriv_eq_bilinFormAt` identifies, for a real-valued smooth `1`-form `α`,
  `mextDeriv α.1 x ![v, w]` with `(mextDerivₗ I 1 α).bilinFormAt x v w`.
* `TauCeti.RoughForm.contDiffOn_indicator_inChartAt`,
  `TauCeti.IsSmoothForm.extDerivWithin_indicator_inChartAt`,
  `TauCeti.IsSmoothForm.extDeriv_indicator_inChartAt`,
  `TauCeti.IsSmoothForm.contDiff_indicator_inChartAt`: extending the chart expression
  `φ.inChartAt α` of a form with compact `tsupport` inside `(extChartAt I α).source` by zero
  outside `(extChartAt I α).target` preserves `C^r` regularity on `range I`; on a `C²` manifold,
  `extDerivWithin` on `range I` of this extension agrees with the extension of the chart
  expression of `mextDeriv φ` for a `C¹` form `φ`, and so does `extDeriv` when the model is
  boundaryless; and the extension is `C¹` on all of `E` when
  moreover `tsupport φ` is disjoint from `I.boundary M`.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Chapter 14.
* Mathlib's alternating-bundle coordinates (`ContinuousAlternatingMap.inCoordinates`) and
  inverse tangent coordinates (`TangentBundle.symmL_trivializationAt`).
-/

public section

noncomputable section

open Set Filter Bundle
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

namespace RoughForm

/-- The alternating-bundle fibre coordinate of a form is its inverse-chart pullback. -/
theorem inCoordinates_eq_inChartAt [IsManifold I 1 M] (φ : RoughForm I M F k)
    {x₀ x : M} (hx : x ∈ (extChartAt I x₀).source) :
    ContinuousAlternatingMap.inCoordinates E F x₀ x x₀ x (φ x) =
      φ.inChartAt x₀ (extChartAt I x₀ x) := by
  simp only [ContinuousAlternatingMap.inCoordinates,
    Bundle.Trivial.eq_trivialization M F (trivializationAt F (Trivial M F) x₀),
    Bundle.Trivial.continuousLinearMapAt_trivialization]
  ext v
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousLinearMap.compContinuousAlternatingMap_coe, inChartAt_apply]
  simp only [Function.comp_apply, ContinuousLinearMap.id_apply]
  rw [TangentBundle.symmL_trivializationAt (by simpa only [extChartAt_source] using hx)]
  -- The model tangent fibre is canonically E; evaluate before identifying the base point.
  change φ x (fun i ↦ mfderivWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm
      (range I) (extChartAt I x₀ x) (v i)) = _
  rw [(extChartAt I x₀).left_inv hx]

/-- A differentiable section has a differentiable coordinate expression in the preferred chart,
with derivatives taken within the inverse image of the subset intersected with the model range. -/
theorem differentiableWithinAt_inChartAt [IsManifold I 1 M]
    (φ : RoughForm I M F k) {s : Set M} {x : M}
    (hφ : MDifferentiableWithinAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (φ y)) s x) :
    DifferentiableWithinAt ℝ (φ.inChartAt x) ((extChartAt I x).symm ⁻¹' s ∩ range I)
      (extChartAt I x x) := by
  have heq := φ.trivializationAt_snd_eventuallyEq_inChartAt x
  have hc := (mdifferentiableWithinAt_section_iff I φ).mp hφ
  have hflat := hc.differentiableWithinAt_writtenInExtChartAt
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id,
    PartialEquiv.refl_coe, Function.comp_def, id_eq] at hflat
  exact hflat.congr_of_eventuallyEq (heq.symm.filter_mono (nhdsWithin_mono _ inter_subset_right))
    (heq.self_of_nhdsWithin (extChartAt_target_subset_range x (mem_extChartAt_target x))).symm

/-- A section differentiable at `x` has a coordinate expression in the chart centred at `x`
that is differentiable within the model range at the chart image of `x`. -/
theorem differentiableWithinAt_range_inChartAt_of_mdifferentiableAt [IsManifold I 1 M]
    (φ : RoughForm I M F k) {x : M}
    (hφ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (φ y)) x) :
    DifferentiableWithinAt ℝ (φ.inChartAt x) (range I) (extChartAt I x x) := by
  simpa only [preimage_univ, univ_inter] using
    φ.differentiableWithinAt_inChartAt (s := univ) hφ.mdifferentiableWithinAt

/-- On a boundaryless manifold, a section differentiable at `x` has a coordinate expression in the
chart centred at `x` that is differentiable at the chart image of `x`. -/
theorem differentiableAt_inChartAt [IsManifold I 1 M] [I.Boundaryless]
    (φ : RoughForm I M F k) {x : M}
    (hφ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (φ y)) x) :
    DifferentiableAt ℝ (φ.inChartAt x) (extChartAt I x x) := by
  have h := φ.differentiableWithinAt_range_inChartAt_of_mdifferentiableAt hφ
  rwa [I.range_eq_univ, differentiableWithinAt_univ] at h

/-- Section regularity within a subset implies flat regularity in the chart centred at the
point. The derivative set is the inverse image of the subset intersected with the model range. -/
theorem contDiffWithinAt_inChartAt [IsManifold I 1 M] {n : WithTop ℕ∞}
    (φ : RoughForm I M F k) {s : Set M} {x : M}
    (hφ : ContMDiffWithinAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) n
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (φ y)) s x) :
    ContDiffWithinAt ℝ n (φ.inChartAt x) ((extChartAt I x).symm ⁻¹' s ∩ range I)
      (extChartAt I x x) := by
  have heq := φ.trivializationAt_snd_eventuallyEq_inChartAt x
  rw [contMDiffWithinAt_section_iff, contMDiffWithinAt_iff_source,
    contMDiffWithinAt_iff_contDiffWithinAt] at hφ
  exact hφ.congr_of_eventuallyEq (heq.symm.filter_mono (nhdsWithin_mono _ inter_subset_right))
    (heq.self_of_nhdsWithin (extChartAt_target_subset_range x (mem_extChartAt_target x))).symm

/-- A `C^n` section has a `C^n` coordinate expression in the chart centred at `x`, within the
model range at the chart image of `x`. -/
theorem contDiffWithinAt_range_inChartAt_of_contMDiffAt [IsManifold I 1 M] {n : WithTop ℕ∞}
    (φ : RoughForm I M F k) {x : M}
    (hφ : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) n
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (φ y)) x) :
    ContDiffWithinAt ℝ n (φ.inChartAt x) (range I) (extChartAt I x x) := by
  simpa only [preimage_univ, univ_inter] using
    φ.contDiffWithinAt_inChartAt (s := univ) hφ.contMDiffWithinAt

/-- Near the chart point, the coordinate expression of `mextDerivWithin φ s` in the chart centred
at `x` is the flat exterior derivative of the coordinate expression of `φ` within the coordinate
set. The form is `C¹` as a section on `s`, which has unique derivatives and is contained in the
closure of its interior. -/
theorem inChartAt_mextDerivWithin_eventuallyEq [IsManifold I 2 M] (φ : RoughForm I M F k)
    {s : Set M}
    (hφ : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) 1
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (φ y)) s)
    (hs : UniqueMDiffOn I s) (hsc : s ⊆ closure (interior s)) (x : M) :
    RoughForm.inChartAt (I := I) (mextDerivWithin φ s) x
      =ᶠ[𝓝[(extChartAt I x).symm ⁻¹' s ∩ range I] (extChartAt I x x)]
        extDerivWithin (φ.inChartAt x) ((extChartAt I x).symm ⁻¹' s ∩ range I) := by
  filter_upwards [nhdsWithin_mono _ inter_subset_right
    (extChartAt_target_mem_nhdsWithin (I := I) x), self_mem_nhdsWithin] with z hz hzt
  exact φ.inChartAt_mextDerivWithin hs hz hzt.1 (hsc hzt.1)
    ((φ.contDiffWithinAt_inChartAt (hφ _ hzt.1)).differentiableWithinAt one_ne_zero)

end RoughForm

/-- The exterior derivative within a subset costs one derivative: if `φ` is a `C^(n+1)` section on
`s`, then `mextDerivWithin φ s` is a `C^n` section on `s`. The subset has unique derivatives and is
contained in the closure of its interior; it may contain boundary and corner points. -/
theorem contMDiffOn_mextDerivWithin [IsManifold I 2 M] (φ : RoughForm I M F k) {s : Set M}
    {n : WithTop ℕ∞}
    (hφ : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) (n + 1)
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (φ y)) s)
    (hs : UniqueMDiffOn I s) (hsc : s ⊆ closure (interior s)) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin (k + 1)]→L[ℝ] F)) n
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin (k + 1)]→L[ℝ] F) y (mextDerivWithin φ s y)) s := by
  intro x hx
  let t : Set E := (extChartAt I x).symm ⁻¹' s ∩ range I
  let a : Set E := (extChartAt I x).symm ⁻¹' s ∩ (extChartAt I x).target
  have hxs : (extChartAt I x).symm (extChartAt I x x) ∈ s := by
    simpa only [extChartAt_to_inv] using hx
  have hta : t =ᶠ[𝓝 (extChartAt I x x)] a := by
    filter_upwards [extChartAt_target_eventuallyEqSet_of_mem (mem_extChartAt_target (I := I) x)]
      with z hz
    simp only [t, a, mem_inter_iff, hz]
  -- The flat exterior derivative is `C^n` on the chart image of `s`, which has unique derivatives.
  have ha : ContDiffWithinAt ℝ n (extDerivWithin (φ.inChartAt x) a) a (extChartAt I x x) :=
    contDiffWithinAt_extDerivWithin ((φ.contDiffWithinAt_inChartAt (hφ x hx)).mono
        (inter_subset_inter_right _ (extChartAt_target_subset_range x)))
      (by simpa only [a, inter_comm] using hs.uniqueDiffOn_target_inter x) le_rfl
      ⟨hxs, mem_extChartAt_target x⟩
  have ht : ContDiffWithinAt ℝ n (extDerivWithin (φ.inChartAt x) t) t (extChartAt I x x) := by
    rw [contDiffWithinAt_congr_set hta]
    refine ha.congr_of_eventuallyEq_of_mem ?_ ⟨hxs, mem_extChartAt_target x⟩
    filter_upwards [nhdsWithin_le_nhds (Filter.Eventually.eventually_nhds hta)] with z hz
    exact extDerivWithin_congr_set hz
  -- Read the section in the bundle chart at `x`; there it is the coordinate expression above.
  rw [contMDiffWithinAt_section_iff, contMDiffWithinAt_iff_source,
    contMDiffWithinAt_iff_contDiffWithinAt]
  refine ht.congr_of_eventuallyEq_of_mem ?_ ⟨hxs, mem_range_self _⟩
  filter_upwards [φ.inChartAt_mextDerivWithin_eventuallyEq (hφ.of_le le_add_self) hs hsc x,
    nhdsWithin_mono _ inter_subset_right (extChartAt_target_mem_nhdsWithin (I := I) x)]
    with z hz hzT
  simp only [Function.comp_apply, FiberBundle.trivializationAt_continuousAlternatingMap_apply]
  rw [RoughForm.inCoordinates_eq_inChartAt _ ((extChartAt I x).map_target hzT),
    (extChartAt I x).right_inv hzT, hz]

/-- The exterior derivative takes `C^p` fixed-coefficient forms to `C^n` forms when `n + 1 ≤ p`,
including infinite regularity, over any model with corners. -/
theorem isSmoothBundleForm_mextDeriv [IsManifold I 2 M] {p n : WithTop ℕ∞}
    (φ : RoughForm I M F k)
    (hφ : IsSmoothBundleForm (I := I) (F := F) (V := Trivial M F) p φ)
    (hnp : n + 1 ≤ p) :
    IsSmoothBundleForm (I := I) (F := F) (V := Trivial M F) n (mextDeriv φ) := by
  rw [isSmoothBundleForm_def] at hφ ⊢
  simp only [← mextDerivWithin_univ, ← contMDiffOn_univ]
  exact contMDiffOn_mextDerivWithin φ (hφ.of_le hnp).contMDiffOn
    (uniqueMDiffOn_univ (I := I)) (by simp)

/-- The exterior derivative takes `C^p` forms to `C^n` forms when `n + 1 ≤ p`. -/
theorem isSmoothForm_mextDeriv [IsManifold I 2 M] {p n : WithTop ℕ∞}
    {φ : RoughForm I M F k} (hφ : IsSmoothForm I p φ) (hnp : n + 1 ≤ p) :
    IsSmoothForm I n (mextDeriv φ) := by
  rw [isSmoothForm_def]
  exact (isSmoothBundleForm_def n _).mp
    (isSmoothBundleForm_mextDeriv φ ((isSmoothBundleForm_def p _).mpr hφ.contMDiff) hnp)

/-- The exterior derivative of a `C¹` form is a continuous section. -/
theorem IsSmoothForm.continuous_mextDeriv [IsManifold I 2 M]
    {φ : RoughForm I M F k} (hφ : IsSmoothForm I 1 φ) :
    IsSmoothForm I 0 (mextDeriv φ) :=
  isSmoothForm_mextDeriv hφ (by simp)

/-- The exterior derivative of a smooth fixed-coefficient form is smooth. -/
theorem mextDeriv_mem_smoothBundleForms [IsManifold I 2 M] {φ : RoughForm I M F k}
    (hφ : φ ∈ smoothBundleForms I F (Bundle.Trivial M F) k) :
    mextDeriv φ ∈ smoothBundleForms I F (Bundle.Trivial M F) (k + 1) :=
  mem_smoothBundleForms.mpr <| isSmoothBundleForm_mextDeriv (n := ∞) φ
    (mem_smoothBundleForms.mp hφ) (by simp)

section Regularity

/-- In the form's own preferred chart, its section regularity is its coordinate regularity
within the model range at the chart center. -/
theorem IsSmoothForm.contDiffWithinAt_inChartAt_self [IsManifold I 1 M]
    {n : WithTop ℕ∞}
    {φ : RoughForm I M F k} (hφ : IsSmoothForm I n φ) (x : M) :
    ContDiffWithinAt ℝ n (φ.inChartAt x) (range I) (extChartAt I x x) := by
  exact φ.contDiffWithinAt_range_inChartAt_of_contMDiffAt (hφ.contMDiff x)

/-- Exterior differentiation commutes with finite sums of C1 forms. The differentiability
hypotheses ensure additivity of the coordinate derivatives. -/
theorem mextDeriv_sum [IsManifold I 1 M] {ι : Type*}
    (φ : ι → RoughForm I M F k) (s : Finset ι) (hφ : ∀ i ∈ s, IsSmoothForm I 1 (φ i)) :
    mextDeriv (∑ i ∈ s, φ i) = ∑ i ∈ s, mextDeriv (φ i) := by
  funext x
  rw [mextDeriv_sum_apply fun i hi ↦
    ((hφ i hi).contDiffWithinAt_inChartAt_self x).differentiableWithinAt one_ne_zero,
    Finset.sum_apply]

/-- Exterior differentiation is additive on `C¹` forms. -/
theorem IsSmoothForm.mextDeriv_add [IsManifold I 1 M] {φ ψ : RoughForm I M F k}
    (hφ : IsSmoothForm I 1 φ) (hψ : IsSmoothForm I 1 ψ) :
    mextDeriv (φ + ψ) = mextDeriv φ + mextDeriv ψ :=
  funext fun x ↦ TauCeti.mextDeriv_add
    ((hφ.contDiffWithinAt_inChartAt_self x).differentiableWithinAt one_ne_zero)
    ((hψ.contDiffWithinAt_inChartAt_self x).differentiableWithinAt one_ne_zero)

/-- Coordinate regularity of a form transfers between preferred charts: regularity within the
model range in the chart at `β`, at the image of a point of the overlap, gives the same regularity
in the chart at `α`. The coordinate change and its derivative must have one more order of
regularity, so the manifold is `C^(n+1)`. -/
theorem RoughForm.contDiffWithinAt_inChartAt_of_contDiffWithinAt_inChartAt {n : WithTop ℕ∞}
    [IsManifold I (n + 1) M] (φ : RoughForm I M F k) {α β : M} {z : E}
    (hz : z ∈ (extChartAt I α).target) (hβ : (extChartAt I α).symm z ∈ (extChartAt I β).source)
    (h : ContDiffWithinAt ℝ n (φ.inChartAt β) (range I)
      (extChartAt I β ((extChartAt I α).symm z))) :
    ContDiffWithinAt ℝ n (φ.inChartAt α) (range I) z := by
  have : IsManifold I 1 M := IsManifold.of_le (n := n + 1) le_add_self
  let T := extChartAt I β ∘ (extChartAt I α).symm
  have hzr : z ∈ range I := extChartAt_target_subset_range α hz
  have hsource : z ∈ ((extChartAt I α).symm ≫ extChartAt I β).source := by
    rw [PartialEquiv.trans_source, PartialEquiv.symm_source]
    exact ⟨hz, hβ⟩
  have hT : ContDiffWithinAt ℝ (n + 1) T (range I) z :=
    contDiffWithinAt_ext_coord_change β α hsource
  have hmap : MapsTo T (range I) (range I) := fun ζ _ ↦
    ⟨chartAt H β ((extChartAt I α).symm ζ), rfl⟩
  have hcomp := h.comp z (hT.of_le le_self_add) hmap
  have hD := hT.fderivWithin_right I.uniqueDiffOn le_rfl hzr
  have hp := ((ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM
    (𝕜 := ℝ) (ι := Fin k) (G := F) n).comp_contDiffWithinAt hD).clm_apply hcomp
  have heq : φ.inChartAt α =ᶠ[𝓝[range I] z] fun ζ ↦
      (φ.inChartAt β (T ζ)).compContinuousLinearMap (fderivWithin ℝ T (range I) ζ) := by
    have h₁ := extChartAt_target_mem_nhdsWithin_of_mem hz
    have h₂ : (extChartAt I α).symm ⁻¹' (extChartAt I β).source ∈ 𝓝[range I] z :=
      (continuousAt_extChartAt_symm'' hz).continuousWithinAt.preimage_mem_nhdsWithin
        (extChartAt_source_mem_nhds' hβ)
    filter_upwards [h₁, h₂] with ζ hζ hζβ
    exact φ.inChartAt_eq_compContinuousLinearMap hζ hζβ
  exact hp.congr_of_eventuallyEq heq (heq.self_of_nhdsWithin hzr)

/-- A C1 form has C1 coefficients at every point of each preferred chart target on a C2
manifold. The coordinate cocycle transports both the form and the chart derivative. -/
theorem IsSmoothForm.contDiffWithinAt_inChartAt [IsManifold I 2 M]
    {φ : RoughForm I M F k} (hφ : IsSmoothForm I 1 φ) (α : M) {z : E}
    (hz : z ∈ (extChartAt I α).target) :
    ContDiffWithinAt ℝ 1 (φ.inChartAt α) (range I) z :=
  have : IsManifold I (1 + 1) M := IsManifold.of_le (n := 2) (by norm_num)
  φ.contDiffWithinAt_inChartAt_of_contDiffWithinAt_inChartAt (n := 1) hz
    (mem_extChartAt_source _) (hφ.contDiffWithinAt_inChartAt_self _)

/-- On a `C²` manifold, the actual exterior derivative read in any preferred chart is the
flat exterior derivative of the original coordinate expression. -/
theorem IsSmoothForm.inChartAt_mextDeriv_eq [IsManifold I 2 M]
    {φ : RoughForm I M F k} (hφ : IsSmoothForm I 1 φ) (α : M) {z : E}
    (hz : z ∈ (extChartAt I α).target) :
    (TauCeti.mextDeriv φ).inChartAt α z = extDerivWithin (φ.inChartAt α) (range I) z :=
  φ.inChartAt_mextDeriv hz
    ((hφ.contDiffWithinAt_inChartAt_self _).differentiableWithinAt one_ne_zero)

/-- On a `C^(n+1)` manifold, a form which is `C^n` on an open set `U` has `C^n` coordinate
expression in any preferred chart on the interior points of the chart target lying over `U`. -/
theorem RoughForm.contDiffOn_inChartAt_of_contMDiffOn {n : WithTop ℕ∞} [IsManifold I 1 M]
    [IsManifold I (n + 1) M] (φ : RoughForm I M F k) {U : Set M} (hU : IsOpen U)
    (hφ : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) n
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (φ y)) U) (α : M) :
    ContDiffOn ℝ n (φ.inChartAt α)
      (interior (extChartAt I α).target ∩ (extChartAt I α).symm ⁻¹' U) := by
  intro z hz
  have hrange : ContDiffWithinAt ℝ n (φ.inChartAt α) (range I) z :=
    φ.contDiffWithinAt_inChartAt_of_contDiffWithinAt_inChartAt (interior_subset hz.1)
      (mem_extChartAt_source _) (φ.contDiffWithinAt_range_inChartAt_of_contMDiffAt
        ((hφ _ hz.2).contMDiffAt (hU.mem_nhds hz.2)))
  have hnhds : range I ∈ 𝓝 z :=
    mem_of_superset (isOpen_interior.mem_nhds hz.1)
      (interior_subset.trans (extChartAt_target_subset_range α))
  exact (hrange.contDiffAt hnhds).contDiffWithinAt

/-- On a `C^(n+1)` manifold, a `C^n` form has `C^n` coordinate expression in any preferred chart on
the interior of the chart target. -/
theorem IsSmoothForm.contDiffOn_inChartAt_interior_target {n : WithTop ℕ∞} [IsManifold I 1 M]
    [IsManifold I (n + 1) M] {φ : RoughForm I M F k}
    (hφ : IsSmoothForm I n φ) (α : M) :
    ContDiffOn ℝ n (φ.inChartAt α) (interior (extChartAt I α).target) := by
  simpa only [preimage_univ, inter_univ] using
    φ.contDiffOn_inChartAt_of_contMDiffOn isOpen_univ hφ.contMDiff.contMDiffOn α

/-- On the interior of a preferred chart target on a `C²` manifold, the manifold exterior derivative
of a `C¹` form read in that chart is the ordinary flat exterior derivative `extDeriv`. -/
theorem IsSmoothForm.inChartAt_mextDeriv_eq_extDeriv [IsManifold I 2 M]
    {φ : RoughForm I M F k} (hφ : IsSmoothForm I 1 φ) (α : M) {z : E}
    (hz : z ∈ interior (extChartAt I α).target) :
    (TauCeti.mextDeriv φ).inChartAt α z = extDeriv (φ.inChartAt α) z := by
  have hnhds : range I ∈ 𝓝 z :=
    mem_of_superset (isOpen_interior.mem_nhds hz)
      (interior_subset.trans (extChartAt_target_subset_range α))
  rw [hφ.inChartAt_mextDeriv_eq α (interior_subset hz), ← extDerivWithin_univ,
    extDerivWithin_congr_set (eventuallyEqSet_univ.2 hnhds)]

/-- Regularity of a form's coordinate expression in its own preferred chart implies pointwise
regularity of its bundle section, including within the full model range at boundary points. -/
theorem contMDiffAt_form_of_contDiffWithinAt_inChartAt_self [IsManifold I 1 M]
    {r : WithTop ℕ∞} {φ : RoughForm I M F k} {x : M}
    (hφ : ContDiffWithinAt ℝ r (φ.inChartAt x) (range I) (extChartAt I x x)) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) r
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (φ y)) x := by
  rw [contMDiffAt_section_iff x, contMDiffAt_iff_source,
    contMDiffWithinAt_iff_contDiffWithinAt]
  have heq := φ.trivializationAt_snd_eventuallyEq_inChartAt x
  exact hφ.congr_of_eventuallyEq heq (heq.self_of_nhdsWithin
    (extChartAt_target_subset_range x (mem_extChartAt_target x)))

/-- Differentiability of a form's coordinate expression in its own preferred chart, within the
full model range, implies differentiability of its bundle section at the point. -/
theorem mdifferentiableAt_form_of_differentiableWithinAt_inChartAt_self [IsManifold I 1 M]
    {φ : RoughForm I M F k} {x : M}
    (hφ : DifferentiableWithinAt ℝ (φ.inChartAt x) (range I) (extChartAt I x x)) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (φ y)) x := by
  rw [mdifferentiableAt_section_iff,
    mdifferentiableAt_iff_source_of_mem_source (mem_chart_source H x),
    mdifferentiableWithinAt_iff_differentiableWithinAt]
  have heq := φ.trivializationAt_snd_eventuallyEq_inChartAt x
  exact hφ.congr_of_eventuallyEq heq (heq.self_of_nhdsWithin
    (extChartAt_target_subset_range x (mem_extChartAt_target x)))

/-- Regularity of a form's coordinate expression in any preferred chart, at the image of a point
of its source, implies regularity of the bundle section at that point. -/
theorem contMDiffAt_form_of_contDiffWithinAt_inChartAt {n : WithTop ℕ∞} [IsManifold I 1 M]
    [IsManifold I (n + 1) M] {φ : RoughForm I M F k} {α x : M}
    (hx : x ∈ (extChartAt I α).source)
    (hφ : ContDiffWithinAt ℝ n (φ.inChartAt α) (range I) (extChartAt I α x)) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) n
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (φ y)) x := by
  refine contMDiffAt_form_of_contDiffWithinAt_inChartAt_self ?_
  rw [← extChartAt_to_inv (I := I) x] at hx hφ
  exact φ.contDiffWithinAt_inChartAt_of_contDiffWithinAt_inChartAt
    (mem_extChartAt_target x) hx hφ

/-- The pullback of a flat form along a preferred extended chart is `C^n` at a point of the chart
source when the flat form is `C^n` within the model range at the chart image of the point. The flat
form need not be regular on a neighbourhood in the model space, which matters at boundary
points. -/
theorem contMDiffAt_mpullback_extChartAt {n : WithTop ℕ∞} [IsManifold I 1 M]
    [IsManifold I (n + 1) M] {η : E → E [⋀^Fin k]→L[ℝ] F} {α x : M}
    (hx : x ∈ (extChartAt I α).source)
    (hη : ContDiffWithinAt ℝ n η (range I) (extChartAt I α x)) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) n
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y
        (mpullback I 𝓘(ℝ, E) (extChartAt I α) (η : RoughForm 𝓘(ℝ, E) E F k) y)) x := by
  have heq : (mpullback I 𝓘(ℝ, E) (extChartAt I α) (η : RoughForm 𝓘(ℝ, E) E F k)).inChartAt α
      =ᶠ[𝓝[range I] extChartAt I α x] η := by
    filter_upwards [extChartAt_target_mem_nhdsWithin' hx] with z hz
    exact RoughForm.inChartAt_mpullback_extChartAt _ α hz
  exact contMDiffAt_form_of_contDiffWithinAt_inChartAt hx (hη.congr_of_eventuallyEq heq
    (heq.self_of_nhdsWithin (extChartAt_target_subset_range α ((extChartAt I α).map_source hx))))

/-- A `C^r` form `α` on an open set `s` intersected with the model range, pulled back along the
chart at `x` and cut off by a `C^r` function supported where the chart lands in `s`, is a `C^r`
form on all of `M`. -/
theorem isSmoothForm_smul_mpullback_extChartAt {r : WithTop ℕ∞} [IsManifold I 1 M]
    [IsManifold I (r + 1) M] {x : M} {s : Set E} (hs : IsOpen s)
    {α : E → E [⋀^Fin k]→L[ℝ] F} (hα : ContDiffOn ℝ r α (s ∩ range I)) {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ) r χ)
    (hχs : tsupport χ ⊆ (chartAt H x).source ∩ extChartAt I x ⁻¹' s) :
    IsSmoothForm I r
      (fun y ↦ χ y • mpullback I 𝓘(ℝ, E) (extChartAt I x) (α : RoughForm 𝓘(ℝ, E) E F k) y) := by
  rw [isSmoothForm_def]
  refine hχ.contMDiffOn.smul_section_of_tsupport (isOpen_extChartAt_preimage x hs) hχs
    fun y hy ↦ ContMDiffAt.contMDiffWithinAt ?_
  obtain ⟨hys, hyr⟩ := mem_extChartAt_source_and_mem_of_mem_preimage hy
  exact contMDiffAt_mpullback_extChartAt hys ((hα _ hyr).mono_of_mem_nhdsWithin
    (inter_mem (mem_nhdsWithin_of_mem_nhds (hs.mem_nhds hyr.1)) self_mem_nhdsWithin))

/-- Regularity of the coordinate expression in each point's own preferred chart implies
regularity of the differential-form section. -/
theorem IsSmoothForm.of_contDiffWithinAt_inChartAt_self [IsManifold I 1 M]
    {r : WithTop ℕ∞} {φ : RoughForm I M F k}
    (hφ : ∀ x, ContDiffWithinAt ℝ r (φ.inChartAt x) (range I) (extChartAt I x x)) :
    IsSmoothForm I r φ := by
  rw [isSmoothForm_def]
  exact fun x ↦ contMDiffAt_form_of_contDiffWithinAt_inChartAt_self (hφ x)

/-- The `0`-form of a function is a `C^n` section at `x` exactly when the function is `C^n` at
`x`. -/
@[simp]
theorem contMDiffAt_ofFunction_iff [IsManifold I 1 M] {n : WithTop ℕ∞} {f : M → F} {x : M} :
    ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 0]→L[ℝ] F)) n
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 0]→L[ℝ] F) y (RoughForm.ofFunction I f y)) x ↔
      ContMDiffAt I 𝓘(ℝ, F) n f x := by
  have key : ContDiffWithinAt ℝ n ((RoughForm.ofFunction I f).inChartAt x) (range I)
      (extChartAt I x x) ↔ ContMDiffAt I 𝓘(ℝ, F) n f x := by
    rw [RoughForm.inChartAt_ofFunction, contMDiffAt_iff_source,
      contMDiffWithinAt_iff_contDiffWithinAt]
    exact (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E F (Fin 0)).toContinuousLinearEquiv
      |>.comp_contDiffWithinAt_iff
  refine ⟨fun h ↦ key.1 ?_, fun h ↦ contMDiffAt_form_of_contDiffWithinAt_inChartAt_self
    (key.2 h)⟩
  exact (RoughForm.ofFunction I f).contDiffWithinAt_range_inChartAt_of_contMDiffAt h

/-- The `0`-form of a function is a `C^n` form exactly when the function is `C^n`. -/
@[simp]
theorem isSmoothForm_ofFunction_iff [IsManifold I 1 M] {n : WithTop ℕ∞} {f : M → F} :
    IsSmoothForm I n (RoughForm.ofFunction I f) ↔ ContMDiff I 𝓘(ℝ, F) n f :=
  (isSmoothForm_def n _).trans (forall_congr' fun _ ↦ contMDiffAt_ofFunction_iff)

/-- The `0`-form of a function differentiable at a point is a section differentiable there. -/
theorem mdifferentiableAt_ofFunction [IsManifold I 1 M] {f : M → F} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f x) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 0]→L[ℝ] F))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 0]→L[ℝ] F) y (RoughForm.ofFunction I f y)) x := by
  rw [mdifferentiableAt_section_iff]
  -- Alternating maps of degree zero ignore the change of tangent coordinates.
  have heq : (fun y ↦ (trivializationAt (E [⋀^Fin 0]→L[ℝ] F)
      (fun y ↦ TangentSpace I y [⋀^Fin 0]→L[ℝ] F) x ⟨y, RoughForm.ofFunction I f y⟩).2) =
      fun y ↦ ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E F (Fin 0) (f y) := by
    funext y
    ext v
    simp [FiberBundle.trivializationAt_continuousAlternatingMap_apply,
      ContinuousAlternatingMap.inCoordinates]
  rw [heq]
  exact ((ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E F (Fin 0)).toContinuousLinearEquiv
    : F →L[ℝ] E [⋀^Fin 0]→L[ℝ] F).mdifferentiableAt.comp x hf

/-- **Local primitives glue to a global one.** If near every point `x` the function `f` differs by
a constant from a function `g` which is `C^r` at `x` with `d g = φ` at `x`, then the
`0`-form of `f` is a `C^r` primitive of `φ`. -/
theorem isSmoothForm_ofFunction_and_mextDeriv_eq_of_forall_eventuallyEq_add_const
    [IsManifold I 1 M] {r : WithTop ℕ∞} {φ : RoughForm I M F 1} {f : M → F}
    (hloc : ∀ x, ∃ g : M → F, ∃ c : F, ContMDiffAt I 𝓘(ℝ, F) r g x ∧
      (∀ᶠ y in 𝓝 x, f y = g y + c) ∧ mextDeriv (RoughForm.ofFunction I g) x = φ x) :
    IsSmoothForm I r (RoughForm.ofFunction I f) ∧ mextDeriv (RoughForm.ofFunction I f) = φ := by
  refine ⟨isSmoothForm_ofFunction_iff.mpr fun x ↦ ?_, funext fun x ↦ ?_⟩
  · obtain ⟨g, c, hg, hfg, -⟩ := hloc x
    exact (hg.add contMDiffAt_const).congr_of_eventuallyEq hfg
  · obtain ⟨g, c, -, hfg, hdg⟩ := hloc x
    rw [← hdg]
    exact mextDeriv_ofFunction_eq_of_eventuallyEq_add_const hfg

end Regularity

/-- Every zero-dimensional form is smooth: its coordinate functions have singleton domain. -/
theorem isSmoothForm_zeroDim {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Subsingleton E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {n : WithTop ℕ∞}
    (φ : RoughForm I M F k) :
    IsSmoothForm I n φ := by
  refine IsSmoothForm.of_contDiffWithinAt_inChartAt_self fun x ↦ ?_
  have he : φ.inChartAt x = fun _ ↦ φ.inChartAt x 0 :=
    funext fun y ↦ congrArg (φ.inChartAt x) (Subsingleton.elim y 0)
  rw [he]
  exact contDiffWithinAt_const

/-- Over the model space `𝓘(ℝ, E)`, a form is a `C^n` section exactly when it is a `C^n`
function into the space of alternating maps. -/
@[simp] theorem isSmoothForm_modelSpace_iff {n : WithTop ℕ∞} {φ : RoughForm 𝓘(ℝ, E) E F k} :
    IsSmoothForm 𝓘(ℝ, E) n φ ↔ ContDiff ℝ (E := E) (F := E [⋀^Fin k]→L[ℝ] F) n φ := by
  have key (x : E) : ContDiffWithinAt ℝ n (φ.inChartAt x) (range 𝓘(ℝ, E))
      (extChartAt 𝓘(ℝ, E) x x) ↔ ContDiffAt ℝ (E := E) (F := E [⋀^Fin k]→L[ℝ] F) n φ x := by
    simp only [RoughForm.inChartAt_modelSpace, modelWithCornersSelf_coe, range_id]
    exact contDiffWithinAt_univ
  exact ⟨fun h ↦ contDiff_iff_contDiffAt.mpr fun x ↦
      (key x).mp (h.contDiffWithinAt_inChartAt_self x),
    fun h ↦ IsSmoothForm.of_contDiffWithinAt_inChartAt_self fun x ↦ (key x).mpr h.contDiffAt⟩

/-- Over the model space `𝓘(ℝ, E)`, a form that is a `C^n` section within `s` at `x` is a `C^n`
function into the space of alternating maps within `s` at `x`. -/
theorem RoughForm.contDiffWithinAt_of_contMDiffWithinAt_modelSpace {n : WithTop ℕ∞}
    {φ : RoughForm 𝓘(ℝ, E) E F k} {s : Set E} {x : E}
    (hφ : ContMDiffWithinAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) n
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (φ y)) s x) :
    ContDiffWithinAt ℝ (E := E) (F := E [⋀^Fin k]→L[ℝ] F) n φ s x := by
  simpa only [RoughForm.inChartAt_modelSpace, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, preimage_id, modelWithCornersSelf_coe, range_id, inter_univ, id_eq]
    using φ.contDiffWithinAt_inChartAt hφ

variable (I) in
/-- The exterior derivative as a real linear map on smooth fixed-coefficient forms. -/
def mextDerivₗ [IsManifold I 2 M] (k : ℕ) :
    SmoothForm I M F k →ₗ[ℝ] SmoothForm I M F (k + 1) where
  toFun φ := ⟨mextDeriv φ.val, mextDeriv_mem_smoothBundleForms φ.property⟩
  map_add' φ ψ := by
    apply Subtype.ext
    funext x
    apply mextDeriv_add
    · exact RoughForm.differentiableWithinAt_range_inChartAt_of_mdifferentiableAt φ.val
        (φ.mdifferentiableAt x)
    · exact RoughForm.differentiableWithinAt_range_inChartAt_of_mdifferentiableAt ψ.val
        (ψ.mdifferentiableAt x)
  map_smul' c φ := Subtype.ext (mextDeriv_smul c φ.val)

variable (I) in
/-- The bundled derivative has the usual rough exterior derivative as its underlying form. -/
@[simp]
theorem mextDerivₗ_apply [IsManifold I 2 M] (k : ℕ) (φ : SmoothForm I M F k) :
    (mextDerivₗ I k φ : RoughForm I M F (k + 1)) = mextDeriv φ.val :=
  (rfl)

/-- The exterior derivative of a smooth form vanishes at the points near which the form vanishes. -/
theorem mextDerivₗ_apply_eq_zero_of_eventually_eq_zero [IsManifold I 2 M] {k : ℕ}
    {φ : SmoothForm I M F k} {x : M} (h : ∀ᶠ y in 𝓝 x, φ.val y = 0) :
    (mextDerivₗ I k φ).val x = 0 := by
  rw [mextDerivₗ_apply, mextDeriv_congr_of_eventuallyEq (η := 0) h]
  simp

/-- On a manifold of finite dimension at most `k`, every smooth `k`-form is closed: it lies in the
kernel of the exterior derivative. -/
theorem mem_ker_mextDerivₗ_of_finrank_le [IsManifold I 2 M] [FiniteDimensional ℝ E]
    (h : Module.finrank ℝ E ≤ k) (φ : SmoothForm I M F k) : φ ∈ LinearMap.ker (mextDerivₗ I k) :=
  LinearMap.mem_ker.2 (Subtype.ext ((mextDerivₗ_apply I k φ).trans
    (mextDeriv_eq_zero_of_finrank_le h φ.val)))

/-- The exterior derivative of a smooth function, regarded as a `0`-form, evaluated on a tangent
vector, is the derivative of the function applied to that vector. -/
theorem mextDerivₗ_zero_apply [IsManifold I 2 M] (f : SmoothForm I M F 0) (x : M)
    (v : TangentSpace I x) :
    (mextDerivₗ I 0 f).val x ![v] = mvfderiv I (fun y ↦ f.val y 0) x v := by
  calc (mextDerivₗ I 0 f).val x ![v]
      = mextDeriv (RoughForm.ofFunction I fun y ↦ f.val y 0) x ![v] := by
        rw [mextDerivₗ_apply, ← RoughForm.eq_ofFunction]
    _ = mvfderiv I (fun y ↦ f.val y 0) x v := by
        rw [mextDeriv_ofFunction, ContinuousAlternatingMap.ofSubsingleton_apply_apply,
          Matrix.cons_val_zero]

namespace SmoothForm

/-- The `0`-form of a smooth function, as a smooth form. -/
def ofFunction [IsManifold I 1 M] (f : C^∞⟮I, M; 𝓘(ℝ, F), F⟯) : SmoothForm I M F 0 :=
  ⟨RoughForm.ofFunction I f, (isSmoothForm_ofFunction_iff.mpr f.contMDiff).mem_smoothBundleForms⟩

/-- The rough form underlying the smooth `0`-form of a function is its rough `0`-form. -/
@[simp]
theorem coe_ofFunction [IsManifold I 1 M] (f : C^∞⟮I, M; 𝓘(ℝ, F), F⟯) :
    (ofFunction f : RoughForm I M F 0) = RoughForm.ofFunction I f :=
  (rfl)

@[simp]
theorem ofFunction_add [IsManifold I 1 M] (f g : C^∞⟮I, M; 𝓘(ℝ, F), F⟯) :
    ofFunction (f + g) = ofFunction f + ofFunction g := by
  ext x v
  simp [RoughForm.ofFunction_apply]

@[simp]
theorem ofFunction_smul [IsManifold I 1 M] (c : ℝ) (f : C^∞⟮I, M; 𝓘(ℝ, F), F⟯) :
    ofFunction (c • f) = c • ofFunction f := by
  ext x v
  simp [RoughForm.ofFunction_apply]

/-- Evaluating the smooth `0`-form of a function on the empty tuple of tangent vectors recovers the
function. -/
theorem ofFunction_apply_zero [IsManifold I 1 M] (f : C^∞⟮I, M; 𝓘(ℝ, F), F⟯) :
    (fun y ↦ (ofFunction f).val y 0) = f :=
  funext fun y ↦ by rw [coe_ofFunction, RoughForm.ofFunction_apply]

/-- The `0`-form of a sum of smooth functions is the sum of their `0`-forms. -/
@[simp]
theorem ofFunction_add [IsManifold I 1 M] (f g : C^∞⟮I, M; 𝓘(ℝ, F), F⟯) :
    ofFunction (f + g) = ofFunction f + ofFunction g :=
  Subtype.ext <| by
    rw [Submodule.coe_add, coe_ofFunction, coe_ofFunction, coe_ofFunction, ContMDiffMap.coe_add,
      RoughForm.ofFunction_add]

/-- The `0`-form of a real multiple of a smooth function is that multiple of its `0`-form. -/
@[simp]
theorem ofFunction_smul [IsManifold I 1 M] (c : ℝ) (f : C^∞⟮I, M; 𝓘(ℝ, F), F⟯) :
    ofFunction (c • f) = c • ofFunction f :=
  Subtype.ext <| by
    rw [Submodule.coe_smul, coe_ofFunction, coe_ofFunction, ContMDiffMap.coe_smul,
      RoughForm.ofFunction_smul]

/-- The function underlying a smooth `0`-form is smooth. -/
theorem contMDiff_apply_zero [IsManifold I 1 M] (f : SmoothForm I M F 0) :
    ContMDiff I 𝓘(ℝ, F) ∞ fun y ↦ f.val y 0 := by
  rw [← isSmoothForm_ofFunction_iff, ← RoughForm.eq_ofFunction]
  exact f.isSmoothForm

/-- Every smooth `0`-form is the `0`-form of its underlying smooth function. -/
theorem eq_ofFunction [IsManifold I 1 M] (f : SmoothForm I M F 0) :
    f = ofFunction (show C^∞⟮I, M; 𝓘(ℝ, F), F⟯ from ⟨_, f.contMDiff_apply_zero⟩) :=
  Subtype.ext <| funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ by
    rw [coe_ofFunction, RoughForm.ofFunction_apply, Subsingleton.elim v 0, ContMDiffMap.coeFn_mk]

/-- The smooth `0`-form of a real function `u` is `u` times the constant `0`-form `1`. -/
theorem ofFunction_eq_funSMulₗ_one [IsManifold I 1 M] (u : C^∞⟮I, M; ℝ⟯) :
    ofFunction u = funSMulₗ u (ofFunction (ContMDiffMap.const 1)) := by
  apply Subtype.ext
  funext x
  ext v
  simp [RoughForm.ofFunction_apply, ContMDiffMap.const_apply]

/-- A constant smooth form on a normed space has `C^n` regularity for every
`n : WithTop ℕ∞`, including `ω`. -/
theorem isSmoothForm_const {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    (A : V [⋀^Fin k]→L[ℝ] F) (n : WithTop ℕ∞) :
    IsSmoothForm 𝓘(ℝ, V) n (const A).val := by
  have hconst : (const A).val = fun _ : V ↦ A := by
    ext z v
    rw [const_apply]
    -- `TangentSpace 𝓘(ℝ, V) z` is definitionally `V`, on which
    -- `NormedSpace.fromTangentSpace z` is the identity.
    rfl
  rw [hconst]
  exact isSmoothForm_modelSpace_iff.2 contDiff_const

/-- The exterior derivative of a smooth form is a smooth section. -/
theorem contMDiff_mextDeriv [IsManifold I 2 M] (φ : SmoothForm I M F k) :
    ContMDiff I (I.prod 𝓘(ℝ, E [⋀^Fin (k + 1)]→L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (E [⋀^Fin (k + 1)]→L[ℝ] F) x (mextDeriv φ.val x)) :=
  (mextDerivₗ I k φ).contMDiff

/-- The exterior derivative commutes with transport across an equality of degrees. -/
theorem mextDerivₗ_cast [IsManifold I 2 M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n m : ℕ} (h : n = m) (α : SmoothForm I M F n) :
    mextDerivₗ I m
        (LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M F q) h α) =
      LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M F q)
        (congrArg (fun q : ℕ ↦ q + 1) h) (mextDerivₗ I n α) := by
  cases h
  simp

/-- The exterior derivative of a difference of forms at `x` is the difference of their exterior
derivatives at `x`. (Not a simp lemma: `simp` proves it through `map_sub`.) -/
theorem mextDerivₗ_sub_apply [IsManifold I 2 M] (φ ψ : SmoothForm I M F k) (x : M) :
    (mextDerivₗ I k (φ - ψ)).val x = (mextDerivₗ I k φ).val x - (mextDerivₗ I k ψ).val x := by
  rw [map_sub, AddSubgroupClass.coe_sub, Pi.sub_apply]

/-- The exterior derivative of a one-form, evaluated on two tangent vectors, is the bilinear form
of the two-form `dα`. -/
theorem mextDeriv_eq_bilinFormAt [IsManifold I 2 M] (α : SmoothForm I M ℝ 1) (x : M)
    (v w : TangentSpace I x) :
    mextDeriv α.val x ![v, w] = (mextDerivₗ I 1 α).bilinFormAt x v w := by
  rw [bilinFormAt_apply, SmoothBundleForm.eval₂_apply, mextDerivₗ_apply]

/-- A tangent vector lies in the kernel of the bilinear form of `dα` exactly when `dα` vanishes on
every pair with that vector as its first argument. -/
theorem mem_ker_bilinFormAt_mextDerivₗ_iff [IsManifold I 2 M] {α : SmoothForm I M ℝ 1} {x : M}
    {v : TangentSpace I x} :
    v ∈ LinearMap.ker ((mextDerivₗ I 1 α).bilinFormAt x) ↔ ∀ w, mextDeriv α.val x ![v, w] = 0 := by
  rw [mem_ker_bilinFormAt_iff, mextDerivₗ_apply]

/-- A smooth form on a finite-dimensional space vanishing outside a ball is bounded. -/
theorem exists_forall_norm_le [FiniteDimensional ℝ E] (ζ : SmoothForm 𝓘(ℝ, E) E F k) {ρ : ℝ}
    (hζ : ∀ z, ρ < ‖z‖ → ζ.val z = 0) :
    ∃ D : ℝ, ∀ z, ‖(show E [⋀^Fin k]→L[ℝ] F from ζ.val z)‖ ≤ D := by
  have hc : ContDiff ℝ (E := E) (F := E [⋀^Fin k]→L[ℝ] F) ∞ ζ.val :=
    isSmoothForm_modelSpace_iff.1 ζ.isSmoothForm
  exact (HasCompactSupport.intro (isCompact_closedBall (0 : E) ρ) fun z hz ↦
    hζ z (by simpa using hz)).exists_bound_of_continuous hc.continuous

end SmoothForm

/-- A coordinate form supported compactly inside the chart extends with the same regularity
within the model range. Regularity outside the model range is unnecessary. -/
theorem RoughForm.contDiffOn_indicator_inChartAt {r : WithTop ℕ∞}
    (φ : RoughForm I M F k) (α : M)
    (hφ : ∀ z ∈ (extChartAt I α).target,
      ContDiffWithinAt ℝ r (φ.inChartAt α) (range I) z)
    (hc : IsCompact (_root_.tsupport (α := E [⋀^Fin _]→L[ℝ] F) φ)) (hs :
    (_root_.tsupport (α := E [⋀^Fin _]→L[ℝ] F) φ) ⊆ (extChartAt I α).source) :
    ContDiffOn ℝ r ((extChartAt I α).target.indicator (φ.inChartAt α)) (range I) := by
  classical
  intro z _
  by_cases ht : z ∈ (extChartAt I α).target
  · exact (hφ z ht).congr_of_eventuallyEq (φ.indicator_inChartAt_eventuallyEq α ht)
      (indicator_of_mem ht _)
  · have hn : z ∉ _root_.tsupport ((extChartAt I α).target.indicator (φ.inChartAt α)) :=
      φ.notMem_tsupport_indicator_inChartAt α hc hs ht
    have he : (extChartAt I α).target.indicator (φ.inChartAt α) =ᶠ[𝓝 z] 0 := by
      filter_upwards [(_root_.isClosed_tsupport _).isOpen_compl.mem_nhds hn] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    exact (contDiffAt_const.congr_of_eventuallyEq he).contDiffWithinAt

/-- For a form supported inside one chart, exterior differentiation of its zero extension
is the zero extension of its actual manifold exterior derivative, throughout the model range. -/
theorem IsSmoothForm.extDerivWithin_indicator_inChartAt [IsManifold I 2 M]
    {φ : RoughForm I M F k} (hφ : IsSmoothForm I 1 φ) (α : M)
    (hc : IsCompact (_root_.tsupport (α := E [⋀^Fin _]→L[ℝ] F) φ)) (hs :
    (_root_.tsupport (α := E [⋀^Fin _]→L[ℝ] F) φ) ⊆ (extChartAt I α).source) :
    EqOn (extDerivWithin ((extChartAt I α).target.indicator (φ.inChartAt α)) (range I))
      ((extChartAt I α).target.indicator ((TauCeti.mextDeriv φ).inChartAt α)) (range I) := by
  classical
  intro z hz
  by_cases ht : z ∈ (extChartAt I α).target
  · rw [indicator_of_mem ht, hφ.inChartAt_mextDeriv_eq α ht, extDerivWithin,
      extDerivWithin]
    exact congrArg ContinuousAlternatingMap.alternatizeUncurryFin
      ((φ.indicator_inChartAt_eventuallyEq α ht).fderivWithin_eq (indicator_of_mem ht _))
  · rw [indicator_of_notMem ht]
    have hn : z ∉ _root_.tsupport ((extChartAt I α).target.indicator (φ.inChartAt α)) :=
      φ.notMem_tsupport_indicator_inChartAt α hc hs ht
    rw [extDerivWithin,
      (HasFDerivWithinAt.of_notMem_tsupport ℝ (s := range I) hn).fderivWithin
        (I.uniqueDiffOn z hz)]
    exact map_zero _

/-- On a boundaryless model, the exterior derivative of the coordinate expression, extended by zero,
of a form supported inside one chart is the coordinate expression, extended by zero, of its exterior
derivative. This is `IsSmoothForm.extDerivWithin_indicator_inChartAt` without the model range. -/
theorem IsSmoothForm.extDeriv_indicator_inChartAt [I.Boundaryless] [IsManifold I 2 M]
    {φ : RoughForm I M F k} (hφ : IsSmoothForm I 1 φ) (α : M)
    (hc : IsCompact (_root_.tsupport (α := E [⋀^Fin _]→L[ℝ] F) φ)) (hs :
    (_root_.tsupport (α := E [⋀^Fin _]→L[ℝ] F) φ) ⊆ (extChartAt I α).source) :
    extDeriv ((extChartAt I α).target.indicator (φ.inChartAt α)) =
      (extChartAt I α).target.indicator ((TauCeti.mextDeriv φ).inChartAt α) := by
  funext z
  simpa only [I.range_eq_univ, extDerivWithin_univ] using
    hφ.extDerivWithin_indicator_inChartAt α hc hs (I.range_eq_univ ▸ mem_univ z)

/-- A compact chart-supported `C¹` form whose support avoids the boundary has a globally `C¹`
coordinate extension by zero. No integration or finite-dimensional hypothesis is required. -/
theorem IsSmoothForm.contDiff_indicator_inChartAt [IsManifold I 2 M]
    {φ : RoughForm I M F k} (hφ : IsSmoothForm I 1 φ) (α : M)
    (hc : IsCompact (_root_.tsupport (α := E [⋀^Fin _]→L[ℝ] F) φ)) (hs :
    (_root_.tsupport (α := E [⋀^Fin _]→L[ℝ] F) φ) ⊆ (extChartAt I α).source)
    (hd : Disjoint (_root_.tsupport (α := E [⋀^Fin _]→L[ℝ] F) φ) (I.boundary M)) :
    ContDiff ℝ 1 ((extChartAt I α).target.indicator (φ.inChartAt α)) := by
  classical
  apply contDiff_iff_contDiffAt.mpr
  intro y
  by_cases hy : y ∈ _root_.tsupport ((extChartAt I α).target.indicator (φ.inChartAt α))
  · have ht := mem_interior_iff_mem_nhds.mp
      (φ.tsupport_indicator_inChartAt_subset_interior α hc hs hd hy)
    have hr : range I ∈ 𝓝 y := mem_of_superset ht (extChartAt_target_subset_range α)
    have he : (extChartAt I α).target.indicator (φ.inChartAt α) =ᶠ[𝓝 y] φ.inChartAt α := by
      filter_upwards [ht] with z hz
      exact indicator_of_mem hz _
    have hy := (hφ.contDiffWithinAt_inChartAt α (mem_of_mem_nhds ht)).contDiffAt hr
    exact hy.congr_of_eventuallyEq he
  · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hy)

end TauCeti
