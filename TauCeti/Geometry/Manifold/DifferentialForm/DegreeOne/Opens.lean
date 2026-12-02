/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
public import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Opens
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Real one-forms on open subsets agree locally with global one-forms

Let `V` be an open subset of a Hausdorff manifold `M` modelled on a finite-dimensional space. A
smooth real one-form `a` on `V` agrees near any point `x` of `V` with the restriction to `V` of a
smooth one-form `a'` on `M` (`TauCeti.SmoothForm.exists_eventually_mpullback_subtype_val_eq`):
read through the inclusion `T*V → T*M` of cotangent bundles
(`TauCeti.CotangentBundle.openInclusion`), the covector field of `a` is a smooth section of `T*M`
over `V`, and a bump function supported in `V` and equal to one near `x` extends it to a global
section. Since the exterior derivative is
local and commutes with restriction, `da'` then agrees with `da` near `x` as well
(`TauCeti.SmoothForm.eventually_mextDerivₗ_eq_of_eventually_mpullback_subtype_val_eq`).

This lets a construction carried out on an open submanifold, where it produces one-forms on `V`,
supply one-forms on `M` near each point, as statements about germs of forms on `M` require.

## Main results

* `TauCeti.SmoothForm.degreeOneEquiv_mpullback_subtype_val_apply`: restriction to `V` does not
  change the covectors of a one-form.
* `TauCeti.SmoothForm.exists_eventually_mpullback_subtype_val_eq`: a smooth one-form on `V` is near
  every point of `V` the restriction of a smooth one-form on `M`.
* `TauCeti.SmoothForm.eventually_mextDerivₗ_eq_of_eventually_mpullback_subtype_val_eq`: then the
  exterior derivatives agree near that point too.
-/

public section

noncomputable section

open Bundle Filter TopologicalSpace
open scoped ContDiff Manifold Topology

namespace TauCeti.SmoothForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Restricting a smooth one-form to an open subset does not change its covectors. -/
@[simp]
theorem degreeOneEquiv_mpullback_subtype_val_apply {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (V : Opens M) (a : SmoothForm I M F 1) (x : V) :
    degreeOneEquiv (mpullback (Subtype.val : V → M) contMDiff_subtypeVal a) x =
      degreeOneEquiv a x := by
  ext v
  exact (degreeOneEquiv_apply_apply _ x v).trans ((congrArg (· fun _ ↦ v)
    (coe_mpullback_subtype_val_apply a x)).trans (degreeOneEquiv_apply_apply a x v).symm)

/-- **A one-form on an open subset is locally a global one-form.** A smooth real one-form `a` on an
open subset `V` of `M` agrees near any point `x` of `V` with the restriction to `V` of a smooth
one-form on `M`. -/
theorem exists_eventually_mpullback_subtype_val_eq [FiniteDimensional ℝ E] [T2Space M]
    (V : Opens M)
    (a : SmoothForm I V ℝ 1) (x : V) :
    ∃ a' : SmoothForm I M ℝ 1, ∀ᶠ y in 𝓝 x,
      (mpullback (Subtype.val : V → M) contMDiff_subtypeVal a').val y = a.val y := by
  classical
  -- The covector field of `a`, read on `M` and extended by zero outside `V`.
  let c : (y : M) → TangentSpace I y →L[ℝ] ℝ := fun y ↦
    if hy : y ∈ V then degreeOneEquiv a ⟨y, hy⟩ else 0
  -- It is smooth on `V`: on `V` it is the covector field of `a` followed by `T*V → T*M`.
  have hc : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) y (c y)) V := by
    intro y hy
    have hf := (CotangentBundle.contMDiffAt_openInclusion_iff V
      (fun z : V ↦ (TotalSpace.mk' (E →L[ℝ] ℝ) z (degreeOneEquiv a z) : CotangentBundle I V))
      ⟨y, hy⟩).2 ((degreeOneEquiv a).contMDiff ⟨y, hy⟩)
    have heq : (CotangentBundle.openInclusion V ∘ fun z : V ↦
        (TotalSpace.mk' (E →L[ℝ] ℝ) z (degreeOneEquiv a z) : CotangentBundle I V)) =
        fun z : V ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (z : M) (c z) := by
      funext z
      have hcz : c z = degreeOneEquiv a z := dite_eq_left z.property
      rw [Function.comp_apply, CotangentBundle.openInclusion_def, hcz]
      -- The tangent spaces of `V` and of `M` at `z` are both the model space `E`.
      exact CotangentBundle.ext rfl fun v ↦ by
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          Manifold.tangentSpaceOpenEquiv_symm_apply]
        rfl
    rw [heq] at hf
    exact ((contMDiffAt_subtype_iff
      (f := fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) y (c y)) (x := ⟨y, hy⟩)).1 hf).contMDiffWithinAt
  -- A global smooth section agreeing with it near `x`.
  obtain ⟨t, ht, -, -⟩ := ContMDiffSection.exists_eventuallyEq_isCompact_tsupport_subset
    isCompact_singleton (by rw [nhdsSet_singleton]; exact V.isOpen.mem_nhds x.property) hc
  rw [nhdsSet_singleton] at ht
  obtain ⟨a', rfl⟩ := degreeOneEquiv.surjective t
  refine ⟨a', ((continuous_subtypeVal.tendsto x).eventually ht).mono fun y hy ↦ ?_⟩
  rw [coe_mpullback_subtype_val_apply]
  ext v
  -- A one-form is evaluated through its covector field.
  have hv : v = fun _ ↦ v 0 := funext fun i ↦ congrArg v (Subsingleton.elim i 0)
  have hcy : c y = degreeOneEquiv a y := dite_eq_left y.property
  rw [hv, ← degreeOneEquiv_apply_apply, hy, hcy]
  exact degreeOneEquiv_apply_apply a y (v 0)

/-- **Locally agreeing one-forms have locally agreeing exterior derivatives.** If the restriction
to an open subset `V` of a smooth one-form `a'` on `M` agrees near `x ∈ V` with a smooth one-form
`a` on `V`, then `da'` agrees with `da` near `x`. -/
theorem eventually_mextDerivₗ_eq_of_eventually_mpullback_subtype_val_eq {V : Opens M}
    {a : SmoothForm I V ℝ 1} {a' : SmoothForm I M ℝ 1} {x : V}
    (h : ∀ᶠ y in 𝓝 x,
      (mpullback (Subtype.val : V → M) contMDiff_subtypeVal a').val y = a.val y) :
    ∀ᶠ y : V in 𝓝 x, (mextDerivₗ I 1 a').val (y : M) = (mextDerivₗ I 1 a).val y := by
  refine (eventually_eventually_nhds.2 h).mono fun y hy ↦ ?_
  rw [← coe_mpullback_subtype_val_apply, ← mextDerivₗ_mpullback, mextDerivₗ_apply,
    mextDerivₗ_apply]
  exact mextDeriv_congr_of_eventuallyEq hy

end TauCeti.SmoothForm
