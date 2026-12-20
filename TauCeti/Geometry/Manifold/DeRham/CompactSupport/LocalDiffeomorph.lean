/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.ExtendByZero
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective

/-!
# Compactly supported forms along injective local diffeomorphisms

Let `φ : N → M` be an injective smooth local diffeomorphism into a Hausdorff manifold, for instance
a chart, or an open embedding whose differential is everywhere invertible. Then `φ` is a
diffeomorphism onto its open image (`IsLocalDiffeomorph.diffeomorphOfInjective`), so a compactly
supported smooth form `γ` on `N` can be moved to the image and extended by zero to `M`
(`TauCeti.compactlySupportedForms.exists_mpullback_subtypeVal_eq`). The result is a compactly
supported smooth form `α` on `M`, supported in the image of `φ`, whose pullback along `φ` is `γ`
(`TauCeti.compactlySupportedForms.exists_mpullback_eq_of_isLocalDiffeomorph`).

This is how forms built in a local model, such as a Euclidean space, are transplanted to a manifold
along a chart: integrals of the transplanted forms are computed by pulling them back to the model.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Chapter 17,
  "Cohomology with Compact Support".
-/

public section

noncomputable section

open Set TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti

namespace compactlySupportedForms

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I 1 M]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]

/-- **Transplanting a compactly supported form along an injective local diffeomorphism.** Let
`φ : N → M` be an injective smooth local diffeomorphism into a Hausdorff manifold. Every compactly
supported smooth form `γ` on `N` is the pullback along `φ` of a compactly supported smooth form on
`M` supported in the image of `φ`: the form `γ` moved to the image of `φ` and extended by zero. -/
theorem exists_mpullback_eq_of_isLocalDiffeomorph {φ : N → M}
    (hφ : IsLocalDiffeomorph J I ∞ φ) (hinj : Function.Injective φ) {k : ℕ}
    {γ : SmoothForm J N ℝ k} (hγ : γ ∈ compactlySupportedForms J N k) :
    ∃ α ∈ compactlySupportedForms I M k,
      _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) α.val ⊆ range φ ∧
        SmoothForm.mpullback φ hφ.contMDiff α = γ := by
  rcases isEmpty_or_nonempty N with hN | _
  · -- On an empty manifold every form is zero.
    exact ⟨0, zero_mem _, fun x hx ↦ absurd hx (notMem_tsupport_iff_eventuallyEq.2
      (Filter.Eventually.of_forall fun _ ↦ rfl)), Subtype.ext (funext fun x ↦ isEmptyElim x)⟩
  -- Move `γ` to the image `W` of `φ` along the diffeomorphism `D : N ≃ W`.
  set D := hφ.diffeomorphOfInjective hinj
  have hp : IsProperMap D.symm := D.symm.toHomeomorph.isProperMap
  obtain ⟨α, hα, hαW, hαγ⟩ := exists_mpullback_subtypeVal_eq hφ.image
    (mpullback D.symm D.symm.contMDiff hp k ⟨γ, hγ⟩).property
  refine ⟨α, hα, hαW, ?_⟩
  -- Pull back along `φ = Subtype.val ∘ D`, then undo `D.symm`.
  have hφD : φ = Subtype.val ∘ D := funext fun x ↦ (hφ.coe_diffeomorphOfInjective_apply hinj x).symm
  rw [SmoothForm.mpullback_congr _ (contMDiff_subtypeVal.comp D.contMDiff) hφD,
    ← SmoothForm.mpullback_mpullback D Subtype.val D.contMDiff contMDiff_subtypeVal, hαγ,
    coe_mpullback,
    SmoothForm.mpullback_mpullback D D.symm D.contMDiff D.symm.contMDiff]
  exact (SmoothForm.mpullback_congr _ contMDiff_id D.symm_comp_self γ).trans
    (LinearMap.congr_fun SmoothForm.mpullback_id γ)

end compactlySupportedForms

end TauCeti
