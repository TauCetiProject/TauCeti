/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Positive

/-!
# Restricted roots under Lie algebra isomorphisms

Let `e : L ≃ L'` be an isomorphism of Lie algebras which carries a submodule `𝔞` of `L` onto a
submodule `𝔟` of `L'`, and let `f : 𝔞 ≃ 𝔟` be the restriction of `e`. Then `e` carries the
restricted root space of `μ ∘ f` onto that of `μ`, for every functional `μ` on `𝔟`, so `μ` is a
restricted root of `𝔟` exactly when `μ ∘ f` is a restricted root of `𝔞`. For an automorphism `e`
with `e 𝔞 = 𝔞` this says that `e` permutes the restricted roots of `𝔞`. Over an ordered ring `e`
carries the sum of the root spaces positive at `H₀ ∈ 𝔞` onto the sum of those positive at `f H₀`.

## Main results

* `Submodule.apply_mem_restrictedRootSpace_iff`: `e x ∈ 𝔤_μ` exactly when `x ∈ 𝔤_{μ ∘ f}`.
* `Submodule.comp_mem_restrictedRoots_iff`: `μ ∘ f` is a restricted root exactly when `μ` is.
* `Submodule.apply_mem_positiveRestrictedRootSpace_iff`: `e x` lies in the sum of the root spaces
  positive at `f H₀` exactly when `x` lies in the sum of those positive at `H₀`.
-/

public section

open Module

namespace Submodule

variable {R L L' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [LieRing L'] [LieAlgebra R L']
  {𝔞 : Submodule R L} {𝔟 : Submodule R L'} {e : L ≃ₗ⁅R⁆ L'} {f : 𝔞 ≃ₗ[R] 𝔟} {μ : Dual R 𝔟}

/-- An isomorphism `e` of Lie algebras restricting to `f : 𝔞 ≃ 𝔟` carries exactly the restricted
root space of `μ ∘ f` into the restricted root space of `μ`. -/
theorem apply_mem_restrictedRootSpace_iff (hf : ∀ X, (f X : L') = e X) {x : L} :
    e x ∈ 𝔟.restrictedRootSpace μ ↔ x ∈ 𝔞.restrictedRootSpace (μ ∘ₗ f.toLinearMap) := by
  rw [mem_restrictedRootSpace, mem_restrictedRootSpace, f.surjective.forall]
  refine forall_congr' fun X ↦ ?_
  rw [hf, ← LieEquiv.map_lie, ← map_smul, EmbeddingLike.apply_eq_iff_eq, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap]

/-- **Isomorphisms preserve restricted roots**: for an isomorphism `e` of Lie algebras restricting
to `f : 𝔞 ≃ 𝔟`, the functional `μ ∘ f` is a restricted root of `𝔞` exactly when `μ` is a restricted
root of `𝔟`. -/
theorem comp_mem_restrictedRoots_iff (hf : ∀ X, (f X : L') = e X) :
    μ ∘ₗ f.toLinearMap ∈ 𝔞.restrictedRoots ↔ μ ∈ 𝔟.restrictedRoots := by
  rw [mem_restrictedRoots, mem_restrictedRoots]
  refine and_congr (not_congr ⟨fun h ↦ LinearMap.ext fun X ↦ ?_, fun h ↦ ?_⟩) (not_congr ?_)
  · simpa using LinearMap.congr_fun h (f.symm X)
  · rw [h, LinearMap.zero_comp]
  · rw [Submodule.eq_bot_iff, Submodule.eq_bot_iff, (EquivLike.surjective e).forall]
    refine forall_congr' fun x ↦ ?_
    rw [apply_mem_restrictedRootSpace_iff hf, EmbeddingLike.map_eq_zero_iff]

section Positive

variable {R L L' : Type*} [CommRing R] [Preorder R] [LieRing L] [LieAlgebra R L] [LieRing L']
  [LieAlgebra R L'] {𝔞 : Submodule R L} {𝔟 : Submodule R L'} {e : L ≃ₗ⁅R⁆ L'} {f : 𝔞 ≃ₗ[R] 𝔟}

private theorem apply_mem_positiveRestrictedRootSpace (hf : ∀ X, (f X : L') = e X) {H₀ : 𝔞} {x : L}
    (hx : x ∈ 𝔞.positiveRestrictedRootSpace H₀) :
    e x ∈ 𝔟.positiveRestrictedRootSpace (f H₀) := by
  refine apply_mem_of_mem_positiveRestrictedRootSpace e.toLinearEquiv.toLinearMap
    (fun μ hμ z hz ↦ ?_) hx
  refine restrictedRootSpace_le_positiveRestrictedRootSpace (μ := μ ∘ₗ f.symm.toLinearMap)
    (by simpa using hμ) ((apply_mem_restrictedRootSpace_iff hf).2 ?_)
  rwa [LinearMap.comp_assoc, LinearEquiv.symm_comp, LinearMap.comp_id]

/-- An isomorphism `e` of Lie algebras restricting to `f : 𝔞 ≃ 𝔟` carries exactly the sum of the
restricted root spaces positive at `H₀ : 𝔞` into the sum of those positive at `f H₀`. -/
theorem apply_mem_positiveRestrictedRootSpace_iff (hf : ∀ X, (f X : L') = e X) {H₀ : 𝔞} {x : L} :
    e x ∈ 𝔟.positiveRestrictedRootSpace (f H₀) ↔ x ∈ 𝔞.positiveRestrictedRootSpace H₀ := by
  refine ⟨fun h ↦ ?_, apply_mem_positiveRestrictedRootSpace hf⟩
  have hf' (Y : 𝔟) : (f.symm Y : L) = e.symm Y := by
    rw [← LieEquiv.symm_apply_apply e (f.symm Y : L), ← hf, LinearEquiv.apply_symm_apply]
  simpa using apply_mem_positiveRestrictedRootSpace hf' h

end Positive

end Submodule
