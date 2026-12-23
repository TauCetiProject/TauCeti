/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Evaluation on a tensor product and split exact sequences

For modules `M` and `N` over a commutative semiring `R`, the evaluation `M ⊗ Hom(M, N) → N` is the
linear map `m ⊗ ℓ ↦ ℓ m`. This file shows that the evaluation is additive in a split exact sequence
`A → B → C`: the evaluation of `B` is the sum of the evaluations of `A` and `C` at compatible
elements.

## Main statements

* `TensorProduct.uncurry_flip_add_uncurry_flip`: the additivity of the evaluation.
-/

public section

namespace TensorProduct

variable {R A B C N : Type*} [CommSemiring R] [AddCommMonoid A] [AddCommMonoid B]
  [AddCommMonoid C] [AddCommMonoid N] [Module R A] [Module R B] [Module R C] [Module R N]

/-- Let `f : A → B` and `g : B → C` be linear maps with a retraction `r` of `f` and a section `s` of
`g` such that `f r + s g = 1`. If `u` in `B ⊗ Hom(B, N)`, `v` in `A ⊗ Hom(A, N)` and `w` in
`C ⊗ Hom(C, N)` are compatible in `B ⊗ Hom(A, N)` and in `C ⊗ Hom(B, N)`, then the evaluation of `u`
is the sum of those of `w` and `v`. -/
theorem uncurry_flip_add_uncurry_flip {f : A →ₗ[R] B} {g : B →ₗ[R] C} {r : B →ₗ[R] A}
    {s : C →ₗ[R] B} (hrf : Function.LeftInverse r f) (hgs : Function.RightInverse s g)
    (hrs : ∀ b, f (r b) + s (g b) = b) {u : TensorProduct R B (B →ₗ[R] N)}
    {v : TensorProduct R A (A →ₗ[R] N)} {w : TensorProduct R C (C →ₗ[R] N)}
    (hv : f.rTensor (A →ₗ[R] N) v = (LinearMap.lcomp R N f).lTensor B u)
    (hw : (LinearMap.lcomp R N g).lTensor C w = g.rTensor (B →ₗ[R] N) u) :
    uncurry (.id R) C (C →ₗ[R] N) N LinearMap.id.flip w +
        uncurry (.id R) A (A →ₗ[R] N) N LinearMap.id.flip v =
      uncurry (.id R) B (B →ₗ[R] N) N LinearMap.id.flip u := by
  have key : uncurry (.id R) C (C →ₗ[R] N) N LinearMap.id.flip ∘ₗ
          (LinearMap.lcomp R N s).lTensor C ∘ₗ g.rTensor (B →ₗ[R] N) +
        uncurry (.id R) A (A →ₗ[R] N) N LinearMap.id.flip ∘ₗ
          r.rTensor (A →ₗ[R] N) ∘ₗ (LinearMap.lcomp R N f).lTensor B =
      uncurry (.id R) B (B →ₗ[R] N) N LinearMap.id.flip :=
    ext' fun b ℓ ↦ by
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.rTensor_tmul,
        LinearMap.lTensor_tmul, uncurry_apply, LinearMap.flip_apply, LinearMap.id_apply,
        LinearMap.lcomp_apply]
      rw [← map_add, add_comm, hrs]
  have h₁ : r.rTensor (A →ₗ[R] N) (f.rTensor (A →ₗ[R] N) v) = v := by
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp,
      show r ∘ₗ f = LinearMap.id from LinearMap.ext hrf, LinearMap.rTensor_id, LinearMap.id_apply]
  have h₂ : (LinearMap.lcomp R N s).lTensor C ((LinearMap.lcomp R N g).lTensor C w) = w := by
    have h : LinearMap.lcomp R N s ∘ₗ LinearMap.lcomp R N g = LinearMap.id :=
      LinearMap.ext fun ℓ ↦ LinearMap.ext fun c ↦ congrArg ℓ (hgs c)
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, h, LinearMap.lTensor_id,
      LinearMap.id_apply]
  rw [← key, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, ← hv, ← hw, h₁, h₂]

end TensorProduct
