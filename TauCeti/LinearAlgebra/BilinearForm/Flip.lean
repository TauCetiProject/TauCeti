/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# Flips of bilinear forms

Over any commutative ring, subtracting the flipped alternating form doubles its values. The
flip of a symmetric or alternating form is a multiple of the form, by `1` or `-1`. The flip of a
bilinear form transported along a linear equivalence is the transported flip, and its
right map `w ↦ B(-, w)` stays surjective.
-/

public section

namespace LinearMap.BilinForm.IsAlt

/-- The skew part of an alternating bilinear form over a commutative ring is twice that form. -/
theorem sub_flip_apply_eq_two_mul {S M : Type*} [CommRing S] [AddCommGroup M] [Module S M]
    {Λ : LinearMap.BilinForm S M} (hΛ : Λ.IsAlt) (a b : M) :
    (Λ - Λ.flip) a b = 2 * Λ a b := by
  have hf : (Λ.flip a) b = Λ b a := LinearMap.flip_apply Λ b a
  simp only [LinearMap.sub_apply]
  rw [hf, ← hΛ.neg_eq a b, sub_neg_eq_add, two_mul]

end LinearMap.BilinForm.IsAlt

namespace LinearMap.BilinForm

/-- A symmetric or alternating form satisfies `B y x = ε * B x y` for a scalar `ε`, namely `1` or
`-1`. -/
theorem exists_forall_apply_swap_eq_mul {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {B : LinearMap.BilinForm R M} (hB : B.IsSymm ∨ B.IsAlt) :
    ∃ ε : R, (ε = 1 ∨ ε = -1) ∧ ∀ x y, B y x = ε * B x y := by
  rcases hB with hB | hB
  · exact ⟨1, .inl rfl, fun x y ↦ by rw [one_mul, hB.eq]⟩
  · exact ⟨-1, .inr rfl, fun x y ↦ by rw [neg_one_mul, hB.neg_eq]⟩

variable {R M M' : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid M']
  [Module R M']

/-- Transporting a bilinear form along a linear equivalence commutes with flipping it. -/
@[simp]
theorem congr_flip (e : M ≃ₗ[R] M') (B : LinearMap.BilinForm R M) :
    (congr e B).flip = congr e B.flip :=
  LinearMap.ext₂ fun _ _ ↦ by simp [congr_apply]

/-- Transporting a bilinear form along a linear equivalence preserves the surjectivity of its
right map `w ↦ B(-, w)` onto the dual. -/
theorem congr_flip_surjective (e : M ≃ₗ[R] M') {B : LinearMap.BilinForm R M}
    (hB : Function.Surjective B.flip) : Function.Surjective (congr e B).flip := by
  intro φ
  obtain ⟨v, hv⟩ := hB (φ ∘ₗ e.toLinearMap)
  refine ⟨e v, LinearMap.ext fun w ↦ ?_⟩
  simpa using congr($hv (e.symm w))

end LinearMap.BilinForm
