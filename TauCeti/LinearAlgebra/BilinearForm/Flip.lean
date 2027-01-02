/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
import TauCeti.LinearAlgebra.BilinearForm.Basic
import TauCeti.LinearAlgebra.SesquilinearForm.Basic

/-!
# Flips of bilinear forms

Over any commutative ring, subtracting the flipped alternating form doubles its values. The
flip of a symmetric or alternating form is a multiple of the form, by `1` or `-1`. Conversely, a
form whose flip is `(-1)^n` times the form is symmetric if `n` is even and, when `2` is regular in
the ring, alternating if `n` is odd. If `2` is regular and the form is nonzero, both implications
are equivalences. The flip of a bilinear form transported along a linear equivalence is the
transported flip, and its right map `w ↦ B(-, w)` stays surjective.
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

section Sign

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {B : LinearMap.BilinForm R M}
  {n : ℕ}

/-- A bilinear form whose flip is an even power of `-1` times the form is symmetric. -/
theorem isSymm_of_even_of_flip_eq_neg_one_pow_smul (hn : Even n) (h : B.flip = (-1 : R) ^ n • B) :
    B.IsSymm :=
  isSymm_iff_flip.mpr <| h.trans (by rw [hn.neg_one_pow, one_smul])

/-- If `2` is regular, a bilinear form whose flip is an odd power of `-1` times the form is
alternating. -/
theorem isAlt_of_odd_of_flip_eq_neg_one_pow_smul (h2 : IsLeftRegular (2 : R))
    (hn : Odd n) (h : B.flip = (-1 : R) ^ n • B) : B.IsAlt :=
  LinearMap.IsAlt.of_neg_eq_flip (fun a b hab ↦ h2 (by simpa [nsmul_eq_mul] using hab)) fun x y ↦ by
    simpa [hn.neg_one_pow] using (LinearMap.congr_fun₂ h x y).symm

/-- If `2` is regular, a nonzero bilinear form whose flip is `(-1)^n` times the form is symmetric
exactly when `n` is even. -/
theorem isSymm_iff_even_of_flip_eq_neg_one_pow_smul (h2 : IsLeftRegular (2 : R)) (hB : B ≠ 0)
    (h : B.flip = (-1 : R) ^ n • B) : B.IsSymm ↔ Even n :=
  ⟨fun hs ↦ Nat.not_odd_iff_even.mp fun hodd ↦ hB <|
    TauCeti.BilinForm.eq_zero_of_isSymm_of_isAlt h2 hs
      (isAlt_of_odd_of_flip_eq_neg_one_pow_smul h2 hodd h),
    fun hn ↦ isSymm_of_even_of_flip_eq_neg_one_pow_smul hn h⟩

/-- If `2` is regular, a nonzero bilinear form whose flip is `(-1)^n` times the form is alternating
exactly when `n` is odd. -/
theorem isAlt_iff_odd_of_flip_eq_neg_one_pow_smul (h2 : IsLeftRegular (2 : R)) (hB : B ≠ 0)
    (h : B.flip = (-1 : R) ^ n • B) : B.IsAlt ↔ Odd n :=
  ⟨fun ha ↦ Nat.not_even_iff_odd.mp fun hn ↦ hB <|
    TauCeti.BilinForm.eq_zero_of_isSymm_of_isAlt h2
      (isSymm_of_even_of_flip_eq_neg_one_pow_smul hn h) ha,
    fun hn ↦ isAlt_of_odd_of_flip_eq_neg_one_pow_smul h2 hn h⟩

end Sign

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
