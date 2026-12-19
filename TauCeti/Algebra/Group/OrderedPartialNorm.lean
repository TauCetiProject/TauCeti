/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.End

/-!
# Ordered partial norms

An endomorphism of a monoid defines a partial norm by multiplying successive images in order.

## Main definitions

* `TauCeti.orderedPartialNorm`: the ordered product of successive images.

## Main results

* `TauCeti.orderedPartialNorm_zero`, `TauCeti.orderedPartialNorm_succ`: evaluation.
* `TauCeti.orderedPartialNorm_add`: concatenation of ordered products.
* `TauCeti.orderedPartialNorm_mul_of_pow_eq_one`: periodicity.
* `TauCeti.orderedPartialNorm_twistedConj`: compatibility with twisted conjugation.

## References

* P. Hamacher and E. Viehmann, *Finiteness properties of affine Deligne–Lusztig varieties*,
  Documenta Mathematica 25 (2020), Lemma 5.2.
-/

@[expose] public section

namespace TauCeti

variable {M : Type*} [Monoid M]

/-- The product of the first `n` successive images of `b` under the endomorphism `σ`. -/
def orderedPartialNorm (σ : Monoid.End M) : ℕ → M → M
  | 0, _ => 1
  | n + 1, b => orderedPartialNorm σ n b * (σ ^ n) b

/-- The empty partial norm is one. -/
@[simp] theorem orderedPartialNorm_zero (σ : Monoid.End M) (b : M) :
    orderedPartialNorm σ 0 b = 1 := (rfl)

/-- Append the next image to the ordered partial norm. -/
@[simp] theorem orderedPartialNorm_succ (σ : Monoid.End M) (n : ℕ) (b : M) :
    orderedPartialNorm σ (n + 1) b = orderedPartialNorm σ n b * (σ ^ n) b := (rfl)

/-- Concatenation shifts the second partial norm by the length of the first. -/
theorem orderedPartialNorm_add (σ : Monoid.End M) (m n : ℕ) (b : M) :
    orderedPartialNorm σ (m + n) b =
      orderedPartialNorm σ m b * (σ ^ m) (orderedPartialNorm σ n b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (σ ^ (m + n)) b = (σ ^ m) ((σ ^ n) b) := by
      -- Multiplication of endomorphisms is composition.
      rw [pow_add]; rfl
    simp only [Nat.add_succ, orderedPartialNorm_succ, ih, map_mul, h, mul_assoc]

/-- If the `r`-th power of the endomorphism is the identity, the norm repeats in blocks. -/
theorem orderedPartialNorm_mul_of_pow_eq_one (σ : Monoid.End M) (r n : ℕ)
    (h : σ ^ r = 1) (b : M) :
    orderedPartialNorm σ (r * n) b = orderedPartialNorm σ r b ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp [Nat.mul_succ, orderedPartialNorm_add, ih, pow_mul, h, pow_succ]

/-- The partial norm of a twisted conjugate in a group has endpoints `g` and `(σ ^ r) g`. -/
theorem orderedPartialNorm_twistedConj {G : Type*} [Group G]
    (σ : Monoid.End G) (r : ℕ) (b g : G) :
    orderedPartialNorm σ r (g * b * (σ g)⁻¹) =
      g * orderedPartialNorm σ r b * ((σ ^ r) g)⁻¹ := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h : (σ ^ (r + 1)) g = (σ ^ r) (σ g) := by
      -- Multiplication of endomorphisms is composition.
      rw [pow_succ]; rfl
    rw [orderedPartialNorm_succ, ih, orderedPartialNorm_succ]
    simp only [map_mul, map_inv, h, mul_assoc, inv_mul_cancel_left]

end TauCeti
