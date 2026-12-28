/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Hom.TwistedNorm.Basic
import Mathlib.Order.Iterate
import Mathlib.Tactic.Linarith

/-!
# Straight elements for a length function

Let `τ` be an endomorphism of a group `G` and let `ℓ : G → ℕ` be subadditive, `ℓ (x y) ≤ ℓ x + ℓ y`,
like a length, with `ℓ 1 = 0`. If `ℓ (τ x) ≤ ℓ x` for every `x`, the twisted norms
`N_n(w) = w · τ w ⋯ τ^(n-1) w` satisfy `ℓ (N_n(w)) ≤ n ℓ w`. The element `w` is **`τ`-straight**
when equality holds for every `n` (`MonoidHom.IsStraight`). When `τ` is the identity, this says that
`ℓ (wⁿ) = n ℓ w`.

For the length of an extended affine Weyl group and the action `τ` of Frobenius, the straight
elements are those whose length is determined by their Newton point. This file proves the part of
the theory that needs only a length: a straight element has minimal length in its `τ`-conjugacy
class, and every element of the class with that length is straight. The reason is that a
`τ`-conjugation changes the lengths of all the twisted norms by a bounded amount.

## Main definitions

* `MonoidHom.IsStraight`: the straight elements for `τ` and `ℓ`.

## Main results

In these results `ℓ` is subadditive and `τ` does not increase `ℓ`.

* `MonoidHom.length_twistedNorm_le`: `ℓ (N_n(w)) ≤ n ℓ w`, if `ℓ 1 = 0`.
* `MonoidHom.IsStraight.length_le`: **a straight element has minimal length in its `τ`-conjugacy
  class.**
* `MonoidHom.IsStraight.of_length_le`: **an element of minimal length in the `τ`-conjugacy class of
  a straight element is straight.**

## References

* X. He, *Geometric and homological properties of affine Deligne–Lusztig varieties*, Ann. of Math.
  179 (2014), §2.4.
* X. He and S. Nie, *Minimal length elements of extended affine Weyl groups*, Compositio Math. 150
  (2014), §2.
-/

public section

namespace MonoidHom

/-- An element `w` is **straight** for an endomorphism `τ` and a function `ℓ`, thought of as a
length, when `ℓ (w · τ w ⋯ τ^(n-1) w) = n ℓ w` for every `n`. -/
def IsStraight {G : Type*} [Monoid G] (τ : G →* G) (ℓ : G → ℕ) (w : G) : Prop :=
  ∀ n, ℓ (τ.twistedNorm n w) = n * ℓ w

section Monoid

variable {G : Type*} [Monoid G] {τ : G →* G} {ℓ : G → ℕ} {w : G}

/-- The defining property of a straight element. -/
theorem isStraight_iff : τ.IsStraight ℓ w ↔ ∀ n, ℓ (τ.twistedNorm n w) = n * ℓ w :=
  Iff.rfl

/-- For the identity endomorphism, `w` is straight when `ℓ (wⁿ) = n ℓ w` for every `n`. -/
theorem isStraight_id_iff : (MonoidHom.id G).IsStraight ℓ w ↔ ∀ n, ℓ (w ^ n) = n * ℓ w := by
  have h (n : ℕ) : (MonoidHom.id G).twistedNorm n w = w ^ n := by
    simpa using map_twistedNorm_eq_pow (MonoidHom.id G) (τ := MonoidHom.id G) (fun _ ↦ by simp) n w
  simp only [isStraight_iff, h]

/-- The identity is straight when it has length zero. -/
theorem isStraight_one (h : ℓ 1 = 0) : τ.IsStraight ℓ 1 := fun n ↦ by
  rw [twistedNorm_one, h, mul_zero]

/-- If `τ` does not increase the length, neither do its iterates. -/
theorem length_iterate_le (hτ : ∀ x, ℓ (τ x) ≤ ℓ x) (n : ℕ) (x : G) :
    ℓ ((⇑τ)^[n] x) ≤ ℓ x := by
  simpa using monotone_id.le_iterate_comp_of_le (h := ℓ) (g := ⇑τ) (fun y ↦ by simpa using hτ y) n x

/-- If `ℓ` is subadditive with `ℓ 1 = 0` and `τ` does not increase it, the length of the `n`-th
twisted norm of `w` is at most `n ℓ w`. -/
theorem length_twistedNorm_le (h1 : ℓ 1 = 0) (hmul : ∀ x y, ℓ (x * y) ≤ ℓ x + ℓ y)
    (hτ : ∀ x, ℓ (τ x) ≤ ℓ x) (w : G) (n : ℕ) : ℓ (τ.twistedNorm n w) ≤ n * ℓ w := by
  induction n with
  | zero => simp [h1]
  | succ n ih =>
    rw [twistedNorm_succ, Nat.succ_mul, Nat.add_comm]
    exact (hmul _ _).trans (Nat.add_le_add_left ((hτ _).trans ih) _)

/-- **An element of length zero is straight**, if the length is subadditive with `ℓ 1 = 0` and `τ`
does not increase it. -/
theorem isStraight_of_length_eq_zero (h1 : ℓ 1 = 0) (hmul : ∀ x y, ℓ (x * y) ≤ ℓ x + ℓ y)
    (hτ : ∀ x, ℓ (τ x) ≤ ℓ x) (hw : ℓ w = 0) : τ.IsStraight ℓ w := fun n ↦
  (length_twistedNorm_le h1 hmul hτ w n).antisymm (by simp [hw])

end Monoid

variable {G : Type*} [Group G] {τ : G →* G} {ℓ : G → ℕ} {w : G}

/-- If `ℓ` is subadditive and `τ` does not increase it, a `τ`-conjugation by `g` lowers the lengths
of all twisted norms by at most `ℓ g⁻¹ + ℓ g`. -/
theorem length_twistedNorm_le_length_twistedNorm_twistedConj_add
    (hmul : ∀ x y, ℓ (x * y) ≤ ℓ x + ℓ y) (hτ : ∀ x, ℓ (τ x) ≤ ℓ x) (g w : G) (n : ℕ) :
    ℓ (τ.twistedNorm n w) ≤ ℓ (τ.twistedNorm n (g * w * (τ g)⁻¹)) + (ℓ g⁻¹ + ℓ g) := by
  have h : τ.twistedNorm n w =
      g⁻¹ * τ.twistedNorm n (g * w * (τ g)⁻¹) * (⇑τ)^[n] g := by
    rw [twistedNorm_mul_mul_inv_apply]
    simp [mul_assoc]
  rw [h]
  have h1 := hmul (g⁻¹ * τ.twistedNorm n (g * w * (τ g)⁻¹)) ((⇑τ)^[n] g)
  have h2 := hmul g⁻¹ (τ.twistedNorm n (g * w * (τ g)⁻¹))
  have h3 := length_iterate_le hτ n g
  omega

namespace IsStraight

/-- **A straight element has minimal length in its `τ`-conjugacy class**, if `ℓ` is subadditive and
`τ` does not increase it. -/
theorem length_le (hw : τ.IsStraight ℓ w) (hmul : ∀ x y, ℓ (x * y) ≤ ℓ x + ℓ y)
    (hτ : ∀ x, ℓ (τ x) ≤ ℓ x) (g : G) :
    ℓ w ≤ ℓ (g * w * (τ g)⁻¹) := by
  have h1 : ℓ 1 = 0 := by simpa using hw 0
  by_contra! hlt
  -- Compare the twisted norms of length `ℓ g⁻¹ + ℓ g + 1`.
  have h := length_twistedNorm_le_length_twistedNorm_twistedConj_add hmul hτ g w (ℓ g⁻¹ + ℓ g + 1)
  have h' := length_twistedNorm_le h1 hmul hτ (g * w * (τ g)⁻¹) (ℓ g⁻¹ + ℓ g + 1)
  rw [hw] at h
  nlinarith

/-- **An element of the `τ`-conjugacy class of a straight element `w` is straight if it is not
longer than `w`**, provided `ℓ` is subadditive and `τ` does not increase it. -/
theorem of_length_le (hw : τ.IsStraight ℓ w) (hmul : ∀ x y, ℓ (x * y) ≤ ℓ x + ℓ y)
    (hτ : ∀ x, ℓ (τ x) ≤ ℓ x) {g : G}
    (hg : ℓ (g * w * (τ g)⁻¹) ≤ ℓ w) : τ.IsStraight ℓ (g * w * (τ g)⁻¹) := by
  have h1 : ℓ 1 = 0 := by simpa using hw 0
  set v := g * w * (τ g)⁻¹ with hv
  refine fun n ↦ (length_twistedNorm_le h1 hmul hτ v n).antisymm ?_
  by_contra! hlt
  -- The norm of `v` of length `n + m` is at most `ℓ (N_n v) + m ℓ v`, and that of `w` is
  -- `(n + m) ℓ w`; iterate the defect at `n` often enough to exceed `ℓ g⁻¹ + ℓ g`.
  have hdefect (r : ℕ) : ℓ (τ.twistedNorm (n * r) v) + r ≤ n * r * ℓ v := by
    induction r with
    | zero => simp [h1]
    | succ r ih =>
      rw [Nat.mul_succ, twistedNorm_add]
      have := hmul (τ.twistedNorm (n * r) v) ((⇑τ)^[n * r] (τ.twistedNorm n v))
      have hiter := length_iterate_le hτ (n * r) (τ.twistedNorm n v)
      nlinarith
  have h := length_twistedNorm_le_length_twistedNorm_twistedConj_add hmul hτ g w
    (n * (ℓ g⁻¹ + ℓ g + 1))
  rw [hw, ← hv] at h
  have := hdefect (ℓ g⁻¹ + ℓ g + 1)
  nlinarith [Nat.mul_le_mul_left (n * (ℓ g⁻¹ + ℓ g + 1)) hg]

end IsStraight

end MonoidHom
