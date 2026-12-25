/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Parity
public import TauCeti.Algebra.LinearRecurrence.Alternating
public import TauCeti.QuantumGroups.QuantumInteger.Chebyshev
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Two-colored quantum numbers

Let `x` and `y` be elements of a commutative ring, thought of as the values `[2]_s` and `[2]_t` of
the quantum number `[2]` in two colors `s` and `t`. The two-colored quantum numbers are the two
sequences `[n]_s` and `[n]_t` with `[0] = 0`, `[1] = 1` in both colors and

```text
[n + 2]_s = [2]_s [n + 1]_t - [n]_s,        [n + 2]_t = [2]_t [n + 1]_s - [n]_t.
```

Exchanging the colors exchanges `x` and `y`, so one function of the ordered pair `(x, y)` records
both sequences: `[n]_s = twoColoredQInt x y n` and `[n]_t = twoColoredQInt y x n`. For `x = y = δ`
both are the quantum integer `TauCeti.qInt R δ n`.

They are the coefficients by which the product of two reflections with non-symmetric Cartan
integers `x` and `y` acts on the two roots, and so describe the rank-two part of a realization of
a Coxeter system.

## Main definitions

* `TauCeti.twoColoredQInt x y n`: the two-colored quantum number `[n]_s` for `[2]_s = x` and
  `[2]_t = y`.

## Main results

* `TauCeti.twoColoredQInt_add_two`: the defining recursion.
* `TauCeti.twoColoredQInt_self`: with equal colors these are the quantum integers.
* `TauCeti.twoColoredQInt_comm_of_odd`, `TauCeti.mul_twoColoredQInt_of_even`: `[n]_s = [n]_t` for
  odd `n`, and `[2]_t [n]_s = [2]_s [n]_t` for even `n`.
* `TauCeti.twoColoredQInt_add_two_eq_ite`: the recursion within one color, whose multiplier
  alternates between `[2]_s` and `[2]_t`.
* `TauCeti.twoColoredQInt_eq_rankTwoDenom`: over `ℤ` these are the solution `TauCeti.rankTwoDenom`
  of the alternating recurrence with initial values `0` and `1`.
* `TauCeti.twoColoredQInt_neg_neg`: the effect of the sign change of `[2]_s` and `[2]_t` that
  relates the two conventions in the literature.
* `RingHom.map_twoColoredQInt`: compatibility with ring homomorphisms.

## References

* B. Elias, *The two-color Soergel calculus*, Compositio Mathematica 152 (2016), Appendix A.
* A. Hazi, *Existence and rotatability of the two-colored Jones–Wenzl projector*, for the
  recursion in the sign convention used here.
-/

public section

namespace TauCeti

variable {R : Type*} [CommRing R]

/-- The **two-colored quantum number** `[n]_s` for `[2]_s = x` and `[2]_t = y`, given by
`[0]_s = 0`, `[1]_s = 1` and `[n + 2]_s = [2]_s [n + 1]_t - [n]_s`. The number `[n]_t` of the other
color is `twoColoredQInt y x n`. -/
def twoColoredQInt (x y : R) : ℕ → R
  | 0 => 0
  | 1 => 1
  | n + 2 => x * twoColoredQInt y x (n + 1) - twoColoredQInt x y n

/-- `[0]_s = 0`. -/
@[simp]
theorem twoColoredQInt_zero (x y : R) : twoColoredQInt x y 0 = 0 := by
  rw [twoColoredQInt]

/-- `[1]_s = 1`. -/
@[simp]
theorem twoColoredQInt_one (x y : R) : twoColoredQInt x y 1 = 1 := by
  rw [twoColoredQInt]

/-- The defining recursion `[n + 2]_s = [2]_s [n + 1]_t - [n]_s`. -/
theorem twoColoredQInt_add_two (x y : R) (n : ℕ) :
    twoColoredQInt x y (n + 2) = x * twoColoredQInt y x (n + 1) - twoColoredQInt x y n := by
  rw [twoColoredQInt]

/-- `[2]_s = x`. -/
@[simp]
theorem twoColoredQInt_two (x y : R) : twoColoredQInt x y 2 = x := by
  simp [twoColoredQInt_add_two]

/-- When the two colors agree, the two-colored quantum numbers are the quantum integers. -/
@[simp]
theorem twoColoredQInt_self (δ : R) (n : ℕ) : twoColoredQInt δ δ n = qInt R δ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih₀ ih₁ => rw [twoColoredQInt_add_two, qInt_add_two, ih₀, ih₁]

/-- In even degree the two colors are proportional, `[2]_t [2k]_s = [2]_s [2k]_t`, and in odd
degree they agree, `[2k + 1]_s = [2k + 1]_t`. The two statements are proved together. -/
private theorem twoColoredQInt_parity (x y : R) (k : ℕ) :
    y * twoColoredQInt x y (2 * k) = x * twoColoredQInt y x (2 * k) ∧
      twoColoredQInt x y (2 * k + 1) = twoColoredQInt y x (2 * k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨heven, hodd⟩ := ih
    have h : y * twoColoredQInt x y (2 * (k + 1)) = x * twoColoredQInt y x (2 * (k + 1)) := by
      rw [mul_add_one, twoColoredQInt_add_two, twoColoredQInt_add_two]
      linear_combination -heven - x * y * hodd
    refine ⟨h, ?_⟩
    have hrec (a b : R) : twoColoredQInt a b (2 * (k + 1) + 1) =
        a * twoColoredQInt b a (2 * (k + 1)) - twoColoredQInt a b (2 * k + 1) :=
      twoColoredQInt_add_two a b (2 * k + 1)
    rw [hrec, hrec]
    linear_combination -h - hodd

/-- For odd `n` the two-colored quantum number `[n]` does not depend on the color. -/
theorem twoColoredQInt_comm_of_odd (x y : R) {n : ℕ} (hn : Odd n) :
    twoColoredQInt x y n = twoColoredQInt y x n := by
  obtain ⟨k, rfl⟩ := hn
  exact (twoColoredQInt_parity x y k).2

/-- For even `n` the two-colored quantum numbers satisfy `[2]_t [n]_s = [2]_s [n]_t`. -/
theorem mul_twoColoredQInt_of_even (x y : R) {n : ℕ} (hn : Even n) :
    y * twoColoredQInt x y n = x * twoColoredQInt y x n := by
  obtain ⟨k, rfl⟩ := hn.exists_two_nsmul
  simpa using (twoColoredQInt_parity x y k).1

/-- The recursion within one color, `[n + 2]_s = m [n + 1]_s - [n]_s`, whose multiplier `m` is
`[2]_s` for even `n` and `[2]_t` for odd `n`. -/
theorem twoColoredQInt_add_two_eq_ite (x y : R) (n : ℕ) :
    twoColoredQInt x y (n + 2) =
      (if Even n then x else y) * twoColoredQInt x y (n + 1) - twoColoredQInt x y n := by
  rw [twoColoredQInt_add_two]
  split_ifs with hn
  · rw [twoColoredQInt_comm_of_odd y x hn.add_one]
  · rw [mul_twoColoredQInt_of_even x y (Nat.not_even_iff_odd.mp hn).add_one]

/-- Over `ℤ` the two-colored quantum numbers are the solution of the alternating rank-two
recurrence with initial values `0` and `1`. -/
theorem twoColoredQInt_eq_rankTwoDenom (b c : ℤ) :
    twoColoredQInt b c = rankTwoDenom b c 0 1 :=
  eq_rankTwoDenom (twoColoredQInt_zero b c) (twoColoredQInt_one b c)
    (twoColoredQInt_add_two_eq_ite b c)

/-- Negating both `[2]_s` and `[2]_t` multiplies `[n]_s` by `(-1) ^ (n + 1)`. -/
theorem twoColoredQInt_neg_neg (x y : R) (n : ℕ) :
    twoColoredQInt (-x) (-y) n = (-1) ^ (n + 1) * twoColoredQInt x y n := by
  induction n using Nat.twoStepInduction generalizing x y with
  | zero => simp
  | one => simp
  | more n ih₀ ih₁ =>
    rw [twoColoredQInt_add_two, twoColoredQInt_add_two, ih₀, ih₁]
    ring

end TauCeti

namespace RingHom

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Two-colored quantum numbers commute with ring homomorphisms. -/
@[simp]
theorem map_twoColoredQInt (f : R →+* S) (x y : R) (n : ℕ) :
    f (TauCeti.twoColoredQInt x y n) = TauCeti.twoColoredQInt (f x) (f y) n := by
  induction n using Nat.twoStepInduction generalizing x y with
  | zero => simp
  | one => simp
  | more n ih₀ ih₁ => simp [TauCeti.twoColoredQInt_add_two, ih₀, ih₁]

end RingHom
