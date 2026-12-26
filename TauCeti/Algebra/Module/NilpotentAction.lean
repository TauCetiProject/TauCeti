/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.BigOperators
import Mathlib.RingTheory.Ideal.Basic

/-!
# Vectors of a module on which scalars act nilpotently

Commuting elements of a semiring annihilating a vector of a module in degrees `r₁` and `r₀` have
sum annihilating it in every degree `k` with `r₁ + r₀ ≤ k + 1`; over a ring, so does their
difference. These are the pointwise forms of Mathlib's
`Commute.add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero`.

For a sequence of scalars `x₀ = 1, x₁, x₂, …` that multiplies like divided powers, the file gives a
condition under which a scalar `y` maps a vector killed by almost all `x_s` to such a vector.

## Main results

* `Commute.add_pow_smul_eq_zero_of_add_le_succ_of_pow_smul_eq_zero`,
  `Commute.sub_pow_smul_eq_zero_of_add_le_succ_of_pow_smul_eq_zero`: nilpotent action of `x + y`
  (`x`, `y` in a semiring) and of `x - y` (`x`, `y` in a ring) at each degree `k` with
  `r₁ + r₀ ≤ k + 1` when commuting `x`, `y` kill a vector `u` of a module at degrees `r₁`, `r₀`.
* `TauCeti.dividedPowers_smul_smul_eq_zero_of_sum_eq_zero`: if `x_s` kills `u` for `s ≥ r`, and `y`
  satisfies relations `∑_(s ≤ m) c_s x_(m-s) y x_s = 0` with `c₀ = 1` for `m > b`, then `x_m` kills
  `y u` for `m ≥ r + b`.
-/

public section

namespace Commute

variable {A M : Type*} [AddCommMonoid M] {x y : A} {r₁ r₀ k : ℕ} {u : M}

/-- If commuting elements `x` and `y` of a semiring satisfy `x ^ r₁ • u = 0` and `y ^ r₀ • u = 0`,
then `(x + y) ^ k • u = 0` whenever `r₁ + r₀ ≤ k + 1`. This is the pointwise form of
`Commute.add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero`. -/
theorem add_pow_smul_eq_zero_of_add_le_succ_of_pow_smul_eq_zero [Semiring A] [Module A M]
    (hxy : Commute x y) (hx : x ^ r₁ • u = 0) (hy : y ^ r₀ • u = 0) (hk : r₁ + r₀ ≤ k + 1) :
    (x + y) ^ k • u = 0 := by
  -- The scalars killing `u` form the left ideal `ker (a ↦ a • u)`, i.e. `Ideal.torsionOf A M u`.
  have hmem (a : A) : a ∈ (LinearMap.toSpanSingleton A M u).ker ↔ a • u = 0 := by
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
  exact (hmem _).1 <|
    Ideal.add_pow_mem_of_pow_mem_of_le_of_commute _ ((hmem _).2 hx) ((hmem _).2 hy) hk hxy

/-- If commuting elements `x` and `y` of a ring satisfy `x ^ r₁ • u = 0` and `y ^ r₀ • u = 0`,
then `(x - y) ^ k • u = 0` whenever `r₁ + r₀ ≤ k + 1`. -/
theorem sub_pow_smul_eq_zero_of_add_le_succ_of_pow_smul_eq_zero [Ring A] [Module A M]
    (hxy : Commute x y) (hx : x ^ r₁ • u = 0) (hy : y ^ r₀ • u = 0) (hk : r₁ + r₀ ≤ k + 1) :
    (x - y) ^ k • u = 0 := by
  rw [sub_eq_add_neg]
  refine hxy.neg_right.add_pow_smul_eq_zero_of_add_le_succ_of_pow_smul_eq_zero hx ?_ hk
  rw [neg_pow, mul_smul, hy, smul_zero]

end Commute

namespace TauCeti

open Finset

variable {R A M : Type*} [Monoid R] [Semiring A] [MulAction R A] [IsScalarTower R A A]
  [AddCommMonoid M] [Module A M]

/-- Let `x₀ = 1, x₁, x₂, …` be elements of a semiring that multiply like divided powers: `xₖ xₗ`
is a scalar multiple of `xₖ₊ₗ`. Suppose that `y` satisfies a relation
`∑_(s ≤ m) c_s x_(m-s) y x_s = 0` with `c₀ = 1` for every `m > b`. If `x_s u = 0` for all `s ≥ r`,
then `x_m y u = 0` for all `m ≥ r + b`. -/
theorem dividedPowers_smul_smul_eq_zero_of_sum_eq_zero {x : ℕ → A} {y : A} {b : ℕ} (hx : x 0 = 1)
    (hmul : ∀ k l, ∃ c : R, x k * x l = c • x (k + l))
    (hrel : ∀ m, b < m → ∃ c : ℕ → R, c 0 = 1 ∧
      ∑ s ∈ range (m + 1), c s • (x (m - s) * y * x s) = 0)
    {r : ℕ} {u : M} (hu : ∀ s, r ≤ s → x s • u = 0) {m : ℕ} (hm : r + b ≤ m) :
    x m • y • u = 0 := by
  have key (c : R) (a : A) (w : M) (h : a • w = 0) : (c • a) • w = 0 := by
    rw [← smul_one_mul c a, mul_smul, h, smul_zero]
  induction r using Nat.strong_induction_on generalizing u m with
  | _ r ih =>
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have h0 : u = 0 := by simpa [hx] using hu 0 le_rfl
    rw [h0, smul_zero, smul_zero]
  obtain ⟨c, hc, h⟩ := hrel m (by omega)
  replace h := congrArg (· • u) h
  simp only [sum_smul, zero_smul] at h
  -- Every term of the relation other than the one for `s = 0` kills `u`.
  rw [sum_range_succ', sum_eq_zero fun s _ => key _ _ _ ?_, zero_add, hc, one_smul, hx, mul_one,
    Nat.sub_zero, mul_smul] at h
  · exact h
  rw [mul_smul, mul_smul]
  rcases lt_or_ge (s + 1) r with hs | hs
  · refine ih (r - (s + 1)) (by omega) (fun t ht => ?_) (by omega)
    obtain ⟨d, hd⟩ := hmul t (s + 1)
    rw [← mul_smul, hd]
    exact key _ _ _ (hu _ (by omega))
  · rw [hu _ hs, smul_zero, smul_zero]

end TauCeti
