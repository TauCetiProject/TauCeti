/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Basic.ENNReal.BigOperators

/-!
# Multiples and quotients of natural numbers in `ℝ≥0∞`

* `ENNReal.natCast_div_natCast_lt_ofReal_iff`: for a positive natural number `n`, the quotient
  `m / n` in `ℝ≥0∞` is below `ENNReal.ofReal ε` exactly when `m < ε * n` in `ℝ`.
* `ENNReal.one_lt_natCast_div_two_iff`: the quotient `d / 2` in `ℝ≥0∞` exceeds `1` exactly when
  `3 ≤ d`.
* `ENNReal.natCast_div_two_eq_two_iff`, `ENNReal.two_le_natCast_div_two_iff`: the quotient `d / 2`
  in `ℝ≥0∞` is `2` exactly when `d = 4`, and at least `2` exactly when `4 ≤ d`.
* `ENNReal.one_le_natCast_div_natCast_iff`, `ENNReal.one_lt_natCast_div_natCast_iff`: the quotient
  `d / a` in `ℝ≥0∞` is at least `1` exactly when `a ≤ d`, for `d ≠ 0`, and exceeds `1` exactly when
  `a < d`.
* `ENNReal.natCast_div_natCast_ne_top`: the quotient `d / a` in `ℝ≥0∞` is finite for `a ≠ 0`.
* `ENNReal.sum_natCast_div_natCast_le_ofReal_iff`: for positive natural denominators `d h`, a
  finite sum of quotients `a h / d h` in `ℝ≥0∞` is at most `ofReal θ`, for `θ ≥ 0`, exactly when
  the same sum in `ℝ` is at most `θ`. This reads a weighted order computed in `ℝ≥0∞` back in `ℝ`.
* `ENNReal.natCast_mul_ofReal_le_ofReal_iff`: for `b ≥ 0`, the multiple `n * ofReal a` in `ℝ≥0∞`
  is at most `ofReal b` exactly when `n * a ≤ b` in `ℝ`. This reads a bound `#Z * δ ≤ E` on a
  number of points carrying a quantum `δ` of energy back in `ℝ`.
* `ENNReal.inv_natCard_lt_one`: the reciprocal of the number of elements of a finite nontrivial type
  is less than `1` in `ℝ≥0∞`.
* `ENNReal.natCast_mul_inv_pow_le_one`: if `a ≤ d ^ n`, then `a * d⁻¹ ^ n ≤ 1` in `ℝ≥0∞`.
  This bounds the total weight of the labels at one depth.
* `ENNReal.pow_sub_mul_inv_pow`: for `a ≠ 0, ∞` and `j ≤ K`, `a ^ (K - j) * a⁻¹ ^ K = a⁻¹ ^ j`.
* `ENNReal.le_and_eq_two_pow_sub_of_natCast_mul_inv_two_pow_eq`: if `N * 2⁻¹ ^ b = 2⁻¹ ^ a` for a
  natural number `N`, then `a ≤ b` and `N = 2 ^ (b - a)`. This counts the cells of a dyadic
  partition that make up a cell of a coarser one.
* `Set.finite_of_forall_finset_card_mul_le`: a set all of whose finite subsets `T` satisfy
  `#T * δ ≤ E` in `ℝ≥0∞`, for `δ ≠ 0` and `E ≠ ∞`, is finite. This is how a set of points each
  carrying a fixed quantum `δ` of a total energy `E` is shown to be finite.
-/

public section

open scoped ENNReal

namespace ENNReal

/-- The reciprocal of the number of elements of a finite nontrivial type is less than one. -/
theorem inv_natCard_lt_one (α : Type*) [Finite α] [Nontrivial α] : (Nat.card α : ℝ≥0∞)⁻¹ < 1 :=
  ENNReal.inv_lt_one.mpr (by exact_mod_cast Finite.one_lt_card)

/-- If a natural number is bounded by a power, its product with the
corresponding power of the reciprocal is at most one. -/
theorem natCast_mul_inv_pow_le_one {a d n : ℕ} (h : a ≤ d ^ n) :
    (a : ℝ≥0∞) * (d : ℝ≥0∞)⁻¹ ^ n ≤ 1 := by
  rw [← ENNReal.inv_pow]
  refine le_trans (mul_le_mul_left ?_ _) (ENNReal.mul_inv_le_one _)
  exact_mod_cast h

/-- For a positive natural number `n`, the quotient `m / n` in `ℝ≥0∞` is below `ENNReal.ofReal ε`
exactly when `m < ε * n` in `ℝ`. -/
theorem natCast_div_natCast_lt_ofReal_iff {m n : ℕ} (hn : 0 < n) {ε : ℝ} :
    (m : ℝ≥0∞) / n < ENNReal.ofReal ε ↔ (m : ℝ) < ε * n := by
  -- Clear the denominator in `ℝ≥0∞`, then compare a natural number with a real.
  rw [ENNReal.div_lt_iff (by simp [hn.ne']) (by simp), ← ENNReal.ofReal_natCast n,
    ← ENNReal.ofReal_mul' (Nat.cast_nonneg n)]
  exact ENNReal.natCast_lt_ofReal

/-- For natural numbers `a` and `d ≠ 0`, the quotient `d / a` in `ℝ≥0∞` is at least `1` exactly when
`a ≤ d`. -/
theorem one_le_natCast_div_natCast_iff {d a : ℕ} (hd : d ≠ 0) : (1 : ℝ≥0∞) ≤ d / a ↔ a ≤ d := by
  rw [ENNReal.le_div_iff_mul_le (.inr (by exact_mod_cast hd)) (.inr (by simp)), one_mul,
    Nat.cast_le]

/-- For natural numbers `a` and `d`, the quotient `d / a` in `ℝ≥0∞` exceeds `1` exactly when
`a < d`. -/
theorem one_lt_natCast_div_natCast_iff {d a : ℕ} : (1 : ℝ≥0∞) < d / a ↔ a < d := by
  rw [ENNReal.lt_div_iff_mul_lt (by simp) (by simp), one_mul, Nat.cast_lt]

/-- For a natural number `d`, the quotient `d / 2` in `ℝ≥0∞` exceeds `1` exactly when `3 ≤ d`. -/
theorem one_lt_natCast_div_two_iff {d : ℕ} : (1 : ℝ≥0∞) < d / 2 ↔ 3 ≤ d := by
  exact_mod_cast one_lt_natCast_div_natCast_iff (d := d) (a := 2)

/-- For a natural number `d`, the quotient `d / 2` in `ℝ≥0∞` is `2` exactly when `d = 4`. -/
theorem natCast_div_two_eq_two_iff {d : ℕ} : (d : ℝ≥0∞) / 2 = 2 ↔ d = 4 := by
  rw [eq_comm, ENNReal.eq_div_iff two_ne_zero ENNReal.ofNat_ne_top]
  norm_cast
  omega

/-- For a natural number `d`, the quotient `d / 2` in `ℝ≥0∞` is at least `2` exactly when
`4 ≤ d`. -/
theorem two_le_natCast_div_two_iff {d : ℕ} : (2 : ℝ≥0∞) ≤ d / 2 ↔ 4 ≤ d := by
  rw [ENNReal.le_div_iff_mul_le (.inl two_ne_zero) (.inl ENNReal.ofNat_ne_top)]
  norm_cast

/-- For natural numbers `d` and `a ≠ 0`, the quotient `d / a` in `ℝ≥0∞` is finite. -/
theorem natCast_div_natCast_ne_top {d a : ℕ} (ha : a ≠ 0) : (d : ℝ≥0∞) / a ≠ ∞ :=
  ENNReal.div_ne_top (by simp) (by exact_mod_cast ha)

/-- For positive natural denominators `d h` and `θ ≥ 0`, a finite sum of quotients `a h / d h` of
natural numbers is at most `ofReal θ` in `ℝ≥0∞` exactly when it is at most `θ` in `ℝ`. -/
theorem sum_natCast_div_natCast_le_ofReal_iff {κ : Type*} {s : Finset κ} {a d : κ → ℕ}
    (hd : ∀ h ∈ s, 0 < d h) {θ : ℝ} (hθ : 0 ≤ θ) :
    ∑ h ∈ s, (a h : ℝ≥0∞) / d h ≤ ENNReal.ofReal θ ↔ ∑ h ∈ s, (a h : ℝ) / d h ≤ θ := by
  have hq (h : κ) (hh : h ∈ s) : ENNReal.ofReal ((a h : ℝ) / d h) = (a h : ℝ≥0∞) / d h := by
    rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr (hd h hh)), ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast]
  rw [← ENNReal.ofReal_le_ofReal_iff hθ, ENNReal.ofReal_sum_of_nonneg fun h _ ↦ by positivity,
    Finset.sum_congr rfl hq]

/-- For `b ≥ 0`, the multiple `n * ofReal a` in `ℝ≥0∞` is at most `ofReal b` exactly when
`n * a ≤ b` in `ℝ`. -/
theorem natCast_mul_ofReal_le_ofReal_iff {n : ℕ} {a b : ℝ} (hb : 0 ≤ b) :
    (n : ℝ≥0∞) * ENNReal.ofReal a ≤ ENNReal.ofReal b ↔ n * a ≤ b := by
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_le_ofReal_iff hb]

/-- For `a ≠ 0, ∞` and `j ≤ K`, the `a ^ (K - j)` cells of mass `a⁻¹ ^ K` have total mass
`a⁻¹ ^ j`. -/
theorem pow_sub_mul_inv_pow {a : ℝ≥0∞} (ha : a ≠ 0) (ha' : a ≠ ∞) {j K : ℕ} (h : j ≤ K) :
    a ^ (K - j) * a⁻¹ ^ K = a⁻¹ ^ j := by
  rw [← ENNReal.inv_pow, ← ENNReal.inv_pow, ← div_eq_mul_inv, eq_comm, ← one_div,
    ENNReal.eq_div_iff (pow_ne_zero _ ha) (pow_ne_top ha'), ← pow_sub_mul_pow a h,
    mul_assoc, ENNReal.mul_div_cancel (pow_ne_zero _ ha) (pow_ne_top ha'), mul_one]

/-- If `N` cells of mass `2⁻¹ ^ b` have total mass `2⁻¹ ^ a`, then `a ≤ b` and
`N = 2 ^ (b - a)`. -/
theorem le_and_eq_two_pow_sub_of_natCast_mul_inv_two_pow_eq {N a b : ℕ}
    (h : (N : ℝ≥0∞) * 2⁻¹ ^ b = 2⁻¹ ^ a) : a ≤ b ∧ N = 2 ^ (b - a) := by
  rw [← ENNReal.inv_pow, ← ENNReal.inv_pow, ← div_eq_mul_inv, ← one_div,
    ENNReal.div_eq_div_iff (by simp) (by simp) (by simp) (by simp), mul_one] at h
  have h' : 2 ^ a * N = 2 ^ b := by exact_mod_cast h
  have hab : a ≤ b := (Nat.pow_dvd_pow_iff_le_right (by norm_num)).1 (Dvd.intro _ h')
  refine ⟨hab, Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos a) ?_⟩
  rw [h', ← pow_add, Nat.add_sub_cancel' hab]

end ENNReal

/-- A set all of whose finite subsets `T` satisfy `#T * δ ≤ E`, for `δ ≠ 0` and `E ≠ ∞`, is
finite. -/
theorem Set.finite_of_forall_finset_card_mul_le {α : Type*} {Z : Set α} {δ E : ℝ≥0∞}
    (hδ : δ ≠ 0) (hE : E ≠ ∞) (h : ∀ T : Finset α, ↑T ⊆ Z → T.card * δ ≤ E) : Z.Finite := by
  by_contra hinf
  obtain ⟨k, hk⟩ := ENNReal.exists_nat_mul_gt hδ hE
  obtain ⟨T, hTZ, hTk⟩ := Set.Infinite.exists_subset_card_eq hinf k
  exact (h T hTZ).not_gt (hTk ▸ hk)
