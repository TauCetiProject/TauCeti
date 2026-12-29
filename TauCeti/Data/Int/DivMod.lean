/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Int.Init
public import Mathlib.Data.Int.ModEq
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Group.Basic

/-!
# Quotient and remainder of a successor in `ℤ`, and reflected quotients

Passing from `m` to `m + 1` either increases the remainder `m % n` by one, keeping the quotient
`m / n`, or, when `m % n + 1 = n`, resets the remainder to `0` and increases the quotient by one.
These are the integer counterparts of `Nat.succ_div_of_not_dvd` and `Nat.succ_div_of_dvd`, phrased
by the remainder so that they apply to the periodic indexing `m ↦ (m / n, m % n)`.

## Main results

* `Int.add_one_ediv_of_emod_add_one_lt`, `Int.add_one_emod_of_emod_add_one_lt`: if
  `m % n + 1 < n` then `(m + 1) / n = m / n` and `(m + 1) % n = m % n + 1`.
* `Int.add_one_ediv_of_emod_add_one_eq`, `Int.add_one_emod_of_emod_add_one_eq`: if
  `m % n + 1 = n` then `(m + 1) / n = m / n + 1` (for `n ≠ 0`) and `(m + 1) % n = 0`.
* `Int.exists_lt_eq_add_mul`: every integer is `k + n * q` with `k : ℕ`, `k < n`, for `n > 0`.
* `Int.ediv_emod_of_mul_add_fin_eq`: if `n q + j = m` with `j : Fin n`, then `m / n = q` and
  `m % n = j`.
* `Int.divModEquiv_natCast`, `Int.divModEquiv_add_natCast`: quotient and remainder by `d` of `r < d`
  and of `i + d`, for the equivalence `Int.divModEquiv d`.
* `Int.ediv_add_sub_ediv_eq_zero_or_one`: the quotient by `N` rises by `0` or `1` when the
  numerator rises by `d ∈ [0, N]`.
* `Int.abs_ediv_add_one_sub_abs_neg_ediv_add_one`: for `0 < x` not divisible by `0 < n`,
  `|x / n + 1| - |-x / n + 1| = 1`.
* `Int.sq_emod_eight`: every integer square has remainder `0`, `1`, or `4` modulo `8`.
* `Int.emod_four_sq_emod_eight`: the square of an integer modulo `8` is determined by the integer
  modulo `4`.
* `Int.sq_mul_emod_four_eq_zero_or_one`: multiplying a residue `0` or `1` modulo `4`
  by a square preserves this property.
* `Int.four_dvd_sub_sq_iff`: `4 ∣ D - D ^ 2` iff `D % 4 = 0 ∨ D % 4 = 1`.
* `Int.exists_dvd_and_sq_dvd_iff`: some `r` has `p ∣ 2r + b` and `p² ∣ r² + b r + n` iff
  `b² - 4n = p² e` with `e % 4 = 0` or `e % 4 = 1`.
* `TauCeti.natCast_mul_sub_div`: reflecting `x ↦ T - x` reflects the quotient of `b x` by `T`:
  `⌊b (T - x) / T⌋ = b - 1 - ⌊b x / T⌋` for `x ≤ T` with `T ∤ b x`.
* `TauCeti.mem_of_le_of_modEq`: a set of integers stable under adding `h` contains every integer
  above one of its elements and congruent to it modulo `h`.
* `TauCeti.mem_lowerBounds_of_forall_notMem_Ico`: a set stable under adding `h` which does not meet
  a window of length `h` lies above it.
-/

public section

namespace Int

variable {m n : ℤ}

/-- If the remainder of `m` modulo `n` is not the last one, `m + 1` has the same quotient. -/
theorem add_one_ediv_of_emod_add_one_lt (h : m % n + 1 < n) : (m + 1) / n = m / n := by
  by_cases hn : n = 0
  · simp [hn]
  have := emod_nonneg m hn
  have := emod_add_mul_ediv m n
  exact ((Int.ediv_emod_unique (r := m % n + 1) (by omega)).2 ⟨by omega, by omega, h⟩).1

/-- If the remainder of `m` modulo `n` is not the last one, `m + 1` has the next remainder. -/
theorem add_one_emod_of_emod_add_one_lt (h : m % n + 1 < n) : (m + 1) % n = m % n + 1 := by
  rw [emod_def, add_one_ediv_of_emod_add_one_lt h, emod_def]
  omega

/-- If the remainder of `m` modulo `n ≠ 0` is the last one, `m + 1` has the next quotient. -/
theorem add_one_ediv_of_emod_add_one_eq (hn : n ≠ 0) (h : m % n + 1 = n) :
    (m + 1) / n = m / n + 1 :=
  Int.ediv_eq_of_eq_mul_right hn (by have := emod_add_mul_ediv m n; rw [Int.mul_add]; omega)

/-- If the remainder of `m` modulo `n` is the last one, `m + 1` is divisible by `n`. -/
theorem add_one_emod_of_emod_add_one_eq (h : m % n + 1 = n) : (m + 1) % n = 0 :=
  emod_eq_zero_of_dvd ⟨m / n + 1, by have := emod_add_mul_ediv m n; rw [Int.mul_add]; omega⟩

/-- The quotient by `N` rises by `0` or `1` when the numerator rises by `d ∈ [0, N]`. -/
theorem ediv_add_sub_ediv_eq_zero_or_one {t d N : ℤ} (hd : 0 ≤ d) (hdN : d ≤ N) :
    (t + d) / N - t / N = 0 ∨ (t + d) / N - t / N = 1 := by
  rcases eq_or_lt_of_le (hd.trans hdN) with hN | hN
  · simp [← hN]
  have h₁ : t / N ≤ (t + d) / N := Int.ediv_le_ediv hN (by omega)
  have h₂ : (t + d) / N ≤ (t + N) / N := Int.ediv_le_ediv hN (by omega)
  rw [show t + N = t + 1 * N by ring, Int.add_mul_ediv_right _ _ hN.ne'] at h₂
  omega

/-- For `0 < x` not divisible by `0 < n`, negating `x` lowers the floor quotient `x / n + 1` from
`x / n + 1 ≥ 1` to `-(x / n) ≤ 0`, so `|x / n + 1| - |-x / n + 1| = 1`. -/
theorem abs_ediv_add_one_sub_abs_neg_ediv_add_one {x : ℤ} (hn : 0 < n) (hx : 0 < x)
    (hdvd : ¬ n ∣ x) : |x / n + 1| - |-x / n + 1| = 1 := by
  simp only [Int.neg_ediv, hdvd, ↓reduceIte, Int.sign_eq_one_of_pos hn]
  have : 0 ≤ x / n := Int.ediv_nonneg hx.le hn.le
  rw [abs_of_nonneg (by omega), abs_of_nonpos (by omega)]
  ring

/-- For `0 < q`, multiplying the natural residue `(p % q).toNat` by `j` and reducing modulo `q` in
`ℕ` gives the integer residue `j * p % q`. -/
theorem natCast_toNat_emod_mul_mod {p : ℤ} {q : ℕ} (hq : 0 < q) (j : ℕ) :
    (((p % q).toNat * j % q : ℕ) : ℤ) = j * p % q := by
  have h0 := Int.emod_nonneg p (by exact_mod_cast hq.ne' : (q : ℤ) ≠ 0)
  push_cast [Int.toNat_of_nonneg h0]
  rw [mul_comm (j : ℤ)]
  exact (Int.mod_modEq p q).mul_right (j : ℤ)

/-- Every integer square has remainder `0`, `1`, or `4` modulo `8`. -/
theorem sq_emod_eight (a : ℤ) : a ^ 2 % 8 = 0 ∨ a ^ 2 % 8 = 1 ∨ a ^ 2 % 8 = 4 := by
  have hs : a ^ 2 % 8 = (a % 8) ^ 2 % 8 := (Int.mod_modEq a 8).symm.pow 2
  have h : a % 8 = 0 ∨ a % 8 = 1 ∨ a % 8 = 2 ∨ a % 8 = 3 ∨ a % 8 = 4 ∨ a % 8 = 5 ∨
      a % 8 = 6 ∨ a % 8 = 7 := by omega
  rcases h with h | h | h | h | h | h | h | h <;> rw [hs, h] <;> norm_num

/-- The square of an integer modulo `8` is determined by the integer modulo `4`. -/
theorem emod_four_sq_emod_eight (a : ℤ) : (a % 4) ^ 2 % 8 = a ^ 2 % 8 := by
  have h : a ^ 2 = (a % 4) ^ 2 + 8 * (a / 4 * (a % 4) + 2 * (a / 4) ^ 2) := by
    linear_combination (-a - (4 * (a / 4) + a % 4)) * Int.mul_ediv_add_emod a 4
  rw [h, Int.add_mul_emod_self_left]

/-- For `D ≡ 0, 1 mod 4` and any integer `f`, `f² D ≡ 0, 1 mod 4`. -/
theorem sq_mul_emod_four_eq_zero_or_one {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1) (f : ℤ) :
    f ^ 2 * D % 4 = 0 ∨ f ^ 2 * D % 4 = 1 := by
  rw [Int.mul_emod, Int.sq_emod_four]
  rcases hD with hd | hd
  · simp [hd]
  · simp only [hd, mul_one]
    omega

/-- An integer `D` satisfies `4 ∣ D - D ^ 2` if and only if `D % 4 = 0 ∨ D % 4 = 1`. -/
theorem four_dvd_sub_sq_iff (D : ℤ) : (4 : ℤ) ∣ D - D ^ 2 ↔ D % 4 = 0 ∨ D % 4 = 1 := by
  grind [Int.dvd_iff_emod_eq_zero, Int.sq_emod_four]

/-- **Roots modulo `p²` and the discriminant.** An integer `r` with `p ∣ 2r + b` and
`p² ∣ r² + b r + n` exists exactly when `b² - 4n` is `p² e` with `e` congruent to `0` or `1`
modulo `4`. -/
theorem exists_dvd_and_sq_dvd_iff (p b n : ℤ) :
    (∃ r : ℤ, p ∣ 2 * r + b ∧ p ^ 2 ∣ r ^ 2 + b * r + n) ↔
      ∃ e : ℤ, b ^ 2 - 4 * n = p ^ 2 * e ∧ (e % 4 = 0 ∨ e % 4 = 1) := by
  constructor
  · rintro ⟨r, ⟨s, hs⟩, ⟨m, hm⟩⟩
    refine ⟨s ^ 2 - 4 * m, by linear_combination (2 * r + b + p * s) * hs - 4 * hm, ?_⟩
    have h := Int.sq_emod_four s
    omega
  · rintro ⟨e, he, he'⟩
    -- `p e - b` is even, as `b² - 4n = p² e`, so `r = (p e - b) / 2` has `2r + b = p e`
    obtain ⟨r, hr⟩ : Even (p * e - b) := by
      have h : Even (b ^ 2 - 4 * n) ↔ Even (p ^ 2 * e) := by rw [he]
      simp [parity_simps] at h ⊢
      tauto
    obtain ⟨t, ht⟩ := (four_dvd_sub_sq_iff e).2 he'
    refine ⟨r, ⟨e, by linear_combination -hr⟩, -t, mul_left_cancel₀ (four_ne_zero (α := ℤ)) ?_⟩
    linear_combination (-(2 * r + b + p * e)) * hr - p ^ 2 * ht - he

/-- Every integer is `k + n * q` for some natural number `k < n` and integer `q`, when
`n > 0`. -/
theorem exists_lt_eq_add_mul {n : ℕ} (hn : 0 < n) (m : ℤ) :
    ∃ k < n, ∃ q : ℤ, m = k + n * q := by
  have h0 := emod_nonneg m (by omega : (n : ℤ) ≠ 0)
  have hlt := emod_lt_of_pos m (by omega : (0 : ℤ) < n)
  refine ⟨(m % n).toNat, by omega, m / n, ?_⟩
  rw [toNat_of_nonneg h0, emod_add_mul_ediv]

/-- If `n q + j = m` with `j : Fin n`, then `q` and `j` are the quotient and the remainder of `m`
by `n`. -/
theorem ediv_emod_of_mul_add_fin_eq {n : ℕ} {q m : ℤ} {j : Fin n} (h : (n : ℤ) * q + j = m) :
    m / n = q ∧ m % n = j :=
  (Int.ediv_emod_unique (by exact_mod_cast j.pos)).mpr
    ⟨by rw [← h]; ring, by omega, by exact_mod_cast j.isLt⟩

/-- The quotient of `r < d` by `d` is `0` and its remainder is `r`. -/
theorem divModEquiv_natCast {d : ℕ} [NeZero d] (r : Fin d) : divModEquiv d (r : ℕ) = (0, r) := by
  rw [← Equiv.eq_symm_apply, divModEquiv_symm_apply, zero_mul, zero_add]

/-- Adding `d` to an integer raises its quotient by `d` by one and keeps its remainder. -/
theorem divModEquiv_add_natCast {d : ℕ} [NeZero d] (i : ℤ) :
    divModEquiv d (i + d) = ((divModEquiv d i).1 + 1, (divModEquiv d i).2) := by
  have h := (divModEquiv d).symm_apply_apply i
  rw [divModEquiv_symm_apply] at h
  rw [← Equiv.eq_symm_apply, divModEquiv_symm_apply, add_one_mul, add_right_comm, h]

end Int

namespace TauCeti

/-- **Reflected quotients.** For `x ≤ T` with `T ∤ b x`, `⌊b (T - x) / T⌋ = b - 1 - ⌊b x / T⌋`. -/
theorem natCast_mul_sub_div {T b x : ℕ} (hx : x ≤ T) (h : ¬ T ∣ b * x) :
    ((b * (T - x) / T : ℕ) : ℤ) = b - 1 - (b * x / T : ℕ) := by
  have hT0 : T ≠ 0 := by
    rintro rfl
    exact h (by simp [Nat.le_zero.1 hx])
  have hT : (T : ℤ) ≠ 0 := by exact_mod_cast hT0
  push_cast [Nat.cast_sub hx]
  have hsplit : (b : ℤ) * (T - x) = -(b * x) + b * T := by ring
  have hdvd : ¬ (T : ℤ) ∣ b * x := by exact_mod_cast h
  rw [hsplit, Int.add_mul_ediv_right _ _ hT, Int.neg_ediv]
  simp only [hdvd, ↓reduceIte,
    Int.sign_natCast_of_ne_zero hT0]
  ring

/-- A set stable under adding `h` contains every integer above one of its elements and congruent
to it modulo `h`. -/
theorem mem_of_le_of_modEq {h : ℕ} {A : Set ℤ} {a b : ℤ} (hA : ∀ a ∈ A, a + (h : ℤ) ∈ A)
    (hb : b ∈ A) (hle : b ≤ a) (hmod : b ≡ a [ZMOD h]) : a ∈ A := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hmod
  have := Set.MapsTo.add_nsmul hA k.toNat hb
  rw [nsmul_eq_mul] at this
  convert this using 1
  rcases (Int.natCast_nonneg h).eq_or_lt with hh | hh
  · rw [← hh, zero_mul] at hk
    simp only [← hh, mul_zero, add_zero]
    omega
  · rw [Int.toNat_of_nonneg (nonneg_of_mul_nonneg_right (hk ▸ sub_nonneg.mpr hle) hh)]
    linear_combination hk

/-- If a set of integers stable under adding `h > 0` does not meet the window `[b, b + h)`, it
contains no element below the end of this window. -/
theorem mem_lowerBounds_of_forall_notMem_Ico {h : ℕ} {A : Set ℤ} {b : ℤ} (hh : 0 < h)
    (hA : ∀ a ∈ A, a + (h : ℤ) ∈ A) (hb : ∀ a ∈ Set.Ico b (b + h), a ∉ A) :
    b + h ∈ lowerBounds A := by
  intro a ha
  by_contra! hab
  -- The integer of the window that is congruent to `a` is at least `a`.
  have hh' : (0 : ℤ) < h := by exact_mod_cast hh
  have hlt := Int.emod_lt_of_pos (a - b) hh'
  have hnn := Int.emod_nonneg (a - b) hh'.ne'
  have hle : a ≤ b + (a - b) % h := by
    rcases le_total b a with hba | hba
    · rw [Int.emod_eq_of_lt (by omega) (by omega)]
      omega
    · omega
  exact hb (b + (a - b) % h) (Set.mem_Ico.mpr (by omega)) (mem_of_le_of_modEq hA ha hle
    (Int.modEq_iff_dvd.mpr ⟨-((a - b) / h), by linear_combination Int.emod_add_mul_ediv (a - b) h⟩))

end TauCeti
