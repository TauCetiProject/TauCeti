/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import TauCeti.Algebra.ContinuedFractions.Euclidean
public import TauCeti.Algebra.Order.Floor.Div

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# Hirzebruch–Jung continued fractions of rational numbers

Given integers `0 < r < n`, the **Hirzebruch–Jung (minus) continued fraction**
`n / r = [[b₁, …, bₗ]]` is defined recursively by taking the ceiling quotient
`b₁ = ⌈n / r⌉ ≥ 2` and remainder `r' = b₁ * r - n` (`0 ≤ r' < r`), terminating when
`r' = 0` and otherwise recursing on `(r, r')`:

```text
n / r = b₁ - 1 / (b₂ - 1 / (⋯ - 1 / bₗ)).
```

Equivalently, `n / r` corresponds to the product of `SL₂(ℤ)` step matrices
`∏ i, !![bᵢ, -1; 1, 0]`, whose first column is `(n, r)` in the coprime case (it sends
`(1, 0)` to `(n, r)`). Reversing the list of digits corresponds to transposing-and-conjugating
this matrix product, which replaces `r mod n` by its multiplicative inverse `r' mod n`. Compared
with Mathlib's regular continued fraction `GenContFract.of ((n : ℚ) / r) = [a₀; a₁, a₂, …]`,
each odd-indexed partial quotient `a₂ₖ₊₁` contributes `a₂ₖ₊₁ - 1` copies of `2`, while
even-indexed partial quotients follow Hirzebruch's conversion rule: `a₀ ↦ a₀ + 1` unless it is
the only quotient (a lone `a₀` is kept unchanged), an interior even-indexed `a₂ₖ ↦ a₂ₖ + 2`, and
a final even-indexed `a₂ₖ` (`k ≥ 1`) `↦ a₂ₖ + 1`.

## Main definitions

* `TauCeti.HirzebruchJung.hjExpansion`: the minus continued fraction digit list
  `hjExpansion n r : List ℕ` (totalized to `[]` when `r = 0` or `n ≤ r`).
* `TauCeti.HirzebruchJung.hjLength`: the length of `hjExpansion n r`.
* `TauCeti.HirzebruchJung.hjEval`: rational evaluation `[[b₁, …, bₗ]]` of a digit list.
* `TauCeti.HirzebruchJung.hjStepMatrix`, `TauCeti.HirzebruchJung.hjMatrix`: the
  `SL(2, ℤ)` step matrices `ModularGroup.T ^ b * ModularGroup.S` (`!![b, -1; 1, 0]`) and their
  list product.
* `TauCeti.HirzebruchJung.regToHJ`: Hirzebruch's conversion from Euclidean regular continued
  fraction digits to Hirzebruch–Jung digits.
* `TauCeti.HirzebruchJung.hjSeq`: the linear recurrence `u_{i+2} = b_{i+1} • u_{i+1} - u_i`
  driven by a digit list.

## Main statements

* `TauCeti.HirzebruchJung.two_le_of_mem_hjExpansion`: every digit of `hjExpansion n r` is at
  least `2`.
* `TauCeti.HirzebruchJung.hjEval_hjExpansion`: for `r < n`,
  `hjEval (hjExpansion n r) = n / r`.
* `TauCeti.HirzebruchJung.hjExpansion_mul_left`,
  `TauCeti.HirzebruchJung.hjExpansion_div_gcd`: invariance under common positive scaling.
* `TauCeti.HirzebruchJung.hjExpansion_hjMatrix`,
  `TauCeti.HirzebruchJung.hjMatrix_hjExpansion_col0_eq_div_gcd`,
  `TauCeti.HirzebruchJung.hjMatrix_reverse`: correspondence between `hjExpansion` and the
  first column of `hjMatrix`, and reversal identity for `hjMatrix`.
* `TauCeti.HirzebruchJung.hjExpansion_reverse`: for `r, r' < n` with `r * r' ≡ 1 [MOD n]`,
  `hjExpansion n r' = (hjExpansion n r).reverse`.
* `TauCeti.HirzebruchJung.hjExpansion_one_right`, `TauCeti.HirzebruchJung.hjExpansion_self_sub_one`:
  `n / 1 = [[n]]` and `n / (n - 1) = [[2, …, 2]]`.
* `TauCeti.HirzebruchJung.hjSeq_mul_sub_mul`: the determinant of two solutions of `hjSeq` is
  constant.
* `TauCeti.HirzebruchJung.hjSeq_one_inv_hjEval_length_add_one`: started from `(1, [[L]]⁻¹)`, the
  recurrence on `L` vanishes one step after the last digit.
* `TauCeti.HirzebruchJung.hjSeq_hjExpansion_length`,
  `TauCeti.HirzebruchJung.hjSeq_hjExpansion_length_add_one`: started from `(n, r)`, the
  recurrence on `hjExpansion n r` ends at `gcd n r` and then `0`.
* `TauCeti.HirzebruchJung.hjExpansion_eq_regToHJ_euclidQuotients`,
  `TauCeti.HirzebruchJung.hjExpansion_eq_regToHJ_of_genContFract`: comparison between
  `hjExpansion n r` and `TauCeti.euclidQuotients n r` / Mathlib's `GenContFract.of ((n : ℚ) / r)`.

## References

* F. Hirzebruch, *Hilbert modular surfaces*, L'Enseignement Mathématique 19 (1973), §2.5,
  equation (19).
* W. Fulton, *Introduction to Toric Varieties*, Princeton Univ. Press (1993), §2.6.
-/

public section

namespace TauCeti.HirzebruchJung

open scoped Matrix MatrixGroups

/-! ### Definition and basic properties -/

/-- The Hirzebruch–Jung (minus) continued fraction `[[b₁, …, bₗ]]` of `n / r`, where
`b₁ = n ⌈/⌉ r ≥ 2` and the next remainder is `r' = b₁ * r - n < r`.
Totalized to `[]` when `r = 0` or `n ≤ r`. -/
def hjExpansion (n r : ℕ) : List ℕ :=
  if r = 0 ∨ n ≤ r then []
  else
    let b := n ⌈/⌉ r
    b :: hjExpansion r (b * r - n)
termination_by r
decreasing_by
  have hnot : ¬(r = 0 ∨ n ≤ r) := by assumption
  have hr0 : 0 < r := Nat.pos_of_ne_zero fun h => hnot (Or.inl h)
  exact Nat.ceilDiv_mul_sub_lt hr0

/-- At `r = 0`, `hjExpansion` is empty. -/
@[simp]
theorem hjExpansion_zero (n : ℕ) : hjExpansion n 0 = [] := by
  rw [hjExpansion]
  simp

/-- When `n ≤ r`, `hjExpansion n r` is empty. -/
@[simp]
theorem hjExpansion_eq_nil_of_le {n r : ℕ} (h : n ≤ r) : hjExpansion n r = [] := by
  rw [hjExpansion]
  simp [h]

/-- Recursive step of `hjExpansion` for `0 < r < n`. -/
theorem hjExpansion_of_lt {n r : ℕ} (hr : 0 < r) (h : r < n) :
    hjExpansion n r = (n ⌈/⌉ r) :: hjExpansion r ((n ⌈/⌉ r) * r - n) := by
  rw [hjExpansion]
  have hcond : ¬(r = 0 ∨ n ≤ r) := by omega
  simp [hcond]

/-- `hjExpansion n r` is empty if and only if `r = 0` or `n ≤ r`. -/
@[simp]
theorem hjExpansion_eq_nil_iff {n r : ℕ} : hjExpansion n r = [] ↔ r = 0 ∨ n ≤ r := by
  by_cases h : r = 0 ∨ n ≤ r
  · rcases h with rfl | h
    · simp
    · simp [h]
  · have hr : 0 < r := Nat.pos_of_ne_zero fun hr0 => h (Or.inl hr0)
    have hlt : r < n := Nat.lt_of_not_ge fun hle => h (Or.inr hle)
    simp [hjExpansion_of_lt hr hlt, h]

/-- For `0 < r < n`, `hjExpansion n r` is nonempty. -/
theorem hjExpansion_ne_nil {n r : ℕ} (hr : 0 < r) (h : r < n) : hjExpansion n r ≠ [] := by
  rw [ne_eq, hjExpansion_eq_nil_iff]
  omega

@[elab_as_elim]
private theorem hjExpansion_ind {P : ℕ → ℕ → Prop}
    (hbase : ∀ n r, r = 0 ∨ n ≤ r → P n r)
    (hstep : ∀ n r, 0 < r → r < n →
      n ≤ (n ⌈/⌉ r) * r → (n ⌈/⌉ r) * r - n < r → P r ((n ⌈/⌉ r) * r - n) → P n r)
    (n r : ℕ) : P n r := by
  fun_induction hjExpansion n r with
  | case1 n r h => exact hbase n r h
  | case2 n r h _ ih =>
    have hr0 : 0 < r := Nat.pos_of_ne_zero fun hr => h (Or.inl hr)
    exact hstep n r hr0 (Nat.lt_of_not_ge fun hle => h (Or.inr hle))
      (Nat.mul_comm _ _ ▸ le_smul_ceilDiv (β := ℕ) hr0) (Nat.ceilDiv_mul_sub_lt hr0) ih

/-- Every digit in `hjExpansion n r` is at least `2`. -/
theorem two_le_of_mem_hjExpansion {n r b : ℕ} (hb : b ∈ hjExpansion n r) : 2 ≤ b := by
  induction n, r using hjExpansion_ind generalizing b with
  | hbase n r h => rcases h with rfl | h <;> simp_all
  | hstep n r hr0 hnr _ _ ih =>
    have hb2 : 2 ≤ n ⌈/⌉ r := (Nat.le_ceilDiv_iff_mul_lt hr0).2 (by omega)
    rw [hjExpansion_of_lt hr0 hnr, List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact hb2
    · exact ih hb

/-- The length of the Hirzebruch–Jung continued fraction of `n / r`. -/
def hjLength (n r : ℕ) : ℕ :=
  (hjExpansion n r).length

/-- `hjLength n r` equals `(hjExpansion n r).length`. -/
@[simp]
theorem hjLength_eq_length (n r : ℕ) : hjLength n r = (hjExpansion n r).length := by
  rw [hjLength]

/-- For `0 < r < n`, `hjLength n r` is positive. -/
theorem hjLength_pos {n r : ℕ} (hr : 0 < r) (h : r < n) : 0 < hjLength n r :=
  List.length_pos_of_ne_nil (hjExpansion_ne_nil hr h)

/-! ### Finite examples -/

-- `hjExpansion 3 1 = [3]`
example : hjExpansion 3 1 = [3] := by
  rw [hjExpansion_of_lt (by omega) (by omega)]
  norm_num [Nat.ceilDiv_eq_add_pred_div]

-- `hjExpansion 3 2 = [2, 2]`
example : hjExpansion 3 2 = [2, 2] := by
  rw [hjExpansion_of_lt (by omega) (by omega)]
  norm_num [Nat.ceilDiv_eq_add_pred_div]
  rw [hjExpansion_of_lt (by omega) (by omega)]
  norm_num [Nat.ceilDiv_eq_add_pred_div]

-- `hjExpansion 5 2 = [3, 2]`
example : hjExpansion 5 2 = [3, 2] := by
  rw [hjExpansion_of_lt (by omega) (by omega)]
  norm_num [Nat.ceilDiv_eq_add_pred_div]
  rw [hjExpansion_of_lt (by omega) (by omega)]
  norm_num [Nat.ceilDiv_eq_add_pred_div]

-- `hjExpansion 5 3 = [2, 3]`
example : hjExpansion 5 3 = [2, 3] := by
  rw [hjExpansion_of_lt (by omega) (by omega)]
  norm_num [Nat.ceilDiv_eq_add_pred_div]
  rw [hjExpansion_of_lt (by omega) (by omega)]
  norm_num [Nat.ceilDiv_eq_add_pred_div]

-- `hjExpansion 6 5 = [2, 2, 2, 2, 2]`
example : hjExpansion 6 5 = [2, 2, 2, 2, 2] := by
  rw [hjExpansion_of_lt (by omega) (by omega)]; norm_num [Nat.ceilDiv_eq_add_pred_div]
  rw [hjExpansion_of_lt (by omega) (by omega)]; norm_num [Nat.ceilDiv_eq_add_pred_div]
  rw [hjExpansion_of_lt (by omega) (by omega)]; norm_num [Nat.ceilDiv_eq_add_pred_div]
  rw [hjExpansion_of_lt (by omega) (by omega)]; norm_num [Nat.ceilDiv_eq_add_pred_div]
  rw [hjExpansion_of_lt (by omega) (by omega)]; norm_num [Nat.ceilDiv_eq_add_pred_div]

-- `hjExpansion 12 5 = [3, 2, 3]`
example : hjExpansion 12 5 = [3, 2, 3] := by
  rw [hjExpansion_of_lt (by omega) (by omega)]; norm_num [Nat.ceilDiv_eq_add_pred_div]
  rw [hjExpansion_of_lt (by omega) (by omega)]; norm_num [Nat.ceilDiv_eq_add_pred_div]
  rw [hjExpansion_of_lt (by omega) (by omega)]; norm_num [Nat.ceilDiv_eq_add_pred_div]

-- `hjExpansion 12 7 = [2, 4, 2]`
example : hjExpansion 12 7 = [2, 4, 2] := by
  rw [hjExpansion_of_lt (by omega) (by omega)]; norm_num [Nat.ceilDiv_eq_add_pred_div]
  rw [hjExpansion_of_lt (by omega) (by omega)]; norm_num [Nat.ceilDiv_eq_add_pred_div]
  rw [hjExpansion_of_lt (by omega) (by omega)]; norm_num [Nat.ceilDiv_eq_add_pred_div]

/-! ### Rational evaluation -/

/-- Evaluate a Hirzebruch–Jung digit list `[[b₁, …, bₗ]]` in `ℚ`:
`[] ↦ 0`, `[b] ↦ b`, and `b :: c :: cs ↦ b - ([[c, …]])⁻¹`. -/
def hjEval : List ℕ → ℚ
  | [] => 0
  | [b] => (b : ℚ)
  | b :: c :: cs => (b : ℚ) - (hjEval (c :: cs))⁻¹

@[simp]
theorem hjEval_nil : hjEval [] = 0 := by
  rw [hjEval]

@[simp]
theorem hjEval_singleton (b : ℕ) : hjEval [b] = (b : ℚ) := by
  rw [hjEval]

/-- Evaluation of a list of length at least two. -/
@[simp]
theorem hjEval_cons_cons (b c : ℕ) (cs : List ℕ) :
    hjEval (b :: c :: cs) = (b : ℚ) - (hjEval (c :: cs))⁻¹ := by
  rw [hjEval]

/-- Evaluation of `b :: cs` (using `0⁻¹ = 0` in `ℚ` when `cs = []`). -/
theorem hjEval_cons (b : ℕ) (cs : List ℕ) :
    hjEval (b :: cs) = (b : ℚ) - (hjEval cs)⁻¹ := by
  cases cs with
  | nil => simp
  | cons c cs' => rw [hjEval]

/-- Every nonempty list of integers at least `2` evaluates to a rational strictly greater
than `1`. -/
theorem one_lt_hjEval {L : List ℕ} (hL : L ≠ []) (hb : ∀ b ∈ L, 2 ≤ b) :
    1 < hjEval L := by
  induction L with
  | nil => exact (hL rfl).elim
  | cons b cs ih =>
    have hb2 : (2 : ℚ) ≤ b := by exact_mod_cast hb b (by simp)
    cases cs with
    | nil =>
      rw [hjEval_singleton]
      linarith
    | cons c cs' =>
      have hih : 1 < hjEval (c :: cs') :=
        ih (by simp) fun x hx => hb x (by simp [hx])
      have hinv : (hjEval (c :: cs'))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hih
      rw [hjEval_cons_cons]
      linarith

/-- For `r < n`, the Hirzebruch–Jung expansion `hjExpansion n r` evaluates back to `n / r`. -/
theorem hjEval_hjExpansion {n r : ℕ} (h : r < n) :
    hjEval (hjExpansion n r) = (n : ℚ) / r := by
  induction n, r using hjExpansion_ind with
  | hbase n r hbase =>
    rcases hbase with rfl | hle
    · simp
    · omega
  | hstep n r hr0 hnr hnb hr'lt ih =>
    rw [hjExpansion_of_lt hr0 hnr]
    set b := n ⌈/⌉ r
    set r' := b * r - n
    have hbQ : (b : ℚ) * r - r' = n := by
      have hsum : r' + n = b * r := by omega
      have hsumQ : (r' : ℚ) + n = b * r := by exact_mod_cast hsum
      linarith
    rcases Nat.eq_zero_or_pos r' with hr'0 | hr'pos
    · have hbn : b * r = n := by omega
      rw [hr'0, hjExpansion_zero, hjEval_singleton]
      have hbnQ : (b : ℚ) * r = n := by exact_mod_cast hbn
      have hrQ : (r : ℚ) ≠ 0 := by exact_mod_cast hr0.ne'
      field_simp
      exact hbnQ
    · rw [hjEval_cons, ih hr'lt]
      have hrQ : (r : ℚ) ≠ 0 := by exact_mod_cast hr0.ne'
      have _ : (r' : ℚ) ≠ 0 := by exact_mod_cast hr'pos.ne'
      field_simp
      linarith

/-! ### Scaling invariance -/

/-- `hjExpansion` is invariant under multiplying both arguments by a nonzero natural number. -/
theorem hjExpansion_mul_left (k n r : ℕ) (hk : k ≠ 0) :
    hjExpansion (k * n) (k * r) = hjExpansion n r := by
  have hk0 : 0 < k := Nat.pos_of_ne_zero hk
  induction n, r using hjExpansion_ind with
  | hbase n r h =>
    rcases h with rfl | h
    · simp
    · rw [hjExpansion_eq_nil_of_le h, hjExpansion_eq_nil_of_le (Nat.mul_le_mul_left k h)]
  | hstep n r hr0 hnr hnb hr'lt ih =>
    have hknr : k * r < k * n := Nat.mul_lt_mul_of_pos_left hnr hk0
    set b := n ⌈/⌉ r
    have hlow0 : b * r < n + r := (Nat.le_ceilDiv_iff_mul_lt hr0).1 le_rfl
    have hkr : 0 < k * r := Nat.mul_pos hk0 hr0
    have hmul : b * (k * r) = k * (b * r) := mul_left_comm b k r
    have hceil : (k * n) ⌈/⌉ (k * r) = b :=
      (Nat.ceilDiv_eq_iff hkr).mpr (by rw [hmul]; exact ⟨by nlinarith, by nlinarith⟩)
    rw [hjExpansion_of_lt hkr hknr, hjExpansion_of_lt hr0 hnr, hceil]
    have hrem : b * (k * r) - k * n = k * (b * r - n) := by
      rw [hmul, ← Nat.mul_sub_left_distrib]
    rw [hrem, ih]

/-- Dividing both arguments by `Nat.gcd n r` preserves `hjExpansion`. -/
theorem hjExpansion_div_gcd (n r : ℕ) :
    hjExpansion (n / n.gcd r) (r / n.gcd r) = hjExpansion n r := by
  set d := n.gcd r
  rcases Nat.eq_zero_or_pos d with hd | hd
  · have hn0 : n = 0 := (Nat.gcd_eq_zero_iff.mp hd).1
    have hr0 : r = 0 := (Nat.gcd_eq_zero_iff.mp hd).2
    simp [hn0, hr0]
  · have hmul := hjExpansion_mul_left d (n / d) (r / d) hd.ne'
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left n r),
      Nat.mul_div_cancel' (Nat.gcd_dvd_right n r)] at hmul
    exact hmul.symm

/-! ### Matrix representation and reversal symmetry -/

/-- The `SL(2, ℤ)` step matrix `ModularGroup.T ^ b * ModularGroup.S`, with underlying matrix
`!![b, -1; 1, 0]`. -/
def hjStepMatrix (b : ℤ) : SL(2, ℤ) :=
  ModularGroup.T ^ b * ModularGroup.S

theorem hjStepMatrix_def (b : ℤ) : hjStepMatrix b = ModularGroup.T ^ b * ModularGroup.S :=
  (rfl)

/-- Underlying `2 × 2` matrix of `hjStepMatrix b`. -/
theorem coe_hjStepMatrix (b : ℤ) :
    (hjStepMatrix b : Matrix (Fin 2) (Fin 2) ℤ) = !![b, -1; 1, 0] := by
  rw [hjStepMatrix, Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow,
    ModularGroup.coe_S, Matrix.mul_fin_two]
  simp

@[simp]
theorem hjStepMatrix_zero_zero (b : ℤ) : hjStepMatrix b 0 0 = b := by
  simp [coe_hjStepMatrix]

@[simp]
theorem hjStepMatrix_zero_one (b : ℤ) : hjStepMatrix b 0 1 = -1 := by
  simp [coe_hjStepMatrix]

@[simp]
theorem hjStepMatrix_one_zero (b : ℤ) : hjStepMatrix b 1 0 = 1 := by
  simp [coe_hjStepMatrix]

@[simp]
theorem hjStepMatrix_one_one (b : ℤ) : hjStepMatrix b 1 1 = 0 := by
  simp [coe_hjStepMatrix]

/-- The `SL(2, ℤ)` matrix product `∏ b ∈ L, ModularGroup.T ^ (b : ℤ) * ModularGroup.S`
associated with a digit list `L`. -/
def hjMatrix (L : List ℕ) : SL(2, ℤ) :=
  (L.map fun b => hjStepMatrix (b : ℤ)).prod

@[simp]
theorem hjMatrix_nil : hjMatrix [] = 1 := by
  simp [hjMatrix]

@[simp]
theorem hjMatrix_cons (b : ℕ) (L : List ℕ) :
    hjMatrix (b :: L) = hjStepMatrix (b : ℤ) * hjMatrix L := by
  simp [hjMatrix]

@[simp]
theorem hjMatrix_append (L₁ L₂ : List ℕ) :
    hjMatrix (L₁ ++ L₂) = hjMatrix L₁ * hjMatrix L₂ := by
  simp [hjMatrix]

/-- The `(0, 0)` entry of `hjStepMatrix b * M`. -/
@[simp]
theorem hjStepMatrix_mul_apply_zero_zero (b : ℤ) (M : SL(2, ℤ)) :
    (hjStepMatrix b * M) 0 0 = b * M 0 0 - M 1 0 := by
  simp [Matrix.SpecialLinearGroup.coe_mul, coe_hjStepMatrix, Matrix.mul_apply,
    Fin.sum_univ_two, sub_eq_add_neg]

/-- The `(0, 1)` entry of `hjStepMatrix b * M`. -/
@[simp]
theorem hjStepMatrix_mul_apply_zero_one (b : ℤ) (M : SL(2, ℤ)) :
    (hjStepMatrix b * M) 0 1 = b * M 0 1 - M 1 1 := by
  simp [Matrix.SpecialLinearGroup.coe_mul, coe_hjStepMatrix, Matrix.mul_apply,
    Fin.sum_univ_two, sub_eq_add_neg]

/-- The `(1, 0)` entry of `hjStepMatrix b * M`. -/
@[simp]
theorem hjStepMatrix_mul_apply_one_zero (b : ℤ) (M : SL(2, ℤ)) :
    (hjStepMatrix b * M) 1 0 = M 0 0 := by
  simp [Matrix.SpecialLinearGroup.coe_mul, coe_hjStepMatrix, Matrix.mul_apply, Fin.sum_univ_two]

/-- The `(1, 1)` entry of `hjStepMatrix b * M`. -/
@[simp]
theorem hjStepMatrix_mul_apply_one_one (b : ℤ) (M : SL(2, ℤ)) :
    (hjStepMatrix b * M) 1 1 = M 0 1 := by
  simp [Matrix.SpecialLinearGroup.coe_mul, coe_hjStepMatrix, Matrix.mul_apply, Fin.sum_univ_two]

/-- Sign and ordering inequalities for the entries of `hjMatrix L` when `L ≠ []` and all digits are
at least `2`. -/
theorem hjMatrix_entries {L : List ℕ} (hL : L ≠ []) (hb : ∀ b ∈ L, 2 ≤ b) :
    0 < hjMatrix L 1 0 ∧ hjMatrix L 1 0 < hjMatrix L 0 0 ∧
      0 < -hjMatrix L 0 1 ∧ 0 ≤ -hjMatrix L 1 1 ∧
      -hjMatrix L 1 1 ≤ -hjMatrix L 0 1 ∧ -hjMatrix L 0 1 < hjMatrix L 0 0 := by
  induction L with
  | nil => exact (hL rfl).elim
  | cons b L ih =>
    have hb2 : (2 : ℤ) ≤ b := by exact_mod_cast hb b (by simp)
    cases L with
    | nil =>
      rw [hjMatrix_cons, hjMatrix_nil, mul_one]
      simp only [hjStepMatrix_zero_zero, hjStepMatrix_zero_one, hjStepMatrix_one_zero,
        hjStepMatrix_one_one, neg_neg, neg_zero]
      omega
    | cons c L' =>
      obtain ⟨h10, h00, h01, h11, h11_01, h01_00⟩ :=
        ih (by simp) fun x hx => hb x (by simp [hx])
      have hdet := Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one (hjMatrix (b :: c :: L'))
      rw [hjMatrix_cons] at hdet ⊢
      simp only [hjStepMatrix_mul_apply_zero_zero, hjStepMatrix_mul_apply_zero_one,
        hjStepMatrix_mul_apply_one_zero, hjStepMatrix_mul_apply_one_one] at hdet ⊢
      set M := hjMatrix (c :: L')
      have hP00 : M 0 0 < b * M 0 0 - M 1 0 := by nlinarith
      have hlt : -(b * M 0 1 - M 1 1) < b * M 0 0 - M 1 0 := by nlinarith
      refine ⟨by omega, hP00, by nlinarith, by omega, by nlinarith, hlt⟩

/-- Recovering `L` as `hjExpansion` of the first column of `hjMatrix L`. -/
theorem hjExpansion_hjMatrix {L : List ℕ} (hb : ∀ b ∈ L, 2 ≤ b) :
    hjExpansion (hjMatrix L 0 0).natAbs (hjMatrix L 1 0).natAbs = L := by
  induction L with
  | nil => simp
  | cons b L ih =>
    have hb2 : 2 ≤ b := hb b (by simp)
    cases L with
    | nil =>
      rw [hjMatrix_cons, hjMatrix_nil, mul_one]
      simp only [hjStepMatrix_zero_zero, hjStepMatrix_one_zero, Int.natAbs_natCast]
      rw [hjExpansion_of_lt (by omega) (by omega)]
      simp
    | cons c L' =>
      obtain ⟨h10, h00, -, -, -, -⟩ :=
        hjMatrix_entries (L := c :: L') (by simp) fun x hx => hb x (by simp [hx])
      have ih_rec := ih fun x hx => hb x (by simp [hx])
      have hP_pos : 0 < b * hjMatrix (c :: L') 0 0 - hjMatrix (c :: L') 1 0 := by
        have : (2 : ℤ) ≤ b := by exact_mod_cast hb2
        nlinarith
      have hQ_nat : ((hjMatrix (b :: c :: L')) 1 0).natAbs = (hjMatrix (c :: L') 0 0).natAbs := by
        rw [hjMatrix_cons, hjStepMatrix_mul_apply_one_zero]
      set p := (hjMatrix (c :: L') 0 0).natAbs
      set q := (hjMatrix (c :: L') 1 0).natAbs
      have hpZ : (p : ℤ) = hjMatrix (c :: L') 0 0 := Int.natAbs_of_nonneg (by omega)
      have hqZ : (q : ℤ) = hjMatrix (c :: L') 1 0 := Int.natAbs_of_nonneg (by omega)
      have hqp : 0 < q ∧ q < p := by omega
      have hqbp : q ≤ b * p := by
        have : p ≤ b * p := Nat.le_mul_of_pos_left p (by omega); omega
      have hP_nat : ((hjMatrix (b :: c :: L')) 0 0).natAbs = b * p - q := by
        zify [hqbp]
        rw [hjMatrix_cons, hjStepMatrix_mul_apply_zero_zero, abs_of_nonneg hP_pos.le, hpZ, hqZ]
      have hlt_pq : p < b * p - q := by
        have : 2 * p ≤ b * p := Nat.mul_le_mul_right p hb2; omega
      have hdiv : (b * p - q) ⌈/⌉ p = b :=
        (Nat.ceilDiv_eq_iff (hqp.1.trans hqp.2)).mpr ⟨Nat.sub_le _ _, by omega⟩
      rw [hP_nat, hQ_nat, hjExpansion_of_lt (hqp.1.trans hqp.2) hlt_pq, hdiv,
        Nat.sub_sub_self hqbp, ih_rec]

/-- When `r < n` and `Nat.Coprime n r`, the first column of `hjMatrix (hjExpansion n r)`
is `(n, r)`. -/
theorem hjMatrix_hjExpansion_col0 {n r : ℕ} (h : r < n) (hcop : Nat.Coprime n r) :
    hjMatrix (hjExpansion n r) 0 0 = (n : ℤ) ∧
    hjMatrix (hjExpansion n r) 1 0 = (r : ℤ) := by
  induction n, r using hjExpansion_ind with
  | hbase n r hbase =>
    rcases hbase with rfl | hle
    · have hn1 : n = 1 := by simpa using hcop
      simp [hn1]
    · omega
  | hstep n r hr0 hnr hnb hr'lt ih =>
    rw [hjExpansion_of_lt hr0 hnr]
    set b := n ⌈/⌉ r
    set r' := b * r - n
    have hcop' : Nat.Coprime r r' := by
      rw [Nat.Coprime, Nat.gcd_mul_right_sub_right hnb, Nat.gcd_comm]
      exact hcop
    rcases Nat.eq_zero_or_pos r' with hr'0 | _
    · have hbn : b * r = n := by omega
      have hr1 : r = 1 := by
        rw [hr'0] at hcop'
        simpa using hcop'
      subst hr1
      simp only [hr'0, hjExpansion_zero, hjMatrix_cons, hjMatrix_nil, mul_one,
        hjStepMatrix_zero_zero, hjStepMatrix_one_zero, Int.natCast_one, and_true]
      omega
    · obtain ⟨ih0, ih1⟩ := ih hr'lt hcop'
      rw [hjMatrix_cons]
      simp only [hjStepMatrix_mul_apply_zero_zero, hjStepMatrix_mul_apply_one_zero,
        ih0, ih1, and_true]
      dsimp only [r']
      zify [hnb]
      ring

/-- The first column of `hjMatrix (hjExpansion n r)` equals `(n / d, r / d)` for `r < n`,
where `d = Nat.gcd n r`. -/
theorem hjMatrix_hjExpansion_col0_eq_div_gcd {n r : ℕ} (h : r < n) :
    hjMatrix (hjExpansion n r) 0 0 = ((n / n.gcd r : ℕ) : ℤ) ∧
    hjMatrix (hjExpansion n r) 1 0 = ((r / n.gcd r : ℕ) : ℤ) := by
  have hd : 0 < n.gcd r := Nat.gcd_pos_of_pos_left r (Nat.zero_lt_of_lt h)
  have hlt : r / n.gcd r < n / n.gcd r :=
    Nat.div_lt_div_of_lt_of_dvd (Nat.gcd_dvd_left n r) h
  rw [← hjExpansion_div_gcd]
  exact hjMatrix_hjExpansion_col0 hlt (Nat.coprime_div_gcd_div_gcd hd)

/-- Reversing a digit list corresponds to transposing `hjMatrix L` and conjugating by
`!![1, 0; 0, -1]`. -/
theorem hjMatrix_reverse (L : List ℕ) :
    (hjMatrix L.reverse : Matrix (Fin 2) (Fin 2) ℤ) =
      !![(1 : ℤ), 0; 0, -1] * (hjMatrix L : Matrix (Fin 2) (Fin 2) ℤ)ᵀ *
        !![(1 : ℤ), 0; 0, -1] := by
  set S : Matrix (Fin 2) (Fin 2) ℤ := !![(1 : ℤ), 0; 0, -1]
  have hSS : S * S = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply]
  have hSstep (b : ℤ) :
      S * (hjStepMatrix b : Matrix (Fin 2) (Fin 2) ℤ)ᵀ * S = hjStepMatrix b := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [S, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  induction L with
  | nil => simp [hSS]
  | cons b L ih =>
    rw [List.reverse_cons, hjMatrix_append, Matrix.SpecialLinearGroup.coe_mul,
      hjMatrix_cons b L, Matrix.SpecialLinearGroup.coe_mul, Matrix.transpose_mul,
      hjMatrix_cons b [], hjMatrix_nil, mul_one]
    calc
      (hjMatrix L.reverse : Matrix (Fin 2) (Fin 2) ℤ) * hjStepMatrix (b : ℤ)
        = (S * (hjMatrix L : Matrix (Fin 2) (Fin 2) ℤ)ᵀ * S) *
            (S * (hjStepMatrix (b : ℤ) : Matrix (Fin 2) (Fin 2) ℤ)ᵀ * S) := by
          rw [ih, hSstep]
      _ = S * ((hjMatrix L : Matrix (Fin 2) (Fin 2) ℤ)ᵀ * (S * S) *
            (hjStepMatrix (b : ℤ) : Matrix (Fin 2) (Fin 2) ℤ)ᵀ) * S := by
          simp only [Matrix.mul_assoc]
      _ = S * ((hjMatrix L : Matrix (Fin 2) (Fin 2) ℤ)ᵀ *
            (hjStepMatrix (b : ℤ) : Matrix (Fin 2) (Fin 2) ℤ)ᵀ) * S := by
          rw [hSS, Matrix.mul_one]

/-- The `(0, 0)` entry of `hjMatrix L.reverse` equals that of `hjMatrix L`. -/
@[simp]
theorem hjMatrix_reverse_zero_zero (L : List ℕ) :
    hjMatrix L.reverse 0 0 = hjMatrix L 0 0 := by
  have h := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 0) (hjMatrix_reverse L)
  rw [Matrix.eta_fin_two (hjMatrix L : Matrix (Fin 2) (Fin 2) ℤ)ᵀ, Matrix.mul_fin_two,
    Matrix.mul_fin_two] at h
  simpa using h

/-- The `(1, 0)` entry of `hjMatrix L.reverse` equals `-hjMatrix L 0 1`. -/
@[simp]
theorem hjMatrix_reverse_one_zero (L : List ℕ) :
    hjMatrix L.reverse 1 0 = -hjMatrix L 0 1 := by
  have h := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 1 0) (hjMatrix_reverse L)
  rw [Matrix.eta_fin_two (hjMatrix L : Matrix (Fin 2) (Fin 2) ℤ)ᵀ, Matrix.mul_fin_two,
    Matrix.mul_fin_two] at h
  simpa using h

/-- Reversal symmetry of the Hirzebruch–Jung expansion: if `r, r' < n` and `r * r' ≡ 1 [MOD n]`,
then `hjExpansion n r' = (hjExpansion n r).reverse`. -/
theorem hjExpansion_reverse {n r r' : ℕ} (hr : r < n) (hr' : r' < n)
    (hmod : r * r' ≡ 1 [MOD n]) :
    hjExpansion n r' = (hjExpansion n r).reverse := by
  by_cases h0 : r = 0 ∨ r' = 0
  · have hmul0 : r * r' = 0 := by rcases h0 with rfl | rfl <;> simp
    have hn1 : n = 1 :=
      Nat.eq_one_of_dvd_one (Nat.modEq_zero_iff_dvd.mp (by simpa [hmul0] using hmod.symm))
    subst hn1
    have hr0 : r = 0 := by omega
    have hr'0 : r' = 0 := by omega
    simp [hr0, hr'0]
  · have hr0 : 0 < r := Nat.pos_of_ne_zero fun h => h0 (Or.inl h)
    have hcop : Nat.Coprime n r := (Nat.coprime_of_mul_modEq_one r' hmod).symm
    set L := hjExpansion n r
    have hL : L ≠ [] := hjExpansion_ne_nil hr0 hr
    have hb : ∀ b ∈ L, 2 ≤ b := fun _ hb => two_le_of_mem_hjExpansion hb
    obtain ⟨hM00, hM10⟩ := hjMatrix_hjExpansion_col0 hr hcop
    obtain ⟨-, -, h01pos, h11nn, -, h01lt⟩ := hjMatrix_entries hL hb
    set s := (-hjMatrix L 0 1).natAbs
    set t := (-hjMatrix L 1 1).natAbs
    have hdet := Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one (hjMatrix L)
    rw [hM00, hM10] at hdet
    have hrs : r * s = n * t + 1 := by
      have hsZ : hjMatrix L 0 1 = -(s : ℤ) := by omega
      have htZ : hjMatrix L 1 1 = -(t : ℤ) := by omega
      rw [hsZ, htZ] at hdet
      exact_mod_cast (by linarith : (r : ℤ) * s = n * t + 1)
    have hsn : s < n := by
      have : (n : ℤ) = hjMatrix L 0 0 := hM00.symm
      exact Int.ofNat_lt.mp (by omega)
    have hs_eq : r' = s := by
      have hrs_mod : s * r ≡ 1 [MOD n] := by rw [mul_comm, hrs, Nat.ModEq, Nat.mul_add_mod]
      have h1 : r' ≡ s * r * r' [MOD n] := by simpa using hrs_mod.symm.mul_right r'
      have hcong : r' ≡ s [MOD n] := h1.trans (by simpa [mul_assoc] using hmod.mul_left s)
      rw [← Nat.mod_eq_of_lt hr', hcong, Nat.mod_eq_of_lt hsn]
    have hrev := hjExpansion_hjMatrix (L := L.reverse) (by simpa using hb)
    have hMrev0 : (hjMatrix L.reverse 0 0).natAbs = n := by
      rw [hjMatrix_reverse_zero_zero, hM00, Int.natAbs_natCast]
    have hMrev1 : (hjMatrix L.reverse 1 0).natAbs = r' := by
      rw [hjMatrix_reverse_one_zero]; exact hs_eq.symm
    rwa [hMrev0, hMrev1] at hrev

/-! ### Two closed forms -/

/-- The expansion of `n / 1` is the single digit `n`, for `1 < n`. -/
theorem hjExpansion_one_right {n : ℕ} (hn : 1 < n) : hjExpansion n 1 = [n] := by
  rw [hjExpansion_of_lt Nat.one_pos hn, ceilDiv_one, mul_one, Nat.sub_self, hjExpansion_zero]

private lemma hjExpansion_replicate_two (k m m' : ℕ) (hm : 0 < m) :
    hjExpansion ((k + 1) * m + m') (k * m + m') =
      List.replicate k 2 ++ hjExpansion (m + m') m' := by
  induction k with
  | zero => simp
  | succ j ih =>
    have hm_add : (j + 2) * m = (j + 1) * m + m := by ring
    have hm_le : (j + 2) * m ≤ 2 * ((j + 1) * m) := by nlinarith
    have hv0 : 0 < (j + 1) * m + m' := by
      have : 1 * m ≤ (j + 1) * m := Nat.mul_le_mul_right m (by omega)
      omega
    have hvu : (j + 1) * m + m' < (j + 2) * m + m' := by omega
    have hdiv : ((j + 2) * m + m') ⌈/⌉ ((j + 1) * m + m') = 2 :=
      (Nat.ceilDiv_eq_iff hv0).mpr ⟨by omega, by omega⟩
    have hrem_le : (j + 2) * m + m' ≤ 2 * ((j + 1) * m + m') := by omega
    have hrem : 2 * ((j + 1) * m + m') - ((j + 2) * m + m') = j * m + m' := by
      zify [hrem_le]
      ring
    have hadd : (j + 1 + 1) * m + m' = (j + 2) * m + m' := by ring
    rw [hadd, hjExpansion_of_lt hv0 hvu, hdiv, hrem, ih]
    simp [List.replicate_succ]

/-- The expansion of `n / (n - 1)` is `n - 1` digits `2`. -/
theorem hjExpansion_self_sub_one (n : ℕ) : hjExpansion n (n - 1) = List.replicate (n - 1) 2 := by
  cases n with
  | zero => simp
  | succ k => simpa using hjExpansion_replicate_two k 1 0 Nat.one_pos

/-! ### The linear recurrence driven by a digit list -/

section Recurrence

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N]

/-- The sequence `u₀ = u`, `u₁ = v`, `u_{i+2} = b_{i+1} • u_{i+1} - u_i` driven by a digit list
`L = [b₁, …, bₗ]`. The entries `u₀, …, u_{ℓ+1}` are the meaningful ones; past the end of the list
the sequence is totalized to stay at `u_{ℓ+1}`.

Started from `(n, r)` on `hjExpansion n r` it runs through the successive remainders of the
Hirzebruch–Jung algorithm (`hjSeq_hjExpansion_length`, `hjSeq_hjExpansion_length_add_one`).
Started from points of the plane it produces the points `Pᵢ` of the resolution of a cyclic
quotient singularity. -/
def hjSeq : List ℕ → M → M → ℕ → M
  | _, u, _, 0 => u
  | [], _, v, _ + 1 => v
  | b :: L, u, v, i + 1 => hjSeq L v (b • v - u) i

@[simp]
theorem hjSeq_zero (L : List ℕ) (u v : M) : hjSeq L u v 0 = u := by
  cases L <;> rfl

@[simp]
theorem hjSeq_nil_add_one (u v : M) (i : ℕ) : hjSeq [] u v (i + 1) = v := (rfl)

@[simp]
theorem hjSeq_cons_add_one (b : ℕ) (L : List ℕ) (u v : M) (i : ℕ) :
    hjSeq (b :: L) u v (i + 1) = hjSeq L v (b • v - u) i := (rfl)

@[simp]
theorem hjSeq_one (L : List ℕ) (u v : M) : hjSeq L u v 1 = v := by
  cases L <;> simp

/-- The defining recurrence `u_{i+2} = b_{i+1} • u_{i+1} - u_i`, for each digit of the list. -/
theorem hjSeq_add_two {L : List ℕ} {i : ℕ} (h : i < L.length) (u v : M) :
    hjSeq L u v (i + 2) = L[i] • hjSeq L u v (i + 1) - hjSeq L u v i := by
  induction L generalizing u v i with
  | nil => simp at h
  | cons b L ih =>
    cases i with
    | zero => simp
    | succ i =>
      rw [List.length_cons] at h
      simp only [hjSeq_cons_add_one, List.getElem_cons_succ]
      exact ih (by omega) _ _

/-- The recurrence is linear: an additive map commutes with it. -/
theorem map_hjSeq (f : M →+ N) (L : List ℕ) (u v : M) (i : ℕ) :
    f (hjSeq L u v i) = hjSeq L (f u) (f v) i := by
  induction L generalizing u v i with
  | nil => cases i <;> simp
  | cons b L ih => cases i <;> simp [ih, map_sub, map_nsmul]

/-- The determinant `xᵢ yᵢ₊₁ - xᵢ₊₁ yᵢ` of two solutions of the recurrence is constant along the
digit list. -/
theorem hjSeq_mul_sub_mul {R : Type*} [CommRing R] {L : List ℕ} {i : ℕ} (hi : i ≤ L.length)
    (x₀ x₁ y₀ y₁ : R) :
    hjSeq L x₀ x₁ i * hjSeq L y₀ y₁ (i + 1) - hjSeq L x₀ x₁ (i + 1) * hjSeq L y₀ y₁ i =
      x₀ * y₁ - x₁ * y₀ := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [hjSeq_add_two (by omega), hjSeq_add_two (by omega), ← ih (by omega)]
    simp only [nsmul_eq_mul]
    ring

private theorem ceilDiv_nsmul_sub_eq_natCast {n r : ℕ} (h : n ≤ n ⌈/⌉ r * r) :
    (n ⌈/⌉ r) • (r : ℤ) - n = ((n ⌈/⌉ r * r - n : ℕ) : ℤ) := by
  rw [nsmul_eq_mul]
  push_cast [h]
  ring

/-- Started from `(n, r)`, the recurrence on `hjExpansion n r` ends at the last nonzero remainder
`gcd n r` of the Hirzebruch–Jung algorithm. -/
theorem hjSeq_hjExpansion_length {n r : ℕ} (h : r < n) :
    hjSeq (hjExpansion n r) (n : ℤ) r (hjExpansion n r).length = n.gcd r := by
  induction n, r using hjExpansion_ind with
  | hbase n r hbase =>
    obtain rfl : r = 0 := by omega
    simp
  | hstep n r hr0 hnr hnb hr'lt ih =>
    rw [hjExpansion_of_lt hr0 hnr, List.length_cons, hjSeq_cons_add_one,
      ceilDiv_nsmul_sub_eq_natCast hnb, ih hr'lt, Nat.gcd_mul_right_sub_right hnb, Nat.gcd_comm]

/-- Started from `(n, r)`, the recurrence on `hjExpansion n r` reaches the remainder `0` one step
after the last digit. -/
theorem hjSeq_hjExpansion_length_add_one {n r : ℕ} (h : r < n) :
    hjSeq (hjExpansion n r) (n : ℤ) r ((hjExpansion n r).length + 1) = 0 := by
  induction n, r using hjExpansion_ind with
  | hbase n r hbase =>
    obtain rfl : r = 0 := by omega
    simp
  | hstep n r hr0 hnr hnb hr'lt ih =>
    rw [hjExpansion_of_lt hr0 hnr, List.length_cons, hjSeq_cons_add_one,
      ceilDiv_nsmul_sub_eq_natCast hnb]
    exact ih hr'lt

/-- **The recurrence started from `(1, [[L]]⁻¹)` vanishes one step after the last digit.** For a
digit list `L = [b₁, …, bₗ]` with every digit at least `2`, the sequence `u₀ = 1`,
`u₁ = [[b₁, …, bₗ]]⁻¹`, `u_{i+2} = b_{i+1} u_{i+1} - u_i` has `u_{ℓ+1} = 0`. -/
theorem hjSeq_one_inv_hjEval_length_add_one {L : List ℕ} (hb : ∀ b ∈ L, 2 ≤ b) :
    hjSeq L (1 : ℚ) (hjEval L)⁻¹ (L.length + 1) = 0 := by
  induction L with
  | nil => simp
  | cons b L ih =>
    have hD : hjEval (b :: L) ≠ 0 := (zero_lt_one.trans (one_lt_hjEval (by simp) hb)).ne'
    -- Each step divides by a tail, `u_{i+1} = u_i [[b_{i+1}, …, bₗ]]⁻¹`, and the empty tail is
    -- `[[]] = 0`, whose inverse is `0` in `ℚ`. Concretely, one step of the recurrence rescales the
    -- starting values `(1, [[L]]⁻¹)` of the tail by `[[b :: L]]⁻¹`.
    have hstep : b • (hjEval (b :: L))⁻¹ - 1 = (hjEval (b :: L))⁻¹ * (hjEval L)⁻¹ := by
      have hc := hjEval_cons b L
      rw [nsmul_eq_mul]
      field_simp
      rw [hc, one_div]
      ring
    have hmap := map_hjSeq (AddMonoidHom.mulLeft (hjEval (b :: L))⁻¹) L 1 (hjEval L)⁻¹
      (L.length + 1)
    simp only [AddMonoidHom.coe_mulLeft, mul_one] at hmap
    rw [List.length_cons, hjSeq_cons_add_one, hstep, ← hmap,
      ih fun c hc => hb c (List.mem_cons_of_mem b hc), mul_zero]

end Recurrence

/-! ### Comparison with regular continued fractions (`GenContFract.of`) -/

/-- Hirzebruch's conversion from a list of regular continued fraction partial quotients
`[a₀, a₁, …, aₖ]` to Hirzebruch–Jung minus continued fraction digits. -/
def regToHJ : List ℕ → List ℕ
  | [] => []
  | [a] => [a]
  | [a, b] => (a + 1) :: List.replicate (b - 1) 2
  | a :: b :: c :: rest =>
      (a + 1) :: List.replicate (b - 1) 2 ++ regToHJ ((c + 1) :: rest)
termination_by L => L.length

@[simp]
theorem regToHJ_nil : regToHJ [] = [] := by
  rw [regToHJ]

@[simp]
theorem regToHJ_singleton (a : ℕ) : regToHJ [a] = [a] := by
  rw [regToHJ]

@[simp]
theorem regToHJ_pair (a b : ℕ) :
    regToHJ [a, b] = (a + 1) :: List.replicate (b - 1) 2 := by
  rw [regToHJ]

@[simp]
theorem regToHJ_cons_cons_cons (a b c : ℕ) (rest : List ℕ) :
    regToHJ (a :: b :: c :: rest) =
      (a + 1) :: List.replicate (b - 1) 2 ++ regToHJ ((c + 1) :: rest) := by
  rw [regToHJ]

private lemma hjExpansion_mod_step {n r : ℕ} (hr0 : 0 < r) (h : r < n) (hm0 : 0 < n % r) :
    hjExpansion n r =
      (n / r + 1) :: List.replicate (r / (n % r) - 1) 2 ++
        hjExpansion (n % r + r % (n % r)) (r % (n % r)) := by
  set a₀ := n / r
  set m := n % r
  have hdiv : n = a₀ * r + m := by rw [mul_comm]; exact (Nat.div_add_mod n r).symm
  have hm_lt : m < r := Nat.mod_lt n hr0
  have ha₁ : 1 ≤ r / m := Nat.div_pos hm_lt.le hm0
  set a₁ := r / m
  set m' := r % m
  have hr_div : r = a₁ * m + m' := by rw [mul_comm]; exact (Nat.div_add_mod r m).symm
  have ha₀r : (a₀ + 1) * r = a₀ * r + r := by ring
  have hceil : n ⌈/⌉ r = a₀ + 1 :=
    (Nat.ceilDiv_eq_iff hr0).mpr ⟨by omega, by omega⟩
  have hrem : (a₀ + 1) * r - n = r - m := by omega
  have hr_eq : r = ((a₁ - 1) + 1) * m + m' := by rw [Nat.sub_add_cancel ha₁]; exact hr_div
  have hrm_eq : r - m = (a₁ - 1) * m + m' := by
    zify [hm_lt.le, ha₁]; nlinarith
  rw [hjExpansion_of_lt hr0 h, hceil, hrem, hrm_eq, hr_eq,
    hjExpansion_replicate_two (a₁ - 1) m m' hm0, List.cons_append]

/-- For `r < n`, `hjExpansion n r` equals `regToHJ (TauCeti.euclidQuotients n r)`. -/
theorem hjExpansion_eq_regToHJ_euclidQuotients {n r : ℕ} (h : r < n) :
    hjExpansion n r = regToHJ (TauCeti.euclidQuotients n r) := by
  induction r using Nat.strong_induction_on generalizing n with
  | ind r ih =>
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · simp
    · set a₀ := n / r with ha₀
      set m := n % r with hm
      have hm_lt : m < r := Nat.mod_lt n hr0
      rw [TauCeti.euclidQuotients_of_pos hr0]
      rcases Nat.eq_zero_or_pos m with hm0 | hm0
      · have hnr : n = a₀ * r := by
          rw [ha₀, mul_comm]
          exact (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (hm ▸ hm0))).symm
        rw [← hm, hm0, TauCeti.euclidQuotients_zero, regToHJ_singleton,
          hjExpansion_of_lt hr0 h]
        have hceil : n ⌈/⌉ r = a₀ := by
          rw [hnr, mul_comm a₀ r]
          exact smul_ceilDiv hr0 a₀
        rw [hceil, ← hnr, Nat.sub_self, hjExpansion_zero]
      · rw [hjExpansion_mod_step hr0 h hm0, TauCeti.euclidQuotients_of_pos hm0, ← hm]
        set m' := r % m
        rcases Nat.eq_zero_or_pos m' with hm'0 | hm'0
        · rw [hm'0, TauCeti.euclidQuotients_zero, regToHJ_pair, hjExpansion_zero,
            List.append_nil]
        · rw [TauCeti.euclidQuotients_of_pos hm'0, regToHJ_cons_cons_cons]
          congr 2
          have hm'_lt_r : m' < r := lt_of_lt_of_le (Nat.mod_lt r hm0) (Nat.le_of_lt hm_lt)
          have ih' := ih m' hm'_lt_r (n := m + m') (by omega)
          rw [TauCeti.euclidQuotients_of_pos hm'0, Nat.add_div_right _ hm'0,
            Nat.add_mod_right m m'] at ih'
          exact ih'

/-- Comparison with Mathlib's regular continued fraction: for `0 < r < n`, if
`GenContFract.of ((n : ℚ) / r)` has head `a₀` and partial denominators `as`, then
`hjExpansion n r = regToHJ (a₀ :: as)`. -/
theorem hjExpansion_eq_regToHJ_of_genContFract {n r a₀ : ℕ} {as : List ℕ}
    (hr : 0 < r) (h : r < n)
    (hh : (GenContFract.of ((n : ℚ) / r)).h = (a₀ : ℤ))
    (has : ∀ k : ℕ,
      (GenContFract.of ((n : ℚ) / r)).partDens.get? k = as[k]?.map (Nat.cast : ℕ → ℚ)) :
    hjExpansion n r = regToHJ (a₀ :: as) := by
  have ha₀ : a₀ = n / r := by
    rw [GenContFract.of_h_eq_headD_euclidQuotients, TauCeti.euclidQuotients_of_pos hr] at hh
    exact_mod_cast hh.symm
  have has_eq : as = (TauCeti.euclidQuotients n r).tail := by
    apply List.ext_getElem?
    intro k
    have hk :=
      (has k).symm.trans (GenContFract.of_partDens_get?_eq_tail_euclidQuotients n r k)
    exact Option.map_injective Nat.cast_injective hk
  rw [hjExpansion_eq_regToHJ_euclidQuotients h, TauCeti.euclidQuotients_of_pos hr]
  rw [TauCeti.euclidQuotients_of_pos hr, List.tail_cons] at has_eq
  rw [ha₀, has_eq]

end TauCeti.HirzebruchJung

