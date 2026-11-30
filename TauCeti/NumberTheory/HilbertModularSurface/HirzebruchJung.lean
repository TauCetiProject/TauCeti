/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Rat.Floor
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import TauCeti.Algebra.ContinuedFractions.Euclidean
public import TauCeti.Algebra.Order.Floor.Div
public import TauCeti.Data.Nat.GCD

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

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

* `TauCeti.HilbertModularSurface.hjExpansion`: the minus continued fraction digit list
  `hjExpansion n r : List ℕ` (totalized to `[]` when `r = 0` or `n ≤ r`).
* `TauCeti.HilbertModularSurface.hjLength`: the length of `hjExpansion n r`.
* `TauCeti.HilbertModularSurface.hjEval`: rational evaluation `[[b₁, …, bₗ]]` of a digit list.
* `TauCeti.HilbertModularSurface.hjStepMatrix`, `TauCeti.HilbertModularSurface.hjMatrix`: the
  `SL(2, ℤ)` step matrices `ModularGroup.T ^ b * ModularGroup.S` (`!![b, -1; 1, 0]`) and their
  list product.
* `TauCeti.HilbertModularSurface.regToHJ`: Hirzebruch's conversion from Euclidean regular continued
  fraction digits to Hirzebruch–Jung digits.

## Main statements

* `TauCeti.HilbertModularSurface.two_le_mem_hjExpansion`: every digit of `hjExpansion n r` is at
  least `2`.
* `TauCeti.HilbertModularSurface.hjEval_hjExpansion`: for `r < n`,
  `hjEval (hjExpansion n r) = n / r`.
* `TauCeti.HilbertModularSurface.hjExpansion_mul_left`,
  `TauCeti.HilbertModularSurface.hjExpansion_div_gcd`: invariance under common positive scaling.
* `TauCeti.HilbertModularSurface.hjExpansion_hjMatrix`,
  `TauCeti.HilbertModularSurface.hjMatrix_hjExpansion_col0_eq_div_gcd`,
  `TauCeti.HilbertModularSurface.hjMatrix_reverse`: correspondence between `hjExpansion` and the
  first column of `hjMatrix`, and reversal identity for `hjMatrix`.
* `TauCeti.HilbertModularSurface.hjExpansion_reverse`: for `r, r' < n` with `r * r' ≡ 1 [MOD n]`,
  `hjExpansion n r' = (hjExpansion n r).reverse`.
* `TauCeti.HilbertModularSurface.hjExpansion_eq_regToHJ_regCF`,
  `TauCeti.HilbertModularSurface.hjExpansion_eq_regToHJ_of_genContFract`: comparison between
  `hjExpansion n r` and `GenContFract.regCF n r` / Mathlib's `GenContFract.of ((n : ℚ) / r)`.

## References

* F. Hirzebruch, *Hilbert modular surfaces*, L'Enseignement Mathématique 19 (1973), §2.5,
  equation (19).
* W. Fulton, *Introduction to Toric Varieties*, Princeton Univ. Press (1993), §2.6.
-/

public section

namespace TauCeti.HilbertModularSurface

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
theorem hjExpansion_of_le {n r : ℕ} (h : n ≤ r) : hjExpansion n r = [] := by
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

/-- Every digit in `hjExpansion n r` is at least `2`. -/
theorem two_le_mem_hjExpansion {n r b : ℕ} (hb : b ∈ hjExpansion n r) : 2 ≤ b := by
  induction r using Nat.strong_induction_on generalizing n with
  | ind r ih =>
    by_cases h : r = 0 ∨ n ≤ r
    · rcases h with rfl | h
      · simp at hb
      · simp [h] at hb
    · have hr0 : 0 < r := Nat.pos_of_ne_zero fun hr => h (Or.inl hr)
      have hnr : r < n := Nat.lt_of_not_ge fun hle => h (Or.inr hle)
      have hlt : (n ⌈/⌉ r) * r - n < r := Nat.ceilDiv_mul_sub_lt hr0
      have hb2 : 2 ≤ n ⌈/⌉ r := (Nat.le_ceilDiv_iff_mul_lt hr0).2 (by omega)
      rw [hjExpansion_of_lt hr0 hnr, List.mem_cons] at hb
      rcases hb with rfl | hb
      · exact hb2
      · exact ih ((n ⌈/⌉ r) * r - n) hlt hb

/-- The length of the Hirzebruch–Jung continued fraction of `n / r`. -/
@[expose]
def hjLength (n r : ℕ) : ℕ :=
  (hjExpansion n r).length

@[simp]
theorem hjLength_zero (n : ℕ) : hjLength n 0 = 0 := by
  simp [hjLength]

@[simp]
theorem hjLength_of_le {n r : ℕ} (h : n ≤ r) : hjLength n r = 0 := by
  simp [hjLength, h]

@[simp]
theorem hjLength_eq_zero_iff {n r : ℕ} : hjLength n r = 0 ↔ r = 0 ∨ n ≤ r := by
  simp [hjLength]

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
  induction r using Nat.strong_induction_on generalizing n with
  | ind r ih =>
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · simp
    · rw [hjExpansion_of_lt hr0 h]
      set b := n ⌈/⌉ r
      set r' := b * r - n
      have hnb : n ≤ b * r := Nat.le_ceilDiv_mul hr0
      have hr'lt : r' < r := Nat.ceilDiv_mul_sub_lt hr0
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
      · rw [hjEval_cons, ih r' hr'lt hr'lt]
        have hrQ : (r : ℚ) ≠ 0 := by exact_mod_cast hr0.ne'
        have _ : (r' : ℚ) ≠ 0 := by exact_mod_cast hr'pos.ne'
        field_simp
        linarith

/-! ### Scaling invariance -/

/-- `hjExpansion` is invariant under multiplying both arguments by a nonzero natural number. -/
theorem hjExpansion_mul_left (k n r : ℕ) (hk : k ≠ 0) :
    hjExpansion (k * n) (k * r) = hjExpansion n r := by
  have hk0 : 0 < k := Nat.pos_of_ne_zero hk
  induction r using Nat.strong_induction_on generalizing n with
  | ind r ih =>
    by_cases h : r = 0 ∨ n ≤ r
    · rcases h with rfl | h
      · simp
      · rw [hjExpansion_of_le h, hjExpansion_of_le (Nat.mul_le_mul_left k h)]
    · have hr0 : 0 < r := Nat.pos_of_ne_zero fun hr => h (Or.inl hr)
      have hnr : r < n := Nat.lt_of_not_ge fun hle => h (Or.inr hle)
      have hknr : k * r < k * n := Nat.mul_lt_mul_of_pos_left hnr hk0
      set b := n ⌈/⌉ r
      have hr'lt : b * r - n < r := Nat.ceilDiv_mul_sub_lt hr0
      have hlow0 : b * r < n + r := (Nat.le_ceilDiv_iff_mul_lt hr0).1 le_rfl
      have hnb : n ≤ b * r := Nat.le_ceilDiv_mul hr0
      have hkr : 0 < k * r := Nat.mul_pos hk0 hr0
      have hceil : (k * n) ⌈/⌉ (k * r) = b := by
        refine (Nat.ceilDiv_eq_iff hkr).mpr ⟨?_, ?_⟩
        · have : b * (k * r) = k * (b * r) := by ring
          nlinarith
        · have : b * (k * r) = k * (b * r) := by ring
          nlinarith
      rw [hjExpansion_of_lt hkr hknr, hjExpansion_of_lt hr0 hnr, hceil]
      have hrem : b * (k * r) - k * n = k * (b * r - n) := by
        have : b * (k * r) = k * (b * r) := by ring
        rw [this, ← Nat.mul_sub_left_distrib]
      rw [hrem, ih (b * r - n) hr'lt r]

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
      have hdet : (hjMatrix (b :: c :: L') : Matrix (Fin 2) (Fin 2) ℤ).det = 1 :=
        Matrix.SpecialLinearGroup.det_coe _
      rw [Matrix.det_fin_two] at hdet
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

/-- The first column of `hjMatrix (hjExpansion n r)` equals `(n / d, r / d)` for `r < n`,
where `d = Nat.gcd n r`. -/
theorem hjMatrix_hjExpansion_col0_eq_div_gcd {n r : ℕ} (h : r < n) :
    hjMatrix (hjExpansion n r) 0 0 = ((n / n.gcd r : ℕ) : ℤ) ∧
    hjMatrix (hjExpansion n r) 1 0 = ((r / n.gcd r : ℕ) : ℤ) := by
  induction r using Nat.strong_induction_on generalizing n with
  | ind r ih =>
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp [Nat.div_self h]
    · rw [hjExpansion_of_lt hr h]
      set b := n ⌈/⌉ r
      set r' := b * r - n
      have hnb : n ≤ b * r := Nat.le_ceilDiv_mul hr
      have hr'lt : r' < r := Nat.ceilDiv_mul_sub_lt hr
      rcases Nat.eq_zero_or_pos r' with hr'0 | _
      · have hbn : b * r = n := by omega
        have hd : n.gcd r = r := by rw [← hbn]; exact Nat.gcd_mul_left_left b r
        rw [hr'0, hjExpansion_zero, hjMatrix_cons, hjMatrix_nil, mul_one, hd, Nat.div_self hr]
        simp only [hjStepMatrix_zero_zero, hjStepMatrix_one_zero, Int.natCast_one, and_true]
        rw [← hbn, Nat.mul_div_cancel b hr]
      · obtain ⟨ih0, ih1⟩ := ih r' hr'lt hr'lt
        have hgcd : r.gcd r' = n.gcd r := Nat.gcd_mul_sub_eq hnb
        set d := n.gcd r
        have hd0 : 0 < d := Nat.gcd_pos_of_pos_right n hr
        have hdr : d * (r / d) = r := Nat.mul_div_cancel' (Nat.gcd_dvd_right n r)
        have hdr' : d * (r' / d) = r' := Nat.mul_div_cancel' (hgcd ▸ Nat.gcd_dvd_right r r')
        have hdn : d * (n / d) = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n r)
        have hsub_le : r' / d ≤ b * (r / d) := by
          apply Nat.le_of_mul_le_mul_left _ hd0
          rw [hdr', mul_left_comm, hdr]; exact Nat.sub_le (b * r) n
        have hdiv_eq : b * (r / d) - r' / d = n / d := by
          apply Nat.eq_of_mul_eq_mul_left hd0
          rw [Nat.mul_sub_left_distrib, mul_left_comm, hdr, hdr', hdn]; omega
        rw [hjMatrix_cons]
        simp only [hjStepMatrix_mul_apply_zero_zero, hjStepMatrix_mul_apply_one_zero,
          ih0, ih1, hgcd, and_true]
        zify [hsub_le]; exact_mod_cast hdiv_eq

/-- When `r < n` and `Nat.Coprime n r`, the first column of `hjMatrix (hjExpansion n r)`
is `(n, r)`. -/
theorem hjMatrix_hjExpansion_col0 {n r : ℕ} (h : r < n) (hcop : Nat.Coprime n r) :
    hjMatrix (hjExpansion n r) 0 0 = (n : ℤ) ∧
    hjMatrix (hjExpansion n r) 1 0 = (r : ℤ) := by
  have hcol := hjMatrix_hjExpansion_col0_eq_div_gcd h
  rw [hcop.gcd_eq_one, Nat.div_one, Nat.div_one] at hcol
  exact hcol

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
    rw [List.reverse_cons, hjMatrix_append, Matrix.SpecialLinearGroup.coe_mul]
    nth_rw 2 [hjMatrix_cons]
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.transpose_mul, hjMatrix_cons, hjMatrix_nil,
      mul_one]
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
theorem hjMatrix_reverse_zero_zero (L : List ℕ) :
    hjMatrix L.reverse 0 0 = hjMatrix L 0 0 := by
  have h := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 0) (hjMatrix_reverse L)
  rw [Matrix.eta_fin_two (hjMatrix L : Matrix (Fin 2) (Fin 2) ℤ)ᵀ, Matrix.mul_fin_two,
    Matrix.mul_fin_two] at h
  simpa using h

/-- The `(1, 0)` entry of `hjMatrix L.reverse` equals `-hjMatrix L 0 1`. -/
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
    have hb : ∀ b ∈ L, 2 ≤ b := fun _ hb => two_le_mem_hjExpansion hb
    obtain ⟨hM00, hM10⟩ := hjMatrix_hjExpansion_col0 hr hcop
    obtain ⟨-, -, h01pos, h11nn, -, h01lt⟩ := hjMatrix_entries hL hb
    set s := (-hjMatrix L 0 1).natAbs
    set t := (-hjMatrix L 1 1).natAbs
    have hdet : (hjMatrix L : Matrix (Fin 2) (Fin 2) ℤ).det = 1 :=
      Matrix.SpecialLinearGroup.det_coe _
    rw [Matrix.det_fin_two] at hdet
    change hjMatrix L 0 0 * hjMatrix L 1 1 - hjMatrix L 0 1 * hjMatrix L 1 0 = 1 at hdet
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

private lemma hjExpansion_replicate_two (k m m' : ℕ) (hm : 0 < m) :
    hjExpansion ((k + 1) * m + m') (k * m + m') =
      List.replicate k 2 ++ hjExpansion (m + m') m' := by
  induction k with
  | zero => simp
  | succ j ih =>
    have hv0 : 0 < (j + 1) * m + m' := by
      have : 1 * m ≤ (j + 1) * m := Nat.mul_le_mul_right m (by omega)
      omega
    have hvu : (j + 1) * m + m' < (j + 2) * m + m' := by
      have : (j + 2) * m = (j + 1) * m + m := by ring
      omega
    have hdiv : ((j + 2) * m + m') ⌈/⌉ ((j + 1) * m + m') = 2 := by
      refine (Nat.ceilDiv_eq_iff hv0).mpr ⟨?_, ?_⟩
      · have : (j + 2) * m ≤ 2 * ((j + 1) * m) := by nlinarith
        omega
      · have : (j + 2) * m = (j + 1) * m + m := by ring
        omega
    have hrem_le : (j + 2) * m + m' ≤ 2 * ((j + 1) * m + m') := by
      have : (j + 2) * m ≤ 2 * ((j + 1) * m) := by nlinarith
      omega
    have hrem : 2 * ((j + 1) * m + m') - ((j + 2) * m + m') = j * m + m' := by
      zify [hrem_le]
      ring
    have hadd : (j + 1 + 1) * m + m' = (j + 2) * m + m' := by ring
    rw [hadd, hjExpansion_of_lt hv0 hvu, hdiv, hrem, ih]
    simp [List.replicate_succ]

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
  have hceil : n ⌈/⌉ r = a₀ + 1 := by
    refine (Nat.ceilDiv_eq_iff hr0).mpr ⟨?_, ?_⟩
    · have : (a₀ + 1) * r = a₀ * r + r := by ring
      omega
    · have : (a₀ + 1) * r = a₀ * r + r := by ring
      omega
  have hrem : (a₀ + 1) * r - n = r - m := by
    have hn_le : n ≤ (a₀ + 1) * r := by nlinarith
    have hm_le : m ≤ r := by omega
    zify [hn_le, hm_le]
    nlinarith
  have hr_eq : r = ((a₁ - 1) + 1) * m + m' := by rw [Nat.sub_add_cancel ha₁]; exact hr_div
  have hrm_eq : r - m = (a₁ - 1) * m + m' := by
    have hm_le : m ≤ r := by omega
    zify [hm_le, ha₁]; nlinarith
  rw [hjExpansion_of_lt hr0 h, hceil, hrem, hrm_eq, hr_eq,
    hjExpansion_replicate_two (a₁ - 1) m m' hm0, List.cons_append]

/-- For `r < n`, `hjExpansion n r` equals `regToHJ (GenContFract.regCF n r)`. -/
theorem hjExpansion_eq_regToHJ_regCF {n r : ℕ} (h : r < n) :
    hjExpansion n r = regToHJ (GenContFract.regCF n r) := by
  induction r using Nat.strong_induction_on generalizing n with
  | ind r ih =>
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · simp
    · set a₀ := n / r
      set m := n % r
      have hm_lt : m < r := Nat.mod_lt n hr0
      rw [GenContFract.regCF_of_pos hr0]
      rcases Nat.eq_zero_or_pos m with hm0 | hm0
      · have hnr : n = a₀ * r := by
          rw [mul_comm]
          exact (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hm0)).symm
        have hm_eq : n % r = 0 := hm0
        rw [hm_eq, GenContFract.regCF_zero, regToHJ_singleton, hjExpansion_of_lt hr0 h]
        have hceil : n ⌈/⌉ r = a₀ := by
          rw [hnr, mul_comm a₀ r]
          exact smul_ceilDiv hr0 a₀
        rw [hceil, ← hnr, Nat.sub_self, hjExpansion_zero]
      · rw [hjExpansion_mod_step hr0 h hm0, GenContFract.regCF_of_pos hm0]
        set m' := r % m
        rcases Nat.eq_zero_or_pos m' with hm'0 | hm'0
        · rw [hm'0, GenContFract.regCF_zero, regToHJ_pair]
          simp [m]
        · rw [GenContFract.regCF_of_pos hm'0, regToHJ_cons_cons_cons]
          congr 2
          have hm'_lt_r : m' < r := lt_of_lt_of_le (Nat.mod_lt r hm0) (Nat.le_of_lt hm_lt)
          have ih' := ih m' hm'_lt_r (n := m + m') (by omega)
          rw [GenContFract.regCF_of_pos hm'0, Nat.add_div_right _ hm'0,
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
    rw [GenContFract.of_h_eq_headD_regCF, GenContFract.regCF_of_pos hr] at hh
    exact_mod_cast hh.symm
  have has_eq : as = (GenContFract.regCF n r).tail := by
    apply List.ext_getElem?
    intro k
    have hk := (has k).symm.trans (GenContFract.of_partDens_get?_eq_tail_regCF n r k)
    exact Option.map_injective Nat.cast_injective hk
  rw [hjExpansion_eq_regToHJ_regCF h, GenContFract.regCF_of_pos hr]
  rw [GenContFract.regCF_of_pos hr, List.tail_cons] at has_eq
  rw [ha₀, has_eq]

end TauCeti.HilbertModularSurface

