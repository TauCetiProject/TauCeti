/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import TauCeti.Algebra.BigOperators.Finset.Powerset
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import TauCeti.NumberTheory.MulChar.WeilBound

/-!
# Prescribed quadratic-character patterns over finite fields

Let `F` be a finite field of odd characteristic with `q` elements, `A ⊆ F` a finite set and
`ε : F → ℤ` a choice of signs `±1` on `A`. Weil's bound for multiplicative character sums
(`MulChar.norm_sum_apply_eval_le`) controls the number `N` of points `x ∉ A` with
`quadraticChar F (x - a) = ε a` for every `a ∈ A`:

`|2 ^ #A * N - q| ≤ (#A * 2 ^ (#A - 1) - 2 ^ #A + 1) * √q + #A * 2 ^ (#A - 1)`.

Expanding the indicator product `∏_{a ∈ A} (1 + ε a * η(x - a))` over all `x` gives `2 ^ #A * N`,
plus a boundary contribution from `x ∈ A` in `[0, #A * 2 ^ (#A - 1)]`, and equals `q` plus a sum
over nonempty subsets `T ⊆ A` of the character sums `∑_x η(∏_{a ∈ T} (x - a))`. Each of these is
at most `(#T - 1) √q` in absolute value (`TauCeti.abs_sum_prod_quadraticChar_sub_le`); summing over
the subsets uses `Finset.sum_powerset_card`.

For two shifts the character sum is exactly `-1`
(`TauCeti.sum_prod_quadraticChar_sub_of_card_eq_two`), much smaller than Weil's `√q`. Using this
for the pairs in `A` gives the sharper error `TauCeti.quadraticPatternError`, in which the
coefficient of `√q` is smaller by `(#A).choose 2`. For two signs the error is `5` and for three it
is `2 √q + 15`, so every pattern on three points occurs as soon as `q > 25`. Both thresholds are
sharp: some pattern on two points does not occur for `q = 5`, and some pattern on three points does
not occur for `q = 25`.

## Main results

* `TauCeti.abs_sum_prod_quadraticChar_sub_le`: Weil's bound on a nonempty product of shifts
  of the quadratic character, with the sum taken in `ℤ`.
* `TauCeti.quadraticPatternError q n` is the error for `n` signs. It increases strictly with `n`,
  and for three signs it is below `q` exactly when `q > 25`
  (`TauCeti.quadraticPatternError_three_lt_iff`).
* `TauCeti.abs_two_pow_mul_card_filter_quadraticChar_eq_sub_le_quadraticPatternError` counts
  points realizing a prescribed `±1` quadratic-character pattern on `A` in odd characteristic, and
  `TauCeti.abs_two_pow_mul_card_filter_quadraticChar_eq_sub_le` is the displayed bound above.
* `TauCeti.exists_notMem_forall_quadraticChar_eq` realizes every such pattern on at most
  `n` points if `quadraticPatternError q n < q`, in particular if `n ^ 2 * 4 ^ (n - 1) < q`.
  `TauCeti.exists_notMem_forall_quadraticChar_eq_of_disjoint` prescribes one sign on each
  of two disjoint sets.

## References

* A. Weil, *On some exponential sums*, Proc. Nat. Acad. Sci. U.S.A. 34 (1948), 204–207.
* R. L. Graham and J. H. Spencer, *A constructive solution to a tournament problem*, Canad. Math.
  Bull. 14 (1971), 45–48 (character-sum indicator product for prescribed quadratic characters).
* A. Bonato, *The search for n-e.c. graphs*, Contributions to Discrete Mathematics 4 (2009),
  §3, p. 6 (attribution of the character-sum method to Graham–Spencer, Blass–Exoo–Harary, and
  Bollobás–Thomason).
-/

public section

open Finset

namespace TauCeti

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- **Weil's bound for shifted quadratic characters.** In odd characteristic, the sum of
products over a nonempty set `T` of shifts is at most `(#T - 1) √q` in absolute value. -/
theorem abs_sum_prod_quadraticChar_sub_le (hF : ringChar F ≠ 2) {T : Finset F}
    (hT : T.Nonempty) :
    |((∑ x : F, ∏ a ∈ T, quadraticChar F (x - a) : ℤ) : ℝ)| ≤ ((#T : ℝ) - 1) * √(Nat.card F) := by
  let ηC : MulChar F ℂ := (quadraticChar F).ringHomComp (Int.castRingHom ℂ)
  have hη : ηC ≠ 1 := quadraticChar_ringHomComp_ne_one hF (by simp)
  have hw := ηC.norm_sum_prod_apply_sub_le hη hT
  have hsum : ∑ x : F, ∏ a ∈ T, ηC (x - a) =
      ((∑ x : F, ∏ a ∈ T, quadraticChar F (x - a) : ℤ) : ℂ) := by
    simp only [ηC, MulChar.ringHomComp_apply, Int.coe_castRingHom, Int.cast_sum, Int.cast_prod]
  rwa [hsum, ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs] at hw

/-- In odd characteristic, the sum of products over two distinct shifts of the quadratic character
is exactly `-1`, while Weil's bound only gives `√q`. -/
theorem sum_prod_quadraticChar_sub_of_card_eq_two (hF : ringChar F ≠ 2) {T : Finset F}
    (hT : #T = 2) : ∑ x : F, ∏ a ∈ T, quadraticChar F (x - a) = -1 := by
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hT
  simpa [prod_pair hab, sub_eq_add_neg, hab] using sum_quadraticChar_add_mul_add hF (-a) (-b)

/-! ## The error bound -/

/-- Error bound for the count scaled by `2 ^ n`, where `q` is the field order and `n` is
the number of prescribed signs. The formula also gives zero for the empty pattern. -/
noncomputable def quadraticPatternError (q n : ℕ) : ℝ :=
  ((n : ℝ) * 2 ^ (n - 1) - 2 ^ n + 1 - n.choose 2) * √q + n * 2 ^ (n - 1) + n.choose 2

/-- The square-root term, which comes from three or more shifts, the boundary contribution, and the
contribution of the pairs of shifts to the pattern error. -/
theorem quadraticPatternError_def (q n : ℕ) :
    quadraticPatternError q n =
      ((n : ℝ) * 2 ^ (n - 1) - 2 ^ n + 1 - n.choose 2) * √q + n * 2 ^ (n - 1) + n.choose 2 :=
  (rfl)

@[simp]
theorem quadraticPatternError_zero (q : ℕ) : quadraticPatternError q 0 = 0 := by
  simp [quadraticPatternError_def]

@[simp]
theorem quadraticPatternError_one (q : ℕ) : quadraticPatternError q 1 = 1 := by
  norm_num [quadraticPatternError_def]

/-- For two signs the error does not depend on the field order. -/
@[simp]
theorem quadraticPatternError_two (q : ℕ) : quadraticPatternError q 2 = 5 := by
  norm_num [quadraticPatternError_def]

@[simp]
theorem quadraticPatternError_three (q : ℕ) : quadraticPatternError q 3 = 2 * √q + 15 := by
  norm_num [quadraticPatternError_def, Nat.choose_succ_succ]
  ring

/-- The exact increase in the error bound when one more sign is prescribed. -/
theorem quadraticPatternError_succ (q n : ℕ) :
    quadraticPatternError q (n + 1) =
      quadraticPatternError q n +
        (n * (2 ^ (n - 1) - 1) * √q + n * 2 ^ (n - 1) + n + 2 ^ n) := by
  cases n with
  | zero => simp
  | succ m =>
    simp only [quadraticPatternError_def, Nat.add_sub_cancel, Nat.choose_succ_succ' (m + 1) 1,
      Nat.choose_one_right, Nat.cast_add, Nat.cast_one, pow_succ]
    ring

/-- Each additional sign increases the error bound by at least one. -/
theorem quadraticPatternError_add_one_le_succ (q n : ℕ) :
    quadraticPatternError q n + 1 ≤ quadraticPatternError q (n + 1) := by
  rw [quadraticPatternError_succ]
  have hpow (k : ℕ) : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have h0 : (0 : ℝ) ≤ 2 ^ (n - 1) - 1 := sub_nonneg.mpr (hpow _)
  exact add_le_add_right ((hpow n).trans (le_add_of_nonneg_left (by positivity))) _

/-- The pattern error increases with the number of signs. -/
theorem strictMono_quadraticPatternError (q : ℕ) : StrictMono (quadraticPatternError q) :=
  strictMono_nat_of_lt_succ fun n ↦
    (lt_add_one _).trans_le (quadraticPatternError_add_one_le_succ q n)

/-- The pattern error is at least the number of prescribed signs. -/
theorem le_quadraticPatternError (q n : ℕ) : (n : ℝ) ≤ quadraticPatternError q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (add_le_add_left ih 1).trans (quadraticPatternError_add_one_le_succ q n)

/-- For `q ≥ 1` the pattern error is at most the error obtained by applying Weil's bound to the
pairs of shifts as well. -/
theorem quadraticPatternError_le {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    quadraticPatternError q n ≤
      ((n : ℝ) * 2 ^ (n - 1) - 2 ^ n + 1) * √q + n * 2 ^ (n - 1) := by
  have hsqrt : (1 : ℝ) ≤ √q := Real.one_le_sqrt.mpr (by exact_mod_cast hq)
  rw [quadraticPatternError_def]
  linarith [le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) (n.choose 2)) hsqrt]

/-- The standard order bound for Paley extension makes the pattern error less than `q`. -/
theorem quadraticPatternError_lt {q n : ℕ} (h : n ^ 2 * 4 ^ (n - 1) < q) :
    quadraticPatternError q n < q := by
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · simpa using h
  have hM : (n : ℝ) * 2 ^ (n - 1) < √q := by
    rw [Real.lt_sqrt (by positivity), mul_pow, pow_right_comm (2 : ℝ) (n - 1) 2]
    rw [show (2 : ℝ) ^ 2 = 4 by norm_num]
    exact_mod_cast h
  have hpow : (2 : ℝ) ≤ 2 ^ n := le_self_pow₀ (by norm_num) hn.ne'
  refine (quadraticPatternError_le (Nat.one_le_of_lt h) n).trans_lt ?_
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg q), Real.sqrt_nonneg (q : ℝ)]

/-- For three signs the error `2 √q + 15` is below `q` exactly when `q > 25`. -/
theorem quadraticPatternError_three_lt_iff {q : ℕ} : quadraticPatternError q 3 < q ↔ 25 < q := by
  have hs := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) q)
  have h5 : 25 < q ↔ 5 < √(q : ℝ) := by
    rw [Real.lt_sqrt (by norm_num), ← Nat.cast_lt (α := ℝ)]
    norm_num
  rw [h5, quadraticPatternError_three]
  constructor <;> intro h <;> nlinarith [Real.sqrt_nonneg (q : ℝ)]

/-! ## Counting the points with a given pattern -/

-- proof-specific: the pattern count subtracts exactly the boundary terms indexed by A.
/-- For signs `ε a = ±1` on `A`, the boundary sum `∑_{x ∈ A} ∏_{a ∈ A} (1 + ε a * η(x - a))` of
the indicator products lies in `[0, #A * 2 ^ (#A - 1)]`. -/
private theorem sum_prod_one_add_mul_quadraticChar_bounds {A : Finset F} {ε : F → ℤ}
    (hε : ∀ a ∈ A, ε a = 1 ∨ ε a = -1) :
    0 ≤ ∑ x ∈ A, ∏ a ∈ A, (1 + ε a * quadraticChar F (x - a)) ∧
      ∑ x ∈ A, ∏ a ∈ A, (1 + ε a * quadraticChar F (x - a)) ≤ #A * (2 : ℤ) ^ (#A - 1) := by
  -- For `x ∈ A` the `a = x` factor is `1` and every other factor is `0` or `2`.
  have hpt (x : F) (hx : x ∈ A) : 0 ≤ ∏ a ∈ A, (1 + ε a * quadraticChar F (x - a)) ∧
      ∏ a ∈ A, (1 + ε a * quadraticChar F (x - a)) ≤ (2 : ℤ) ^ (#A - 1) := by
    rw [← mul_prod_erase A _ hx, sub_self, MulChar.map_zero, mul_zero, add_zero, one_mul]
    have hfac (a : F) (ha : a ∈ A.erase x) :
        0 ≤ 1 + ε a * quadraticChar F (x - a) ∧ 1 + ε a * quadraticChar F (x - a) ≤ 2 := by
      have hxa : x - a ≠ 0 := sub_ne_zero.mpr (mem_erase.mp ha).1.symm
      rcases hε a (mem_of_mem_erase ha) with h1 | h1 <;>
        rcases quadraticChar_dichotomy hxa with h2 | h2 <;> norm_num [h1, h2]
    refine ⟨prod_nonneg fun a ha ↦ (hfac a ha).1, ?_⟩
    rw [← card_erase_of_mem hx, ← prod_const]
    exact prod_le_prod₀ (fun a ha ↦ (hfac a ha).1) (fun a ha ↦ (hfac a ha).2)
  refine ⟨sum_nonneg fun x hx ↦ (hpt x hx).1, ?_⟩
  have h := sum_le_card_nsmul A _ _ fun x hx ↦ (hpt x hx).2
  rwa [nsmul_eq_mul] at h

-- proof-specific: only the pattern count needs this normalization away from the shifts.
/-- For signs `ε a = ±1` on `A` and `x ∉ A`, the indicator product
`∏_{a ∈ A} (1 + ε a * η(x - a))` is `2 ^ #A` if `x` realizes the pattern `ε` on `A`, else `0`. -/
private theorem prod_one_add_mul_quadraticChar_of_notMem {A : Finset F} {ε : F → ℤ}
    (hε : ∀ a ∈ A, ε a = 1 ∨ ε a = -1) {x : F} (hx : x ∉ A) :
    ∏ a ∈ A, (1 + ε a * quadraticChar F (x - a)) =
      if ∀ a ∈ A, quadraticChar F (x - a) = ε a then (2 : ℤ) ^ #A else 0 := by
  split_ifs with hmatch
  · rw [← prod_const]
    refine prod_congr rfl fun a ha ↦ ?_
    rw [hmatch a ha]
    rcases hε a ha with h | h <;> norm_num [h]
  · push Not at hmatch
    obtain ⟨a, ha, hne⟩ := hmatch
    refine prod_eq_zero ha ?_
    have hxa : x - a ≠ 0 := sub_ne_zero.mpr fun h ↦ hx (by rwa [h])
    rcases hε a ha with h1 | h1 <;> rcases quadraticChar_dichotomy hxa with h2 | h2 <;>
      simp_all

-- proof-specific: the total of the bounds on the character sums in the pattern count.
/-- Summing `(#T - 1) r` over the nonempty subsets `T ⊆ A`, but `1` instead of `r` when `#T = 2`,
gives `(#A * 2 ^ (#A - 1) - 2 ^ #A + 1 - (#A).choose 2) r + (#A).choose 2`. -/
private theorem sum_powerset_erase_card_sub_one_mul {ι : Type*} [DecidableEq ι] (A : Finset ι)
    (r : ℝ) :
    ∑ T ∈ A.powerset.erase ∅, (((#T : ℝ) - 1) * r - if #T = 2 then r - 1 else 0) =
      ((#A : ℝ) * 2 ^ (#A - 1) - 2 ^ #A + 1 - (#A).choose 2) * r + (#A).choose 2 := by
  have hcard : ∑ T ∈ A.powerset, (#T : ℝ) = (#A : ℝ) * 2 ^ (#A - 1) := by
    exact_mod_cast A.sum_powerset_card
  have hpairs : ∑ T ∈ A.powerset, (if #T = 2 then r - 1 else 0) = (#A).choose 2 * (r - 1) := by
    rw [← sum_filter, ← powersetCard_eq_filter, sum_const, card_powersetCard, nsmul_eq_mul]
  have hfull : ∑ T ∈ A.powerset, (((#T : ℝ) - 1) * r - if #T = 2 then r - 1 else 0) =
      ((#A : ℝ) * 2 ^ (#A - 1) - 2 ^ #A) * r - (#A).choose 2 * (r - 1) := by
    rw [sum_sub_distrib, hpairs, ← sum_mul, sum_sub_distrib, hcard]
    -- It remains to read the sum of ones over the powerset as the real number `2 ^ #A`.
    simp
  have hsplit := add_sum_erase A.powerset
    (fun T ↦ ((#T : ℝ) - 1) * r - if #T = 2 then r - 1 else 0) (empty_mem_powerset A)
  simp only [card_empty, Nat.cast_zero, zero_sub, OfNat.zero_ne_ofNat, ite_false] at hsplit
  linarith

-- proof-specific: this error term cancels the boundary correction in the pattern count.
/-- In odd characteristic, for signs `ε a = ±1` on `A`, the indicator products satisfy
`|∑_x ∏_{a ∈ A} (1 + ε a * η(x - a)) - q| ≤ quadraticPatternError q #A - #A * 2 ^ (#A - 1)`. -/
private theorem abs_sum_prod_one_add_sub_card_le (hF : ringChar F ≠ 2) (A : Finset F) (ε : F → ℤ)
    (hε : ∀ a ∈ A, ε a = 1 ∨ ε a = -1) :
    |((∑ x : F, ∏ a ∈ A, (1 + ε a * quadraticChar F (x - a)) : ℤ) : ℝ) - Nat.card F| ≤
      quadraticPatternError (Nat.card F) #A - #A * 2 ^ (#A - 1) := by
  -- Expand the product over subsets `T ⊆ A`; the empty subset contributes `q`.
  have hexp : ∑ x : F, ∏ a ∈ A, (1 + ε a * quadraticChar F (x - a)) - (Nat.card F : ℤ) =
      ∑ T ∈ A.powerset.erase ∅, (∏ a ∈ T, ε a) * ∑ x : F, ∏ a ∈ T, quadraticChar F (x - a) := by
    simp_rw [prod_one_add, prod_mul_distrib]
    rw [sum_comm, ← add_sum_erase _ _ (empty_mem_powerset A)]
    simp only [prod_empty, sum_const, card_univ, nsmul_eq_mul, mul_one,
      Nat.card_eq_fintype_card, add_sub_cancel_left]
    exact sum_congr rfl fun T _ ↦ (mul_sum _ _ _).symm
  have hcast : ((∑ x : F, ∏ a ∈ A, (1 + ε a * quadraticChar F (x - a)) : ℤ) : ℝ) - Nat.card F =
      ∑ T ∈ A.powerset.erase ∅,
        ((∏ a ∈ T, ε a : ℤ) : ℝ) * ((∑ x : F, ∏ a ∈ T, quadraticChar F (x - a) : ℤ) : ℝ) := by
    exact_mod_cast hexp
  have hsum := sum_powerset_erase_card_sub_one_mul A √(Nat.card F)
  rw [hcast, quadraticPatternError_def, add_right_comm, add_sub_cancel_right, ← hsum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun T hT ↦ ?_)
  have hTsub : T ⊆ A := mem_powerset.mp (mem_of_mem_erase hT)
  have hεabs : |((∏ a ∈ T, ε a : ℤ) : ℝ)| = 1 := by
    rw [Int.cast_prod, abs_prod]
    exact prod_eq_one fun a ha ↦ by rcases hε a (hTsub ha) with h | h <;> norm_num [h]
  rw [abs_mul, hεabs, one_mul]
  split_ifs with h2
  · -- The sum over a pair of shifts is `-1`.
    rw [sum_prod_quadraticChar_sub_of_card_eq_two hF h2, h2]
    norm_num
  · rw [sub_zero]
    exact abs_sum_prod_quadraticChar_sub_le hF (ne_empty_iff_nonempty.mp (mem_erase.mp hT).1)

/-- **Prescribed quadratic-character patterns, sharp form.** Let `F` be a finite field of odd
characteristic with `q` elements, `A ⊆ F` a finite set, and `ε : F → ℤ` with `ε a = 1` or
`ε a = -1` for every `a ∈ A`. The number `N` of points `x ∉ A` with `quadraticChar F (x - a) = ε a`
for every `a ∈ A` satisfies `|2 ^ #A * N - q| ≤ quadraticPatternError q #A`. -/
theorem abs_two_pow_mul_card_filter_quadraticChar_eq_sub_le_quadraticPatternError
    (hF : ringChar F ≠ 2) (A : Finset F) (ε : F → ℤ) (hε : ∀ a ∈ A, ε a = 1 ∨ ε a = -1) :
    |(2 : ℝ) ^ #A * #{x | x ∉ A ∧ ∀ a ∈ A, quadraticChar F (x - a) = ε a} - Nat.card F| ≤
      quadraticPatternError (Nat.card F) #A := by
  let Q : F → ℤ := fun x ↦ ∏ a ∈ A, (1 + ε a * quadraticChar F (x - a))
  -- Outside `A`, `Q` is `2 ^ #A` on the pattern points and `0` elsewhere.
  have hfilt : (univ \ A).filter (fun x ↦ ∀ a ∈ A, quadraticChar F (x - a) = ε a) =
      ({x | x ∉ A ∧ ∀ a ∈ A, quadraticChar F (x - a) = ε a} : Finset F) := by
    ext x
    simp
  have hcompl : ∑ x ∈ univ \ A, Q x =
      (2 : ℤ) ^ #A * #{x | x ∉ A ∧ ∀ a ∈ A, quadraticChar F (x - a) = ε a} := by
    rw [sum_congr rfl fun x hx ↦ prod_one_add_mul_quadraticChar_of_notMem hε (mem_sdiff.mp hx).2,
      ← sum_filter, hfilt, sum_const, nsmul_eq_mul, mul_comm]
  have hR : ((∑ x : F, Q x : ℤ) : ℝ) =
      (2 : ℝ) ^ #A * #{x | x ∉ A ∧ ∀ a ∈ A, quadraticChar F (x - a) = ε a} +
        ((∑ x ∈ A, Q x : ℤ) : ℝ) := by
    have hZ := (sum_sdiff (subset_univ A) (f := Q)).symm
    rw [hcompl] at hZ
    exact_mod_cast hZ
  -- The boundary contribution of `x ∈ A` lies in `[0, #A * 2 ^ (#A - 1)]`.
  obtain ⟨hA_nonneg, hA_le⟩ := sum_prod_one_add_mul_quadraticChar_bounds hε (A := A)
  have hA_nonneg' : (0 : ℝ) ≤ ((∑ x ∈ A, Q x : ℤ) : ℝ) := by exact_mod_cast hA_nonneg
  have hA_le' : ((∑ x ∈ A, Q x : ℤ) : ℝ) ≤ (#A : ℝ) * 2 ^ (#A - 1) := by exact_mod_cast hA_le
  have hmain := abs_le.mp (abs_sum_prod_one_add_sub_card_le hF A ε hε)
  rw [abs_le]
  constructor <;> linarith [hmain.1, hmain.2, hR]

/-- **Prescribed quadratic-character patterns.** Let `F` be a finite field of odd characteristic
with `q` elements, `A ⊆ F` a finite set, and `ε : F → ℤ` with `ε a = 1` or `ε a = -1` for every
`a ∈ A`. The number `N` of points `x ∉ A` with `quadraticChar F (x - a) = ε a` for every `a ∈ A`
satisfies `|2 ^ #A * N - q| ≤ (#A * 2 ^ (#A - 1) - 2 ^ #A + 1) * √q + #A * 2 ^ (#A - 1)`. -/
theorem abs_two_pow_mul_card_filter_quadraticChar_eq_sub_le (hF : ringChar F ≠ 2)
    (A : Finset F) (ε : F → ℤ) (hε : ∀ a ∈ A, ε a = 1 ∨ ε a = -1) :
    |(2 : ℝ) ^ #A * #{x | x ∉ A ∧ ∀ a ∈ A, quadraticChar F (x - a) = ε a} - Nat.card F| ≤
      ((#A : ℝ) * 2 ^ (#A - 1) - 2 ^ #A + 1) * √(Nat.card F) + (#A : ℝ) * 2 ^ (#A - 1) :=
  (abs_two_pow_mul_card_filter_quadraticChar_eq_sub_le_quadraticPatternError hF A ε hε).trans
    (quadraticPatternError_le Nat.card_pos _)

/-! ## When every sign pattern occurs -/

/-- In odd characteristic every sign pattern on at most `n` points occurs off those points
when the error for `n` signs is less than the field order. -/
theorem exists_notMem_forall_quadraticChar_eq (hF : ringChar F ≠ 2) {n : ℕ}
    (hn : quadraticPatternError (Nat.card F) n < Nat.card F)
    {A : Finset F} (hA : #A ≤ n) {ε : F → ℤ} (hε : ∀ a ∈ A, ε a = 1 ∨ ε a = -1) :
    ∃ x ∉ A, ∀ a ∈ A, quadraticChar F (x - a) = ε a := by
  have h := ((strictMono_quadraticPatternError _).monotone hA).trans_lt hn
  have hcount :=
    (abs_two_pow_mul_card_filter_quadraticChar_eq_sub_le_quadraticPatternError hF A ε hε).trans_lt h
  have hpos := (abs_lt.mp hcount).1
  rw [← zero_sub (Nat.card F : ℝ), sub_lt_sub_iff_right] at hpos
  have hc := pos_of_mul_pos_right hpos (by positivity)
  rw [Nat.cast_pos, card_pos] at hc
  obtain ⟨x, hx⟩ := hc
  exact ⟨x, (mem_filter.mp hx).2⟩

/-- Two disjoint sets of total size at most `n` can each be assigned a constant sign
in odd characteristic when the error for `n` signs is less than the field order. -/
theorem exists_notMem_forall_quadraticChar_eq_of_disjoint (hF : ringChar F ≠ 2) {n : ℕ}
    (hn : quadraticPatternError (Nat.card F) n < Nat.card F)
    {A B : Finset F} (hAB : Disjoint A B) (hcard : #A + #B ≤ n)
    {s t : ℤ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    ∃ x, x ∉ A ∧ x ∉ B ∧ (∀ a ∈ A, quadraticChar F (x - a) = s) ∧
      ∀ b ∈ B, quadraticChar F (x - b) = t := by
  obtain ⟨x, hx, he⟩ := exists_notMem_forall_quadraticChar_eq hF hn
    ((card_union_le A B).trans hcard) (ε := fun a ↦ if a ∈ A then s else t)
    (fun a _ ↦ by split <;> assumption)
  rw [mem_union, not_or] at hx
  refine ⟨x, hx.1, hx.2, fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · simpa only [ite_eq_left ha] using he a (mem_union_left _ ha)
  · simpa only [ite_eq_right (disjoint_right.mp hAB hb)] using he b (mem_union_right _ hb)

end TauCeti
