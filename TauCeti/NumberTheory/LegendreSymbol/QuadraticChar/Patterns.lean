/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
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

## Main results

* `TauCeti.abs_sum_prod_quadraticChar_sub_le`: Weil's bound on a nonempty product of shifts
  of the quadratic character, with the sum taken in `ℤ`.
* `TauCeti.abs_two_pow_mul_card_filter_quadraticChar_eq_sub_le` counts points realizing
  a prescribed `±1` quadratic-character pattern on `A` in odd characteristic.
* `TauCeti.exists_notMem_forall_quadraticChar_sub_eq`: once `q > n ^ 2 * 4 ^ (n - 1)`, every
  `±1` pattern on a set of at most `n` points is realized by a point outside the set.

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

-- proof-specific: this error term cancels the boundary correction in the pattern count.
/-- In odd characteristic, for signs `ε a = ±1` on `A`, the indicator products satisfy
`|∑_x ∏_{a ∈ A} (1 + ε a * η(x - a)) - q| ≤ (#A * 2 ^ (#A - 1) - 2 ^ #A + 1) √q`. -/
private theorem abs_sum_prod_one_add_sub_card_le (hF : ringChar F ≠ 2) (A : Finset F) (ε : F → ℤ)
    (hε : ∀ a ∈ A, ε a = 1 ∨ ε a = -1) :
    |((∑ x : F, ∏ a ∈ A, (1 + ε a * quadraticChar F (x - a)) : ℤ) : ℝ) - Nat.card F| ≤
      ((#A : ℝ) * 2 ^ (#A - 1) - 2 ^ #A + 1) * √(Nat.card F) := by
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
  rw [hcast]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ T ∈ A.powerset.erase ∅,
        |((∏ a ∈ T, ε a : ℤ) : ℝ) * ((∑ x : F, ∏ a ∈ T, quadraticChar F (x - a) : ℤ) : ℝ)|
      ≤ ∑ T ∈ A.powerset.erase ∅, ((#T : ℝ) - 1) * √(Nat.card F) := by
        refine sum_le_sum fun T hT ↦ ?_
        have hTsub : T ⊆ A := mem_powerset.mp (mem_of_mem_erase hT)
        have hεabs : |((∏ a ∈ T, ε a : ℤ) : ℝ)| = 1 := by
          rw [Int.cast_prod, abs_prod]
          exact prod_eq_one fun a ha ↦ by rcases hε a (hTsub ha) with h | h <;> norm_num [h]
        rw [abs_mul, hεabs, one_mul]
        exact abs_sum_prod_quadraticChar_sub_le hF (ne_empty_iff_nonempty.mp (mem_erase.mp hT).1)
    _ = ((#A : ℝ) * 2 ^ (#A - 1) - 2 ^ #A + 1) * √(Nat.card F) := by
        -- `∑_{T ⊆ A} (#T - 1) = #A * 2 ^ (#A - 1) - 2 ^ #A`, and the empty set contributes `-1`.
        rw [← sum_mul]
        congr 1
        have hcard : ∑ T ∈ A.powerset, (#T : ℝ) = (#A : ℝ) * 2 ^ (#A - 1) := by
          exact_mod_cast A.sum_powerset_card
        have hfull : ∑ T ∈ A.powerset, ((#T : ℝ) - 1) = (#A : ℝ) * 2 ^ (#A - 1) - 2 ^ #A := by
          rw [sum_sub_distrib, hcard, sum_const, card_powerset]
          -- It remains to read the `ℕ`-scalar `2 ^ #A • (1 : ℝ)` as the real number `2 ^ #A`.
          simp
        have hsplit := add_sum_erase A.powerset (fun T ↦ (#T : ℝ) - 1) (empty_mem_powerset A)
        simp only [card_empty, Nat.cast_zero, zero_sub] at hsplit
        linarith

/-- **Prescribed quadratic-character patterns.** Let `F` be a finite field of odd characteristic
with `q` elements, `A ⊆ F` a finite set, and `ε : F → ℤ` with `ε a = 1` or `ε a = -1` for every
`a ∈ A`. The number `N` of points `x ∉ A` with `quadraticChar F (x - a) = ε a` for every `a ∈ A`
satisfies `|2 ^ #A * N - q| ≤ (#A * 2 ^ (#A - 1) - 2 ^ #A + 1) * √q + #A * 2 ^ (#A - 1)`. -/
theorem abs_two_pow_mul_card_filter_quadraticChar_eq_sub_le (hF : ringChar F ≠ 2)
    (A : Finset F) (ε : F → ℤ) (hε : ∀ a ∈ A, ε a = 1 ∨ ε a = -1) :
    |(2 : ℝ) ^ #A * #{x | x ∉ A ∧ ∀ a ∈ A, quadraticChar F (x - a) = ε a} - Nat.card F| ≤
      ((#A : ℝ) * 2 ^ (#A - 1) - 2 ^ #A + 1) * √(Nat.card F) + (#A : ℝ) * 2 ^ (#A - 1) := by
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

/-- **Existence of prescribed quadratic-character patterns.** Let `F` be a finite field of odd
characteristic with `q` elements and `A ⊆ F` a set of at most `n` elements, where
`q > n ^ 2 * 4 ^ (n - 1)`. For every choice of signs `ε a = ±1` on `A`, some `x ∉ A` satisfies
`quadraticChar F (x - a) = ε a` for every `a ∈ A`. -/
theorem exists_notMem_forall_quadraticChar_sub_eq (hF : ringChar F ≠ 2) {n : ℕ}
    (hn : n ^ 2 * 4 ^ (n - 1) < Nat.card F) {A : Finset F} (hA : #A ≤ n) (ε : F → ℤ)
    (hε : ∀ a ∈ A, ε a = 1 ∨ ε a = -1) :
    ∃ x, x ∉ A ∧ ∀ a ∈ A, quadraticChar F (x - a) = ε a := by
  rcases A.eq_empty_or_nonempty with rfl | hA₀
  · exact ⟨0, by simp⟩
  set m := #A with hm
  have hm₁ : 1 ≤ m := hA₀.card_pos
  -- With `M = m 2 ^ (m - 1)`, the threshold says `M ^ 2 < q`, that is `M < √q`.
  set M : ℝ := (m : ℝ) * 2 ^ (m - 1) with hM
  have hMq : M < √(Nat.card F) := by
    have hle : m ^ 2 * 4 ^ (m - 1) ≤ n ^ 2 * 4 ^ (n - 1) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hA 2) (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hsq : M ^ 2 < Nat.card F := by
      have h : ((m ^ 2 * 4 ^ (m - 1) : ℕ) : ℝ) < Nat.card F := by exact_mod_cast hle.trans_lt hn
      push_cast at h
      rwa [hM, mul_pow, ← pow_mul, mul_comm (m - 1) 2, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
    exact Real.lt_sqrt (by positivity) |>.mpr hsq
  -- Since `2 ^ m ≥ 2`, the coefficient of `√q` in the error term is at most `M - 1`.
  have h2m : (2 : ℝ) ≤ 2 ^ m := by
    calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hm₁
  have hcoef : (M - 2 ^ m + 1) * √(Nat.card F) ≤ (M - 1) * √(Nat.card F) :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  have hsqrt := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (Nat.card F))
  -- So `2 ^ m N ≥ q - (M - 1) √q - M = (√q - M)(√q + 1) > 0`.
  have hbound := (abs_le.mp (abs_two_pow_mul_card_filter_quadraticChar_eq_sub_le hF A ε hε)).1
  rw [← hm, ← hM] at hbound
  have hpos : (0 : ℝ) < 2 ^ m * #{x | x ∉ A ∧ ∀ a ∈ A, quadraticChar F (x - a) = ε a} := by
    nlinarith [Real.sqrt_nonneg (Nat.card F : ℝ)]
  obtain ⟨x, hx⟩ := card_pos.mp (Nat.cast_pos.mp (pos_of_mul_pos_right hpos (by positivity)))
  exact ⟨x, (mem_filter.mp hx).2⟩

end TauCeti
