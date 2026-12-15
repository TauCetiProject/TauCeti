/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.GroupTheory.OrderOfElement
import TauCeti.Algebra.BigOperators.Finset.Powerset
import TauCeti.Algebra.Polynomial.Squarefree
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import TauCeti.NumberTheory.MulChar.WeilBound

/-!
# Prescribed quadratic-character patterns over finite fields

Let `F` be a finite field with `q` elements and quadratic character `η = quadraticChar F`. When `F`
has odd characteristic, Weil's bound for multiplicative character sums
(`MulChar.norm_sum_apply_eval_le`) controls the number `N` of points `x ∉ A` satisfying
`η(x - a) = ε(a)` for every `a` in a finite set `A ⊆ F` and a prescribed sign pattern
`ε : A → {1, -1}`:

`|2 ^ #A * N - q| ≤ (#A * 2 ^ #A / 2 - 2 ^ #A + 1) * √q + #A * 2 ^ #A / 2`.

Expanding the integer indicator product `∏_{a ∈ A} (1 + ε(a) η(x - a))` turns `2 ^ #A * N` (up to
the boundary contribution from `x ∈ A`, which lies between `0` and `#A * 2 ^ (#A - 1)`) into `q`
plus a sum over nonempty subsets `T ⊆ A` of character sums `∑_x η(∏_{a ∈ T} (x - a))`. Each
polynomial `∏_{a ∈ T} (X - a)` is squarefree of degree `#T` and hence not a constant times a square
(`Polynomial.not_exists_C_mul_pow_prod_X_sub_C`), so Weil's bound gives at most `(#T - 1) √q` per
subset, and summing `(#T - 1)` over all nonempty subsets `T ⊆ A` via `Finset.sum_powerset_card`
yields the stated coefficient.

Whenever `q > n ^ 2 * 4 ^ (n - 1)`, the main term `q` strictly exceeds the error for every subset
of size at most `n`, forcing `N > 0`. This existence threshold underlies the `n`-existential
closure of Paley graphs and Paley tournaments.

## Main results

* `TauCeti.abs_two_pow_mul_card_sub_le`: prescribed quadratic-character pattern count in odd
  characteristic.
* `TauCeti.exists_quadraticChar_pattern_of_card_le`: existence of a point `z ∉ A` realizing any
  prescribed `±1` quadratic-character pattern on `A` when `#A ≤ n` and `q > n ^ 2 * 4 ^ (n - 1)`.

## References

* A. Weil, *On some exponential sums*, Proc. Nat. Acad. Sci. U.S.A. 34 (1948), 204–207.
* R. L. Graham and J. H. Spencer, *A constructive solution to a tournament problem*, Canad. Math.
  Bull. 14 (1971), 45–48 (character-sum indicator product for prescribed quadratic characters).
* A. Bonato, *The search for n-e.c. graphs*, Contributions to Discrete Mathematics 4 (2009),
  §3, p. 6 (attribution of the character-sum method to Graham–Spencer, Blass–Exoo–Harary, and
  Bollobás–Thomason).
-/

public section

open Finset Polynomial
open scoped Polynomial

section Helpers

variable {F : Type*} [Field F] [Finite F] [DecidableEq F]

attribute [local instance] Fintype.ofFinite

-- proof-specific: boundary factor bound for the indicator product in sum_mem_prod_one_add_bounds.
/-- For `x ∈ A`, the integer indicator product `∏_{a ∈ A} (1 + ε a * η(x - a))` lies in
`[0, 2 ^ (#A - 1)]`, since the `a = x` factor is `1` and each other factor is `0` or `2`. -/
private theorem TauCeti.prod_one_add_mul_quadraticChar_bounds_of_mem {A : Finset F} {ε : F → ℤ}
    (hε : ∀ a ∈ A, ε a = 1 ∨ ε a = -1) {x : F} (hx : x ∈ A) :
    0 ≤ ∏ a ∈ A, (1 + ε a * quadraticChar F (x - a)) ∧
      ∏ a ∈ A, (1 + ε a * quadraticChar F (x - a)) ≤ (2 : ℤ) ^ (#A - 1) := by
  rw [← mul_prod_erase A _ hx, sub_self, MulChar.map_zero, mul_zero, add_zero, one_mul]
  have hfac (a : F) (ha : a ∈ A.erase x) :
      0 ≤ 1 + ε a * quadraticChar F (x - a) ∧ 1 + ε a * quadraticChar F (x - a) ≤ 2 := by
    have hxa : x - a ≠ 0 := sub_ne_zero.mpr (mem_erase.mp ha).1.symm
    rcases hε a (mem_of_mem_erase ha) with h1 | h1 <;>
      rcases quadraticChar_dichotomy hxa with h2 | h2 <;> norm_num [h1, h2]
  refine ⟨prod_nonneg fun a ha ↦ (hfac a ha).1, ?_⟩
  calc ∏ a ∈ A.erase x, (1 + ε a * quadraticChar F (x - a))
      ≤ ∏ _a ∈ A.erase x, (2 : ℤ) :=
        prod_le_prod₀ (fun a ha ↦ (hfac a ha).1) (fun a ha ↦ (hfac a ha).2)
    _ = 2 ^ (#A - 1) := by rw [prod_const, card_erase_of_mem hx]

namespace Finset

-- proof-specific: boundary sum bound over A for abs_two_pow_mul_card_sub_le.
/-- The boundary contribution `∑_{x ∈ A} ∏_{a ∈ A} (1 + ε a * η(x - a))` lies in
`[0, #A * 2 ^ #A / 2]`. -/
private theorem sum_mem_prod_one_add_bounds (A : Finset F) (ε : F → ℤ)
    (hε : ∀ a ∈ A, ε a = 1 ∨ ε a = -1) :
    (0 : ℝ) ≤ ((∑ x ∈ A, ∏ a ∈ A, (1 + ε a * quadraticChar F (x - a)) : ℤ) : ℝ) ∧
      ((∑ x ∈ A, ∏ a ∈ A, (1 + ε a * quadraticChar F (x - a)) : ℤ) : ℝ) ≤
        (#A : ℝ) * 2 ^ #A / 2 := by
  refine ⟨by exact_mod_cast sum_nonneg fun x hx ↦
      (TauCeti.prod_one_add_mul_quadraticChar_bounds_of_mem hε hx).1, ?_⟩
  have hZ : ∑ x ∈ A, ∏ a ∈ A, (1 + ε a * quadraticChar F (x - a)) ≤ #A * (2 : ℤ) ^ (#A - 1) := by
    calc ∑ x ∈ A, ∏ a ∈ A, (1 + ε a * quadraticChar F (x - a))
        ≤ ∑ _x ∈ A, (2 : ℤ) ^ (#A - 1) :=
          sum_le_sum fun x hx ↦ (TauCeti.prod_one_add_mul_quadraticChar_bounds_of_mem hε hx).2
      _ = #A * (2 : ℤ) ^ (#A - 1) := by rw [sum_const, nsmul_eq_mul]
  have hR : ((∑ x ∈ A, ∏ a ∈ A, (1 + ε a * quadraticChar F (x - a)) : ℤ) : ℝ) ≤
      (#A : ℝ) * (2 : ℝ) ^ (#A - 1) := by exact_mod_cast hZ
  rcases eq_or_ne #A 0 with h0 | hpos
  · rw [h0] at hR ⊢
    simpa only [Nat.cast_zero, zero_mul, zero_div] using hR
  · calc ((∑ x ∈ A, ∏ a ∈ A, (1 + ε a * quadraticChar F (x - a)) : ℤ) : ℝ)
        ≤ (#A : ℝ) * (2 : ℝ) ^ (#A - 1) := hR
      _ = (#A : ℝ) * 2 ^ #A / 2 := by
          rw [eq_div_iff two_ne_zero, mul_assoc, ← pow_succ,
            Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hpos)]

end Finset

end Helpers

namespace TauCeti

variable {F : Type*} [Field F] [Finite F] [DecidableEq F]

attribute [local instance] Fintype.ofFinite

-- proof-specific: Weil bound for one nonempty subset term in abs_sum_prod_one_add_sub_card_le.
/-- Weil's bound for the product of quadratic characters `∏_{a ∈ T} η(x - a)` over a nonempty
finite set `T ⊆ F` in odd characteristic: `|∑_x ∏_{a ∈ T} η(x - a)| ≤ (#T - 1) √q`. -/
private theorem abs_sum_prod_quadraticChar_sub_le (hF : ringChar F ≠ 2) {T : Finset F}
    (hT : T.Nonempty) :
    |((∑ x : F, ∏ a ∈ T, quadraticChar F (x - a) : ℤ) : ℝ)| ≤ ((#T : ℝ) - 1) * √(Nat.card F) := by
  classical
  let ηC : MulChar F ℂ := (quadraticChar F).ringHomComp (Int.castRingHom ℂ)
  have hηne : ηC ≠ 1 := quadraticChar_ringHomComp_ne_one hF (by simp)
  have hηsq : ηC ^ 2 = 1 := ((quadraticChar_isQuadratic F).comp (Int.castRingHom ℂ)).sq_eq_one
  have hord : orderOf ηC = 2 := orderOf_eq_prime hηsq hηne
  let f : F[X] := ∏ a ∈ T, (X - C a)
  have hnot : ¬∃ c : F, ∃ h : F[X], f = C c * h ^ orderOf ηC :=
    Polynomial.not_exists_C_mul_pow_prod_X_sub_C hT (by omega)
  have hweil := MulChar.norm_sum_apply_eval_le ηC hnot
  have hsum : ∑ x : F, ηC (f.eval x) = ((∑ x : F, ∏ a ∈ T, quadraticChar F (x - a) : ℤ) : ℂ) := by
    push_cast
    refine sum_congr rfl fun x _ ↦ ?_
    simp [f, ηC, eval_prod, map_prod]
  rw [hsum, ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs] at hweil
  refine hweil.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  have hcard : (f.map (algebraMap F (AlgebraicClosure F))).roots.toFinset.card ≤ #T := by
    calc (f.map (algebraMap F (AlgebraicClosure F))).roots.toFinset.card
        ≤ (f.map (algebraMap F (AlgebraicClosure F))).roots.card := Multiset.toFinset_card_le _
      _ ≤ (f.map (algebraMap F (AlgebraicClosure F))).natDegree := card_roots' _
      _ ≤ f.natDegree := natDegree_map_le
      _ ≤ ∑ a ∈ T, (X - C a).natDegree := natDegree_prod_le _ _
      _ = #T := by simp
  exact sub_le_sub_right (by exact_mod_cast hcard) 1

-- proof-specific: evaluation of the indicator product outside A for abs_two_pow_mul_card_sub_le.
/-- For `x ∉ A`, the integer indicator product `∏_{a ∈ A} (1 + ε a * η(x - a))` equals `2 ^ #A`
when `x` matches the sign pattern `ε` on `A` and `0` otherwise. -/
private theorem prod_one_add_mul_quadraticChar_of_notMem {A : Finset F} {ε : F → ℤ}
    (hε : ∀ a ∈ A, ε a = 1 ∨ ε a = -1) {x : F} (hx : x ∉ A) :
    ∏ a ∈ A, (1 + ε a * quadraticChar F (x - a)) =
      if ∀ a ∈ A, quadraticChar F (x - a) = ε a then (2 : ℤ) ^ #A else 0 := by
  split_ifs with hmatch
  · calc ∏ a ∈ A, (1 + ε a * quadraticChar F (x - a))
        = ∏ _a ∈ A, (2 : ℤ) := prod_congr rfl fun a ha ↦ by
          rw [hmatch a ha]
          rcases hε a ha with h | h <;> norm_num [h]
      _ = 2 ^ #A := prod_const _
  · push Not at hmatch
    obtain ⟨a, ha, hne⟩ := hmatch
    refine prod_eq_zero ha ?_
    have hxa : x - a ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      subst h
      exact hx ha
    rcases hε a ha with h1 | h1 <;> rcases quadraticChar_dichotomy hxa with h2 | h2 <;>
      simp_all

-- proof-specific: subset-expansion Weil estimate for the main term of abs_two_pow_mul_card_sub_le.
/-- Expanding `∑_x ∏_{a ∈ A} (1 + ε a * η(x - a)) - q` over nonempty subsets `T ⊆ A` and applying
Weil's bound to each subset gives `|∑_x P(x) - q| ≤ (#A * 2 ^ #A / 2 - 2 ^ #A + 1) √q`. -/
private theorem abs_sum_prod_one_add_sub_card_le (hF : ringChar F ≠ 2) (A : Finset F) (ε : F → ℤ)
    (hε : ∀ a ∈ A, ε a = 1 ∨ ε a = -1) :
    |((∑ x : F, ∏ a ∈ A, (1 + ε a * quadraticChar F (x - a)) : ℤ) : ℝ) - Nat.card F| ≤
      ((#A : ℝ) * 2 ^ #A / 2 - 2 ^ #A + 1) * √(Nat.card F) := by
  have hexp : ∑ x : F, ∏ a ∈ A, (1 + ε a * quadraticChar F (x - a)) - (Nat.card F : ℤ) =
      ∑ T ∈ A.powerset.erase ∅, (∏ a ∈ T, ε a) * ∑ x : F, ∏ a ∈ T, quadraticChar F (x - a) := by
    simp_rw [prod_one_add, prod_mul_distrib]
    rw [sum_comm, ← add_sum_erase _ _ (empty_mem_powerset A)]
    simp only [prod_empty, sum_const, card_univ, nsmul_eq_mul, mul_one,
      Nat.card_eq_fintype_card, add_sub_cancel_left]
    exact sum_congr rfl fun T _ ↦ (mul_sum _ _ _).symm
  have hcast : ((∑ x : F, ∏ a ∈ A, (1 + ε a * quadraticChar F (x - a)) : ℤ) : ℝ) - Nat.card F =
      ∑ T ∈ A.powerset.erase ∅,
        ((∏ a ∈ T, ε a : ℤ) : ℝ) *
          ((∑ x : F, ∏ a ∈ T, quadraticChar F (x - a) : ℤ) : ℝ) := by
    exact_mod_cast hexp
  rw [hcast]
  calc |∑ T ∈ A.powerset.erase ∅,
          ((∏ a ∈ T, ε a : ℤ) : ℝ) * ((∑ x : F, ∏ a ∈ T, quadraticChar F (x - a) : ℤ) : ℝ)|
      ≤ ∑ T ∈ A.powerset.erase ∅,
          |((∏ a ∈ T, ε a : ℤ) : ℝ)| *
            |((∑ x : F, ∏ a ∈ T, quadraticChar F (x - a) : ℤ) : ℝ)| := by
        simpa only [abs_mul] using
          abs_sum_le_sum_abs (f := fun T ↦ ((∏ a ∈ T, ε a : ℤ) : ℝ) *
            ((∑ x : F, ∏ a ∈ T, quadraticChar F (x - a) : ℤ) : ℝ)) (s := A.powerset.erase ∅)
    _ ≤ ∑ T ∈ A.powerset.erase ∅, ((#T : ℝ) - 1) * √(Nat.card F) := by
        refine sum_le_sum fun T hT ↦ ?_
        have hTsub : T ⊆ A := mem_powerset.mp (mem_of_mem_erase hT)
        have hεabs : |((∏ a ∈ T, ε a : ℤ) : ℝ)| = 1 := by
          rw [Int.cast_prod, abs_prod]
          exact prod_eq_one fun a ha ↦ by rcases hε a (hTsub ha) with h | h <;> norm_num [h]
        rw [hεabs, one_mul]
        exact abs_sum_prod_quadraticChar_sub_le hF (ne_empty_iff_nonempty.mp (mem_erase.mp hT).1)
    _ = ((#A : ℝ) * 2 ^ #A / 2 - 2 ^ #A + 1) * √(Nat.card F) := by
        rw [← sum_mul]
        congr 1
        have hcard : ∑ T ∈ A.powerset, (#T : ℝ) = (#A : ℝ) * 2 ^ #A / 2 := by
          have hN : ∑ T ∈ A.powerset, (#T : ℝ) = (#A : ℝ) * (2 : ℝ) ^ (#A - 1) := by
            exact_mod_cast A.sum_powerset_card
          rcases eq_or_ne #A 0 with h0 | hpos
          · simp [hN, h0]
          · rw [hN, eq_div_iff two_ne_zero, mul_assoc, ← pow_succ,
              Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hpos)]
        have hfull : ∑ T ∈ A.powerset, ((#T : ℝ) - 1) = (#A : ℝ) * 2 ^ #A / 2 - 2 ^ #A := by
          rw [sum_sub_distrib, hcard, sum_const, card_powerset, nsmul_eq_mul,
            mul_one, Nat.cast_pow, Nat.cast_ofNat]
        have hsplit := add_sum_erase A.powerset (fun T ↦ (#T : ℝ) - 1) (empty_mem_powerset A)
        simp only [card_empty, Nat.cast_zero, zero_sub] at hsplit
        linarith

/-- **Prescribed quadratic-character patterns.** Let `F` be a finite field of odd characteristic,
`A ⊆ F` a finite set, and `ε : F → ℤ` a choice of signs `±1` on `A`. The number `N` of points
`x ∉ A` satisfying `quadraticChar F (x - a) = ε a` for every `a ∈ A` satisfies
`|2 ^ #A * N - q| ≤ (#A * 2 ^ #A / 2 - 2 ^ #A + 1) * √q + #A * 2 ^ #A / 2`. -/
theorem abs_two_pow_mul_card_sub_le (hF : ringChar F ≠ 2) (A : Finset F) (ε : F → ℤ)
    (hε : ∀ a ∈ A, ε a = 1 ∨ ε a = -1) :
    |(2 : ℝ) ^ #A * #{x | x ∉ A ∧ ∀ a ∈ A, quadraticChar F (x - a) = ε a} - Nat.card F| ≤
      ((#A : ℝ) * 2 ^ #A / 2 - 2 ^ #A + 1) * √(Nat.card F) + (#A : ℝ) * 2 ^ #A / 2 := by
  let Q : F → ℤ := fun x ↦ ∏ a ∈ A, (1 + ε a * quadraticChar F (x - a))
  have hfilt : (univ \ A).filter (fun x ↦ ∀ a ∈ A, quadraticChar F (x - a) = ε a) =
      ({x | x ∉ A ∧ ∀ a ∈ A, quadraticChar F (x - a) = ε a} : Finset F) := by
    ext x
    simp
  have hcompl : ∑ x ∈ univ \ A, Q x =
      (2 : ℤ) ^ #A * #{x | x ∉ A ∧ ∀ a ∈ A, quadraticChar F (x - a) = ε a} := by
    calc ∑ x ∈ univ \ A, Q x
        = ∑ x ∈ univ \ A,
            if ∀ a ∈ A, quadraticChar F (x - a) = ε a then (2 : ℤ) ^ #A else 0 :=
          sum_congr rfl fun x hx ↦ prod_one_add_mul_quadraticChar_of_notMem hε (mem_sdiff.mp hx).2
      _ = ∑ _x ∈ (univ \ A).filter (fun x ↦ ∀ a ∈ A, quadraticChar F (x - a) = ε a),
            (2 : ℤ) ^ #A := (sum_filter _ _).symm
      _ = (2 : ℤ) ^ #A * #{x | x ∉ A ∧ ∀ a ∈ A, quadraticChar F (x - a) = ε a} := by
          rw [hfilt, sum_const, nsmul_eq_mul, mul_comm]
  have hZ : ∑ x : F, Q x =
      (2 : ℤ) ^ #A * #{x | x ∉ A ∧ ∀ a ∈ A, quadraticChar F (x - a) = ε a} + ∑ x ∈ A, Q x := by
    rw [← sum_sdiff (subset_univ A), hcompl]
  have hR : ((∑ x : F, Q x : ℤ) : ℝ) =
      (2 : ℝ) ^ #A * #{x | x ∉ A ∧ ∀ a ∈ A, quadraticChar F (x - a) = ε a} +
        ((∑ x ∈ A, Q x : ℤ) : ℝ) := by
    exact_mod_cast hZ
  have hdiff : (2 : ℝ) ^ #A * #{x | x ∉ A ∧ ∀ a ∈ A, quadraticChar F (x - a) = ε a} - Nat.card F =
      (((∑ x : F, Q x : ℤ) : ℝ) - Nat.card F) - ((∑ x ∈ A, Q x : ℤ) : ℝ) := by
    linarith
  obtain ⟨hA_nonneg, hA_le⟩ := A.sum_mem_prod_one_add_bounds ε hε
  rw [hdiff]
  calc |(((∑ x : F, Q x : ℤ) : ℝ) - Nat.card F) - ((∑ x ∈ A, Q x : ℤ) : ℝ)|
      ≤ |((∑ x : F, Q x : ℤ) : ℝ) - Nat.card F| + |((∑ x ∈ A, Q x : ℤ) : ℝ)| := abs_sub _ _
    _ ≤ ((#A : ℝ) * 2 ^ #A / 2 - 2 ^ #A + 1) * √(Nat.card F) + (#A : ℝ) * 2 ^ #A / 2 := by
        rw [abs_of_nonneg hA_nonneg]
        exact add_le_add (abs_sum_prod_one_add_sub_card_le hF A ε hε) hA_le

omit [Field F] [Finite F] [DecidableEq F] in
-- proof-specific: threshold error bound for exists_quadraticChar_pattern_of_card_le.
/-- For `m ^ 2 * 4 ^ (m - 1) < q`, the Weil-bound error term
`(m * 2 ^ m / 2 - 2 ^ m + 1) * √q + m * 2 ^ m / 2` is strictly smaller than `q`. -/
private theorem pattern_error_lt_of_sq_mul_pow_lt {m q : ℕ}
    (hq : m ^ 2 * 4 ^ (m - 1) < q) :
    ((m : ℝ) * 2 ^ m / 2 - 2 ^ m + 1) * √q + (m : ℝ) * 2 ^ m / 2 < q := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp only [Nat.cast_zero, zero_mul, pow_zero, zero_div, zero_sub, neg_add_cancel, add_zero,
      Nat.cast_pos]
    simpa using hq
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
  set M : ℝ := (m : ℝ) * (2 : ℝ) ^ (m - 1)
  have hM1 : 1 ≤ M := by
    have h1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (m - 1) := one_le_pow₀ (by norm_num)
    nlinarith
  have hMsq : M ^ 2 < q := by
    have hMsq_eq : M ^ 2 = ((m ^ 2 * 4 ^ (m - 1) : ℕ) : ℝ) := by
      simp only [M, mul_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [← pow_mul, mul_comm (m - 1) 2, pow_mul]
      norm_num
    rw [hMsq_eq]
    exact_mod_cast hq
  have hMlt : M < √q := (Real.lt_sqrt (by linarith)).mpr hMsq
  have htwo : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hm]
  have hhalf : (m : ℝ) * (2 : ℝ) ^ m / 2 = M := by
    rw [htwo]
    simp only [M]
    ring
  have h2ge : (2 : ℝ) ≤ (2 : ℝ) ^ m := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm
  have hqsq : (q : ℝ) = √q ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg _)).symm
  have h1 : (M - (2 : ℝ) ^ m + 1) * √q ≤ (M - 1) * √q :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  rw [hhalf]
  nlinarith

/-- Whenever `F` has odd characteristic and `q > n ^ 2 * 4 ^ (n - 1)`, every prescribed `±1`
quadratic-character pattern on a set `A ⊆ F` of size at most `n` is realized at some `z ∉ A`. -/
theorem exists_quadraticChar_pattern_of_card_le (hF : ringChar F ≠ 2) {n : ℕ}
    (hn : n ^ 2 * 4 ^ (n - 1) < Nat.card F) (A : Finset F) (hA : #A ≤ n) (ε : F → ℤ)
    (hε : ∀ a ∈ A, ε a = 1 ∨ ε a = -1) :
    ∃ z, z ∉ A ∧ ∀ a ∈ A, quadraticChar F (z - a) = ε a := by
  have hmono : #A ^ 2 * 4 ^ (#A - 1) < Nat.card F :=
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.pow_le_pow_left hA 2)
      (Nat.pow_le_pow_right (by omega) (Nat.sub_le_sub_right hA 1))) hn
  have herr := pattern_error_lt_of_sq_mul_pow_lt hmono
  have hbound := (abs_le.mp (abs_two_pow_mul_card_sub_le hF A ε hε)).1
  set N : ℕ := #{x | x ∉ A ∧ ∀ a ∈ A, quadraticChar F (x - a) = ε a}
  have hNpos : 0 < (2 : ℝ) ^ #A * (N : ℝ) := by linarith
  have hcardpos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
    simp [hN0] at hNpos
  obtain ⟨z, hz⟩ := card_pos.mp hcardpos
  exact ⟨z, (mem_filter.mp hz).2⟩

end TauCeti
