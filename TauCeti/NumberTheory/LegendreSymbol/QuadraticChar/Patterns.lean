/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.GroupTheory.OrderOfElement
import TauCeti.Algebra.BigOperators.Finset.Powerset
import TauCeti.Algebra.Polynomial.Squarefree.Basic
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
over nonempty subsets `T ⊆ A` of the character sums `∑_x η(∏_{a ∈ T} (x - a))`. Each polynomial
`∏_{a ∈ T} (X - a)` is squarefree of positive degree, hence not a constant times a square
(`Squarefree.ne_C_mul_pow`), so Weil's bound gives at most `(#T - 1) √q` per subset; summing over
the subsets uses `Finset.sum_powerset_card`.

## Main results

* `TauCeti.abs_two_pow_mul_card_sub_le`: the count of points realizing a prescribed `±1`
  quadratic-character pattern on `A`, in odd characteristic.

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

namespace TauCeti

variable {F : Type*} [Field F] [Finite F] [DecidableEq F]

attribute [local instance] Fintype.ofFinite

-- proof-specific: boundary bound for the indicator products in abs_two_pow_mul_card_sub_le.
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

-- proof-specific: Weil bound for one nonempty subset term of the subset expansion below.
/-- In odd characteristic, for a nonempty finite set `T ⊆ F`,
`|∑_x ∏_{a ∈ T} η(x - a)| ≤ (#T - 1) √q`. -/
private theorem abs_sum_prod_quadraticChar_sub_le (hF : ringChar F ≠ 2) {T : Finset F}
    (hT : T.Nonempty) :
    |((∑ x : F, ∏ a ∈ T, quadraticChar F (x - a) : ℤ) : ℝ)| ≤ ((#T : ℝ) - 1) * √(Nat.card F) := by
  classical
  let ηC : MulChar F ℂ := (quadraticChar F).ringHomComp (Int.castRingHom ℂ)
  have hord : orderOf ηC = 2 := orderOf_eq_prime
    ((quadraticChar_isQuadratic F).comp (Int.castRingHom ℂ)).sq_eq_one
    (quadraticChar_ringHomComp_ne_one hF (by simp))
  let f : F[X] := ∏ a ∈ T, (X - C a)
  have hdeg : f.natDegree = #T := by
    rw [natDegree_prod_of_monic _ _ fun a _ ↦ monic_X_sub_C a]
    simp
  have hsq : Squarefree f :=
    (separable_prod_X_sub_C_iff' (f := id).mpr fun _ _ _ _ h ↦ h).squarefree
  have hweil := MulChar.norm_sum_apply_eval_le ηC (f := f) fun ⟨c, h, hEq⟩ ↦
    hsq.ne_C_mul_pow (by rw [hdeg]; exact hT.card_pos) c h (by omega) hEq
  have hsum : ∑ x : F, ηC (f.eval x) = ((∑ x : F, ∏ a ∈ T, quadraticChar F (x - a) : ℤ) : ℂ) := by
    push_cast
    exact sum_congr rfl fun x _ ↦ by simp [f, ηC, eval_prod, map_prod]
  rw [hsum, ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs] at hweil
  refine hweil.trans (mul_le_mul_of_nonneg_right (sub_le_sub_right ?_ 1) (Real.sqrt_nonneg _))
  -- The number of distinct roots is at most the degree `#T`.
  exact_mod_cast (Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans (natDegree_map_le.trans hdeg.le))

-- proof-specific: evaluation of the indicator product outside A for abs_two_pow_mul_card_sub_le.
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

-- proof-specific: subset-expansion Weil estimate for the main term of abs_two_pow_mul_card_sub_le.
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
          rw [sum_sub_distrib, hcard, sum_const, card_powerset, nsmul_eq_mul,
            mul_one, Nat.cast_pow, Nat.cast_ofNat]
        have hsplit := add_sum_erase A.powerset (fun T ↦ (#T : ℝ) - 1) (empty_mem_powerset A)
        simp only [card_empty, Nat.cast_zero, zero_sub] at hsplit
        linarith

/-- **Prescribed quadratic-character patterns.** Let `F` be a finite field of odd characteristic
with `q` elements, `A ⊆ F` a finite set, and `ε : F → ℤ` with `ε a = 1` or `ε a = -1` for every
`a ∈ A`. The number `N` of points `x ∉ A` with `quadraticChar F (x - a) = ε a` for every `a ∈ A`
satisfies `|2 ^ #A * N - q| ≤ (#A * 2 ^ (#A - 1) - 2 ^ #A + 1) * √q + #A * 2 ^ (#A - 1)`. -/
theorem abs_two_pow_mul_card_sub_le (hF : ringChar F ≠ 2) (A : Finset F) (ε : F → ℤ)
    (hε : ∀ a ∈ A, ε a = 1 ∨ ε a = -1) :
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

end TauCeti
