/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.Digraph.Basic
public import TauCeti.Combinatorics.SimpleGraph.Paley.Basic
import Mathlib.GroupTheory.OrderOfElement
import TauCeti.FieldTheory.Finite.Card
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import TauCeti.NumberTheory.MulChar.WeilBound

/-!
# Prescribed quadratic-character patterns and extension properties of Paley graphs and tournaments

Let `F` be a finite field with `q` elements and quadratic character `η = quadraticChar F`. When `F`
has odd characteristic, Weil's bound for multiplicative character sums
(`MulChar.norm_sum_apply_eval_le`) controls the number `N` of points `x ∉ A` satisfying
`η(x - a) = ε(a)` for every `a` in a finite set `A ⊆ F` and a prescribed sign pattern
`ε : A → {1, -1}`:

`|2 ^ #A * N - q| ≤ (#A * 2 ^ #A / 2 - 2 ^ #A + 1) * √q + #A * 2 ^ #A / 2`.

Expanding the integer indicator product `∏_{a ∈ A} (1 + ε(a) η(x - a))` turns `2 ^ #A * N` (up to
the boundary contribution from `x ∈ A`, which lies between `0` and `#A * 2 ^ (#A - 1)`) into `q`
plus a sum over nonempty subsets `T ⊆ A` of character sums `∑_x η(∏_{a ∈ T} (x - a))`. Each
polynomial `∏_{a ∈ T} (X - a)` is squarefree of degree `#T` and hence not a constant times a square,
so Weil's bound gives at most `(#T - 1) √q` per subset, and summing `(#T - 1)` over all nonempty
subsets `T ⊆ A` yields the stated coefficient.

Whenever `q > n ^ 2 * 4 ^ (n - 1)`, the main term `q` strictly exceeds the error for every subset
of size at most `n`, forcing `N > 0`. This implies:

* For `q ≡ 1 (mod 4)`, `paleyGraph F` is `n`-existentially closed: for disjoint sets `A`, `B` with
  `#A + #B ≤ n`, some vertex outside `A ∪ B` is adjacent to every vertex of `A` and to no vertex
  of `B`.
* Consequently, every finite graph on at most `n + 1` vertices embeds as an induced subgraph of
  `paleyGraph F` by greedy vertex-by-vertex extension.
* The **Paley tournament** `paleyTournament F`, the digraph on `F` with an arc `x → y` when
  `y - x` is a nonzero square (which is a tournament exactly when `q ≡ 3 (mod 4)`), satisfies the
  same `n`-existential closure threshold for every finite field `F` with `q > n ^ 2 * 4 ^ (n - 1)`.

## Main definitions

* `TauCeti.paleyTournament`: the Paley tournament digraph of a field, with an arc `x → y` when
  `x ≠ y` and `y - x` is a square.

## Main results

* `TauCeti.abs_two_pow_mul_card_sub_le`: prescribed quadratic-character pattern count in odd
  characteristic.
* `TauCeti.exists_adj_forall_of_card_le`: `n`-existential closure of `paleyGraph F` for
  `q ≡ 1 (mod 4)` and `q > n ^ 2 * 4 ^ (n - 1)`.
* `TauCeti.nonempty_embedding_paleyGraph`: induced embedding of every finite graph on at most
  `n + 1` vertices into `paleyGraph F` for `q ≡ 1 (mod 4)` and `q > n ^ 2 * 4 ^ (n - 1)`.
* `TauCeti.paleyTournament_adj_iff_not_adj_iff`: `paleyTournament F` is a tournament on distinct
  vertices if and only if `q ≡ 3 (mod 4)`.
* `TauCeti.paleyTournament_exists_adj_forall_of_card_le`: `n`-existential closure of
  `paleyTournament F` for every finite field with `q > n ^ 2 * 4 ^ (n - 1)`.

## References

* A. Bonato, *The search for n-e.c. graphs*, Contributions to Discrete Mathematics 4 (2009),
  Theorem 2 (4), §3, and Theorems 3–5, pp. 4–6.
* A. Blass, G. Exoo, and F. Harary, *Paley graphs satisfy all first-order adjacency axioms*,
  J. Graph Theory 5 (1981), 435–439.
* B. Bollobás and A. Thomason, *Graphs which contain all small graphs*, European J. Combin. 2
  (1981), 13–15.
* R. L. Graham and J. H. Spencer, *A constructive solution to a tournament problem*, Canad. Math.
  Bull. 14 (1971), 45–48.
-/

public section

open Finset Polynomial SimpleGraph
open scoped Polynomial

namespace TauCeti

/-! ### Prescribed quadratic-character patterns -/

/-- A nonempty product of distinct monic linear factors `∏_{a ∈ T} (X - a)` over a field is not a
constant times a square. -/
private theorem not_exists_C_mul_sq_prod_X_sub_C {F : Type*} [Field F] {T : Finset F}
    (hT : T.Nonempty) :
    ¬∃ c : F, ∃ h : F[X], ∏ a ∈ T, (X - C a) = C c * h ^ 2 := by
  classical
  rintro ⟨c, h, hEq⟩
  obtain ⟨a, haT⟩ := hT
  have hprod : ∏ b ∈ T, (X - C b) = (X - C a) * ∏ b ∈ T.erase a, (X - C b) :=
    (mul_prod_erase T (fun b ↦ X - C b) haT).symm
  have hne : (∏ b ∈ T, (X - C b) : F[X]) ≠ 0 :=
    prod_ne_zero_iff.mpr fun b _ ↦ X_sub_C_ne_zero b
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp only [map_zero, zero_mul] at hEq
    exact hne hEq
  have hroot : h.eval a = 0 := by
    have hev := congrArg (Polynomial.eval a) hEq
    rw [hprod, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, eval_mul, eval_C,
      eval_pow] at hev
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hev.symm).resolve_left hc0)
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hroot
  have hdvd : (X - C a) ∣ ∏ b ∈ T.erase a, (X - C b) := by
    refine ⟨C c * q ^ 2, mul_left_cancel₀ (X_sub_C_ne_zero a) ?_⟩
    calc (X - C a) * ∏ b ∈ T.erase a, (X - C b)
        = ∏ b ∈ T, (X - C b) := hprod.symm
      _ = C c * ((X - C a) * q) ^ 2 := by rw [hEq, hq]
      _ = (X - C a) * ((X - C a) * (C c * q ^ 2)) := by ring
  obtain ⟨r, hr⟩ := hdvd
  have hev0 : eval a (∏ b ∈ T.erase a, (X - C b)) = 0 := by
    rw [hr, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul]
  rw [eval_prod, prod_eq_zero_iff] at hev0
  obtain ⟨b, hb, hab⟩ := hev0
  rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hab
  exact (mem_erase.mp hb).1 hab.symm

/-- Sum of `(#T : ℝ)` over all subsets `T ⊆ A` equals `#A * 2 ^ #A / 2`. -/
private theorem sum_powerset_card_real {α : Type*} (A : Finset α) :
    ∑ T ∈ A.powerset, (#T : ℝ) = (#A : ℝ) * 2 ^ #A / 2 := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [powerset_insert, sum_union]
    · rw [sum_image, card_insert_of_notMem ha]
      · have hcongr : ∑ T ∈ s.powerset, (#(insert a T) : ℝ) = ∑ T ∈ s.powerset, ((#T : ℝ) + 1) :=
          sum_congr rfl fun T hT ↦ by
            rw [card_insert_of_notMem fun h ↦ ha (mem_powerset.mp hT h), Nat.cast_add, Nat.cast_one]
        rw [hcongr, sum_add_distrib, ih, sum_const, card_powerset, nsmul_eq_mul, mul_one]
        push_cast
        ring
      · intro T₁ hT₁ T₂ hT₂ hEq
        have h1 : a ∉ T₁ := fun h ↦ ha (mem_powerset.mp hT₁ h)
        have h2 : a ∉ T₂ := fun h ↦ ha (mem_powerset.mp hT₂ h)
        simpa [erase_insert h1, erase_insert h2] using congrArg (fun S ↦ S.erase a) hEq
    · rw [Finset.disjoint_left]
      intro T hTs hTim
      obtain ⟨S, -, rfl⟩ := mem_image.mp hTim
      exact ha (mem_powerset.mp hTs (mem_insert_self a S))

section PatternCount

variable {F : Type*} [Field F] [Finite F] [DecidableEq F]

attribute [local instance] Fintype.ofFinite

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
  have hnot : ¬∃ c : F, ∃ h : F[X], f = C c * h ^ orderOf ηC := by
    rw [hord]
    exact not_exists_C_mul_sq_prod_X_sub_C hT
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
    have hxa : x - a ≠ 0 := sub_ne_zero.mpr fun h ↦ hx (h ▸ ha)
    rcases hε a ha with h1 | h1 <;> rcases quadraticChar_dichotomy hxa with h2 | h2 <;>
      simp_all

/-- For `x ∈ A`, the integer indicator product `∏_{a ∈ A} (1 + ε a * η(x - a))` lies in
`[0, 2 ^ (#A - 1)]`, since the `a = x` factor is `1` and each other factor is `0` or `2`. -/
private theorem prod_one_add_mul_quadraticChar_bounds_of_mem {A : Finset F} {ε : F → ℤ}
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
        have hfull : ∑ T ∈ A.powerset, ((#T : ℝ) - 1) = (#A : ℝ) * 2 ^ #A / 2 - 2 ^ #A := by
          rw [sum_sub_distrib, sum_powerset_card_real, sum_const, card_powerset, nsmul_eq_mul,
            mul_one, Nat.cast_pow, Nat.cast_ofNat]
        have hsplit := add_sum_erase A.powerset (fun T ↦ (#T : ℝ) - 1) (empty_mem_powerset A)
        simp only [card_empty, Nat.cast_zero, zero_sub] at hsplit
        linarith

/-- The boundary contribution `∑_{x ∈ A} ∏_{a ∈ A} (1 + ε a * η(x - a))` lies in
`[0, #A * 2 ^ #A / 2]`. -/
private theorem sum_mem_prod_one_add_bounds (A : Finset F) (ε : F → ℤ)
    (hε : ∀ a ∈ A, ε a = 1 ∨ ε a = -1) :
    (0 : ℝ) ≤ ((∑ x ∈ A, ∏ a ∈ A, (1 + ε a * quadraticChar F (x - a)) : ℤ) : ℝ) ∧
      ((∑ x ∈ A, ∏ a ∈ A, (1 + ε a * quadraticChar F (x - a)) : ℤ) : ℝ) ≤
        (#A : ℝ) * 2 ^ #A / 2 := by
  refine ⟨by exact_mod_cast sum_nonneg fun x hx ↦
      (prod_one_add_mul_quadraticChar_bounds_of_mem hε hx).1, ?_⟩
  have hZ : ∑ x ∈ A, ∏ a ∈ A, (1 + ε a * quadraticChar F (x - a)) ≤ #A * (2 : ℤ) ^ (#A - 1) := by
    calc ∑ x ∈ A, ∏ a ∈ A, (1 + ε a * quadraticChar F (x - a))
        ≤ ∑ _x ∈ A, (2 : ℤ) ^ (#A - 1) :=
          sum_le_sum fun x hx ↦ (prod_one_add_mul_quadraticChar_bounds_of_mem hε hx).2
      _ = #A * (2 : ℤ) ^ (#A - 1) := by rw [sum_const, nsmul_eq_mul]
  have hR : ((∑ x ∈ A, ∏ a ∈ A, (1 + ε a * quadraticChar F (x - a)) : ℤ) : ℝ) ≤
      (#A : ℝ) * (2 : ℝ) ^ (#A - 1) := by exact_mod_cast hZ
  rcases eq_or_ne #A 0 with h0 | hpos
  · simpa [h0] using hR
  · calc ((∑ x ∈ A, ∏ a ∈ A, (1 + ε a * quadraticChar F (x - a)) : ℤ) : ℝ)
        ≤ (#A : ℝ) * (2 : ℝ) ^ (#A - 1) := hR
      _ = (#A : ℝ) * 2 ^ #A / 2 := by
          rw [eq_div_iff two_ne_zero, mul_assoc, ← pow_succ,
            Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hpos)]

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
  obtain ⟨hA_nonneg, hA_le⟩ := sum_mem_prod_one_add_bounds A ε hε
  rw [hdiff]
  calc |(((∑ x : F, Q x : ℤ) : ℝ) - Nat.card F) - ((∑ x ∈ A, Q x : ℤ) : ℝ)|
      ≤ |((∑ x : F, Q x : ℤ) : ℝ) - Nat.card F| + |((∑ x ∈ A, Q x : ℤ) : ℝ)| := abs_sub _ _
    _ ≤ ((#A : ℝ) * 2 ^ #A / 2 - 2 ^ #A + 1) * √(Nat.card F) + (#A : ℝ) * 2 ^ #A / 2 := by
        rw [abs_of_nonneg hA_nonneg]
        exact add_le_add (abs_sum_prod_one_add_sub_card_le hF A ε hε) hA_le

omit [Field F] [Finite F] [DecidableEq F] in
/-- For `m ≥ 1` and `m ^ 2 * 4 ^ (m - 1) < q`, the Weil-bound error term
`(m * 2 ^ m / 2 - 2 ^ m + 1) * √q + m * 2 ^ m / 2` is strictly smaller than `q`. -/
private theorem pattern_error_lt_of_sq_mul_pow_lt {m q : ℕ} (hm : 1 ≤ m)
    (hq : m ^ 2 * 4 ^ (m - 1) < q) :
    ((m : ℝ) * 2 ^ m / 2 - 2 ^ m + 1) * √q + (m : ℝ) * 2 ^ m / 2 < q := by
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
private theorem exists_quadraticChar_pattern_of_card_le (hF : ringChar F ≠ 2) {n : ℕ}
    (hn : n ^ 2 * 4 ^ (n - 1) < Nat.card F) (A : Finset F) (hA : #A ≤ n) (ε : F → ℤ)
    (hε : ∀ a ∈ A, ε a = 1 ∨ ε a = -1) :
    ∃ z, z ∉ A ∧ ∀ a ∈ A, quadraticChar F (z - a) = ε a := by
  rcases eq_or_ne #A 0 with h0 | hpos
  · exact ⟨0, by simp [card_eq_zero.mp h0]⟩
  have hm1 : 1 ≤ #A := Nat.one_le_iff_ne_zero.mpr hpos
  have hmono : #A ^ 2 * 4 ^ (#A - 1) < Nat.card F :=
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.pow_le_pow_left hA 2)
      (Nat.pow_le_pow_right (by omega) (Nat.sub_le_sub_right hA 1))) hn
  have herr := pattern_error_lt_of_sq_mul_pow_lt hm1 hmono
  have hbound := (abs_le.mp (abs_two_pow_mul_card_sub_le hF A ε hε)).1
  set N : ℕ := #{x | x ∉ A ∧ ∀ a ∈ A, quadraticChar F (x - a) = ε a}
  have hNpos : 0 < (2 : ℝ) ^ #A * (N : ℝ) := by linarith
  have hcardpos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
    simp [hN0] at hNpos
  obtain ⟨z, hz⟩ := card_pos.mp hcardpos
  exact ⟨z, (mem_filter.mp hz).2⟩

end PatternCount

/-! ### Existential closure and induced subgraphs -/

section Extension

variable {F : Type*} [Field F] [Finite F]

/-- **Existential closure of the Paley graph.** For a finite field with `q ≡ 1 (mod 4)` elements
and `q > n ^ 2 * 4 ^ (n - 1)`, for any disjoint sets `A`, `B` with `#A + #B ≤ n` there is a vertex
outside `A ∪ B` adjacent to every vertex of `A` and to no vertex of `B`. -/
theorem exists_adj_forall_of_card_le (hF : Nat.card F % 4 = 1) {n : ℕ}
    (hn : n ^ 2 * 4 ^ (n - 1) < Nat.card F) (A B : Finset F) (hAB : Disjoint A B)
    (hcard : #A + #B ≤ n) :
    ∃ z, z ∉ A ∧ z ∉ B ∧ (∀ a ∈ A, (paleyGraph F).Adj z a) ∧
      ∀ b ∈ B, ¬(paleyGraph F).Adj z b := by
  classical
  let _ := Fintype.ofFinite F
  have hsq : IsSquare (-1 : F) :=
    (FiniteField.isSquare_neg_one_iff_natCard (K := F)).mpr (by omega)
  have hF2 : ringChar F ≠ 2 :=
    FiniteField.ringChar_ne_two_of_odd_card (Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_one hF))
  let ε : F → ℤ := fun x ↦ if x ∈ A then 1 else -1
  have hε : ∀ x ∈ A ∪ B, ε x = 1 ∨ ε x = -1 := fun x _ ↦ by
    by_cases hx : x ∈ A <;> simp [ε, hx]
  have hABcard : #(A ∪ B) ≤ n := by rwa [card_union_of_disjoint hAB]
  obtain ⟨z, hzAB, hzpat⟩ := exists_quadraticChar_pattern_of_card_le hF2 hn (A ∪ B) hABcard ε hε
  refine ⟨z, fun h ↦ hzAB (mem_union_left B h), fun h ↦ hzAB (mem_union_right A h), ?_, ?_⟩
  · intro a ha
    rw [paleyGraph_adj_iff_quadraticChar_eq_one hsq, hzpat a (mem_union_left B ha)]
    simp [ε, ha]
  · intro b hb
    rw [paleyGraph_adj_iff_quadraticChar_eq_one hsq, hzpat b (mem_union_right A hb)]
    have hbA : b ∉ A := disjoint_right.mp hAB hb
    simp [ε, hbA]

omit [Finite F] in
/-- Extending an induced embedding of `H.comap Fin.castSuccEmb` by a vertex `z` correctly joined
to the image of the neighbors and non-neighbors of `Fin.last m` yields an induced embedding of
`H`. -/
private theorem embedding_lastCases {m : ℕ} {H : SimpleGraph (Fin (m + 1))}
    (f : H.comap Fin.castSuccEmb ↪g paleyGraph F) {z : F} (hz_ne : ∀ i : Fin m, f i ≠ z)
    (hadj : ∀ i : Fin m, H.Adj (Fin.last m) i.castSucc → (paleyGraph F).Adj z (f i))
    (hnadj : ∀ i : Fin m, ¬H.Adj (Fin.last m) i.castSucc → ¬(paleyGraph F).Adj z (f i)) :
    Nonempty (H ↪g paleyGraph F) := by
  have hinj : Function.Injective (Fin.lastCases z f) := by
    intro u v
    refine Fin.lastCases ?_ (fun i ↦ ?_) u <;> refine Fin.lastCases ?_ (fun j ↦ ?_) v <;> intro hEq
    · rfl
    · simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at hEq
      exact absurd hEq.symm (hz_ne j)
    · simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at hEq
      exact absurd hEq (hz_ne i)
    · simp only [Fin.lastCases_castSucc] at hEq
      exact congrArg Fin.castSucc (f.injective hEq)
  refine ⟨⟨⟨Fin.lastCases z f, hinj⟩, fun {u v} ↦ ?_⟩⟩
  refine Fin.lastCases ?_ (fun i ↦ ?_) u <;> refine Fin.lastCases ?_ (fun j ↦ ?_) v
  · simp
  · simp only [Function.Embedding.coeFn_mk, Fin.lastCases_last, Fin.lastCases_castSucc]
    exact ⟨fun h ↦ by_contra fun hna ↦ hnadj j hna h, hadj j⟩
  · simp only [Function.Embedding.coeFn_mk, Fin.lastCases_last, Fin.lastCases_castSucc]
    exact ⟨fun h ↦ by_contra fun hna ↦ hnadj i (fun ha ↦ hna ha.symm) h.symm,
      fun h ↦ (hadj i h.symm).symm⟩
  · simp only [Function.Embedding.coeFn_mk, Fin.lastCases_castSucc]
    exact f.map_rel_iff

/-- Every simple graph on `Fin k` with `k ≤ n + 1` embeds as an induced subgraph of `paleyGraph F`
when `q ≡ 1 (mod 4)` and `q > n ^ 2 * 4 ^ (n - 1)`. -/
private theorem nonempty_embedding_paleyGraph_fin (hF : Nat.card F % 4 = 1) {n : ℕ}
    (hn : n ^ 2 * 4 ^ (n - 1) < Nat.card F) :
    ∀ {k : ℕ}, k ≤ n + 1 → ∀ H : SimpleGraph (Fin k), Nonempty (H ↪g paleyGraph F)
  | 0, _, H => ⟨⟨Function.Embedding.ofIsEmpty, fun {a} ↦ Fin.elim0 a⟩⟩
  | m + 1, hm, H => by
    classical
    obtain ⟨f⟩ := nonempty_embedding_paleyGraph_fin hF hn (by omega : m ≤ n + 1)
      (H.comap Fin.castSuccEmb)
    let S₁ : Finset (Fin m) := univ.filter fun i ↦ H.Adj (Fin.last m) i.castSucc
    let S₂ : Finset (Fin m) := univ.filter fun i ↦ ¬H.Adj (Fin.last m) i.castSucc
    let A : Finset F := S₁.image f
    let B : Finset F := S₂.image f
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro y hyA hyB
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hyA
      obtain ⟨j, hj, hEq⟩ := mem_image.mp hyB
      exact (mem_filter.mp hj).2 (f.injective hEq ▸ (mem_filter.mp hi).2)
    have hcard : #A + #B ≤ n := by
      have hSdisj : Disjoint S₁ S₂ := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        exact (mem_filter.mp hi2).2 (mem_filter.mp hi1).2
      have hSunion : S₁ ∪ S₂ = univ := by
        ext i
        simp [S₁, S₂, em]
      rw [card_image_of_injective _ f.injective, card_image_of_injective _ f.injective,
        ← card_union_of_disjoint hSdisj, hSunion, card_univ, Fintype.card_fin]
      omega
    obtain ⟨z, hzA, hzB, hadjA, hnadjB⟩ := exists_adj_forall_of_card_le hF hn A B hdisj hcard
    refine embedding_lastCases f (fun i hEq ↦ ?_)
      (fun i hi ↦ hadjA (f i) (mem_image_of_mem f (mem_filter.mpr ⟨mem_univ i, hi⟩)))
      (fun i hi ↦ hnadjB (f i) (mem_image_of_mem f (mem_filter.mpr ⟨mem_univ i, hi⟩)))
    by_cases h : H.Adj (Fin.last m) i.castSucc
    · exact hzA (hEq ▸ mem_image_of_mem f (mem_filter.mpr ⟨mem_univ i, h⟩))
    · exact hzB (hEq ▸ mem_image_of_mem f (mem_filter.mpr ⟨mem_univ i, h⟩))

/-- **Induced subgraphs of the Paley graph.** For a finite field with `q ≡ 1 (mod 4)` elements and
`q > n ^ 2 * 4 ^ (n - 1)`, every finite graph `H` on at most `n + 1` vertices embeds as an induced
subgraph of `paleyGraph F`. -/
theorem nonempty_embedding_paleyGraph (hF : Nat.card F % 4 = 1) {n : ℕ}
    (hn : n ^ 2 * 4 ^ (n - 1) < Nat.card F) {W : Type*} [Finite W] (H : SimpleGraph W)
    (hW : Nat.card W ≤ n + 1) :
    Nonempty (H ↪g paleyGraph F) := by
  let e : W ≃ Fin (Nat.card W) := Finite.equivFin W
  obtain ⟨f⟩ := nonempty_embedding_paleyGraph_fin hF hn hW (H.comap e.symm)
  exact ⟨⟨e.toEmbedding.trans f.toEmbedding, fun {u v} ↦ by
    change (paleyGraph F).Adj (f (e u)) (f (e v)) ↔ H.Adj u v
    rw [f.map_rel_iff]
    simp⟩⟩

/-! ### Paley tournaments -/

/-- The **Paley tournament** of a field `F`: a directed graph with an arc from `x` to `y` when
`x ≠ y` and `y - x` is a square. For a finite field with `q ≡ 3 (mod 4)` elements this is a
tournament. -/
def paleyTournament (F : Type*) [Field F] : Digraph F where
  Adj x y := x ≠ y ∧ IsSquare (y - x)

@[simp]
theorem paleyTournament_adj {K : Type*} [Field K] {x y : K} :
    (paleyTournament K).Adj x y ↔ x ≠ y ∧ IsSquare (y - x) :=
  Iff.rfl

/-- For a finite field `F`, `paleyTournament F` is a tournament (between any two distinct vertices,
exactly one of the two directed arcs is present) if and only if `Nat.card F % 4 = 3`. -/
theorem paleyTournament_adj_iff_not_adj_iff :
    (∀ x y : F, x ≠ y → ((paleyTournament F).Adj x y ↔ ¬(paleyTournament F).Adj y x)) ↔
      Nat.card F % 4 = 3 := by
  classical
  let _ := Fintype.ofFinite F
  constructor
  · intro h
    by_contra hne
    have hsq : IsSquare (-1 : F) := (FiniteField.isSquare_neg_one_iff_natCard (K := F)).mpr hne
    have h01 : (paleyTournament F).Adj 0 1 := ⟨zero_ne_one, by simp⟩
    have h10 : (paleyTournament F).Adj 1 0 := ⟨one_ne_zero, by simpa using hsq⟩
    exact ((h 0 1 zero_ne_one).mp h01) h10
  · intro hF x y hxy
    have hnsq : ¬IsSquare (-1 : F) := by
      rw [FiniteField.isSquare_neg_one_iff_natCard (K := F)]
      omega
    have hneg : quadraticChar F (-1) = -1 :=
      quadraticChar_neg_one_iff_not_isSquare.mpr hnsq
    have hmul : quadraticChar F (x - y) = -quadraticChar F (y - x) := by
      rw [show x - y = (-1 : F) * (y - x) by ring, map_mul, hneg, neg_one_mul]
    simp only [paleyTournament_adj, hxy, hxy.symm, ne_eq, not_false_eq_true, true_and]
    rw [← quadraticChar_one_iff_isSquare (sub_ne_zero.mpr hxy.symm),
      ← quadraticChar_one_iff_isSquare (sub_ne_zero.mpr hxy), hmul]
    rcases quadraticChar_dichotomy (sub_ne_zero.mpr hxy.symm) with h1 | h1 <;> simp [h1]

/-- **Existential closure of the Paley tournament.** For every finite field `F` with
`q > n ^ 2 * 4 ^ (n - 1)` and disjoint sets `A`, `B` with `#A + #B ≤ n`, some vertex `z ∉ A ∪ B`
has an arc to every vertex of `A` and an arc from every vertex of `B`. -/
theorem paleyTournament_exists_adj_forall_of_card_le {n : ℕ}
    (hn : n ^ 2 * 4 ^ (n - 1) < Nat.card F) (A B : Finset F) (hAB : Disjoint A B)
    (hcard : #A + #B ≤ n) :
    ∃ z, z ∉ A ∧ z ∉ B ∧ (∀ a ∈ A, (paleyTournament F).Adj z a) ∧
      ∀ b ∈ B, (paleyTournament F).Adj b z := by
  classical
  let _ := Fintype.ofFinite F
  by_cases hF2 : ringChar F = 2
  · have hn_le : n ≤ n ^ 2 * 4 ^ (n - 1) := by
      rcases eq_or_ne n 0 with rfl | hne
      · simp
      · have h1 : 1 ≤ n * 4 ^ (n - 1) :=
          Nat.mul_pos (Nat.pos_of_ne_zero hne) (Nat.pow_pos (by omega))
        calc n = n * 1 := (mul_one n).symm
          _ ≤ n * (n * 4 ^ (n - 1)) := Nat.mul_le_mul_left n h1
          _ = n ^ 2 * 4 ^ (n - 1) := by ring
    have hlt : #(A ∪ B) < #(univ : Finset F) := by
      rw [card_union_of_disjoint hAB, card_univ, ← Nat.card_eq_fintype_card]
      omega
    obtain ⟨z, -, hz⟩ := exists_mem_notMem_of_card_lt_card hlt
    refine ⟨z, fun h ↦ hz (mem_union_left B h), fun h ↦ hz (mem_union_right A h), ?_, ?_⟩
    · intro a ha
      exact ⟨fun h ↦ hz (h ▸ mem_union_left B ha), FiniteField.isSquare_of_char_two hF2 _⟩
    · intro b hb
      exact ⟨fun h ↦ hz (h ▸ mem_union_right A hb), FiniteField.isSquare_of_char_two hF2 _⟩
  · let ε : F → ℤ := fun x ↦ if x ∈ A then quadraticChar F (-1) else 1
    have hε : ∀ x ∈ A ∪ B, ε x = 1 ∨ ε x = -1 := fun x _ ↦ by
      by_cases hx : x ∈ A
      · simpa [ε, hx] using quadraticChar_dichotomy (neg_ne_zero.mpr (one_ne_zero (α := F)))
      · simp [ε, hx]
    have hABcard : #(A ∪ B) ≤ n := by rwa [card_union_of_disjoint hAB]
    obtain ⟨z, hzAB, hzpat⟩ := exists_quadraticChar_pattern_of_card_le hF2 hn (A ∪ B) hABcard ε hε
    refine ⟨z, fun h ↦ hzAB (mem_union_left B h), fun h ↦ hzAB (mem_union_right A h), ?_, ?_⟩
    · intro a ha
      have hza : z ≠ a := fun h ↦ hzAB (h ▸ mem_union_left B ha)
      have hpat := hzpat a (mem_union_left B ha)
      simp only [ε, ha, ite_true] at hpat
      have h1 : quadraticChar F (a - z) = 1 := by
        rw [show a - z = (-1 : F) * (z - a) by ring, map_mul, hpat, ← sq,
          quadraticChar_sq_one (neg_ne_zero.mpr one_ne_zero)]
      exact ⟨hza, (quadraticChar_one_iff_isSquare (sub_ne_zero.mpr hza.symm)).mp h1⟩
    · intro b hb
      have hzb : b ≠ z := fun h ↦ hzAB (h ▸ mem_union_right A hb)
      have hpat := hzpat b (mem_union_right A hb)
      simp only [ε, disjoint_right.mp hAB hb, ite_false] at hpat
      exact ⟨hzb, (quadraticChar_one_iff_isSquare (sub_ne_zero.mpr hzb.symm)).mp hpat⟩

end Extension

end TauCeti
