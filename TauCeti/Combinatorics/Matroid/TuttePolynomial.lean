/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Data.Fin.VecNotation
public import TauCeti.Combinatorics.Matroid.Minor.Rank
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Matroid.Minor.Finite
import TauCeti.Combinatorics.Matroid.Rank.ENat

/-!
# The Tutte polynomial of a finite matroid

The Tutte polynomial of a finite matroid `M` with ground set `E` and rank function `r` is the
rank generating function
`T_M(x, y) = ∑_{A ⊆ E} (x - 1) ^ (r(E) - r(A)) * (y - 1) ^ (|A| - r(A))`,
a polynomial in two variables with integer coefficients. We realise it in
`MvPolynomial (Fin 2) ℤ`, with `X 0` standing for `x` and `X 1` for `y`, and with the natural
number `(M.eRk A).toNat` as the rank of a set `A`.

The Tutte polynomial satisfies the deletion–contraction recursion proved here: if `e` is neither
a loop nor a coloop then `T_M = T_(M ＼ e) + T_(M ／ e)`, while a loop contributes a factor `y`
and a coloop a factor `x`. The matroid with empty ground set has Tutte polynomial `1`. Passing to
the dual matroid exchanges the two variables, `T_(M✶)(x, y) = T_M(y, x)`, since the complement
`A ↦ E \ A` exchanges the two exponents.

The Tutte polynomial is universal among invariants with such a recursion (Brylawski): a function
`f` on matroids that is `1` on the empty matroid and satisfies `f(M) = y₀ f(M ＼ e)` at a loop,
`f(M) = x₀ f(M ／ e)` at a coloop and `f(M) = a f(M ＼ e) + b f(M ／ e)` otherwise is given on
finite matroids by the rank generating sum
`∑_{A ⊆ E} a ^ ((|E| - |A|) - (r(E) - r(A))) * b ^ r(A) * (x₀ - b) ^ (r(E) - r(A)) *
(y₀ - a) ^ (|A| - r(A))`, with no division by `a` or `b`; when `a` and `b` are units this is
`a ^ (|E| - r(E)) * b ^ r(E) * T_M(x₀ / b, y₀ / a)`. Both the Tutte polynomial and this sum are
instances of one weighted rank generating sum, whose recursions are proved once.

Evaluating at `x = 1` or `y = 1` kills every summand with a positive exponent on the
corresponding factor. At `y = 1` only the sets with `|A| = r(A)`, the independent sets, survive,
and at `x = 1` only those with `r(A) = r(E)`, the spanning sets. Hence `T_M(1, 1)` is the number
of bases, `T_M(2, 1)` the number of independent sets and `T_M(1, 2)` the number of spanning
sets, while `T_M(2, 2) = 2 ^ |E|`.

## Main declarations

* `Matroid.tuttePolynomial`: the Tutte polynomial of a finite matroid.
* `Matroid.tuttePolynomial_eq_delete_add_contract`: deletion–contraction for an element that is
  neither a loop nor a coloop.
* `Matroid.tuttePolynomial_eq_X_one_mul_of_isLoop`,
  `Matroid.tuttePolynomial_eq_X_zero_mul_of_isColoop`: the recursions at a loop and at a coloop.
* `Matroid.tuttePolynomial_dual`: the Tutte polynomial of the dual matroid, with its evaluated
  forms `Matroid.aeval_tuttePolynomial_dual` and `Matroid.eval_tuttePolynomial_dual`.
* `Matroid.aeval_tuttePolynomial`: the value of the Tutte polynomial at a point of a commutative
  ring, as a sum over the subsets of the ground set.
* `Matroid.eval_tuttePolynomial_one_one`, `Matroid.eval_tuttePolynomial_two_one`,
  `Matroid.eval_tuttePolynomial_one_two`, `Matroid.eval_tuttePolynomial_two_two`: the values
  `T_M(1, 1)`, `T_M(2, 1)`, `T_M(1, 2)` and `T_M(2, 2)` count the bases, the independent sets,
  the spanning sets and all the subsets of the ground set.
* `Matroid.eq_sum_of_tutteGrothendieck`: universality, the value of a Tutte–Grothendieck
  invariant as a rank generating sum.
* `Matroid.eq_mul_aeval_tuttePolynomial_of_tutteGrothendieck`: universality for unit weights,
  as an evaluation of the Tutte polynomial.

## References

* F. Ardila, *Algebraic and geometric methods in enumerative combinatorics*, arXiv:1409.2562,
  §7.6, equation (25), Theorem 7.6.1 (with footnote 15) and Proposition 7.6.2, and §7.7.1.
* T. H. Brylawski, *A decomposition for combinatorial geometries*, Trans. Amer. Math. Soc. 171
  (1972), 235–282.
* J. A. Ellis-Monaghan and C. Merino, *Graph polynomials and their applications I: the Tutte
  polynomial*, arXiv:0803.3079, Definitions 2 and 3, Theorems 1, 2 and 3 and Proposition 2.
-/

public section

open Finset MvPolynomial

namespace Matroid

variable {α : Type*} (M : Matroid α) [M.Finite] {e : α}

/-- The Tutte polynomial `T_M(x, y) = ∑_{A ⊆ E} (x - 1) ^ (r(E) - r(A)) * (y - 1) ^ (|A| - r(A))`
of a finite matroid `M` with ground set `E` and rank function `r`, where `X 0` is the variable
`x` and `X 1` the variable `y`. -/
noncomputable def tuttePolynomial : MvPolynomial (Fin 2) ℤ :=
  ∑ A ∈ M.ground_finite.toFinset.powerset,
    (X 0 - 1) ^ (M.eRank.toNat - (M.eRk A).toNat) * (X 1 - 1) ^ (#A - (M.eRk A).toNat)

/-- The Tutte polynomial as a sum over the subsets of the ground set. -/
theorem tuttePolynomial_eq_sum : M.tuttePolynomial = ∑ A ∈ M.ground_finite.toFinset.powerset,
    (X 0 - 1) ^ (M.eRank.toNat - (M.eRk A).toNat) * (X 1 - 1) ^ (#A - (M.eRk A).toNat) :=
  (rfl)

section Weighted

/-! ### The weighted rank generating sum

The Tutte polynomial and the formula for a Tutte–Grothendieck invariant are both instances of
the sum `∑_{A ⊆ E} a ^ ((|E| - |A|) - (r(E) - r(A))) * b ^ r(A) * u ^ (r(E) - r(A)) *
v ^ (|A| - r(A))`, with `a = b = 1`, `u = x - 1`, `v = y - 1` for the former. We prove the
deletion–contraction recursions once for this sum. -/

variable {R : Type*} [CommRing R] (a b u v : R)

/-- The summand of the weighted rank generating sum indexed by a set `A`. -/
private noncomputable def wterm (N : Matroid α) (A : Finset α) : R :=
  a ^ ((N.E.ncard - #A) - (N.eRank.toNat - (N.eRk A).toNat)) * b ^ (N.eRk A).toNat *
    u ^ (N.eRank.toNat - (N.eRk A).toNat) * v ^ (#A - (N.eRk A).toNat)

/-- The weighted rank generating sum of a finite matroid. -/
private noncomputable def wsum (N : Matroid α) [N.Finite] : R :=
  ∑ A ∈ N.ground_finite.toFinset.powerset, wterm a b u v N A

private lemma wsum_eq_sum {s : Finset α} (hs : M.ground_finite.toFinset = s) :
    wsum a b u v M = ∑ A ∈ s.powerset, wterm a b u v M A := by
  subst hs
  rfl

/-- Split a sum over the subsets of the ground set according to whether a set contains `e`. -/
private lemma sum_powerset_ground_eq_sum_add_sum [DecidableEq α] {β : Type*} [AddCommMonoid β]
    (F : Finset α → β) (he : e ∈ M.E) :
    ∑ A ∈ M.ground_finite.toFinset.powerset, F A =
      ∑ A ∈ (M.ground_finite.toFinset.erase e).powerset, F A +
        ∑ A ∈ (M.ground_finite.toFinset.erase e).powerset, F (insert e A) := by
  rw [← sum_powerset_insert (notMem_erase e _), insert_erase (by simpa)]

/-- A set of elements of `E \ {e}`, for `e ∈ E`, has fewer elements than `E`. -/
private lemma card_add_one_le_ncard_ground [DecidableEq α] (he : e ∈ M.E) {A : Finset α}
    (hA : A ⊆ M.ground_finite.toFinset.erase e) : #A + 1 ≤ M.E.ncard := by
  have h := card_erase_add_one (M.ground_finite.mem_toFinset.2 he)
  rw [← Set.ncard_eq_toFinset_card _ M.ground_finite] at h
  exact h ▸ Nat.add_le_add_right (card_le_card hA) 1

/-- Away from a non-coloop `e`, the summand for `M` is `a` times the summand for `M ＼ {e}`. -/
private lemma wterm_deleteElem [DecidableEq α] (he : e ∈ M.E) (hc : ¬ M.IsColoop e)
    {A : Finset α} (hA : A ⊆ M.ground_finite.toFinset.erase e) :
    wterm a b u v M A = a * wterm a b u v (M ＼ {e}) A := by
  have heA : e ∉ A := fun h ↦ by simpa using hA h
  have hE := Set.ncard_sdiff_singleton_add_one he M.ground_finite
  have hcard := card_add_one_le_ncard_ground M he hA
  -- `r(E) = r(E \ {e}) ≤ r(A) + |E \ {e}| - |A|`
  have hr := M.toNat_eRk_le_toNat_eRk_add_card_sdiff A (M.ground_finite.toFinset.erase e)
  rw [card_sdiff_of_subset hA, ← Set.ncard_coe_finset (M.ground_finite.toFinset.erase e),
    coe_erase, Set.Finite.coe_toFinset,
    (not_not.1 (isColoop_iff_sdiff_not_spanning.not.1 hc)).eRk_eq] at hr
  -- the exponent of `a` drops by one when `e` is deleted
  have hexp : M.E.ncard - #A - (M.eRank.toNat - (M.eRk A).toNat) =
      (M.E \ {e}).ncard - #A - (M.eRank.toNat - (M.eRk A).toNat) + 1 := by omega
  rw [wterm, wterm, eRank_deleteElem_of_not_isColoop hc, delete_eRk_eq,
    Set.sdiff_singleton_eq_self (by simpa), delete_ground, hexp, pow_succ]
  ring

/-- For a nonloop `e`, the summand for `M` at `insert e A` is `b` times the summand for
`M ／ {e}` at `A`. -/
private lemma wterm_insert_of_isNonloop [DecidableEq α] (he : M.IsNonloop e) {A : Finset α}
    (heA : e ∉ A) : wterm a b u v M (insert e A) = b * wterm a b u v (M ／ {e}) A := by
  rw [wterm, wterm, coe_insert, he.toNat_eRk_insert, he.toNat_eRank, card_insert_of_notMem heA,
    contract_ground, ← Set.ncard_sdiff_singleton_add_one he.mem_ground M.ground_finite,
    Nat.add_sub_add_right, Nat.add_sub_add_right, Nat.add_sub_add_right, pow_succ]
  ring

/-- For a loop `e`, the summand for `M` at `insert e A` is `v` times the summand for `M ＼ {e}`
at `A`. -/
private lemma wterm_insert_of_isLoop [DecidableEq α] (he : M.IsLoop e) {A : Finset α}
    (heA : e ∉ A) : wterm a b u v M (insert e A) = v * wterm a b u v (M ＼ {e}) A := by
  have hr : M.eRk (insert e (A : Set α)) = M.eRk A := by
    rw [← Set.union_singleton, eRk_eq_eRk_union_eRk_le_zero _ he.eRk_eq.le]
  rw [wterm, wterm, coe_insert, hr, card_insert_of_notMem heA,
    eRank_deleteElem_of_not_isColoop he.not_isColoop, delete_eRk_eq,
    Set.sdiff_singleton_eq_self (by simpa), delete_ground,
    ← Set.ncard_sdiff_singleton_add_one he.mem_ground M.ground_finite, Nat.add_sub_add_right,
    Nat.sub_add_comm (toNat_eRk_le_card M A), pow_succ]
  ring

/-- For a coloop `e` and a set `A` of other elements, the summand for `M` at `A` is `u` times the
summand for `M ／ {e}` at `A`. -/
private lemma wterm_of_isColoop [DecidableEq α] (he : M.IsColoop e) {A : Finset α}
    (hA : A ⊆ M.ground_finite.toFinset.erase e) :
    wterm a b u v M A = u * wterm a b u v (M ／ {e}) A := by
  have heA : e ∉ A := fun h ↦ by simpa using hA h
  have hr : (M ／ {e}).eRk A = M.eRk A := by
    rw [contract_eq_delete_of_subset_coloops (Set.singleton_subset_iff.2 he), delete_eRk_eq,
      Set.sdiff_singleton_eq_self (by simpa)]
  have hE := Set.ncard_sdiff_singleton_add_one he.mem_ground M.ground_finite
  have hrA := toNat_eRk_le_toNat_eRank (M ／ {e}) A
  rw [hr] at hrA
  -- contracting the coloop `e` lowers both `|E|` and `r(E)` by one, so the exponent of `a` stays
  have hexp : M.E.ncard - #A - ((M ／ {e}).eRank.toNat + 1 - (M.eRk A).toNat) =
      (M.E \ {e}).ncard - #A - ((M ／ {e}).eRank.toNat - (M.eRk A).toNat) := by omega
  rw [wterm, wterm, he.isNonloop.toNat_eRank, hexp, hr, contract_ground, Nat.sub_add_comm hrA,
    pow_succ]
  ring

/-- The weighted sum over a matroid with empty ground set is `1`. -/
private lemma wsum_of_ground_eq_empty (h : M.E = ∅) : wsum a b u v M = 1 := by
  rw [wsum_eq_sum M a b u v (s := ∅) (by simpa using h), powerset_empty, sum_singleton, wterm,
    ← eRk_ground, h]
  simp

/-- **Deletion–contraction** for the weighted sum: if `e ∈ E` is neither a loop nor a coloop,
the weighted sum of `M` is `a` times that of `M ＼ {e}` plus `b` times that of `M ／ {e}`. -/
private lemma wsum_eq_delete_add_contract (he : e ∈ M.E) (hl : ¬ M.IsLoop e)
    (hc : ¬ M.IsColoop e) :
    wsum a b u v M = a * wsum a b u v (M ＼ {e}) + b * wsum a b u v (M ／ {e}) := by
  classical
  have hn : M.IsNonloop e := (M.isLoop_or_isNonloop e he).resolve_left hl
  rw [wsum, sum_powerset_ground_eq_sum_add_sum M _ he, wsum, wsum, toFinset_ground_deleteElem,
    toFinset_ground_contractElem, mul_sum, mul_sum]
  congr 1 <;> refine sum_congr rfl fun A hA ↦ ?_
  · exact wterm_deleteElem M a b u v he hc (mem_powerset.1 hA)
  · exact wterm_insert_of_isNonloop M a b u v hn
      (notMem_of_mem_powerset_of_notMem hA (notMem_erase e _))

/-- If `e` is a loop, the weighted sum of `M` is `a + v` times that of `M ＼ {e}`. -/
private lemma wsum_of_isLoop (he : M.IsLoop e) :
    wsum a b u v M = (a + v) * wsum a b u v (M ＼ {e}) := by
  classical
  rw [wsum, sum_powerset_ground_eq_sum_add_sum M _ he.mem_ground, wsum,
    toFinset_ground_deleteElem, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun A hA ↦ ?_
  rw [wterm_deleteElem M a b u v he.mem_ground he.not_isColoop (mem_powerset.1 hA),
    wterm_insert_of_isLoop M a b u v he
      (notMem_of_mem_powerset_of_notMem hA (notMem_erase e _))]
  ring

/-- If `e` is a coloop, the weighted sum of `M` is `u + b` times that of `M ／ {e}`. -/
private lemma wsum_of_isColoop (he : M.IsColoop e) :
    wsum a b u v M = (u + b) * wsum a b u v (M ／ {e}) := by
  classical
  rw [wsum, sum_powerset_ground_eq_sum_add_sum M _ he.mem_ground, wsum,
    toFinset_ground_contractElem, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun A hA ↦ ?_
  rw [wterm_of_isColoop M a b u v he (mem_powerset.1 hA),
    wterm_insert_of_isNonloop M a b u v he.isNonloop
      (notMem_of_mem_powerset_of_notMem hA (notMem_erase e _))]
  ring

end Weighted

/-- The Tutte polynomial is the weighted sum with `a = b = 1`, `u = x - 1` and `v = y - 1`. -/
private lemma tuttePolynomial_eq_wsum : M.tuttePolynomial = wsum 1 1 (X 0 - 1) (X 1 - 1) M := by
  simp [tuttePolynomial, wsum, wterm]

/-- **Deletion–contraction**: if `e ∈ E` is neither a loop nor a coloop, then
`T_M = T_(M ＼ {e}) + T_(M ／ {e})`. -/
theorem tuttePolynomial_eq_delete_add_contract (he : e ∈ M.E) (hl : ¬ M.IsLoop e)
    (hc : ¬ M.IsColoop e) :
    M.tuttePolynomial = (M ＼ {e}).tuttePolynomial + (M ／ {e}).tuttePolynomial := by
  simp only [tuttePolynomial_eq_wsum, wsum_eq_delete_add_contract M _ _ _ _ he hl hc, one_mul]

/-- If `e` is a loop, then `T_M = y * T_(M ＼ {e})`. -/
theorem tuttePolynomial_eq_X_one_mul_of_isLoop (he : M.IsLoop e) :
    M.tuttePolynomial = X 1 * (M ＼ {e}).tuttePolynomial := by
  rw [tuttePolynomial_eq_wsum, tuttePolynomial_eq_wsum, wsum_of_isLoop M _ _ _ _ he,
    add_sub_cancel]

/-- If `e` is a coloop, then `T_M = x * T_(M ／ {e})`. -/
theorem tuttePolynomial_eq_X_zero_mul_of_isColoop (he : M.IsColoop e) :
    M.tuttePolynomial = X 0 * (M ／ {e}).tuttePolynomial := by
  rw [tuttePolynomial_eq_wsum, tuttePolynomial_eq_wsum, wsum_of_isColoop M _ _ _ _ he,
    sub_add_cancel]

/-- A finite matroid with empty ground set has Tutte polynomial `1`. -/
theorem tuttePolynomial_eq_one_of_ground_eq_empty (h : M.E = ∅) : M.tuttePolynomial = 1 := by
  rw [tuttePolynomial_eq_wsum, wsum_of_ground_eq_empty M _ _ _ _ h]

/-- The empty matroid has Tutte polynomial `1`. -/
@[simp]
theorem tuttePolynomial_emptyOn : (emptyOn α).tuttePolynomial = 1 :=
  tuttePolynomial_eq_one_of_ground_eq_empty _ rfl

/-- A matroid whose ground set is a single loop has Tutte polynomial `y`. -/
theorem tuttePolynomial_eq_X_one_of_ground_eq_singleton (hE : M.E = {e}) (he : M.IsLoop e) :
    M.tuttePolynomial = X 1 := by
  rw [tuttePolynomial_eq_X_one_mul_of_isLoop M he,
    tuttePolynomial_eq_one_of_ground_eq_empty _ (by simp [hE]), mul_one]

/-- A matroid whose ground set is a single coloop has Tutte polynomial `x`. -/
theorem tuttePolynomial_eq_X_zero_of_ground_eq_singleton (hE : M.E = {e})
    (he : M.IsColoop e) : M.tuttePolynomial = X 0 := by
  rw [tuttePolynomial_eq_X_zero_mul_of_isColoop M he,
    tuttePolynomial_eq_one_of_ground_eq_empty _ (by simp [hE]), mul_one]

/-- The summand of the Tutte polynomial of `M✶` at `A` is the summand of the Tutte polynomial of
`M` at `E \ A`, with the two variables exchanged. -/
private lemma wterm_dual [DecidableEq α] {A : Finset α} (hA : A ⊆ M.ground_finite.toFinset) :
    wterm (1 : MvPolynomial (Fin 2) ℤ) 1 (X 0 - 1) (X 1 - 1) M✶ A =
      rename (Equiv.swap 0 1) (wterm 1 1 (X 0 - 1) (X 1 - 1) M (M.ground_finite.toFinset \ A)) := by
  set s := M.ground_finite.toFinset with hs
  have hAE : (A : Set α) ⊆ M.E := by simpa [hs, ← coe_subset] using hA
  have hsA : ((s \ A : Finset α) : Set α) = M.E \ A := by simp [hs]
  -- `r✶(A) + r(E) = r(E \ A) + |A|` and `r✶(E) + r(E) = |E|`
  have h₁ := M.toNat_eRk_dual_add_toNat_eRank A.finite_toSet hAE
  have h₂ := M.toNat_eRk_dual_add_toNat_eRank (X := M✶.E) M.ground_finite
  rw [Set.ncard_coe_finset] at h₁
  rw [eRk_ground] at h₂
  simp only [dual_ground, sdiff_self, Set.bot_eq_empty, eRk_empty,
    ENat.toNat_zero, zero_add, Set.ncard_eq_toFinset_card _ M.ground_finite, ← hs] at h₂
  have h₃ := card_sdiff_add_card_eq_card hA
  have h₄ := toNat_eRk_le_card M (s \ A)
  have h₅ := toNat_eRk_le_toNat_eRank M (s \ A : Finset α)
  rw [hsA] at h₄ h₅
  simp only [wterm, one_pow, one_mul, hsA, map_mul, map_pow, map_sub, map_one, rename_X,
    Equiv.swap_apply_left, Equiv.swap_apply_right]
  rw [mul_comm]
  congr 2 <;> omega

/-- **Duality**: the Tutte polynomial of the dual matroid `M✶` is obtained from that of `M` by
exchanging the two variables, `T_(M✶)(x, y) = T_M(y, x)`. -/
@[simp]
theorem tuttePolynomial_dual :
    M✶.tuttePolynomial = rename (Equiv.swap 0 1) M.tuttePolynomial := by
  classical
  set s := M.ground_finite.toFinset with hs
  rw [tuttePolynomial_eq_wsum, tuttePolynomial_eq_wsum,
    wsum_eq_sum M✶ _ _ _ _ (s := s) (by simp [hs]), wsum_eq_sum M _ _ _ _ hs.symm, map_sum]
  refine sum_nbij' (s \ ·) (s \ ·) (by simp) (by simp) (fun A hA ↦ ?_) (fun A hA ↦ ?_)
    (fun A hA ↦ wterm_dual M (mem_powerset.1 hA)) <;>
  exact Finset.sdiff_sdiff_eq_self (mem_powerset.1 hA)

/-- Evaluating the Tutte polynomial of `M✶` at `(a, b)` gives the value of the Tutte polynomial of
`M` at `(b, a)`, in any commutative ring. -/
theorem aeval_tuttePolynomial_dual {R : Type*} [CommRing R] (a b : R) :
    aeval ![a, b] M✶.tuttePolynomial = aeval ![b, a] M.tuttePolynomial := by
  rw [tuttePolynomial_dual, aeval_rename, Matrix.cons_cons_comp_swap_zero_one]

/-- `T_(M✶)(a, b) = T_M(b, a)` for integers `a` and `b`. -/
theorem eval_tuttePolynomial_dual (a b : ℤ) :
    eval ![a, b] M✶.tuttePolynomial = eval ![b, a] M.tuttePolynomial := by
  simpa only [aeval_eq_eval] using M.aeval_tuttePolynomial_dual a b

/-- The value of the Tutte polynomial at a point `v` of a commutative ring `R` is
`∑_{A ⊆ E} (v 0 - 1) ^ (r(E) - r(A)) * (v 1 - 1) ^ (|A| - r(A))`. -/
theorem aeval_tuttePolynomial {R : Type*} [CommRing R] (v : Fin 2 → R) :
    aeval v M.tuttePolynomial = ∑ A ∈ M.ground_finite.toFinset.powerset,
      (v 0 - 1) ^ (M.eRank.toNat - (M.eRk A).toNat) * (v 1 - 1) ^ (#A - (M.eRk A).toNat) := by
  simp [tuttePolynomial_eq_sum]

/-- The number of sets with a property `P` that forces them into the ground set, as a sum of
`0`s and `1`s over the subsets of the ground set. -/
private lemma ncard_setOf_eq_sum (P : Set α → Prop) [DecidablePred P] (hP : ∀ X, P X → X ⊆ M.E) :
    ({X | P X}.ncard : ℤ) = ∑ A ∈ M.ground_finite.toFinset.powerset, if P A then 1 else 0 := by
  rw [sum_boole, ← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ coe_injective]
  congr 2
  ext X
  simp only [Set.mem_ofPred_eq, coe_filter, mem_powerset, Set.mem_image]
  refine ⟨fun hX ↦ ⟨(M.ground_finite.subset (hP X hX)).toFinset, ?_, by simp⟩, ?_⟩
  · simpa [← coe_subset, hP X hX] using hX
  · rintro ⟨A, ⟨-, hA⟩, rfl⟩
    exact hA

omit [M.Finite] in
/-- The exponent `|A| - r(A)` vanishes exactly at the independent sets. -/
private lemma card_sub_toNat_eRk_eq_zero_iff (A : Finset α) :
    #A - (M.eRk A).toNat = 0 ↔ M.Indep A := by
  have := M.toNat_eRk_le_card A
  rw [indep_iff_toNat_eRk_eq_card]
  omega

/-- The exponent `r(E) - r(A)` vanishes exactly at the spanning subsets of the ground set. -/
private lemma toNat_eRank_sub_toNat_eRk_eq_zero_iff {A : Finset α}
    (hA : A ∈ M.ground_finite.toFinset.powerset) :
    M.eRank.toNat - (M.eRk A).toNat = 0 ↔ M.Spanning A := by
  have := M.toNat_eRk_le_toNat_eRank A
  rw [spanning_iff_toNat_eRk_eq_toNat_eRank M (by simpa [← coe_subset] using hA)]
  omega

/-- `T_M(1, 1)` is the number of bases of `M`. -/
theorem eval_tuttePolynomial_one_one :
    eval ![1, 1] M.tuttePolynomial = {B | M.IsBase B}.ncard := by
  classical
  rw [M.ncard_setOf_eq_sum _ fun _ ↦ IsBase.subset_ground, ← aeval_eq_eval, aeval_tuttePolynomial]
  refine sum_congr rfl fun A hA ↦ ?_
  have hB : M.IsBase A ↔ M.Spanning A ∧ M.Indep A :=
    ⟨fun h ↦ ⟨h.spanning, h.indep⟩, fun h ↦ h.1.isBase_of_indep h.2⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, zero_pow_eq, hB,
    card_sub_toNat_eRk_eq_zero_iff, toNat_eRank_sub_toNat_eRk_eq_zero_iff M hA,
    ite_zero_mul_ite_zero, mul_one]

/-- `T_M(2, 1)` is the number of independent sets of `M`. -/
theorem eval_tuttePolynomial_two_one :
    eval ![2, 1] M.tuttePolynomial = {I | M.Indep I}.ncard := by
  classical
  rw [M.ncard_setOf_eq_sum _ fun _ ↦ Indep.subset_ground, ← aeval_eq_eval, aeval_tuttePolynomial]
  refine sum_congr rfl fun A _ ↦ ?_
  norm_num [zero_pow_eq, card_sub_toNat_eRk_eq_zero_iff]

/-- `T_M(1, 2)` is the number of spanning sets of `M`. -/
theorem eval_tuttePolynomial_one_two :
    eval ![1, 2] M.tuttePolynomial = {S | M.Spanning S}.ncard := by
  classical
  rw [M.ncard_setOf_eq_sum _ fun _ ↦ Spanning.subset_ground, ← aeval_eq_eval,
    aeval_tuttePolynomial]
  refine sum_congr rfl fun A hA ↦ ?_
  norm_num [zero_pow_eq, toNat_eRank_sub_toNat_eRk_eq_zero_iff M hA]

/-- `T_M(2, 2) = 2 ^ |E|`. -/
theorem eval_tuttePolynomial_two_two : eval ![2, 2] M.tuttePolynomial = 2 ^ M.E.ncard := by
  rw [← aeval_eq_eval, aeval_tuttePolynomial, Set.ncard_eq_toFinset_card _ M.ground_finite]
  norm_num

section Universality

variable {R : Type*} [CommRing R]

/-- **Universality of the Tutte polynomial** (Brylawski). Let `f` be a function from the matroids
on `α` to a commutative ring, equal to `1` on the empty matroid, such that for every finite
matroid `N` and element `e`, `f N = y₀ * f (N ＼ {e})` if `e` is a loop,
`f N = x₀ * f (N ／ {e})` if `e` is a coloop, and `f N = a * f (N ＼ {e}) + b * f (N ／ {e})`
if `e ∈ N.E` is neither. Then on every finite matroid `M`, with ground set `E` and rank
function `r`,
`f M = ∑_{A ⊆ E} a ^ ((|E| - |A|) - (r(E) - r(A))) * b ^ r(A) * (x₀ - b) ^ (r(E) - r(A)) *
(y₀ - a) ^ (|A| - r(A))`.
No division by `a` or `b` occurs; when they are units this is
`a ^ (|E| - r(E)) * b ^ r(E) * T_M(x₀ / b, y₀ / a)`, see
`Matroid.eq_mul_aeval_tuttePolynomial_of_tutteGrothendieck`. -/
theorem eq_sum_of_tutteGrothendieck (f : Matroid α → R) (a b x₀ y₀ : R)
    (h_empty : f (emptyOn α) = 1)
    (h_loop : ∀ (N : Matroid α) [N.Finite] (e : α), N.IsLoop e → f N = y₀ * f (N ＼ {e}))
    (h_coloop : ∀ (N : Matroid α) [N.Finite] (e : α), N.IsColoop e → f N = x₀ * f (N ／ {e}))
    (h_delete_contract : ∀ (N : Matroid α) [N.Finite] (e : α), e ∈ N.E → ¬ N.IsLoop e →
      ¬ N.IsColoop e → f N = a * f (N ＼ {e}) + b * f (N ／ {e})) :
    f M = ∑ A ∈ M.ground_finite.toFinset.powerset,
      a ^ ((M.E.ncard - #A) - (M.eRank.toNat - (M.eRk A).toNat)) * b ^ (M.eRk A).toNat *
        (x₀ - b) ^ (M.eRank.toNat - (M.eRk A).toNat) * (y₀ - a) ^ (#A - (M.eRk A).toNat) := by
  suffices h : ∀ n (N : Matroid α) [N.Finite], N.E.ncard = n →
      f N = wsum a b (x₀ - b) (y₀ - a) N by
    simpa only [wsum, wterm] using h _ M rfl
  -- induction on the size of the ground set, both sides obeying the same recursions
  intro n
  induction n with
  | zero =>
    intro N _ hN
    have hE : N.E = ∅ := (Set.ncard_eq_zero N.ground_finite).1 hN
    rw [wsum_of_ground_eq_empty N _ _ _ _ hE, ground_eq_empty_iff.1 hE, h_empty]
  | succ n ih =>
    intro N _ hN
    obtain ⟨e, he⟩ : N.E.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    have hn : (N.E \ {e}).ncard = n := by
      have := Set.ncard_sdiff_singleton_add_one he N.ground_finite
      omega
    have hd := ih (N ＼ {e}) (by rwa [delete_ground])
    have hc := ih (N ／ {e}) (by rwa [contract_ground])
    by_cases hl : N.IsLoop e
    · rw [h_loop N e hl, hd, wsum_of_isLoop N _ _ _ _ hl, add_sub_cancel]
    by_cases hcl : N.IsColoop e
    · rw [h_coloop N e hcl, hc, wsum_of_isColoop N _ _ _ _ hcl, sub_add_cancel]
    rw [h_delete_contract N e he hl hcl, hd, hc, wsum_eq_delete_add_contract N _ _ _ _ he hl hcl]

/-- **Universality of the Tutte polynomial**, for unit weights `a` and `b`. Under the hypotheses
of `Matroid.eq_sum_of_tutteGrothendieck`, every finite matroid `M` with ground set `E` and rank
function `r` has `f M = a ^ (|E| - r(E)) * b ^ r(E) * T_M(x₀ / b, y₀ / a)`. -/
theorem eq_mul_aeval_tuttePolynomial_of_tutteGrothendieck (f : Matroid α → R) (a b : Rˣ)
    (x₀ y₀ : R) (h_empty : f (emptyOn α) = 1)
    (h_loop : ∀ (N : Matroid α) [N.Finite] (e : α), N.IsLoop e → f N = y₀ * f (N ＼ {e}))
    (h_coloop : ∀ (N : Matroid α) [N.Finite] (e : α), N.IsColoop e → f N = x₀ * f (N ／ {e}))
    (h_delete_contract : ∀ (N : Matroid α) [N.Finite] (e : α), e ∈ N.E → ¬ N.IsLoop e →
      ¬ N.IsColoop e → f N = a * f (N ＼ {e}) + b * f (N ／ {e})) :
    f M = a ^ (M.E.ncard - M.eRank.toNat) * b ^ M.eRank.toNat *
      aeval ![x₀ * ↑b⁻¹, y₀ * ↑a⁻¹] M.tuttePolynomial := by
  classical
  rw [eq_sum_of_tutteGrothendieck M f a b x₀ y₀ h_empty h_loop h_coloop h_delete_contract,
    tuttePolynomial_eq_sum, map_sum, mul_sum]
  refine sum_congr rfl fun A hA ↦ ?_
  have h₁ := toNat_eRk_le_card M A
  have h₂ := toNat_eRk_le_toNat_eRank M A
  -- `r(E) ≤ r(A) + |E| - |A|`
  have h₃ := M.toNat_eRk_le_toNat_eRk_add_card_sdiff A M.ground_finite.toFinset
  rw [Set.Finite.coe_toFinset, eRk_ground, card_sdiff_of_subset (mem_powerset.1 hA),
    ← Set.ncard_eq_toFinset_card _ M.ground_finite] at h₃
  have h₄ : #A ≤ M.E.ncard :=
    Set.ncard_eq_toFinset_card _ M.ground_finite ▸ card_le_card (mem_powerset.1 hA)
  have ha : (a : R) ^ (M.E.ncard - M.eRank.toNat) =
      a ^ ((M.E.ncard - #A) - (M.eRank.toNat - (M.eRk A).toNat)) *
        a ^ (#A - (M.eRk A).toNat) := by
    rw [← pow_add]
    congr 1
    omega
  have hb : (b : R) ^ M.eRank.toNat =
      b ^ (M.eRk A).toNat * b ^ (M.eRank.toNat - (M.eRk A).toNat) := by
    rw [← pow_add]
    congr 1
    omega
  have hx : x₀ - b = b * (x₀ * ↑b⁻¹ - 1) := by
    rw [mul_sub, mul_left_comm, Units.mul_inv, mul_one, mul_one]
  have hy : y₀ - a = a * (y₀ * ↑a⁻¹ - 1) := by
    rw [mul_sub, mul_left_comm, Units.mul_inv, mul_one, mul_one]
  simp only [ha, hb, hx, hy, mul_pow, map_mul, map_pow, map_sub, map_one, aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

end Universality

end Matroid
