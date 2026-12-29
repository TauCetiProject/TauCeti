/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Dioph.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Prime.Factorial
import TauCeti.Data.Nat.Factorial.Coprime
import TauCeti.NumberTheory.Dioph.Factorial
import TauCeti.NumberTheory.Dioph.NormalForm

/-!
# Diophantine sets are closed under bounded universal quantification

If `S` is a Diophantine set of pairs `(i, v)` and `f` is a Diophantine function, then
`{v | ∀ i < f v, (i, v) ∈ S}` is Diophantine. A Diophantine description of `S` gives one tuple of
witnesses for every `i < f v`, whose number grows with `f v`; the content of the theorem is that
these can be replaced by a number of witnesses independent of `v`. In the theorem of Matiyasevich,
Robinson, Davis and Putnam this is what allows a Diophantine definition to say that every step of a
computation, however long, is correct.

Let `(i, y) ↦ P i y` be an integer polynomial function, and consider the condition that for every
`i < n` there is a tuple `y` with `P i y = 0`. Let `u` be a bound for all the entries of these
tuples, let `Q` be at least `n`, `u` and every `|P i y|` with `i < n` and entries of `y` below `u`,
and let `M = ∏_{k < n} (1 + Q! (k + 1))`. The factors are pairwise coprime and all their prime
divisors exceed `Q`. By the Chinese remainder theorem the tuples are the remainders of a single
tuple `a`, and the indices `i < n` are the remainders of a single number `c`. The condition becomes

  `M ∣ 1 + Q! (c + 1)`, `M ∣ a_j (a_j - 1) ⋯ (a_j - u + 1)` for all `j`, and `M ∣ P c a`.

The first divisibility says that `c ≡ k` modulo the `k`-th factor, the second that modulo a prime
divisor of that factor `a_j` is congruent to a number less than `u`, and the third that these
numbers form a zero of `P k`, being a zero modulo a prime larger than the value. All three are
Diophantine conditions, because factorials and products of arithmetic progressions are Diophantine
functions.

## Main results

* `Dioph.forall_lt_exists_lt_eq_zero_iff_prod_dvd`: the elimination of the bounded quantifier for a
  function `P` that preserves congruences, with a given bound `u` on the witnesses.
* `Dioph.forall_lt_exists_poly_eq_zero_iff`: the elimination for an integer polynomial, with an
  explicit `Q`. It describes the new system in terms of the given polynomial.
* `Dioph.forall_lt_dioph`, `Dioph.vec_forall_lt_dioph`: Diophantine sets are closed under bounded
  universal quantification.

## References

* M. Davis, *Hilbert's tenth problem is unsolvable*, Amer. Math. Monthly 80 (1973), §5,
  Theorem 5.1 and Lemmas 5.1–5.2. The indices here start at zero, the falling factorial replaces
  Davis's product of the `a_j - i`, and `c` is only required to satisfy a divisibility instead of
  the equation `1 + c t = ∏ₖ (1 + k t)`, so that the empty range needs no separate treatment.
-/

public section

open Finset

open scoped Nat

namespace Dioph

variable {β : Type*} {P : ℕ → (β → ℕ) → ℤ}

/-- One direction of `Dioph.forall_lt_exists_lt_eq_zero_iff_prod_dvd`: the Chinese remainder theorem
codes the solutions for all `i < n`, and the indices `i` themselves, by a tuple `a` and a number
`c`. -/
private theorem exists_prod_dvd_of_forall_lt
    (hP : ∀ {m i i' : ℕ} {y y' : β → ℕ}, i ≡ i' [MOD m] → (∀ j, y j ≡ y' j [MOD m]) →
      P i y ≡ P i' y' [ZMOD m])
    {n u Q : ℕ} (hn : n ≤ Q) (h : ∀ i < n, ∃ y : β → ℕ, (∀ j, y j < u) ∧ P i y = 0) :
    ∃ (c : ℕ) (a : β → ℕ),
      ∏ k ∈ range n, (1 + Q ! * (k + 1)) ∣ 1 + Q ! * (c + 1) ∧
      (∀ j, ∏ k ∈ range n, (1 + Q ! * (k + 1)) ∣ (a j).descFactorial u) ∧
      ∏ k ∈ range n, (1 + Q ! * (k + 1)) ∣ (P c a).natAbs := by
  have hcop : Set.Pairwise (range n : Set ℕ)
      (Function.onFun Nat.Coprime fun k ↦ 1 + Q ! * (k + 1)) := fun i hi j hj hij ↦ by
    simp only [coe_range, Set.mem_Iio] at hi hj
    exact Nat.coprime_one_add_factorial_mul (by omega) (by omega) (by omega)
  -- A number is divisible by the product as soon as it is divisible by each factor.
  have hprod {N : ℕ} (h : ∀ i < n, 1 + Q ! * (i + 1) ∣ N) :
      ∏ k ∈ range n, (1 + Q ! * (k + 1)) ∣ N :=
    Finset.prod_dvd_of_isRelPrime
      (fun i hi j hj hij ↦ Nat.coprime_iff_isRelPrime.1 (hcop hi hj hij))
      fun i hi ↦ h i (mem_range.1 hi)
  -- There is a number with prescribed remainders modulo all the factors.
  have crt (r : ℕ → ℕ) : ∃ x, ∀ i < n, x ≡ r i [MOD 1 + Q ! * (i + 1)] := by
    obtain ⟨x, hx⟩ := Nat.chineseRemainderOfFinset r (fun k ↦ 1 + Q ! * (k + 1)) (range n)
      (fun _ _ ↦ by omega) hcop
    exact ⟨x, fun i hi ↦ hx i (mem_range.2 hi)⟩
  choose! y hyu hy using h
  obtain ⟨c, hc⟩ := crt id
  choose a ha using fun j ↦ crt fun i ↦ y i j
  refine ⟨c, a, hprod fun i hi ↦ ?_, fun j ↦ hprod fun i hi ↦ ?_, hprod fun i hi ↦ ?_⟩
  · exact Nat.modEq_zero_iff_dvd.1 <| (((hc i hi).add_right 1).mul_left (Q !)).add_left 1
      |>.trans (Nat.modEq_zero_iff_dvd.2 dvd_rfl)
  · rw [Nat.descFactorial_eq_prod_range]
    refine Dvd.dvd.trans ?_ (dvd_prod_of_mem _ (mem_range.2 (hyu i hi j)))
    rcases le_total (y i j) (a j) with hle | hle
    · exact (Nat.modEq_iff_dvd' hle).1 (ha j i hi).symm
    · simp [Nat.sub_eq_zero_of_le hle]
  · rw [← Int.natCast_dvd, ← Int.modEq_zero_iff_dvd, ← hy i hi]
    exact hP (hc i hi) fun j ↦ ha j i hi

/-- The other direction of `Dioph.forall_lt_exists_lt_eq_zero_iff_prod_dvd`, for a single index `i`:
the remainders of `a` modulo a prime divisor of `1 + Q! (i + 1)` solve the equation for `i`. -/
private theorem exists_lt_eq_zero_of_dvd
    (hP : ∀ {m i i' : ℕ} {y y' : β → ℕ}, i ≡ i' [MOD m] → (∀ j, y j ≡ y' j [MOD m]) →
      P i y ≡ P i' y' [ZMOD m])
    {i u Q c : ℕ} {a : β → ℕ} (hu : u ≤ Q)
    (hQ : ∀ y : β → ℕ, (∀ j, y j < u) → |P i y| ≤ Q)
    (hc : 1 + Q ! * (i + 1) ∣ 1 + Q ! * (c + 1))
    (ha : ∀ j, 1 + Q ! * (i + 1) ∣ (a j).descFactorial u)
    (hca : 1 + Q ! * (i + 1) ∣ (P c a).natAbs) :
    ∃ y : β → ℕ, (∀ j, y j < u) ∧ P i y = 0 := by
  obtain ⟨p, hp, hpi⟩ := Nat.exists_prime_and_dvd (n := 1 + Q ! * (i + 1)) <| by
    have := Nat.mul_pos Q.factorial_pos (Nat.add_one_pos i)
    omega
  have hpQ : Q < p := hp.lt_of_dvd_one_add_factorial_mul hpi
  have hci : i ≡ c [MOD p] := by
    have h : 1 + Q ! * (i + 1) ≡ 1 + Q ! * (c + 1) [MOD p] :=
      (Nat.modEq_zero_iff_dvd.2 hpi).trans (Nat.modEq_zero_iff_dvd.2 (hpi.trans hc)).symm
    exact ((h.add_left_cancel' 1).cancel_left_of_coprime
      (hp.coprime_factorial_of_lt hpQ)).add_right_cancel' 1
  have hau (j : β) : a j % p < u := by
    have h := hpi.trans (ha j)
    rw [Nat.descFactorial_eq_prod_range] at h
    obtain ⟨r, hr, hpr⟩ := hp.prime.exists_mem_finset_dvd h
    rw [mem_range] at hr
    rcases le_or_gt r (a j) with hle | hlt
    · rw [((Nat.modEq_iff_dvd' hle).2 hpr).symm, Nat.mod_eq_of_lt (by omega)]
      exact hr
    · exact (Nat.mod_le _ _).trans_lt (hlt.trans hr)
  -- The value at the remainders is divisible by `p`, and smaller than `p` in absolute value.
  refine ⟨fun j ↦ a j % p, hau, Int.eq_zero_of_abs_lt_dvd (m := p) ?_
    ((hQ _ hau).trans_lt (by exact_mod_cast hpQ))⟩
  rw [← Int.modEq_zero_iff_dvd]
  exact (hP hci fun j ↦ Nat.mod_modEq _ _).trans
    (Int.modEq_zero_iff_dvd.2 (Int.natCast_dvd.2 (hpi.trans hca)))

/-- **Elimination of a bounded universal quantifier, for bounded witnesses** (Davis, Lemma 5.2).
Let `P i y` be an integer depending on a number `i` and a tuple `y`, compatible with congruences.
Let `n, u ≤ Q` and suppose that `|P i y| ≤ Q` whenever `i < n` and all entries of `y` are less than
`u`. Then for every `i < n` the equation `P i y = 0` has a solution with entries less than `u` if
and only if there are one number `c` and one tuple `a` satisfying three divisibilities by
`∏_{k < n} (1 + Q! (k + 1))`. -/
theorem forall_lt_exists_lt_eq_zero_iff_prod_dvd
    (hP : ∀ {m i i' : ℕ} {y y' : β → ℕ}, i ≡ i' [MOD m] → (∀ j, y j ≡ y' j [MOD m]) →
      P i y ≡ P i' y' [ZMOD m])
    {n u Q : ℕ} (hn : n ≤ Q) (hu : u ≤ Q)
    (hQ : ∀ i < n, ∀ y : β → ℕ, (∀ j, y j < u) → |P i y| ≤ Q) :
    (∀ i < n, ∃ y : β → ℕ, (∀ j, y j < u) ∧ P i y = 0) ↔
      ∃ (c : ℕ) (a : β → ℕ),
        ∏ k ∈ range n, (1 + Q ! * (k + 1)) ∣ 1 + Q ! * (c + 1) ∧
        (∀ j, ∏ k ∈ range n, (1 + Q ! * (k + 1)) ∣ (a j).descFactorial u) ∧
        ∏ k ∈ range n, (1 + Q ! * (k + 1)) ∣ (P c a).natAbs := by
  refine ⟨exists_prod_dvd_of_forall_lt hP hn, fun ⟨c, a, hc, ha, hca⟩ i hi ↦ ?_⟩
  have h := dvd_prod_of_mem (fun k ↦ 1 + Q ! * (k + 1)) (mem_range.2 hi)
  exact exists_lt_eq_zero_of_dvd hP hu (hQ i hi) (h.trans hc) (fun j ↦ h.trans (ha j))
    (h.trans hca)

local infixr:67 " ::ₒ " => Option.elim'

local infixr:65 " ⊗ " => Sum.elim

/-- **Elimination of a bounded universal quantifier from a polynomial equation** (Davis, §5).
Let `p` be an integer polynomial in an index `i`, parameters `v` and witnesses `y`, let `q` be a
monotone majorant of `p` (see `Poly.exists_monotone_abs_le`), and let `Q u` be at least
`q (n, v, (u, …, u)) + n + u` for every `u`. Then the equation `p (i, v, y) = 0` has a solution `y`
for every `i < n` if and only if there are a bound `u`, a number `c` and a tuple `a` satisfying
three divisibilities by `∏_{k < n} (1 + (Q u)! (k + 1))`. The number of new witnesses depends only
on the number of witnesses of `p`, and not on `n` or `v`. -/
theorem forall_lt_exists_poly_eq_zero_iff {α : Type*} [Finite β] {p q : Poly (Option α ⊕ β)}
    (hq : Monotone q) (hpq : ∀ w, |p w| ≤ q w) {n : ℕ} {v : α → ℕ} {Q : ℕ → ℕ}
    (hQ : ∀ u, q (n ::ₒ v ⊗ fun _ ↦ u) + n + u ≤ Q u) :
    (∀ i < n, ∃ y : β → ℕ, p (i ::ₒ v ⊗ y) = 0) ↔
      ∃ (u c : ℕ) (a : β → ℕ),
        ∏ k ∈ range n, (1 + (Q u)! * (k + 1)) ∣ 1 + (Q u)! * (c + 1) ∧
        (∀ j, ∏ k ∈ range n, (1 + (Q u)! * (k + 1)) ∣ (a j).descFactorial u) ∧
        ∏ k ∈ range n, (1 + (Q u)! * (k + 1)) ∣ (p (c ::ₒ v ⊗ a)).natAbs := by
  have hq0 (w) : 0 ≤ q w := (abs_nonneg _).trans (hpq w)
  have key (u : ℕ) := forall_lt_exists_lt_eq_zero_iff_prod_dvd
    (P := fun i y ↦ p (i ::ₒ v ⊗ y)) (n := n) (u := u) (Q := Q u)
    (fun hi hy ↦ p.modEq <| by
      rintro ((_ | _) | j)
      exacts [hi, Nat.ModEq.refl _, hy j])
    (by have := hQ u; have := hq0 (n ::ₒ v ⊗ fun _ ↦ u); omega)
    (by have := hQ u; have := hq0 (n ::ₒ v ⊗ fun _ ↦ u); omega)
    fun i hi y hy ↦ by
      have hle : (i ::ₒ v ⊗ y) ≤ (n ::ₒ v ⊗ fun _ ↦ u) := by
        rintro ((_ | _) | j)
        exacts [hi.le, le_rfl, (hy j).le]
      have := (hpq _).trans (hq hle)
      have := hQ u
      omega
  simp only [← key]
  refine ⟨fun h ↦ ?_, fun ⟨u, h⟩ i hi ↦ (h i hi).imp fun _ ↦ And.right⟩
  -- The finitely many entries of the chosen solutions have a common bound.
  choose! y hy using h
  obtain ⟨u, hu⟩ := (Set.finite_range fun x : Fin n × β ↦ y x.1 x.2).bddAbove
  exact ⟨u + 1, fun i hi ↦ ⟨y i, fun j ↦ Nat.lt_succ_of_le (hu ⟨(⟨i, hi⟩, j), rfl⟩), hy i hi⟩⟩

variable {α : Type}

/-- The case of `Dioph.forall_lt_dioph` in which the bound on the index is one of the variables. -/
private theorem forall_lt_none_dioph {S : Set (Option α → ℕ)} (d : Dioph S) :
    Dioph {v : Option α → ℕ | ∀ i < v none, i ::ₒ v ∘ some ∈ S} := by
  obtain ⟨m, P, hP⟩ := d.exists_fin_mvPolynomial
  simp only [← MvPolynomial.toPoly_apply] at hP
  generalize MvPolynomial.toPoly P = p at hP
  obtain ⟨q, hq, hpq⟩ := p.exists_monotone_abs_le
  have hQ (v : Option α → ℕ) (u : ℕ) : q (v none ::ₒ v ∘ some ⊗ fun _ ↦ u) + v none + u ≤
      ((q (v ⊗ fun _ ↦ u)).natAbs + v none + u : ℕ) := by
    rw [Option.elim'_none_some]
    omega
  simp only [hP, forall_lt_exists_poly_eq_zero_iff hq hpq (hQ _)]
  -- The variables are `c`, `u`, `n = v none`, the entries of `v ∘ some`, and the tuple `a`.
  let δ := Option (Option (Option α)) ⊕ Fin m
  have dc : DiophFn fun w : δ → ℕ ↦ w (.inl none) := proj_dioph _
  have du : DiophFn fun w : δ → ℕ ↦ w (.inl (some none)) := proj_dioph _
  have dn : DiophFn fun w : δ → ℕ ↦ w (.inl (some (some none))) := proj_dioph _
  have dq := abs_poly_dioph (q.map (Sum.elim (.inl ∘ some ∘ some) fun _ ↦ .inl (some none) : _ → δ))
  have dp := abs_poly_dioph
    (p.map (Sum.elim (Option.elim' (.inl none) (.inl ∘ some ∘ some ∘ some)) .inr : _ → δ))
  have dQ := factorial_dioph (dq D+ dn D+ du)
  have dM := prod_range_add_mul_add_one_dioph (D.1) dQ dn
  have da (j : Fin m) : DiophFn fun w : δ → ℕ ↦
      (w (.inr j)).descFactorial (w (.inl (some none))) := by
    simp only [Nat.descFactorial_eq_factorial_mul_choose]
    exact factorial_dioph du D* choose_dioph (proj_dioph _) du
  refine (ex1_dioph (ex1_dioph (ex_dioph ((dM D∣ (D.1 D+ dQ D* (dc D+ D.1))) D∧
    (Dioph.iInter fun j ↦ dM D∣ da j) D∧ (dM D∣ dp))))).ext fun v ↦ ?_
  refine exists_congr fun u ↦ exists_congr fun c ↦ exists_congr fun a ↦ ?_
  have eq : (c ::ₒ u ::ₒ v ⊗ a) ∘ (.inl ∘ some ∘ some ⊗ fun _ : Fin m ↦ .inl (some none)) =
      (v ⊗ fun _ ↦ u) := by
    ext (_ | _) <;> rfl
  have ep : (c ::ₒ u ::ₒ v ⊗ a) ∘ (.inl none ::ₒ .inl ∘ some ∘ some ∘ some ⊗ .inr) =
      (c ::ₒ v ∘ some ⊗ a) := by
    ext ((_ | _) | _) <;> rfl
  simp [eq, ep]

/-- **Diophantine sets are closed under bounded universal quantification**: if `S` is a Diophantine
set of pairs `(i, v)` and `f` is a Diophantine function, then the set of all `v` such that
`(i, v) ∈ S` for every `i < f v` is Diophantine. -/
theorem forall_lt_dioph {S : Set (Option α → ℕ)} {f : (α → ℕ) → ℕ} (df : DiophFn f) (d : Dioph S) :
    Dioph {v | ∀ i < f v, i ::ₒ v ∈ S} :=
  diophFn_comp1 (forall_lt_none_dioph d) df

open Vector3 in
/-- Diophantine sets of vectors are closed under bounded universal quantification over the first
component. This is the bounded universal counterpart of `Dioph.vec_ex1_dioph`. -/
theorem vec_forall_lt_dioph {n : ℕ} {S : Set (Vector3 ℕ (n + 1))} {f : Vector3 ℕ n → ℕ}
    (df : DiophFn f) (d : Dioph S) : Dioph {v : Vector3 ℕ n | ∀ i < f v, (i :: v) ∈ S} :=
  (forall_lt_dioph df (reindex_dioph _ (none :: some) d)).ext fun v ↦
    forall₂_congr fun i _ ↦ by
      have e : (i ::ₒ v) ∘ Vector3.cons none some = Vector3.cons i v := by
        ext (_ | _) <;> rfl
      exact iff_of_eq (congrArg (· ∈ S) e)

end Dioph
