/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.FieldTheory.IsRealClosed.Basic
import Mathlib.Algebra.BigOperators.Ring.Nat
import TauCeti.Algebra.Order.BigOperators.Group.Finset
import TauCeti.Algebra.Order.Ring.Ordering.Semireal
import TauCeti.Algebra.Polynomial.BudanFourier
import TauCeti.Algebra.Polynomial.RealClosed.SumTwoSquares
import TauCeti.Algebra.Polynomial.Roots

/-!
# Factorizations with prescribed degree bounds over a real closed field

Let `R` be a real closed field and `P ∈ R[X]` a polynomial of degree at most `D`. Throughout we
use the number `#P.roots + (D - natDegree P)`. When `P ≠ 0`, read as a binary form of degree `D`,
this is the number of roots of `P` on the projective line, counted with multiplicity: the roots of
`P` in `R` and the point at infinity, counted `D - natDegree P` times. The zero form vanishes on
the whole projective line; for `P = 0` the number is `D`, a numerical convention rather than a
root count, and every bound below holds for it trivially. Given a nonempty family of bounds `d_i`
with `Σ_i d_i = D`, this file decides when `P` is a product `Π_i p_i` with `natDegree p_i ≤ d_i`.

A nonzero factor `p_i` with `natDegree p_i ≤ d_i` is again a form of degree `d_i`, and for a
nonzero product the projective root counts add up along the product
(`Polynomial.card_roots_prod_add_sub_eq_sum`). A nonzero form of odd degree
has a root on the projective line, because a polynomial of odd degree over `R` has a root. So such
a product has at least as many projective roots as there are odd `d_i`. Conversely, a nonzero
polynomial without roots in `R` is a product of quadratics, so it has a factor of every even degree
up to its own; filling one bound `d_i` at a time with roots, points at infinity and such
even-degree factors shows that this count is the only obstruction. The parity of the degree of the
root-free part comes from `Polynomial.even_natDegree_sub_card_roots`.

## Main results

* `Polynomial.exists_natDegree_eq_and_card_roots_eq`: over a semireal domain, every degree `d`
  and number `e ≤ d` of roots with `d - e` even is attained, by `X ^ e * (X ^ 2 + 1) ^ j`.
* `Polynomial.exists_dvd_natDegree_eq_two_mul`: a polynomial has a factor of every even degree up
  to its own.
* `Polynomial.one_le_card_roots_add_sub_natDegree`: a polynomial of degree at most an odd `d`
  has a root on the projective line, as a form of degree `d`.
* `Polynomial.card_filter_odd_le_card_roots_prod_add_sub`: a product of polynomials of degrees at
  most `d_i` has at least as many projective roots as there are odd `d_i`.
* `Polynomial.exists_natDegree_le_and_prod_eq_iff`: for a nonempty family of bounds `d_i`, a
  polynomial of degree at most `Σ_i d_i` is such a product exactly when it has at least that many
  projective roots.
* `Polynomial.forall_card_filter_odd_le_iff`: every polynomial of degree at most `Σ_i d_i` has
  that many projective roots exactly when at most one `d_i` is odd.

## References

* K. Kohn, T. Merkh, G. Montúfar, M. Trager, *Geometry of linear convolutional networks*,
  SIAM J. Appl. Algebra Geom. **6** (2022), arXiv:2108.01538v2, Lemma 4.2 (p. 9, proof p. 10)
  and Theorem 4.1 (p. 9), stated there for real binary forms.
-/

public section

open Finset

namespace Polynomial

section Semireal

variable {R : Type*} [CommRing R] [IsDomain R] [IsSemireal R]

/-- Over a semireal domain, `X ^ 2 + 1` has no roots, since `-1` is not a square. -/
@[simp]
theorem roots_X_sq_add_one : (X ^ 2 + 1 : R[X]).roots = 0 := by
  refine Multiset.eq_zero_of_forall_notMem fun x hx ↦ ?_
  have hx := (mem_roots'.mp hx).2
  simp only [IsRoot.def, eval_add, eval_pow, eval_X, eval_one] at hx
  exact (IsSumSq.mul_self x).one_add_ne_zero (by rw [← hx]; ring)

/-- Over a semireal domain, every pair of a degree `d` and a number `e ≤ d` of roots with `d - e`
even occurs: the polynomial `X ^ e * (X ^ 2 + 1) ^ ((d - e) / 2)` has degree `d` and exactly `e`
roots, counted with multiplicity. Over a real closed field the parity condition is necessary
(`Polynomial.even_natDegree_sub_card_roots`). -/
theorem exists_natDegree_eq_and_card_roots_eq {d e : ℕ} (hed : e ≤ d) (he : Even (d - e)) :
    ∃ P : R[X], P.natDegree = d ∧ P.roots.card = e := by
  obtain ⟨j, hj⟩ := he
  have hq : (X ^ 2 + 1 : R[X]).Monic := by
    simpa using monic_X_pow_add_C (1 : R) two_ne_zero
  have hP := (monic_X_pow e).mul (hq.pow j)
  refine ⟨X ^ e * (X ^ 2 + 1) ^ j, ?_, ?_⟩
  · rw [(monic_X_pow e).natDegree_mul (hq.pow j), natDegree_X_pow, hq.natDegree_pow,
      ← C_1, natDegree_X_pow_add_C]
    omega
  · rw [roots_mul hP.ne_zero, roots_X_pow, roots_pow, roots_X_sq_add_one]
    simp

end Semireal

variable {R : Type*} [Field R] [IsRealClosed R]

/-- Over a real closed field, a polynomial without roots has a factor of every even degree up to
its own. -/
private theorem exists_dvd_natDegree_eq_two_mul_of_roots_eq_zero {p : R[X]} (hp : p.roots = 0)
    {j : ℕ} (hj : 2 * j ≤ p.natDegree) : ∃ g, g ∣ p ∧ g.natDegree = 2 * j := by
  rcases eq_or_ne p 0 with rfl | hp0
  · obtain rfl : j = 0 := by simpa using hj
    exact ⟨1, one_dvd _, by simp⟩
  induction j with
  | zero => exact ⟨1, one_dvd p, by simp⟩
  | succ j ih =>
    obtain ⟨g, ⟨h, rfl⟩, hg⟩ := ih (by omega)
    have hg0 : g ≠ 0 := left_ne_zero_of_mul hp0
    have hh0 : h ≠ 0 := right_ne_zero_of_mul hp0
    rw [natDegree_mul hg0 hh0, hg] at hj
    have hroot (x : R) : ¬h.IsRoot x := fun hx ↦ by
      simpa [hp] using (mem_roots hp0).2 (hx.dvd (dvd_mul_left h g))
    obtain ⟨u, v, -, hq⟩ := exists_sq_add_C_sq_dvd_of_forall_not_isRoot hroot (by omega)
    have hq2 : ((X - C u) ^ 2 + C v ^ 2 : R[X]).natDegree = 2 := by
      rw [← C_pow, natDegree_add_C, natDegree_pow, natDegree_X_sub_C]
    refine ⟨g * ((X - C u) ^ 2 + C v ^ 2), mul_dvd_mul_left g hq, ?_⟩
    rw [natDegree_mul hg0 (fun h0 ↦ by simp [h0] at hq2), hg, hq2]
    ring

/-- Splitting off `a` roots and a factor without roots of degree `2 * j` from a nonzero
polynomial; the cofactor keeps the remaining roots. -/
private theorem exists_mul_eq {P : R[X]} (hP : P ≠ 0) {a j : ℕ} (ha : a ≤ P.roots.card)
    (hj : 2 * j + P.roots.card ≤ P.natDegree) :
    ∃ p P', p * P' = P ∧ p.natDegree = a + 2 * j ∧ P'.roots.card + a = P.roots.card ∧
      P'.natDegree + a + 2 * j = P.natDegree := by
  classical
  obtain ⟨Q, hQ, hdeg, hQroots⟩ := exists_prod_multiset_X_sub_C_mul P
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    exact hP (by simpa using hQ.symm)
  obtain ⟨g, ⟨h, rfl⟩, hg⟩ :=
    exists_dvd_natDegree_eq_two_mul_of_roots_eq_zero hQroots (j := j) (by omega)
  have hg0 : g ≠ 0 := left_ne_zero_of_mul hQ0
  have hh0 : h ≠ 0 := right_ne_zero_of_mul hQ0
  -- A sub-multiset `s` of `a` roots; `p` takes these roots and `g`, `P'` the rest.
  obtain ⟨s, hs⟩ := Multiset.card_pos_iff_exists_mem.mp
    (by rw [Multiset.card_powersetCard]; exact Nat.choose_pos ha :
      0 < (Multiset.powersetCard a P.roots).card)
  obtain ⟨hsP, hsa⟩ := Multiset.mem_powersetCard.mp hs
  have hm₁ := monic_multisetProd_X_sub_C s
  have hm₂ := monic_multisetProd_X_sub_C (P.roots - s)
  have hhroots : h.roots = 0 :=
    Multiset.le_zero.mp (hQroots ▸ roots.le_of_dvd hQ0 (dvd_mul_left h g))
  have hP' : ((P.roots - s).map fun x ↦ X - C x).prod * h ≠ 0 := mul_ne_zero hm₂.ne_zero hh0
  refine ⟨(s.map fun x ↦ X - C x).prod * g, ((P.roots - s).map fun x ↦ X - C x).prod * h,
    ?_, ?_, ?_, ?_⟩
  · calc _ = ((s + (P.roots - s)).map fun x ↦ X - C x).prod * (g * h) := by
          rw [Multiset.map_add, Multiset.prod_add]
          ring
      _ = P := by rw [add_tsub_cancel_of_le hsP, hQ]
  · rw [hm₁.natDegree_mul' hg0, natDegree_multiset_prod_X_sub_C_eq_card, hsa, hg]
  · rw [roots_mul hP', roots_multiset_prod_X_sub_C, hhroots, add_zero,
      Multiset.card_sub hsP, hsa]
    omega
  · rw [hm₂.natDegree_mul' hh0, natDegree_multiset_prod_X_sub_C_eq_card,
      Multiset.card_sub hsP, hsa, ← hdeg, natDegree_mul hg0 hh0, hg]
    omega

/-- Over a real closed field, a polynomial has a factor of every even degree up to its own. -/
theorem exists_dvd_natDegree_eq_two_mul {p : R[X]} {j : ℕ} (hj : 2 * j ≤ p.natDegree) :
    ∃ g, g ∣ p ∧ g.natDegree = 2 * j := by
  rcases eq_or_ne p 0 with rfl | hp
  · obtain rfl : j = 0 := by simpa using hj
    exact ⟨1, one_dvd _, by simp⟩
  -- The part of `p` without roots has even degree `2 * t`; take `min j t` quadratic factors from
  -- it and the remaining degree from the roots of `p`.
  obtain ⟨o, ho⟩ := IsSemireal.exists_linearOrder (K := R)
  obtain ⟨t, ht⟩ := even_natDegree_sub_card_roots p
  have hcard := card_roots' p
  obtain ⟨g, h, rfl, hg, -, -⟩ :=
    exists_mul_eq hp (a := 2 * j - 2 * min j t) (j := min j t) (by omega) (by omega)
  exact ⟨g, dvd_mul_right g h, by omega⟩

/-- Over a real closed field, a polynomial of degree at most an odd number `d` has a root on the
projective line when read as a form of degree `d`: a root in `R`, or the point at infinity. -/
theorem one_le_card_roots_add_sub_natDegree {p : R[X]} {d : ℕ} (hd : Odd d)
    (hp : p.natDegree ≤ d) : 1 ≤ p.roots.card + (d - p.natDegree) := by
  rcases hp.lt_or_eq with hlt | rfl
  · omega
  obtain ⟨x, hx⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree hd
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hd
  have := Multiset.card_pos_iff_exists_mem.mpr ⟨x, (mem_roots hp0).2 hx⟩
  omega

variable {ι : Type*}

/-- Over a real closed field, a product of polynomials `p_i` of degrees at most `d_i`, read as a
form of degree `Σ_i d_i`, has at least as many roots on the projective line as there are
odd `d_i`. (For a zero product the right-hand side is the conventional value `Σ_i d_i`.) -/
theorem card_filter_odd_le_card_roots_prod_add_sub {s : Finset ι} {d : ι → ℕ} {p : ι → R[X]}
    (hp : ∀ i ∈ s, (p i).natDegree ≤ d i) :
    #{i ∈ s | Odd (d i)} ≤
      (∏ i ∈ s, p i).roots.card + (∑ i ∈ s, d i - (∏ i ∈ s, p i).natDegree) := by
  by_cases h0 : ∏ i ∈ s, p i = 0
  · simpa [h0] using s.card_filter_odd_le_sum d
  rw [card_roots_prod_add_sub_eq_sum hp h0, card_filter]
  exact sum_le_sum fun i hi ↦ by
    split_ifs with h
    exacts [one_le_card_roots_add_sub_natDegree h (hp i hi), Nat.zero_le _]

/-- **Factorization with prescribed degree bounds** (Kohn–Merkh–Montúfar–Trager, Lemma 4.2).
Over a real closed field, let `P` be a polynomial of degree at most `Σ_{i ∈ s} d_i`, with `s`
nonempty. Then `P` is a product of polynomials `p_i` of degrees at most `d_i` if and only if, read
as a form of degree `Σ_i d_i`, it has at least as many roots on the projective line as there are
odd `d_i`. (For `P = 0` both sides hold: some factor is zero, and the count is the conventional
value `Σ_i d_i`.) -/
theorem exists_natDegree_le_and_prod_eq_iff {s : Finset ι} (hs : s.Nonempty) (d : ι → ℕ)
    {P : R[X]} (hdeg : P.natDegree ≤ ∑ i ∈ s, d i) :
    (∃ p : ι → R[X], (∀ i ∈ s, (p i).natDegree ≤ d i) ∧ ∏ i ∈ s, p i = P) ↔
      #{i ∈ s | Odd (d i)} ≤ P.roots.card + (∑ i ∈ s, d i - P.natDegree) := by
  refine ⟨fun ⟨p, hp, hpP⟩ ↦ hpP ▸ card_filter_odd_le_card_roots_prod_add_sub hp,
    fun hcount ↦ ?_⟩
  rcases eq_or_ne P 0 with rfl | hP
  · obtain ⟨a, ha⟩ := hs
    exact ⟨0, fun _ _ ↦ by simp, prod_eq_zero ha rfl⟩
  induction hs using Finset.Nonempty.cons_induction generalizing P with
  | singleton a => exact ⟨fun _ ↦ P, by simpa using hdeg, by simp⟩
  | cons a s ha _ ih =>
    classical
    rw [sum_cons] at hdeg hcount
    have hodd : #{i ∈ cons a s ha | Odd (d i)} = d a % 2 + #{i ∈ s | Odd (d i)} := by
      rw [filter_cons]
      split_ifs with had
      · rw [card_cons, Nat.odd_iff.mp had, add_comm]
      · rw [Nat.not_odd_iff.mp had, zero_add]
    rw [hodd] at hcount
    have he := s.card_filter_odd_le_sum d
    -- The part of `P` without roots has even degree `2 * t`.
    obtain ⟨o, ho⟩ := IsSemireal.exists_linearOrder (K := R)
    obtain ⟨t, ht⟩ := even_natDegree_sub_card_roots P
    have hcard := card_roots' P
    -- The factor for `a` takes `2 * j` degrees without roots and `b` roots; the rest of its
    -- degree bound `d a` is filled by points at infinity.
    set j := min t (d a / 2)
    set b := min (d a - 2 * j) P.roots.card
    obtain ⟨p, P', hpP, hpdeg, hroots, hdeg'⟩ :=
      exists_mul_eq hP (a := b) (j := j) (by omega) (by omega)
    obtain ⟨p', hp', hprod⟩ := ih (P := P') (by omega) (by omega)
      (right_ne_zero_of_mul (hpP ▸ hP))
    refine ⟨Function.update p' a p, fun i hi ↦ ?_, ?_⟩
    · rcases mem_cons.mp hi with rfl | hi
      · rw [Function.update_self]
        omega
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hi ha)]
        exact hp' i hi
    · rw [prod_cons, Function.update_self, prod_update_of_notMem ha, hprod, hpP]

/-- **The filling criterion** (Kohn–Merkh–Montúfar–Trager, Theorem 4.1). Over a real closed
field, every polynomial of degree at most `Σ_{i ∈ s} d_i`, read as a form of that degree, has at
least as many roots on the projective line as there are odd `d_i` if and only if at most one `d_i`
is odd. (The zero polynomial always satisfies the bound, by the convention above.) -/
theorem forall_card_filter_odd_le_iff {s : Finset ι} {d : ι → ℕ} :
    (∀ P : R[X], P.natDegree ≤ ∑ i ∈ s, d i →
      #{i ∈ s | Odd (d i)} ≤ P.roots.card + (∑ i ∈ s, d i - P.natDegree)) ↔
      #{i ∈ s | Odd (d i)} ≤ 1 := by
  refine ⟨fun h ↦ ?_, fun he P hdeg ↦ ?_⟩
  · -- Some polynomial of degree `D = Σ_i d_i` has only `D % 2 ≤ 1` roots.
    obtain ⟨P, hPdeg, hProots⟩ := exists_natDegree_eq_and_card_roots_eq (R := R)
      (Nat.mod_le (∑ i ∈ s, d i) 2) (by rw [Nat.even_iff]; omega)
    have := h P hPdeg.le
    rw [hPdeg, hProots] at this
    omega
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp he with h0 | h1
    · omega
    · rw [h1]
      exact one_le_card_roots_add_sub_natDegree
        ((Finset.odd_sum_iff_odd_card_odd d).mpr (h1 ▸ odd_one)) hdeg

end Polynomial
