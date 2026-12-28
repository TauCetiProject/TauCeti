/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Monic
import TauCeti.Algebra.Ring.IsFormallyReal

/-!
# Degrees of polynomial sums and products

Mathlib's `Polynomial.degree_mul_le` bounds the degree of a product by the sum of the degrees.
This file records the strict form with one factor of degree below a natural number `a` and the
other of `natDegree` at most `n`: the product has degree below `a + n`.  Stating the bound with
`degree` on the strict side lets the zero polynomial through on either side, which is what a
coefficient window of prescribed length needs when it is read off polynomials that may vanish.

`TauCeti.degree_mul_add_mul_lt_of_degree_lt_of_natDegree_le` combines two such product bounds
into the coefficient window used for polynomial relations with formal degree bounds `m` and `n`;
`Polynomial.mul_add_mul_eq_zero_of_coeff_window` uses it to show that a relation `A * q + B * p = 0`
is forced by the vanishing of a window of coefficients.
`Polynomial.Monic.degree_lt_of_mul_lt` cancels a monic factor `e` from such a strict bound,
lowering it by the degree of `e`.
`Polynomial.natDegree_multiset_prod_X_sub_C_le` bounds the degree of a product of `card s` monic
linear factors by `card s` over any commutative ring, without the nontriviality that Mathlib's
`Polynomial.natDegree_multiset_prod_X_sub_C_eq_card` needs.
The monicity and degree lemmas for `X ^ n + C a * X ^ k + C b` with `k < n` are adapted from
B. Braams, `lean-POLY`, `POLY/Resultant/Trinomial.lean` (<https://github.com/bjbraams/lean-POLY>).
`Polynomial.natDegree_X_pow_add_C_mul_X_add_C` reads off the degree of the trinomial
`X ^ n + C a * X + C b` for `2 ≤ n`, and `Polynomial.natDegree_comp_C_mul_X_add_C` shows
that an affine substitution `X ↦ a X + b` with `a ≠ 0` keeps the degree, while
`Polynomial.natDegree_comp_C_mul_X_le` shows that a rescaling `X ↦ a X` never increases it.
`Polynomial.natDegree_comp_C_sub_C_mul_X_le` shows the same for the affine substitution
`X ↦ a - b X` over a ring. Both follow from `Polynomial.natDegree_comp_le_of_natDegree_le_one`:
composition with a polynomial of degree at most one does not raise the degree.
Over a formally real semiring, the degree of `a ^ 2 + b ^ 2` is twice the larger of the degrees of
`a` and `b` (`Polynomial.natDegree_sq_add_sq`).
If a sum of squares indexed by `ι` in `R` vanishes only for the zero family, then
`Polynomial.two_mul_natDegree_le_natDegree_sum_sq` bounds twice the degree of each polynomial
by the degree of the sum of their squares. By `Polynomial.eq_zero_of_sum_sq_eq_zero`, the same
vanishing property holds in `R[X]`.
Over a semiring without zero divisors, `Polynomial.natDegree_X_mul_mul_le` bounds the degree of
`X * A * B` by that of `X * A ^ 2 + B ^ 2`.
`Polynomial.sub_C_ne_zero` records that a nonconstant polynomial differs from every constant
polynomial, and `Polynomial.natDegree_one_sub_C_mul_le` bounds the degree of `1 - C a * p` by that
of `p`; in particular `Polynomial.natDegree_one_sub_C_mul_X_le` shows that `1 - t X` has degree at
most one, and `Polynomial.coeff_zero_prod_one_sub_C_mul_X` that a product of such factors has
constant term one and so is nonzero over a nontrivial ring
(`Polynomial.prod_one_sub_C_mul_X_ne_zero`).
`Polynomial.natDegree_sub_smul_le` lowers the degree of `q` below `n + 1` by subtracting the
multiple of a polynomial `f` of degree `n + 1` that matches the coefficient of `X ^ (n + 1)`;
`Polynomial.Monic.degree_sub_C_coeff_mul_lt` is its analogue over any ring for a monic `f` of any
degree, zero included, with the strict bound stated on `degree`.
`Polynomial.degree_smul_add_smul` shows that a combination `a • f + b • g` of two polynomials of
the same degree `n` has degree `n` when the leading coefficients do not cancel.
Over a domain, `Polynomial.max_natDegree_C_mul_add_C_mul` shows that a linear change
`(a p + b q, c p + d q)` with `a d - b c ≠ 0` of a pair of polynomials keeps the larger of the two
degrees.
-/

public section

namespace TauCeti

open Polynomial

variable {R : Type*} [Semiring R]

/-- A combination `a • f + b • g` of two polynomials of the same degree `n` has degree `n` when
the leading coefficients do not cancel, that is, when `a * f.leadingCoeff + b * g.leadingCoeff` is
nonzero. -/
theorem _root_.Polynomial.degree_smul_add_smul {f g : R[X]} (hdeg : f.natDegree = g.natDegree)
    {a b : R} (h : a * f.leadingCoeff + b * g.leadingCoeff ≠ 0) :
    (a • f + b • g).degree = f.natDegree := by
  refine degree_eq_of_le_of_coeff_ne_zero ((degree_add_le _ _).trans (max_le ?_ ?_)) ?_
  · exact (degree_smul_le _ _).trans degree_le_natDegree
  · exact (degree_smul_le _ _).trans (hdeg ▸ degree_le_natDegree)
  · rwa [coeff_add, AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.coeff_smul_apply,
      smul_eq_mul, smul_eq_mul, coeff_natDegree, hdeg, coeff_natDegree]

/-- The product of a polynomial of degree below `a` with one of degree at most `n` has degree
below `a + n`; the zero polynomial is allowed on either side. -/
theorem _root_.Polynomial.degree_mul_lt_of_degree_lt_of_natDegree_le {A q : R[X]} {a n : ℕ}
    (hA : A.degree < a) (hq : q.natDegree ≤ n) :
    (A * q).degree < ((a + n : ℕ) : WithBot ℕ) := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp
  · calc (A * q).degree ≤ A.degree + q.degree := degree_mul_le A q
      _ < (a : WithBot ℕ) + n :=
        WithBot.add_lt_add_of_lt_of_le (degree_ne_bot.mpr hq0) hA (degree_le_of_natDegree_le hq)
      _ = ((a + n : ℕ) : WithBot ℕ) := by push_cast; rfl

/-- Cancelling a monic factor `e` from a product of degree below `n` lowers the bound by the
degree of `e`; the cofactor `q` may be zero. -/
theorem _root_.Polynomial.Monic.degree_lt_of_mul_lt {e q : R[X]} {n : ℕ} (he : e.Monic)
    (h : (e * q).degree < n) : q.degree < ((n - e.natDegree : ℕ) : WithBot ℕ) := by
  nontriviality R
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  rw [degree_mul' (by rwa [he.leadingCoeff, one_mul, Ne, leadingCoeff_eq_zero]),
    degree_eq_natDegree hq, degree_eq_natDegree he.ne_zero, ← Nat.cast_add, Nat.cast_lt] at h
  rw [degree_eq_natDegree hq, Nat.cast_lt]
  omega

/-- A relation with multipliers of degrees below `m - j` and `n - j` has degree below
`(m - j) + (n - j) + j`, provided the input degrees are bounded by `m` and `n`. Either input or
multiplier may be zero. -/
theorem degree_mul_add_mul_lt_of_degree_lt_of_natDegree_le {p q A B : R[X]} {m n j : ℕ}
    (hm : p.natDegree ≤ m) (hn : q.natDegree ≤ n)
    (hA : A.degree < (m - j : ℕ)) (hB : B.degree < (n - j : ℕ)) :
    (A * q + B * p).degree < (((m - j) + (n - j) + j : ℕ) : WithBot ℕ) := by
  apply (degree_add_le _ _).trans_lt
  apply max_lt
  · exact (degree_mul_lt_of_degree_lt_of_natDegree_le hA hn).trans_le
      (WithBot.coe_le_coe.mpr (by omega : m - j + n ≤ (m - j) + (n - j) + j))
  · exact (degree_mul_lt_of_degree_lt_of_natDegree_le hB hm).trans_le
      (WithBot.coe_le_coe.mpr (by omega : n - j + m ≤ (m - j) + (n - j) + j))

/-- A relation `A * q + B * p = 0` is forced by the vanishing of a window of coefficients. Let `d`
be the degree of a common divisor `g` of `p` and `q`, and let `A`, `B` have degrees below `m - d`
and `n - d`. If the `(m - d) + (n - d)` coefficients of `A * q + B * p` in degrees
`d, …, (m - d) + (n - d) + d - 1` vanish, the combination has degree below `d`, so the divisor `g`
forces it to vanish; if `g = 0`, then `p = q = 0` directly. -/
theorem _root_.Polynomial.mul_add_mul_eq_zero_of_coeff_window {S : Type*} [CommSemiring S]
    [NoZeroDivisors S] {p q A B g : S[X]} {m n : ℕ}
    (hm : p.natDegree ≤ m) (hn : q.natDegree ≤ n) (hgp : g ∣ p) (hgq : g ∣ q)
    (hAdeg : A.degree < (m - g.natDegree : ℕ)) (hBdeg : B.degree < (n - g.natDegree : ℕ))
    (hwin : ∀ i : Fin ((m - g.natDegree) + (n - g.natDegree)),
      (A * q + B * p).coeff (i + g.natDegree) = 0) :
    A * q + B * p = 0 := by
  rcases eq_or_ne g 0 with rfl | hg0
  · rw [zero_dvd_iff] at hgp hgq
    simp [hgp, hgq]
  set d := g.natDegree
  have hsumdeg : (A * q + B * p).degree < ((m - d) + (n - d) + d : ℕ) :=
    degree_mul_add_mul_lt_of_degree_lt_of_natDegree_le hm hn hAdeg hBdeg
  have hdeg : (A * q + B * p).degree < d := by
    rw [degree_lt_iff_coeff_zero]
    intro e he
    by_cases hlt : e < (m - d) + (n - d) + d
    · have := hwin ⟨e - d, by omega⟩
      rwa [Nat.sub_add_cancel he] at this
    · apply coeff_eq_zero_of_degree_lt
      exact hsumdeg.trans_le (WithBot.coe_le_coe.mpr
        (by omega : (m - d) + (n - d) + d ≤ e))
  exact eq_zero_of_dvd_of_degree_lt
    (dvd_add (dvd_mul_of_dvd_right hgq _) (dvd_mul_of_dvd_right hgp _))
    (by rw [degree_eq_natDegree hg0]; exact hdeg)

/-- A product of `card s` monic linear factors has degree at most `card s`; unlike
`natDegree_multiset_prod_X_sub_C_eq_card`, this needs no nontriviality. -/
theorem _root_.Polynomial.natDegree_multiset_prod_X_sub_C_le {S : Type*} [CommRing S]
    (s : Multiset S) : (s.map fun a ↦ X - C a).prod.natDegree ≤ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, add_comm]
    exact natDegree_mul_le.trans (add_le_add (natDegree_X_sub_C_le a) ih)

/-- A nonconstant polynomial differs from every constant polynomial. -/
theorem _root_.Polynomial.sub_C_ne_zero {S : Type*} [Ring S] {p : S[X]} (hp : 0 < p.natDegree)
    (a : S) : p - C a ≠ 0 :=
  ne_zero_of_natDegree_gt (n := 0) (by rwa [natDegree_sub_C])

/-- Subtracting a constant multiple of `p` from one gives degree at most that of `p`. -/
theorem _root_.Polynomial.natDegree_one_sub_C_mul_le {S : Type*} [Ring S] (a : S) (p : S[X]) :
    (1 - C a * p).natDegree ≤ p.natDegree :=
  (natDegree_sub_le _ _).trans (max_le (by simp) (natDegree_C_mul_le _ _))

/-- The polynomial `1 - a X ^ n` has degree `n` when `a ≠ 0`, including `n = 0`. -/
theorem _root_.Polynomial.natDegree_one_sub_C_mul_X_pow {S : Type*} [Ring S] {a : S}
    (ha : a ≠ 0) (n : ℕ) : (1 - C a * X ^ n).natDegree = n := by
  rw [natDegree_sub, ← C_1, natDegree_sub_C, natDegree_C_mul_X_pow n a ha]

/-- The linear polynomial `1 - t X` has degree at most one. -/
theorem _root_.Polynomial.natDegree_one_sub_C_mul_X_le {S : Type*} [Ring S] (t : S) :
    (1 - C t * X).natDegree ≤ 1 :=
  (natDegree_one_sub_C_mul_le t X).trans natDegree_X_le

/-- Over a division ring, subtracting from a polynomial `q` of degree at most `n + 1` the multiple
of a polynomial `f` of degree `n + 1` with the same coefficient of `X ^ (n + 1)` leaves degree at
most `n`. -/
theorem _root_.Polynomial.natDegree_sub_smul_le {K : Type*} [DivisionRing K] {q f : K[X]} {n : ℕ}
    (hq : q.natDegree ≤ n + 1) (hf : f.natDegree = n + 1) :
    (q - (q.coeff (n + 1) / f.leadingCoeff) • f).natDegree ≤ n := by
  have hf0 : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (by rintro rfl; simp at hf)
  rw [natDegree_le_iff_coeff_eq_zero]
  intro m hm
  rw [coeff_sub, smul_eq_C_mul, coeff_C_mul]
  rcases (Nat.succ_le_of_lt hm).eq_or_lt with rfl | hm'
  · rw [leadingCoeff, hf, div_mul_cancel₀ _ (hf ▸ hf0), sub_self]
  · rw [coeff_eq_zero_of_natDegree_lt (p := q) (by omega),
      coeff_eq_zero_of_natDegree_lt (p := f) (by omega), mul_zero, sub_zero]

/-- Subtracting from a polynomial `p` of degree at most that of a monic polynomial `q` the multiple
of `q` with the same coefficient of `X ^ q.natDegree` leaves degree less than `q.natDegree`. -/
theorem _root_.Polynomial.Monic.degree_sub_C_coeff_mul_lt {S : Type*} [Ring S] {p q : S[X]}
    (hq : q.Monic) (hp : p.natDegree ≤ q.natDegree) :
    (p - C (p.coeff q.natDegree) * q).degree < q.natDegree := by
  rw [degree_lt_iff_coeff_zero]
  intro m hm
  rw [coeff_sub, coeff_C_mul]
  rcases hm.eq_or_lt with rfl | hm
  · rw [hq.coeff_natDegree, mul_one, sub_self]
  · rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt hm), coeff_eq_zero_of_natDegree_lt hm,
      mul_zero, sub_zero]

/-- A finite product `∏ i ∈ s, (1 - a i X)` has constant term one. -/
theorem _root_.Polynomial.coeff_zero_prod_one_sub_C_mul_X {ι S : Type*} [CommRing S]
    (s : Finset ι) (a : ι → S) : (∏ i ∈ s, (1 - C (a i) * X)).coeff 0 = 1 := by
  simp [coeff_zero_eq_eval_zero, eval_prod]

/-- Over a nontrivial ring, a finite product `∏ i ∈ s, (1 - a i X)` is nonzero. -/
theorem _root_.Polynomial.prod_one_sub_C_mul_X_ne_zero {ι S : Type*} [CommRing S] [Nontrivial S]
    (s : Finset ι) (a : ι → S) : ∏ i ∈ s, (1 - C (a i) * X) ≠ 0 := fun h ↦ by
  simpa [h] using coeff_zero_prod_one_sub_C_mul_X s a

/-- For `k < n`, the lower-order part `a Xᵏ + b` of the trinomial `Xⁿ + a Xᵏ + b` has degree
below `n`. -/
private theorem degree_C_mul_X_pow_add_C_lt {n k : ℕ} (hkn : k < n) (a b : R) :
    (C a * X ^ k + C b).degree < (n : WithBot ℕ) :=
  lt_of_le_of_lt (b := (k : WithBot ℕ))
    (degree_add_le_of_degree_le (degree_C_mul_X_pow_le k a)
      (degree_C_le.trans (by exact_mod_cast Nat.zero_le k)))
    (by exact_mod_cast hkn)

/-- For `k < n`, the trinomial `Xⁿ + a Xᵏ + b` over a nontrivial semiring has degree `n`. -/
theorem _root_.Polynomial.natDegree_X_pow_add_C_mul_X_pow_add_C [Nontrivial R] {n k : ℕ}
    (hkn : k < n) (a b : R) : (X ^ n + C a * X ^ k + C b).natDegree = n := by
  rw [add_assoc, natDegree_add_eq_left_of_degree_lt (by
    rw [degree_X_pow]; exact degree_C_mul_X_pow_add_C_lt hkn a b), natDegree_X_pow]

/-- For `k < n`, the trinomial `Xⁿ + a Xᵏ + b` is monic. -/
theorem _root_.Polynomial.monic_X_pow_add_C_mul_X_pow_add_C {n k : ℕ} (hkn : k < n)
    (a b : R) : (X ^ n + C a * X ^ k + C b).Monic := by
  rw [add_assoc]
  exact monic_X_pow_add (degree_C_mul_X_pow_add_C_lt hkn a b)

/-- For `2 ≤ n`, the trinomial `X ^ n + C a * X + C b` has degree `n`. -/
theorem _root_.Polynomial.natDegree_X_pow_add_C_mul_X_add_C [Nontrivial R] (a b : R) {n : ℕ}
    (hn : 2 ≤ n) : (X ^ n + C a * X + C b).natDegree = n := by
  simpa only [pow_one] using natDegree_X_pow_add_C_mul_X_pow_add_C (k := 1) hn a b

/-- An affine substitution `X ↦ a X + b` with `a ≠ 0` keeps the degree. -/
@[simp]
theorem _root_.Polynomial.natDegree_comp_C_mul_X_add_C [NoZeroDivisors R] {a : R} (ha : a ≠ 0)
    (b : R) (p : R[X]) : (p.comp (C a * X + C b)).natDegree = p.natDegree := by
  rw [natDegree_comp, natDegree_linear ha, mul_one]

/-- Composition with a polynomial of degree at most one does not raise the degree. -/
theorem _root_.Polynomial.natDegree_comp_le_of_natDegree_le_one {p q : R[X]}
    (hq : q.natDegree ≤ 1) : (p.comp q).natDegree ≤ p.natDegree :=
  natDegree_comp_le.trans ((Nat.mul_le_mul_left _ hq).trans_eq (mul_one _))

/-- A rescaling `X ↦ a X` does not increase the degree. -/
theorem _root_.Polynomial.natDegree_comp_C_mul_X_le (a : R) (p : R[X]) :
    (p.comp (C a * X)).natDegree ≤ p.natDegree :=
  natDegree_comp_le_of_natDegree_le_one ((natDegree_C_mul_le a X).trans natDegree_X_le)

/-- Composition with the affine polynomial `C a - C b * X` does not raise the degree. -/
theorem _root_.Polynomial.natDegree_comp_C_sub_C_mul_X_le {S : Type*} [Ring S] (p : S[X])
    (a b : S) : (p.comp (C a - C b * X)).natDegree ≤ p.natDegree :=
  natDegree_comp_le_of_natDegree_le_one
    (natDegree_sub_le_of_le (natDegree_C a).le ((natDegree_C_mul_le b X).trans natDegree_X_le))

/-- Over a semiring without zero divisors, the degree of `X * A * B` is at most that of
`X * A ^ 2 + B ^ 2`. -/
theorem _root_.Polynomial.natDegree_X_mul_mul_le [NoZeroDivisors R] (A B : R[X]) :
    (X * A * B).natDegree ≤ (X * A ^ 2 + B ^ 2).natDegree := by
  nontriviality R
  rcases eq_or_ne A 0 with rfl | hA
  · simp
  -- For `A ≠ 0` the degrees of `X * A ^ 2` and `B ^ 2` have different parity, so there is no
  -- cancellation in their sum.
  have h₁ : (X * A ^ 2).natDegree = 2 * A.natDegree + 1 := by
    rw [natDegree_X_mul (pow_ne_zero 2 hA), natDegree_pow]
  have h₂ : (B ^ 2).natDegree = 2 * B.natDegree := natDegree_pow _ _
  have h₃ : (X * A * B).natDegree ≤ A.natDegree + 1 + B.natDegree :=
    natDegree_mul_le.trans (by rw [natDegree_X_mul hA])
  rcases lt_or_gt_of_ne (by omega : 2 * A.natDegree + 1 ≠ 2 * B.natDegree) with h | h
  · rw [natDegree_add_eq_right_of_natDegree_lt (by omega)]
    omega
  · rw [natDegree_add_eq_left_of_natDegree_lt (by omega)]
    omega

/-- Over a formally real semiring, the degree of a sum of two squares of polynomials is twice the
larger of their degrees. -/
theorem _root_.Polynomial.natDegree_sq_add_sq [IsFormallyReal R] (a b : R[X]) :
    (a ^ 2 + b ^ 2).natDegree = 2 * max a.natDegree b.natDegree := by
  -- The leading coefficient of a nonzero polynomial has a nonzero square.
  have hsq (p : R[X]) :
      (p ^ 2).natDegree = 2 * p.natDegree ∧ (p ^ 2).leadingCoeff = p.leadingCoeff ^ 2 := by
    rcases eq_or_ne p 0 with rfl | hp
    · simp
    have h : p.leadingCoeff ^ 2 ≠ 0 := by
      rw [sq]
      exact fun h ↦ hp (leadingCoeff_eq_zero.1 (IsFormallyReal.eq_zero_of_mul_self_eq_zero h))
    exact ⟨natDegree_pow' h, leadingCoeff_pow' h⟩
  -- The leading coefficients of `a ^ 2` and `b ^ 2` cancel only if `a = b = 0`.
  rcases eq_or_ne (a.leadingCoeff ^ 2 + b.leadingCoeff ^ 2) 0 with h | h
  · rw [sq, sq] at h
    have ha := IsFormallyReal.eq_zero_of_mul_self_eq_zero
      (IsFormallyReal.eq_zero_of_add_right (.mul_self _) (.mul_self _) h)
    have hb := IsFormallyReal.eq_zero_of_mul_self_eq_zero
      (IsFormallyReal.eq_zero_of_add_left (.mul_self _) (.mul_self _) h)
    simp [leadingCoeff_eq_zero.1 ha, leadingCoeff_eq_zero.1 hb]
  have hdeg := degree_add_eq_of_leadingCoeff_add_ne_zero (p := a ^ 2) (q := b ^ 2)
    (by rwa [(hsq a).2, (hsq b).2])
  have h₁ := natDegree_le_natDegree ((le_max_left _ _).trans hdeg.ge)
  have h₂ := natDegree_le_natDegree ((le_max_right _ _).trans hdeg.ge)
  have h₃ := natDegree_add_le (a ^ 2) (b ^ 2)
  have h₄ := (hsq a).1
  have h₅ := (hsq b).1
  omega

variable {ι : Type*} [Fintype ι]

/-- If `∑ i, x i ^ 2 = 0` in `R` implies every `x i = 0`, then the degree of a sum of
polynomial squares bounds twice the degree of each polynomial.

Adapted from B. Braams, `lean-POLY`, `POLY/Positivity/CasselsPfister.lean`,
<https://github.com/bjbraams/lean-POLY>. -/
theorem _root_.Polynomial.two_mul_natDegree_le_natDegree_sum_sq
    (hR : ∀ x : ι → R, ∑ i, x i ^ 2 = 0 → x = 0) {g : ι → R[X]} (i : ι) :
    2 * (g i).natDegree ≤ (∑ j, g j ^ 2).natDegree := by
  -- Let `d` be the largest degree; the coefficient of degree `2 d` of the sum is `∑ j, cⱼ²`, where
  -- `cⱼ` is the coefficient of degree `d` of `gⱼ`.
  set d := Finset.univ.sup fun j ↦ (g j).natDegree with hd
  have hle (j : ι) : (g j).natDegree ≤ d :=
    Finset.le_sup (f := fun j ↦ (g j).natDegree) (Finset.mem_univ j)
  refine (Nat.mul_le_mul_left 2 (hle i)).trans (not_lt.1 fun hlt ↦ ?_)
  have hc : ∑ j, (g j).coeff d ^ 2 = 0 := by
    simp only [← coeff_pow_of_natDegree_le (hle _), ← finsetSum_coeff]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i, Finset.mem_univ i⟩
    fun j ↦ (g j).natDegree
  have h0 : (g j).leadingCoeff = 0 := by
    rw [leadingCoeff, ← hj, ← hd]
    exact congrFun (hR _ hc) j
  rw [leadingCoeff_eq_zero.1 h0, natDegree_zero] at hj
  omega

/-- If `∑ i, x i ^ 2 = 0` in `R` implies every `x i = 0`, the same holds in `R[X]`. -/
theorem _root_.Polynomial.eq_zero_of_sum_sq_eq_zero
    (hR : ∀ x : ι → R, ∑ i, x i ^ 2 = 0 → x = 0) {g : ι → R[X]} (h : ∑ i, g i ^ 2 = 0) :
    g = 0 := by
  have hC (i : ι) : g i = C ((g i).coeff 0) :=
    eq_C_of_natDegree_le_zero (by
      have := two_mul_natDegree_le_natDegree_sum_sq hR (g := g) i
      rw [h, natDegree_zero] at this
      omega)
  have h0 := hR (fun i ↦ (g i).coeff 0) <| by
    simpa only [finsetSum_coeff, coeff_zero, sq, mul_coeff_zero] using congrArg (·.coeff 0) h
  funext i
  rw [hC i, congrFun h0 i, Pi.zero_apply, C_0, Pi.zero_apply]

/-- A linear change `(p, q) ↦ (a p + b q, c p + d q)` with `a d - b c ≠ 0` of a pair of polynomials
over a domain preserves the larger of their two degrees. -/
theorem _root_.Polynomial.max_natDegree_C_mul_add_C_mul {S : Type*} [CommRing S]
    [NoZeroDivisors S] {a b c d : S} (hdet : a * d - b * c ≠ 0) (p q : S[X]) :
    max (C a * p + C b * q).natDegree (C c * p + C d * q).natDegree =
      max p.natDegree q.natDegree := by
  have hle (x y : S) (p q : S[X]) :
      (C x * p + C y * q).natDegree ≤ max p.natDegree q.natDegree :=
    (natDegree_add_le _ _).trans (max_le_max (natDegree_C_mul_le _ _) (natDegree_C_mul_le _ _))
  refine (max_le (hle a b p q) (hle c d p q)).antisymm (max_le ?_ ?_)
  -- `(a d - b c) p` and `(a d - b c) q` are linear combinations of the new pair
  · rw [← natDegree_C_mul hdet, show C (a * d - b * c) * p =
        C d * (C a * p + C b * q) + C (-b) * (C c * p + C d * q) by
      simp only [map_sub, map_mul, map_neg]; ring]
    exact hle _ _ _ _
  · rw [← natDegree_C_mul hdet, show C (a * d - b * c) * q =
        C (-c) * (C a * p + C b * q) + C a * (C c * p + C d * q) by
      simp only [map_sub, map_mul, map_neg]; ring]
    exact hle _ _ _ _

end TauCeti
