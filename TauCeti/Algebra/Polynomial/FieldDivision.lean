/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.LinearCombination

/-!
# Linear relations between polynomials over a field

A relation `A * q + B * p = 0` between polynomials over a field says that `p` divides `A * q`;
by the Bézout identity for the gcd, `p` then divides `A * gcd p q`.  So a nonzero `A` in such a
relation has degree at least `deg p - deg (gcd p q)`: this is the degree bound behind the
nonvanishing of the principal subresultant coefficient at the degree of the gcd.

Two polynomials over a field that are not coprime have a monic irreducible common factor
(`Polynomial.exists_monic_irreducible_dvd_of_not_isCoprime`). Conversely, for coprime `p` and `q`
Bézout's identity holds with degree bounds: if `p ≠ 0` and `deg q ≤ e`, every polynomial of degree
at most `deg p + e` is `a q - p b` with `deg a < deg p` and `deg b ≤ e`
(`Polynomial.exists_mul_sub_mul_eq_of_isCoprime_of_natDegree_le`). If `d` is the larger of the two
degrees, every polynomial of degree at most `2 d` is `a q - p b` with `deg a ≤ d` and `deg b ≤ d`
(`Polynomial.exists_mul_sub_mul_eq_of_isCoprime`). In other words the linear map
`(a, b) ↦ a q - p b` from pairs of polynomials of degree at most `d` onto the polynomials of degree
at most `2 d` is surjective.

For `q ≠ 0`, the Euclidean quotient `p / q` is the only polynomial `s` for which `p - s * q` has
degree less than that of `q` (`Polynomial.div_eq_iff_degree_sub_mul_lt`), and it only depends on
the fraction of `p` by `q` (`Polynomial.div_eq_div_of_mul_eq_mul`).

The file also records the degree of a Euclidean quotient: `natDegree (p / q) = deg p - deg q` for
`q ≠ 0` (`Polynomial.natDegree_div`), and how the remainder `p % q` changes when `p` or `q` is
multiplied by a constant (`Polynomial.C_mul_mod`, `Polynomial.mod_C_mul`): it scales with `p`, and
it does not see a nonzero scalar on `q`, so it only depends on `q` up to associates
(`Polynomial.mod_eq_of_associated`). In particular it vanishes modulo a nonzero constant
(`Polynomial.mod_C`).
-/

public section

namespace Polynomial

section

variable {K : Type*} [Field K]

/-- Two polynomials over a field that are not coprime have a monic irreducible common
factor.

Adapted from B. Braams, `lean-COMB`,
`COMB/Hypergeometric/Gosper.lean` (https://github.com/bjbraams/lean-COMB). -/
theorem exists_monic_irreducible_dvd_of_not_isCoprime {x y : K[X]} (hxy : ¬IsCoprime x y) :
    ∃ u : K[X], Irreducible u ∧ u.Monic ∧ u ∣ x ∧ u ∣ y := by
  by_contra hcon
  refine hxy (isCoprime_of_irreducible_dvd (fun h ↦ hcon ⟨X, irreducible_X, monic_X,
    h.1 ▸ dvd_zero X, h.2 ▸ dvd_zero X⟩) fun z hz hzx hzy ↦ ?_)
  obtain ⟨u, hum, hu, huz⟩ := exists_monic_irreducible_factor z hz.not_isUnit
  exact hcon ⟨u, hu, hum, huz.trans hzx, huz.trans hzy⟩

end

variable {K : Type*} [Field K] [DecidableEq K]

/-- In a relation `A * q + B * p = 0`, if `A` has degree below `deg p - deg (gcd p q)`, then
`A = 0`. -/
theorem eq_zero_of_mul_add_mul_eq_zero_of_degree_lt {p q A B : K[X]}
    (hAB : A * q + B * p = 0)
    (hA : A.degree < ((p.natDegree - (EuclideanDomain.gcd p q).natDegree : ℕ) : WithBot ℕ)) :
    A = 0 := by
  by_contra hA0
  have hlt := (natDegree_lt_iff_degree_lt hA0).mpr hA
  have hp : p ≠ 0 := by
    rintro rfl
    simp at hlt
  have hg : EuclideanDomain.gcd p q ≠ 0 := fun h => hp (EuclideanDomain.gcd_eq_zero_iff.mp h).1
  -- Bézout: `A * gcd p q = A * (p * gcdA p q + q * gcdB p q)` is a multiple of `p`.
  have hdvd : p ∣ A * EuclideanDomain.gcd p q :=
    ⟨A * EuclideanDomain.gcdA p q - B * EuclideanDomain.gcdB p q, by
      rw [EuclideanDomain.gcd_eq_gcd_ab]
      linear_combination EuclideanDomain.gcdB p q * hAB⟩
  have := (natDegree_le_of_dvd hdvd (mul_ne_zero hA0 hg)).trans natDegree_mul_le
  omega

omit [DecidableEq K] in
/-- For `q ≠ 0`, the Euclidean quotient `p / q` has degree `deg p - deg q` (truncated
subtraction; both sides are `0` when `deg p < deg q`). -/
theorem natDegree_div (p : K[X]) {q : K[X]} (hq : q ≠ 0) :
    (p / q).natDegree = p.natDegree - q.natDegree := by
  rw [div_def, natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr hq)),
    natDegree_divByMonic _ (monic_mul_leadingCoeff_inv hq),
    natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hq))]

omit [DecidableEq K] in
/-- **Uniqueness of the Euclidean quotient**: for `q ≠ 0`, the quotient `p / q` is the only
polynomial `s` for which `p - s * q` has degree less than that of `q`. -/
theorem div_eq_iff_degree_sub_mul_lt {p q s : K[X]} (hq : q ≠ 0) :
    p / q = s ↔ (p - s * q).degree < q.degree := by
  constructor
  · rintro rfl
    rw [mul_comm, ← EuclideanDomain.mod_eq_sub_mul_div]
    exact degree_mod_lt p hq
  · intro h
    simpa using mul_add_div_of_degree_lt (d := s) h

omit [DecidableEq K] in
/-- The Euclidean quotient `p / q` only depends on the fraction: if `p * q' = p' * q` with nonzero
`q` and `q'`, then `p / q = p' / q'`. -/
theorem div_eq_div_of_mul_eq_mul {p q p' q' : K[X]} (hq : q ≠ 0) (hq' : q' ≠ 0)
    (h : p * q' = p' * q) : p / q = p' / q' := by
  have hmod : q' * (p % q) = q * (p' % q') := by
    have h' : q' * p = q * p' := by linear_combination h
    rw [← mul_mod_mul_left, ← mul_mod_mul_left, h', mul_comm q']
  refine mul_left_cancel₀ (mul_ne_zero hq hq') ?_
  linear_combination q' * EuclideanDomain.div_add_mod p q -
    q * EuclideanDomain.div_add_mod p' q' - hmod + h

omit [DecidableEq K] in
/-- Scaling the dividend by a field element scales the Euclidean remainder by the same element:
`(a p) % q = a (p % q)`. -/
theorem C_mul_mod (a : K) (p q : K[X]) : C a * p % q = C a * (p % q) := by
  simpa only [mod_def, smul_eq_C_mul] using smul_modByMonic (q := q * C q.leadingCoeff⁻¹) a p

omit [DecidableEq K] in
/-- Multiplying the divisor by a nonzero constant does not change the Euclidean remainder:
`p % (a q) = p % q` for `a ≠ 0`. -/
@[simp]
theorem mod_C_mul {a : K} (ha : a ≠ 0) (p q : K[X]) : p % (C a * q) = p % q := by
  refine mul_left_cancel₀ (C_ne_zero.mpr ha) ?_
  rw [← C_mul_mod, mul_mod_mul_left]

omit [DecidableEq K] in
/-- Every polynomial leaves remainder `0` modulo a nonzero constant: `p % C a = 0` for `a ≠ 0`. -/
@[simp]
theorem mod_C {a : K} (ha : a ≠ 0) (p : K[X]) : p % C a = 0 :=
  EuclideanDomain.mod_eq_zero.mpr (isUnit_C.mpr ha.isUnit).dvd

omit [DecidableEq K] in
/-- The Euclidean remainder only depends on the divisor up to associates: `p % q = p % q'` when
`q` and `q'` differ by a unit, for instance when `q'` is the normalization of `q`. -/
theorem mod_eq_of_associated (p : K[X]) {q q' : K[X]} (h : Associated q q') :
    p % q = p % q' := by
  obtain ⟨u, rfl⟩ := h
  obtain ⟨a, ha, hu⟩ := isUnit_iff.mp u.isUnit
  rw [← hu, mul_comm, mod_C_mul ha.ne_zero]

omit [DecidableEq K] in
/-- **Bézout's identity with a remainder.** Let `p ≠ 0` and `q` be coprime and `deg q ≤ e`. Every
polynomial of degree at most `deg p + e` is `a q - p b` for polynomials `a` and `b` with
`deg a < deg p` and `deg b ≤ e`. -/
theorem exists_mul_sub_mul_eq_of_isCoprime_of_natDegree_le {p q N : K[X]} (hpq : IsCoprime p q)
    (hp : p ≠ 0) {e : ℕ} (hq : q.natDegree ≤ e) (hN : N.natDegree ≤ p.natDegree + e) :
    ∃ a b : K[X], a.degree < p.degree ∧ b.natDegree ≤ e ∧ a * q - p * b = N := by
  obtain ⟨u, v, huv⟩ := hpq
  -- Divide `N v` by `p`; with `u p + v q = 1`, the remainder `a` and `b = -(N u + (N v / p) q)`
  -- satisfy `a q - p b = N`.
  have hdiv := EuclideanDomain.div_add_mod (N * v) p
  have ha : (N * v % p).degree < p.degree := degree_mod_lt _ hp
  set a := N * v % p
  set b := -(N * u + N * v / p * q)
  have hab : a * q - p * b = N := by linear_combination q * hdiv + N * huv
  refine ⟨a, b, ha, ?_, hab⟩
  rcases eq_or_ne b 0 with hb | hb
  · simp [hb]
  have hpb : (p * b).natDegree ≤ p.natDegree + e := by
    rw [show p * b = a * q - N by linear_combination -hab]
    exact (natDegree_sub_le _ _).trans
      (max_le (natDegree_mul_le.trans (add_le_add (natDegree_le_natDegree ha.le) hq)) hN)
  rw [natDegree_mul hp hb] at hpb
  omega

omit [DecidableEq K] in
/-- **Bézout's identity with degree bounds.** If `p` and `q` are coprime and `d` is the larger of
their degrees, every polynomial of degree at most `2 d` is `a q - p b` for polynomials `a` and `b`
of degree at most `d`. -/
theorem exists_mul_sub_mul_eq_of_isCoprime {p q N : K[X]} (hpq : IsCoprime p q)
    (hN : N.natDegree ≤ 2 * max p.natDegree q.natDegree) :
    ∃ a b : K[X], a.natDegree ≤ max p.natDegree q.natDegree ∧
      b.natDegree ≤ max p.natDegree q.natDegree ∧ a * q - p * b = N := by
  -- One of `p` and `q` is nonzero of degree `d`: if `p = 0`, then `q` is a unit.
  have key : (p ≠ 0 ∧ p.natDegree = max p.natDegree q.natDegree) ∨
      (q ≠ 0 ∧ q.natDegree = max p.natDegree q.natDegree) := by
    rcases eq_or_ne p 0 with rfl | hp
    · have hq := isCoprime_zero_left.1 hpq
      exact .inr ⟨hq.ne_zero, by simp [natDegree_eq_zero_of_isUnit hq]⟩
    · rcases le_total q.natDegree p.natDegree with h | h
      · exact .inl ⟨hp, (max_eq_left h).symm⟩
      · rcases eq_or_ne q 0 with rfl | hq
        · exact .inl ⟨hp, by simp⟩
        · exact .inr ⟨hq, (max_eq_right h).symm⟩
  rcases key with ⟨hp, hpd⟩ | ⟨hq, hqd⟩
  · obtain ⟨a, b, ha, hb, hab⟩ := exists_mul_sub_mul_eq_of_isCoprime_of_natDegree_le hpq hp
      (N := N) (le_max_right p.natDegree _) (by omega)
    exact ⟨a, b, (natDegree_le_natDegree ha.le).trans hpd.le, hb, hab⟩
  · -- Exchange the roles of `p` and `q`, and replace `N` by `-N`.
    obtain ⟨a, b, ha, hb, hab⟩ := exists_mul_sub_mul_eq_of_isCoprime_of_natDegree_le hpq.symm hq
      (N := -N) (le_max_left _ q.natDegree) (by rw [natDegree_neg]; omega)
    exact ⟨b, a, hb, (natDegree_le_natDegree ha.le).trans hqd.le, by linear_combination -hab⟩

end Polynomial
