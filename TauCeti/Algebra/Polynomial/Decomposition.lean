/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.EraseLead
public import TauCeti.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import TauCeti.Algebra.Polynomial.Degree.Operations

/-!
# Uniqueness of polynomial right components

Two monic right components of the same positive degree, normalized to vanish at zero,
are equal whenever their composites with outer polynomials agree and the degree of an outer
polynomial is nonzero in the coefficient ring, which is a domain.
Consequently arbitrary right components of the same positive degree differ by an affine
change of variable. This is the polynomial rigidity used to recover parameters from
composites, even when postcomposition introduces additional critical points.

The argument compares the degree of the difference of two composites with the same outer
polynomial. Its leading contribution comes from the leading monomial of the outer polynomial;
the leading coefficient of the geometric sum of mixed powers does not vanish, because the degree
of the outer polynomial is nonzero in the coefficient ring.

## Main results

* `Polynomial.natDegree_comp_sub_comp`: the degree of `f.comp p - f.comp q`, for distinct `p` and
  `q` of equal degree and equal leading coefficient, when the degree of `f` is nonzero in `R`.
* `Polynomial.eq_of_comp_eq_comp_of_monic`: uniqueness of normalized right components,
  over a domain in which the degree of the outer polynomial is nonzero.
* `Polynomial.eq_C_mul_add_C_of_comp_eq_comp`: the explicit affine relation between
  arbitrary equal-degree right components over a field in which the degree of the outer polynomial
  is nonzero.

## References

E. Girondo and G. González-Diez, *Introduction to Compact Riemann Surfaces and Dessins
d'Enfants*, Lemma 4.50.
-/

public section

namespace Polynomial

open Finset

variable {R : Type*} [CommRing R] [IsDomain R]

/-- The difference of distinct polynomials of equal degree and equal leading coefficient remains
visible in the highest terms of a difference of `n`-th powers, if `n ≠ 0` in `R`. -/
theorem natDegree_pow_sub_pow {p q : R[X]} (hdeg : p.natDegree = q.natDegree)
    (hlc : p.leadingCoeff = q.leadingCoeff) (hpq : p ≠ q) {n : ℕ} (hn : (n : R) ≠ 0) :
    (p ^ n - q ^ n).natDegree = (n - 1) * p.natDegree + (p - q).natDegree := by
  have hp : p.leadingCoeff ≠ 0 := fun h ↦
    hpq ((leadingCoeff_eq_zero.mp h).trans (leadingCoeff_eq_zero.mp (hlc ▸ h)).symm)
  have hn' : (n * p.leadingCoeff ^ (n - 1) : R) ≠ 0 := mul_ne_zero hn (pow_ne_zero _ hp)
  have hne : ∑ i ∈ range n, p ^ i * q ^ (n - 1 - i) ≠ 0 := fun h ↦ hn' <| by
    rw [← coeff_geom_sum₂_mul_natDegree hdeg hlc, h, coeff_zero]
  rw [← geom_sum₂_mul p q n, natDegree_mul hne (sub_ne_zero.mpr hpq),
    natDegree_geom_sum₂ hdeg hlc hn']

/-- For distinct inputs of equal degree and equal leading coefficient, the degree of the
difference of composites is controlled by the leading term of the outer polynomial, if the degree
of the outer polynomial is nonzero in `R`. The input difference may be constant. -/
theorem natDegree_comp_sub_comp {f p q : R[X]} (hf : (f.natDegree : R) ≠ 0)
    (hdeg : p.natDegree = q.natDegree) (hlc : p.leadingCoeff = q.leadingCoeff) (hpq : p ≠ q) :
    (f.comp p - f.comp q).natDegree =
      (f.natDegree - 1) * p.natDegree + (p - q).natDegree := by
  have hmain := natDegree_pow_sub_pow hdeg hlc hpq hf
  have hf0 : 0 < f.natDegree := Nat.pos_of_ne_zero fun h ↦ hf (by rw [h, Nat.cast_zero])
  have hlcf : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hf0)
  have hexp : f.comp p - f.comp q =
      C f.leadingCoeff * (p ^ f.natDegree - q ^ f.natDegree) +
        (f.eraseLead.comp p - f.eraseLead.comp q) := by
    conv_lhs => rw [← f.eraseLead_add_C_mul_X_pow]
    simp only [add_comp, mul_comp, C_comp, pow_comp, X_comp]
    ring
  -- A linear outer polynomial has no lower nonconstant terms.
  obtain hf1 | hf1 := eq_or_lt_of_le (Nat.succ_le_of_lt hf0)
  · have hz : f.eraseLead.natDegree = 0 := by
      have := f.eraseLead_natDegree_le
      omega
    rw [hexp, eq_C_of_natDegree_eq_zero hz, C_comp, C_comp, sub_self, add_zero,
      natDegree_C_mul hlcf, hmain]
  have hpos : 0 < p.natDegree := by
    by_contra! h
    have hd : p.natDegree = 0 := Nat.eq_zero_of_le_zero h
    refine hpq ?_
    have hd' : q.natDegree = 0 := hdeg ▸ hd
    rw [eq_C_of_natDegree_eq_zero hd, eq_C_of_natDegree_eq_zero hd']
    simpa only [leadingCoeff, hd, hd'] using congrArg C hlc
  -- Bound differences term by term, so constant input differences are covered as well.
  have hlow : (f.eraseLead.comp p - f.eraseLead.comp q).natDegree ≤
      (f.natDegree - 2) * p.natDegree + (p - q).natDegree := by
    have hexplow : f.eraseLead.comp p - f.eraseLead.comp q =
        ∑ i ∈ range (f.eraseLead.natDegree + 1),
          C (f.eraseLead.coeff i) * (p ^ i - q ^ i) := by
      conv_lhs => rw [f.eraseLead.as_sum_range_C_mul_X_pow]
      simp only [sum_comp, mul_comp, C_comp, pow_comp, X_comp, ← sum_sub_distrib, ← mul_sub]
    rw [hexplow]
    apply natDegree_sum_le_of_forall_le
    intro i hi
    apply (natDegree_C_mul_le _ _).trans
    refine (natDegree_pow_sub_pow_le le_rfl hdeg.ge le_rfl i).trans (Nat.add_le_add_right ?_ _)
    rw [mul_comm]
    refine Nat.mul_le_mul_right _ ?_
    have := mem_range.mp hi
    have := f.eraseLead_natDegree_le
    omega
  rw [hexp, natDegree_add_eq_left_of_natDegree_lt, natDegree_C_mul hlcf, hmain]
  rw [natDegree_C_mul hlcf, hmain]
  have := Nat.mul_lt_mul_of_pos_right
    (by omega : f.natDegree - 2 < f.natDegree - 1) hpos
  omega

/-- Monic right components of equal positive degree and equal constant coefficient are
uniquely determined by a common composite, if the degree of the outer polynomial is nonzero in `R`.
This needs to be assumed for only one of the outer polynomials. It cannot be weakened to
nonconstancy: over the field with two elements, `X ^ 2` and `X ^ 2 + X` are distinct, but
`(X ^ 2 + X) ∘ X ^ 2 = X ^ 2 ∘ (X ^ 2 + X)`. -/
theorem eq_of_comp_eq_comp_of_monic {f g p q : R[X]} (hf : (f.natDegree : R) ≠ 0)
    (hp : p.Monic) (hq : q.Monic) (hdeg : p.natDegree = q.natDegree)
    (hpdeg : 0 < p.natDegree) (hzero : p.coeff 0 = q.coeff 0)
    (heq : f.comp p = g.comp q) : p = q := by
  have hqdeg : q.natDegree ≠ 0 := by omega
  have hfg : f.natDegree = g.natDegree := by
    have h := congrArg natDegree heq
    rw [natDegree_comp, natDegree_comp, ← hdeg] at h
    exact Nat.eq_of_mul_eq_mul_right hpdeg h
  have hlc : f.leadingCoeff = g.leadingCoeff := by
    have h := congrArg leadingCoeff heq
    simpa [leadingCoeff_comp hpdeg.ne', leadingCoeff_comp hqdeg,
      hp.leadingCoeff, hq.leadingCoeff] using h
  have hbound : (g - f).natDegree ≤ f.natDegree - 1 := by
    apply natDegree_le_pred
    · exact (natDegree_sub_le g f).trans (by rw [hfg, max_self])
    · rw [coeff_sub, coeff_natDegree, hfg, coeff_natDegree, hlc, sub_self]
  by_contra hpq
  have hdiff : 0 < (p - q).natDegree := by
    by_contra! h
    have hc := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h)
    have hcoeff : (p - q).coeff 0 = 0 := by simp [hzero]
    rw [hcoeff, C_0] at hc
    exact hpq (sub_eq_zero.mp hc)
  have h := natDegree_comp_sub_comp hf hdeg
    (hp.leadingCoeff.trans hq.leadingCoeff.symm) hpq
  have hexp : f.comp p - f.comp q = (g - f).comp q := by
    rw [sub_comp, heq]
  rw [hexp] at h
  have hle := (natDegree_comp_le (p := g - f) (q := q)).trans
    (Nat.mul_le_mul_right q.natDegree hbound)
  rw [← hdeg, h] at hle
  omega

section Field

variable {K : Type*} [Field K]

/-- Equal-degree nonconstant right components of a common polynomial composite differ by
an affine transformation, if the degree of the outer polynomial is nonzero in the field. The
nonzero slope is the ratio of their leading coefficients. -/
theorem eq_C_mul_add_C_of_comp_eq_comp {f g p q : K[X]}
    (hf : (f.natDegree : K) ≠ 0) (hp : 0 < p.natDegree)
    (hdeg : p.natDegree = q.natDegree) (heq : f.comp p = g.comp q) :
    q = C (q.leadingCoeff / p.leadingCoeff) * p +
      C (q.coeff 0 - q.leadingCoeff / p.leadingCoeff * p.coeff 0) := by
  let N (r : K[X]) := C r.leadingCoeff⁻¹ * (r - C (r.coeff 0))
  let A (r : K[X]) := C r.leadingCoeff * X + C (r.coeff 0)
  have hlc (r : K[X]) (hr : 0 < r.natDegree) : r.leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hr)
  have hN (r : K[X]) (hr : 0 < r.natDegree) :
      (N r).Monic ∧ (N r).natDegree = r.natDegree ∧ (N r).coeff 0 = 0 := by
    have hlead : (r - C (r.coeff 0)).leadingCoeff = r.leadingCoeff :=
      leadingCoeff_sub_of_degree_lt (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp hr))
    refine ⟨monic_C_mul_of_mul_leadingCoeff_eq_one ?_, ?_, ?_⟩
    · rw [hlead, inv_mul_cancel₀ (hlc r hr)]
    · simp only [N, natDegree_C_mul (inv_ne_zero (hlc r hr)), natDegree_sub_C]
    · simp [N]
  have hA (r : K[X]) (hr : 0 < r.natDegree) : (A r).comp (N r) = r := by
    simp only [A, N, add_comp, mul_comp, C_comp, X_comp]
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ (hlc r hr), C_1, one_mul]
    exact sub_add_cancel _ _
  have hq : 0 < q.natDegree := by omega
  have hnorm : N p = N q := by
    apply eq_of_comp_eq_comp_of_monic (f := f.comp (A p)) (g := g.comp (A q))
    · simpa [natDegree_comp, A, natDegree_C_mul (hlc p hp)] using hf
    · exact (hN p hp).1
    · exact (hN q hq).1
    · rw [(hN p hp).2.1, (hN q hq).2.1, hdeg]
    · rwa [(hN p hp).2.1]
    · rw [(hN p hp).2.2, (hN q hq).2.2]
    · simpa only [comp_assoc, hA p hp, hA q hq] using heq
  calc
    q = (A q).comp (N p) := by rw [hnorm, hA q hq]
    _ = _ := by
      simp only [A, N, div_eq_mul_inv, add_comp, mul_comp, C_comp, X_comp, map_sub, map_mul]
      ring

end Field

end Polynomial
