/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.ScaleRoots
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.NumberTheory.WeilPolynomial.Basic
public import TauCeti.NumberTheory.WeilPolynomial.Symmetric
import TauCeti.Algebra.BigOperators.Multiset.DivStable
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.Algebra.Polynomial.Splits

/-!
# Reciprocal roots of Weil and symmetric polynomials

The functional equation `q ^ j * a_j = q ^ g * a_{2g - j}` of a `q`-symmetric polynomial
`P = ∑ a_j T^j` of genus `g` (`TauCeti.IsWeilSymmetric`) says that `T ^ (2 g) * P(q / T)` is
`q ^ g * P(T)`. The operation `P ↦ T ^ (2 g) * P(q / T)` acts on roots by `α ↦ q / α`, so the
roots of a symmetric polynomial come in pairs `α`, `q / α`, counted with multiplicity. For the Weil
polynomial of a curve over `𝔽_q` these are the pairs `α`, `conj α` of Frobenius eigenvalues.

The polynomial `T ^ (2 g) * P(q / T)` is `P.reverse.scaleRoots q`: Mathlib's reversal followed by
rescaling of the roots. This presentation needs `P.coeff 0 ≠ 0`, so that `P.reverse` still has
degree `2 g`; for `0 < q` this holds for every nonzero symmetric `P`. The same identity, evaluated
at `T = x` with `x * y = q` in any commutative ring, is
`TauCeti.IsWeilSymmetric.pow_mul_aeval_eq`.

For a Weil `q`-polynomial, symmetric or not, complex conjugation pairs each root `α` with
`q / α = conj α`. This gives `P(0) * reverse P (T) = P(q T)`, which yields the symmetry of the
Newton slopes in `TauCeti.NumberTheory.WeilPolynomial.NewtonSlopes`.

## Main statements

* `TauCeti.IsWeilPolynomial.C_coeff_zero_mul_reverse`: every Weil `q`-polynomial satisfies
  `P(0) * reverse P (T) = P(q T)`.
* `TauCeti.IsWeilSymmetric.reflect_comp_C_mul_X`: for `P` symmetric of genus `g`,
  `(P(q T)).reflect (2 g) = q ^ g * P(T)`, with no hypothesis on `P.coeff 0`.
* `TauCeti.isWeilSymmetric_iff_scaleRoots_reverse`: if `P.coeff 0 ≠ 0`, then `P` is `q`-symmetric
  of genus `g` exactly when it has degree `2 g` and `P.reverse.scaleRoots q = C (q ^ g) * P`.
* `TauCeti.IsWeilSymmetric.aroots_map_div`: over a field `K` in which `q` is nonzero, the root
  multiset `P.aroots K` of a symmetric polynomial `P` is stable under `α ↦ q / α`.
* `TauCeti.isWeilSymmetric_iff_aroots_map_div`: over an algebraically closed field of
  characteristic zero and for `0 < q`, a polynomial `P` of degree `2 g` is `q`-symmetric of genus
  `g` exactly when `P.coeff 0 = q ^ g * P.leadingCoeff` and `P.aroots K` is stable under
  `α ↦ q / α`. For monic `P` the first condition says that the constant term is `q ^ g`.

## References

* W. C. Waterhouse, *Abelian varieties over finite fields*, Ann. Sci. ÉNS (4) 2 (1969), 521–560,
  Chapter 2, pp. 527–528.
-/

public section

namespace TauCeti

open Polynomial

variable {q g : ℕ} {P : ℤ[X]}

/-- The functional equation of a Weil `q`-polynomial up to the constant term:
`P(0) * reverse P (T) = P(q T)`. It needs no parity or symmetry hypothesis, so it also holds for
`T ^ 2 - q`. -/
theorem IsWeilPolynomial.C_coeff_zero_mul_reverse (hP : IsWeilPolynomial q P) :
    C (P.coeff 0) * P.reverse = P.comp ((q : ℤ[X]) * X) := by
  apply map_injective (Int.castRingHom ℂ) Int.cast_injective
  set f := P.map (Int.castRingHom ℂ) with hf
  have hmonic : f.Monic := hP.monic.map _
  have hsplit : f.Splits := IsAlgClosed.splits f
  have hprod : (f.roots.map (X - C ·)).prod = f :=
    (hsplit.eq_prod_roots_of_monic hmonic).symm
  -- The roots are stable under complex conjugation, and `α * conj α = q`.
  have hconj : f.roots.map (starRingEnd ℂ) = f.roots := by
    rw [← hsplit.roots_map (starRingEnd ℂ), hf, map_map,
      RingHom.ext_int ((starRingEnd ℂ).comp (Int.castRingHom ℂ)) (Int.castRingHom ℂ)]
  have hfac : ∀ α ∈ f.roots, (q : ℂ[X]) * X - C (starRingEnd ℂ α) =
      C (-starRingEnd ℂ α) * (1 - C α * X) := fun α hα => by
    have hnorm : ‖α‖ = Real.sqrt q := hP.norm_eq_of_mem_aroots (by
      rwa [aroots_def, algebraMap_int_eq])
    have hmul : α * starRingEnd ℂ α = q := by
      rw [Complex.mul_conj', hnorm, ← Complex.ofReal_pow, Real.sq_sqrt q.cast_nonneg,
        Complex.ofReal_natCast]
    rw [← map_natCast (C : ℂ →+* ℂ[X]), ← hmul, C_mul, C_neg]
    ring
  have hconst : (f.roots.map fun α => -starRingEnd ℂ α).prod = (P.coeff 0 : ℂ) := by
    have h0 : (f.roots.map fun α => -α).prod = (P.coeff 0 : ℂ) := by
      rw [← eq_intCast (Int.castRingHom ℂ), ← coeff_map, ← hf, coeff_zero_eq_eval_zero]
      conv_rhs => rw [← hprod]
      simp [eval_multiset_prod, Multiset.map_map]
    rw [← map_intCast (starRingEnd ℂ), ← h0, map_multiset_prod, Multiset.map_map]
    simp
  have hrev : f.reverse = (f.roots.map fun α => 1 - C α * X).prod := by
    conv_lhs => rw [← hprod]
    rw [reverse_multiset_prod_of_monic (by simp [monic_X_sub_C]), Multiset.map_map]
    exact congrArg _ (Multiset.map_congr rfl fun α _ => by
      simpa using reverse_X_sub_C_pow α 1)
  have hcomp : f.comp ((q : ℂ[X]) * X) =
      (f.roots.map fun α => (q : ℂ[X]) * X - C (starRingEnd ℂ α)).prod := by
    conv_lhs => rw [← hprod, ← hconj]
    simp [multiset_prod_comp, Multiset.map_map]
  have hleft : (C (P.coeff 0) * P.reverse).map (Int.castRingHom ℂ) =
      C (P.coeff 0 : ℂ) * f.reverse := by
    rw [Polynomial.map_mul, map_C, eq_intCast, hf,
      reverse_map_of_isUnit_leadingCoeff (by simp [hP.monic.leadingCoeff])]
  have hright : (P.comp ((q : ℤ[X]) * X)).map (Int.castRingHom ℂ) =
      f.comp ((q : ℂ[X]) * X) := by
    rw [map_comp, Polynomial.map_mul, Polynomial.map_natCast, map_X]
  rw [hleft, hright, hcomp, Multiset.map_congr rfl hfac, Multiset.prod_map_mul, ← hrev, ← hconst]
  simp only [map_multiset_prod, Multiset.map_map, Function.comp_def]

/-- **The functional equation as a reflection.** For `P` symmetric of genus `g`, the reflection
`(P(q T)).reflect (2 g)` is `q ^ g * P(T)`, that is, `T ^ (2 g) * P(q / T) = q ^ g * P(T)`. Unlike
`P.reverse.scaleRoots q`, this form needs no hypothesis on `P.coeff 0`, and it commutes with
reduction to a field even when the degree drops. -/
theorem IsWeilSymmetric.reflect_comp_C_mul_X (hP : IsWeilSymmetric q g P) :
    (P.comp (C (q : ℤ) * X)).reflect (2 * g) = C ((q : ℤ) ^ g) * P := by
  ext k
  rw [coeff_reflect, comp_C_mul_X_coeff, coeff_C_mul]
  rcases le_or_gt k (2 * g) with hk | hk
  · rw [revAt_le hk, mul_comm, hP.pow_mul_coeff (Nat.sub_le _ _), Nat.sub_sub_self hk]
  · rw [revAt_eq_self_of_lt hk, coeff_eq_zero_of_natDegree_lt (hP.natDegree_eq ▸ hk), zero_mul,
      mul_zero]

/-- **The functional equation as a polynomial identity.** If `P.coeff 0 ≠ 0`, then `P` is
`q`-symmetric of genus `g` exactly when it has degree `2 g` and
`P.reverse.scaleRoots q = C (q ^ g) * P`, that is, `T ^ (2 g) * P(q / T) = q ^ g * P(T)`. -/
theorem isWeilSymmetric_iff_scaleRoots_reverse (h0 : P.coeff 0 ≠ 0) :
    IsWeilSymmetric q g P ↔
      P.natDegree = 2 * g ∧ P.reverse.scaleRoots (q : ℤ) = C ((q : ℤ) ^ g) * P := by
  rw [isWeilSymmetric_iff, scaleRoots_reverse_eq_reflect_comp_C_mul_X _ _ h0]
  refine and_congr_right fun hd ↦ ⟨fun h ↦ ?_, fun h j hj ↦ ?_⟩
  · rw [hd]
    exact (isWeilSymmetric_iff.2 ⟨hd, h⟩).reflect_comp_C_mul_X
  · -- compare the coefficients of `X ^ (2 g - j)`
    have hj' := congrArg (fun p : ℤ[X] ↦ p.coeff (2 * g - j)) h
    simp only [hd, coeff_reflect, comp_C_mul_X_coeff, coeff_C_mul, revAt_le (Nat.sub_le _ _),
      Nat.sub_sub_self hj] at hj'
    rw [mul_comm, hj']

/-- **The roots of a symmetric polynomial come in pairs `α`, `q / α`.** Over a field `K` in which
`q` is nonzero, the root multiset of a `q`-symmetric polynomial `P` in `K` is stable under
`α ↦ q / α`, counted with multiplicity. The image of `P` in `K[X]` may drop degree, or vanish. -/
theorem IsWeilSymmetric.aroots_map_div {K : Type*} [Field K] (hq : (q : K) ≠ 0)
    (hP : IsWeilSymmetric q g P) : (P.aroots K).map ((q : K) / ·) = P.aroots K := by
  classical
  have hidK : ((P.map (algebraMap ℤ K)).comp (C (q : K) * X)).reflect (2 * g) =
      C ((q : K) ^ g) * P.map (algebraMap ℤ K) := by
    simpa [← reflect_map, Polynomial.map_comp] using
      congrArg (map (algebraMap ℤ K)) hP.reflect_comp_C_mul_X
  have hN : ((P.map (algebraMap ℤ K)).comp (C (q : K) * X)).natDegree ≤ 2 * g := by
    rw [natDegree_comp, natDegree_C_mul_X _ hq, mul_one]
    exact natDegree_map_le.trans hP.natDegree_eq.le
  -- the multiplicities of `P` at `a` and at `q / a` agree
  have hmult (a : K) : (P.map (algebraMap ℤ K)).rootMultiplicity ((q : K) / a) =
      (P.map (algebraMap ℤ K)).rootMultiplicity a := by
    rcases eq_or_ne a 0 with rfl | ha
    · rw [div_zero]
    have hcomp := (P.map (algebraMap ℤ K)).rootMultiplicity_comp_C_mul_X_add_C _ 0 a⁻¹ hq.isUnit
    rw [C_0, add_zero, add_zero] at hcomp
    rw [div_eq_mul_inv, ← hcomp, ← rootMultiplicity_reflect_eq_inv _ hN ha, hidK,
      rootMultiplicity_C_mul (pow_ne_zero g hq)]
  rw [Multiset.map_div_eq_self_iff hq]
  simpa only [aroots_def, count_roots] using hmult

/-- **The reciprocal-root criterion for symmetry.** Over an algebraically closed field `K` of
characteristic zero and for `0 < q`, a polynomial `P` of degree `2 g` is `q`-symmetric of genus
`g` exactly when its constant term is `q ^ g` times its leading coefficient and its root multiset
in `K` is stable under `α ↦ q / α`. -/
theorem isWeilSymmetric_iff_aroots_map_div {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    (hq : 0 < q) (hd : P.natDegree = 2 * g) :
    IsWeilSymmetric q g P ↔
      P.coeff 0 = (q : ℤ) ^ g * P.leadingCoeff ∧ (P.aroots K).map ((q : K) / ·) = P.aroots K := by
  classical
  rcases eq_or_ne P 0 with rfl | hP0
  · simp [isWeilSymmetric_iff, ← hd]
  have hqK : (q : K) ≠ 0 := Nat.cast_ne_zero.2 hq.ne'
  refine ⟨fun hP ↦ ⟨hP.coeff_zero_eq, hP.aroots_map_div hqK⟩, fun ⟨hc, hr⟩ ↦ ?_⟩
  have hc0 : P.coeff 0 ≠ 0 := hc ▸ mul_ne_zero (by positivity) (leadingCoeff_ne_zero.2 hP0)
  refine (isWeilSymmetric_iff_scaleRoots_reverse hc0).2 ⟨hd, map_injective (algebraMap ℤ K)
    (RingHom.injective_int _) ?_⟩
  have hinj := RingHom.injective_int (algebraMap ℤ K)
  have hc0K : (P.map (algebraMap ℤ K)).coeff 0 ≠ 0 := by
    rwa [coeff_map, map_ne_zero_iff _ hinj]
  -- reduction to `K` keeps the leading and constant coefficients, so it commutes with reversal and
  -- rescaling; both sides then split over `K`, with the same roots and leading coefficient
  rw [map_scaleRoots_reverse _ _ ((map_ne_zero_iff _ hinj).2 (leadingCoeff_ne_zero.2 hP0))
    ((map_ne_zero_iff _ hinj).2 (trailingCoeff_ne_zero.2 hP0)), map_natCast, Polynomial.map_mul,
    map_C, map_pow, map_natCast]
  refine (IsAlgClosed.splits _).eq_of_roots_eq_of_leadingCoeff_eq (IsAlgClosed.splits _) ?_ ?_
  · ext a
    have hr' := (Multiset.map_div_eq_self_iff hqK).1 hr a
    rw [aroots_def, count_roots, count_roots] at hr'
    rw [count_roots, count_roots, rootMultiplicity_C_mul (pow_ne_zero _ hqK),
      rootMultiplicity_scaleRoots_reverse_of_coeff_zero_ne_zero _ hqK hc0K, hr']
  · rw [leadingCoeff_scaleRoots, reverse_leadingCoeff, trailingCoeff_eq_coeff_zero hc0K,
      leadingCoeff_C_mul_of_isUnit (pow_ne_zero _ hqK).isUnit,
      leadingCoeff_map_of_injective hinj, coeff_map, hc, map_mul, map_pow, map_natCast]

end TauCeti
