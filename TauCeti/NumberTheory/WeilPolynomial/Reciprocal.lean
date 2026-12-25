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

* `Polynomial.Splits.C_coeff_zero_mul_reverse_of_roots_map_div`: a split polynomial with nonzero
  constant term and roots stable under `α ↦ q / α` satisfies
  `f(0) * reverse f (T) = lc(f) * f(q T)`.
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

namespace Polynomial

/-- **The functional equation of a split polynomial.** Let `f` split over a field, let `f(0) ≠ 0`
and let the roots of `f` be stable under `α ↦ q / α`. Then `f(0) * reverse f (T) = lc(f) * f(q T)`,
where `lc(f)` is the leading coefficient. -/
theorem Splits.C_coeff_zero_mul_reverse_of_roots_map_div {K : Type*} [Field K] {f : K[X]}
    (hf : f.Splits) {q : K} (h0 : f.coeff 0 ≠ 0) (h : f.roots.map (q / ·) = f.roots) :
    C (f.coeff 0) * f.reverse = C f.leadingCoeff * f.comp (C q * X) := by
  have hrev : f.reverse = C f.leadingCoeff * (f.roots.map fun α => 1 - C α * X).prod := by
    conv_lhs => rw [hf.eq_prod_roots]
    rw [reverse_mul_of_domain, reverse_C,
      reverse_multiset_prod_of_monic (by simp [monic_X_sub_C]), Multiset.map_map]
    exact congrArg _ (congrArg _ (Multiset.map_congr rfl fun α _ => by
      simpa using reverse_X_sub_C_pow α 1))
  rw [hrev]
  rcases eq_or_ne q 0 with rfl | -
  · -- a polynomial with `f(0) ≠ 0` and roots stable under `α ↦ 0` has no root
    have hroots : f.roots = 0 := by
      refine Multiset.eq_zero_of_forall_notMem fun α hα => h0 ?_
      have hα0 := hα
      rw [← h] at hα0
      obtain ⟨β, -, hβ⟩ := Multiset.mem_map.1 hα0
      rw [zero_div] at hβ
      subst hβ
      rw [coeff_zero_eq_eval_zero]
      exact (mem_roots'.1 hα).2
    rw [hroots, Multiset.map_zero, Multiset.prod_zero, mul_one, C_0, zero_mul, comp_zero,
      mul_comm, coeff_zero_eq_eval_zero]
  have hfac := hf.eq_C_mul_prod_roots_of_coeff_zero_ne_zero h0
  have hcomp : f.comp (C q * X) =
      C (f.coeff 0) * (f.roots.map fun α => 1 - C α * X).prod := by
    conv_lhs => arg 1; rw [hfac]
    conv_rhs => rw [← h]
    rw [mul_comp, C_comp, multiset_prod_comp, Multiset.map_map, Multiset.map_map]
    refine congrArg _ (congrArg _ (Multiset.map_congr rfl fun α _ => ?_))
    simp only [Function.comp_apply, sub_comp, one_comp, mul_comp, C_comp, X_comp]
    rw [div_eq_inv_mul, C_mul, mul_assoc]
  rw [hcomp]
  ring

end Polynomial

namespace TauCeti

open Polynomial

variable {q g : ℕ} {P : ℤ[X]}

/-- **The functional equation from the stability of the roots.** Let `P` split over a field `K` of
characteristic zero. If `P(0) ≠ 0` and the roots of `P` in `K` are stable under `α ↦ q / α`,
then `P(0) * reverse P (T) = lc(P) * P(q T)`, where `lc(P)` is the leading coefficient. -/
theorem C_coeff_zero_mul_reverse_of_aroots_map_div {K : Type*} [Field K] [CharZero K]
    (hs : (P.map (algebraMap ℤ K)).Splits) (hP0 : P.coeff 0 ≠ 0)
    (hP : (P.aroots K).map ((q : K) / ·) = P.aroots K) :
    C (P.coeff 0) * P.reverse = C P.leadingCoeff * P.comp ((q : ℤ[X]) * X) := by
  have hne : P ≠ 0 := by
    rintro rfl
    simp at hP0
  have hinj := RingHom.injective_int (algebraMap ℤ K)
  apply map_injective (algebraMap ℤ K) hinj
  have h := hs.C_coeff_zero_mul_reverse_of_roots_map_div (q := (q : K))
    (by rwa [coeff_map, map_ne_zero_iff _ hinj]) (by simpa only [aroots_def] using hP)
  rw [coeff_map, leadingCoeff_map_of_injective hinj, reverse_map_of_leadingCoeff_ne_zero _
    ((map_ne_zero_iff _ hinj).2 (leadingCoeff_ne_zero.2 hne))] at h
  simpa only [Polynomial.map_mul, map_C, map_comp, Polynomial.map_natCast, map_X, map_natCast]
    using h

/-- The functional equation of a Weil `q`-polynomial up to the constant term:
`P(0) * reverse P (T) = P(q T)`. It needs no parity or symmetry hypothesis, so it also holds for
`T ^ 2 - q`. -/
theorem IsWeilPolynomial.C_coeff_zero_mul_reverse (hP : IsWeilPolynomial q P) :
    C (P.coeff 0) * P.reverse = P.comp ((q : ℤ[X]) * X) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · obtain ⟨n, rfl⟩ := isWeilPolynomial_zero_iff_exists_eq_X_pow.1 hP
    rcases n with - | n <;> simp [coeff_X_pow]
  rw [C_coeff_zero_mul_reverse_of_aroots_map_div (IsAlgClosed.splits _)
    (hP.coeff_zero_ne_zero hq.ne') hP.aroots_map_div, hP.monic.leadingCoeff, C_1, one_mul]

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
