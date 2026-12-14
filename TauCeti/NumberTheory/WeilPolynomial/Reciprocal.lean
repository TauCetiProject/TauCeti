/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.ScaleRoots
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.NumberTheory.WeilPolynomial.Symmetric
import TauCeti.Algebra.BigOperators.Multiset.DivStable
import TauCeti.Algebra.Polynomial.Reverse

/-!
# Reciprocal roots of symmetric Weil polynomials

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

## Main statements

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
  rw [isWeilSymmetric_iff]
  refine and_congr_right fun hd ↦ ?_
  -- the coefficient of `X ^ k` in `P.reverse.scaleRoots q` is `P.coeff (2 g - k) * q ^ (2 g - k)`
  have hcoeff (k : ℕ) : (P.reverse.scaleRoots (q : ℤ)).coeff k =
      P.coeff (revAt (2 * g) k) * (q : ℤ) ^ (2 * g - k) := by
    rw [coeff_scaleRoots, coeff_reverse, reverse_natDegree,
      natTrailingDegree_eq_zero.2 (.inr h0), Nat.sub_zero, hd]
  constructor
  · intro h
    -- in degree `2 g`, `P.reverse.scaleRoots q` is the reflection of `P(q T)`
    rw [← IsWeilSymmetric.reflect_comp_C_mul_X (isWeilSymmetric_iff.2 ⟨hd, h⟩)]
    ext k
    rw [hcoeff, coeff_reflect, comp_C_mul_X_coeff]
    rcases le_or_gt k (2 * g) with hk | hk
    · rw [revAt_le hk, mul_comm]
    · rw [revAt_eq_self_of_lt hk, coeff_eq_zero_of_natDegree_lt (hd ▸ hk), zero_mul, zero_mul]
  · intro h j hj
    have hj' := congrArg (fun p : ℤ[X] ↦ p.coeff (2 * g - j)) h
    simp only [hcoeff, coeff_C_mul, revAt_le (Nat.sub_le _ _), Nat.sub_sub_self hj] at hj'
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
  -- reduction to `K` keeps the degree and constant term, so it commutes with reversal and rescaling
  have hR : (P.reverse.scaleRoots (q : ℤ)).map (algebraMap ℤ K) =
      (P.map (algebraMap ℤ K)).reverse.scaleRoots (q : K) := by
    have hlc : algebraMap ℤ K P.leadingCoeff ≠ 0 := by
      simpa using leadingCoeff_ne_zero.2 hP0
    have hlc' : algebraMap ℤ K P.reverse.leadingCoeff ≠ 0 := by
      simpa [reverse_leadingCoeff, trailingCoeff_eq_coeff_zero hc0] using hc0
    rw [map_scaleRoots _ _ _ hlc', ← reverse_map_of_leadingCoeff_ne_zero _ hlc, map_natCast]
  -- over `K`, both sides split, with leading coefficient `q ^ g * lc P` and the same roots
  set R := (P.reverse.scaleRoots (q : ℤ)).map (algebraMap ℤ K)
  have hr' (a : K) : (P.map (algebraMap ℤ K)).rootMultiplicity ((q : K) / a) =
      (P.map (algebraMap ℤ K)).rootMultiplicity a := by
    simpa only [aroots_def, count_roots] using (Multiset.map_div_eq_self_iff hqK).1 hr a
  have hroots : R.roots = (C ((q : K) ^ g) * P.map (algebraMap ℤ K)).roots := by
    ext a
    rw [count_roots, count_roots, rootMultiplicity_C_mul (pow_ne_zero _ hqK), hR,
      rootMultiplicity_scaleRoots_reverse_of_coeff_zero_ne_zero _ hqK (by simpa using hc0), hr']
  have hlcR : R.leadingCoeff = (C ((q : K) ^ g) * P.map (algebraMap ℤ K)).leadingCoeff := by
    rw [leadingCoeff_C_mul_of_isUnit (pow_ne_zero _ hqK).isUnit]
    simp [R, leadingCoeff_map_of_injective (Int.castRingHom K).injective_int, reverse_leadingCoeff,
      trailingCoeff_eq_coeff_zero hc0, hc]
  have hmap : (C ((q : ℤ) ^ g) * P).map (algebraMap ℤ K) =
      C ((q : K) ^ g) * P.map (algebraMap ℤ K) := by
    simp
  rw [hmap,
    ← C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := R)),
    ← C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree
      (p := C ((q : K) ^ g) * P.map (algebraMap ℤ K))), hroots, hlcR]

end TauCeti
