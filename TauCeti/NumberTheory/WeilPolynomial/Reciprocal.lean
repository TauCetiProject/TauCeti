/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.ScaleRoots
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.NumberTheory.WeilPolynomial.Symmetric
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

* `TauCeti.isWeilSymmetric_iff_scaleRoots_reverse`: if `P.coeff 0 ≠ 0`, then `P` is `q`-symmetric
  of genus `g` exactly when it has degree `2 g` and `P.reverse.scaleRoots q = C (q ^ g) * P`.
* `TauCeti.IsWeilSymmetric.aroots_map_div`: over a field `K` in which `q` and the leading
  coefficient of `P` are nonzero, the root multiset `P.aroots K` of a symmetric polynomial `P` is
  stable under `α ↦ q / α`.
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
    ext k
    rw [hcoeff, coeff_C_mul]
    rcases le_or_gt k (2 * g) with hk | hk
    · rw [revAt_le hk, mul_comm, h _ (Nat.sub_le _ _), Nat.sub_sub_self hk]
    · rw [revAt_eq_self_of_lt hk, coeff_eq_zero_of_natDegree_lt (hd ▸ hk), zero_mul, mul_zero]
  · intro h j hj
    have hj' := congrArg (fun p : ℤ[X] ↦ p.coeff (2 * g - j)) h
    simp only [hcoeff, coeff_C_mul, revAt_le (Nat.sub_le _ _), Nat.sub_sub_self hj] at hj'
    rw [mul_comm, hj']

/-- Over a field `K` in which `q`, the leading coefficient and the constant term of `P` are
nonzero, the image of `P.reverse.scaleRoots q` in `K[X]` has multiplicity at `a` equal to the
multiplicity of `P` at `q / a`, for every `a ∈ K`. -/
private theorem rootMultiplicity_map_scaleRoots_reverse {K : Type*} [Field K] (hq : (q : K) ≠ 0)
    (hlc : (P.leadingCoeff : K) ≠ 0) (h0 : (P.coeff 0 : K) ≠ 0) (a : K) :
    ((P.reverse.scaleRoots (q : ℤ)).map (algebraMap ℤ K)).rootMultiplicity a =
      (P.map (algebraMap ℤ K)).rootMultiplicity ((q : K) / a) := by
  have hP0 : P.coeff 0 ≠ 0 := fun h ↦ h0 (by rw [h, Int.cast_zero])
  rw [map_scaleRoots _ _ _ (by rwa [reverse_leadingCoeff, trailingCoeff_eq_coeff_zero hP0,
      algebraMap_int_eq, eq_intCast]),
    ← reverse_map_of_leadingCoeff_ne_zero _ (by rwa [algebraMap_int_eq, eq_intCast]), map_natCast]
  rcases eq_or_ne a 0 with rfl | ha
  · -- neither polynomial vanishes at `0`: their values there are `lc P * q ^ n` and `P(0)`
    have hp0 : P.map (algebraMap ℤ K) ≠ 0 := fun h ↦ hlc <| by
      rw [leadingCoeff, ← eq_intCast (algebraMap ℤ K), ← coeff_map, h, coeff_zero]
    rw [div_zero, rootMultiplicity_eq_zero, rootMultiplicity_eq_zero]
    · simpa [IsRoot, ← coeff_zero_eq_eval_zero, coeff_map] using h0
    · rw [IsRoot, ← coeff_zero_eq_eval_zero, coeff_scaleRoots, coeff_zero_reverse]
      exact mul_ne_zero (leadingCoeff_ne_zero.2 hp0) (pow_ne_zero _ hq)
  · exact rootMultiplicity_scaleRoots_reverse _ hq ha

/-- **The roots of a symmetric polynomial come in pairs `α`, `q / α`.** Over a field `K` in which
`q` and the leading coefficient of a `q`-symmetric polynomial `P` are nonzero, the root multiset
of `P` in `K` is stable under `α ↦ q / α`, counted with multiplicity. -/
theorem IsWeilSymmetric.aroots_map_div {K : Type*} [Field K] (hq : (q : K) ≠ 0)
    (hP : IsWeilSymmetric q g P) (hlc : (P.leadingCoeff : K) ≠ 0) :
    (P.aroots K).map ((q : K) / ·) = P.aroots K := by
  classical
  have h0 : (P.coeff 0 : K) ≠ 0 := by
    rw [hP.coeff_zero_eq, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    exact mul_ne_zero (pow_ne_zero _ hq) hlc
  have hid := ((isWeilSymmetric_iff_scaleRoots_reverse
    fun h ↦ h0 (by rw [h, Int.cast_zero])).1 hP).2
  -- the multiplicities of `P` at `a` and at `q / a` agree
  have hmult (a : K) : (P.map (algebraMap ℤ K)).rootMultiplicity ((q : K) / a) =
      (P.map (algebraMap ℤ K)).rootMultiplicity a := by
    rw [← rootMultiplicity_map_scaleRoots_reverse hq hlc h0, hid, Polynomial.map_mul, map_C,
      rootMultiplicity_C_mul (by simpa using pow_ne_zero g hq)]
  ext a
  rw [aroots_def, ← div_div_cancel₀ hq (b := a),
    Multiset.count_map_eq_count' _ _ (Function.Involutive.injective fun b ↦ div_div_cancel₀ hq),
    count_roots, count_roots, hmult, div_div_cancel₀ hq]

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
  have hlc : (P.leadingCoeff : K) ≠ 0 := Int.cast_ne_zero.2 (leadingCoeff_ne_zero.2 hP0)
  refine ⟨fun hP ↦ ⟨hP.coeff_zero_eq, hP.aroots_map_div hqK hlc⟩, fun ⟨hc, hr⟩ ↦ ?_⟩
  have hc0 : P.coeff 0 ≠ 0 := by
    rw [hc]
    exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 hq.ne')) (leadingCoeff_ne_zero.2 hP0)
  refine (isWeilSymmetric_iff_scaleRoots_reverse hc0).2 ⟨hd, map_injective (algebraMap ℤ K)
    (RingHom.injective_int _) ?_⟩
  -- over `K`, both sides split, with leading coefficient `q ^ g * lc P` and the same roots
  set R := (P.reverse.scaleRoots (q : ℤ)).map (algebraMap ℤ K)
  have hroots : R.roots = (C ((q : K) ^ g) * P.map (algebraMap ℤ K)).roots := by
    ext a
    rw [count_roots, count_roots, rootMultiplicity_C_mul (pow_ne_zero _ hqK),
      rootMultiplicity_map_scaleRoots_reverse hqK hlc (Int.cast_ne_zero.2 hc0), ← count_roots,
      ← count_roots, ← aroots_def, ← Multiset.count_map_eq_count' ((q : K) / ·) (P.aroots K)
        (Function.Involutive.injective fun b ↦ div_div_cancel₀ hqK) ((q : K) / a), hr]
    simp only [div_div_cancel₀ hqK]
  have hlcR : R.leadingCoeff = (C ((q : K) ^ g) * P.map (algebraMap ℤ K)).leadingCoeff := by
    rw [leadingCoeff_map_of_injective (RingHom.injective_int _), leadingCoeff_scaleRoots,
      reverse_leadingCoeff, trailingCoeff_eq_coeff_zero hc0, leadingCoeff_C_mul_of_isUnit
      (pow_ne_zero _ hqK).isUnit, leadingCoeff_map_of_injective (RingHom.injective_int _), hc]
    simp
  rw [Polynomial.map_mul, map_C, map_pow, map_natCast,
    ← C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := R)),
    ← C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree
      (p := C ((q : K) ^ g) * P.map (algebraMap ℤ K))), hroots, hlcR]

end TauCeti
