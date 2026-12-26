/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.WeilPolynomial.Power
public import Mathlib.Basic.Real.Basic
import TauCeti.Analysis.Complex.Polynomial.LowerHalfPlane
import TauCeti.NumberTheory.WeilPolynomial.RealWeil

/-!
# The quadratic factorization of a symmetric Weil polynomial

Let `P` be a Weil `q`-polynomial which is `q`-symmetric of genus `g`. Its real Weil polynomial `h`
is monic of degree `g`, and all its roots `x₁, …, x_g` are real numbers in `[-2 √q, 2 √q]`. Over
`ℝ`, `P = ∏ (X ^ 2 - xᵢ X + q)`: the two roots of the `i`-th factor are a pair `α`, `q / α` of
roots of `P` with sum `xᵢ`. Therefore the `r`-th power sum of the roots of `P` is `∑ D_r(xᵢ)`, where
`D_r` is the Dickson polynomial `dickson 1 q r`, with `D_1 = X` and `D_2 = X ^ 2 - 2 q`.

This turns statements about the power sums of `P`, and so about the virtual curve counts, into
statements about `g` real numbers which are the roots of an integer polynomial.

## Main results

* `TauCeti.IsWeilPolynomial.eq_weilLift_realWeilPolynomial`: `P` is the Weil lift of its real Weil
  polynomial, for every `q`, including `q = 0`.
* `TauCeti.IsWeilPolynomial.splits_realWeilPolynomial`,
  `TauCeti.IsWeilPolynomial.abs_le_of_mem_aroots_realWeilPolynomial`: the real Weil polynomial
  splits over `ℝ`, with roots of absolute value at most `2 √q`.
* `TauCeti.IsWeilPolynomial.map_eq_prod_quadratic`: the factorization of `P` over `ℝ`.
* `TauCeti.weilPowerSum_X_sq_sub_C_mul_X_add_C`: the power sums of `X ^ 2 - x X + q` are the
  Dickson values `D_r(x)`, over any commutative ring.
* `TauCeti.IsWeilPolynomial.weilPowerSum_eq_sum_dickson`: the power sums of `P` in terms of the
  roots of its real Weil polynomial.

## References

* W. C. Waterhouse, *Abelian varieties over finite fields*, Ann. Sci. École Norm. Sup. (4) 2
  (1969), 521–560, Chapter 2, pp. 527–528.
-/

public section

namespace TauCeti

open Polynomial

section Quadratic

variable {R : Type*} [CommRing R]

/-- The polynomial `X ^ 2 - x X + q` is monic. -/
theorem monic_X_sq_sub_C_mul_X_add_C (x q : R) : (X ^ 2 - C x * X + C q : R[X]).Monic := by
  monicity!

/-- **The power sums of a quadratic polynomial are Dickson values**: the `r`-th power sum of the
roots of `X ^ 2 - x X + q` is `(dickson 1 q r).eval x`. -/
@[simp]
theorem weilPowerSum_X_sq_sub_C_mul_X_add_C (x q : R) (r : ℕ) :
    weilPowerSum (monic_X_sq_sub_C_mul_X_add_C x q) r = (dickson 1 q r).eval x := by
  nontriviality R
  have hdeg : (X ^ 2 - C x * X + C q : R[X]).natDegree = 2 := by compute_degree!
  induction r using Nat.twoStepInduction with
  | zero => rw [weilPowerSum_zero, hdeg]; norm_num
  | one =>
    rw [weilPowerSum_one, nextCoeff_of_natDegree_pos (by omega), hdeg]
    simp [coeff_C]
  | more r ih₀ ih₁ =>
    have hroot : AdjoinRoot.root (X ^ 2 - C x * X + C q) ^ 2 =
        x • AdjoinRoot.root (X ^ 2 - C x * X + C q) - q • 1 := by
      have h := AdjoinRoot.eval₂_root (X ^ 2 - C x * X + C q)
      simp only [eval₂_add, eval₂_sub, eval₂_mul, eval₂_X_pow, eval₂_C, eval₂_X] at h
      rw [Algebra.smul_def, Algebra.smul_def, AdjoinRoot.algebraMap_eq]
      linear_combination h
    rw [dickson_add_two, eval_sub, eval_mul, eval_mul, eval_X, eval_C, ← ih₀, ← ih₁,
      weilPowerSum_eq_trace, weilPowerSum_eq_trace, weilPowerSum_eq_trace, pow_add, hroot,
      mul_sub, mul_smul_comm, mul_smul_comm, mul_one, ← pow_succ, map_sub, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul]

end Quadratic

/-- The real Weil polynomial of `X ^ (2 g)` at `q = 0` is `X ^ g`. -/
@[simp]
theorem realWeilPolynomial_zero_X_pow (g : ℕ) : realWeilPolynomial 0 g (X ^ (2 * g)) = X ^ g := by
  rcases g.eq_zero_or_pos with rfl | hg
  · simp [realWeilPolynomial_def]
  rw [realWeilPolynomial_def, Finset.sum_eq_single_of_mem g (Finset.mem_Icc.2 ⟨hg, le_rfl⟩)]
  · simp [coeff_X_pow, show g ≠ 2 * g by omega, ← two_mul, dickson_zero_right 1 hg.ne']
  · intro i _ hi
    simp [coeff_X_pow, show g + i ≠ 2 * g by omega]

variable {q g : ℕ} {P : ℤ[X]}

/-- **A symmetric Weil polynomial is the Weil lift of its real Weil polynomial.** For `0 < q` this
holds without the Weil condition (`TauCeti.realWeilPolynomial_spec`). -/
theorem IsWeilPolynomial.eq_weilLift_realWeilPolynomial (hP : IsWeilPolynomial q P)
    (hs : IsWeilSymmetric q g P) : P = weilLift (q : ℤ) g (realWeilPolynomial q g P) := by
  rcases q.eq_zero_or_pos with rfl | hq
  · obtain ⟨n, rfl⟩ := isWeilPolynomial_zero_iff_exists_eq_X_pow.1 hP
    obtain rfl : n = 2 * g := by simpa using hs.natDegree_eq
    rw [realWeilPolynomial_zero_X_pow, weilLift_def,
      Finset.sum_eq_single_of_mem g (Finset.self_mem_range_succ g)
        fun i _ hi ↦ by simp [coeff_X_pow, hi]]
    simp [pow_mul]
  · exact realWeilPolynomial_spec hq hs

/-- The real Weil polynomial of a symmetric Weil polynomial is monic. -/
theorem IsWeilPolynomial.monic_realWeilPolynomial (hP : IsWeilPolynomial q P)
    (hs : IsWeilSymmetric q g P) : (realWeilPolynomial q g P).Monic :=
  TauCeti.monic_realWeilPolynomial (hs.natDegree_eq ▸ hP.monic.coeff_natDegree)

/-- The real Weil polynomial of a symmetric Weil polynomial of genus `g` has degree `g`. -/
theorem IsWeilPolynomial.natDegree_realWeilPolynomial (hP : IsWeilPolynomial q P)
    (hs : IsWeilSymmetric q g P) : (realWeilPolynomial q g P).natDegree = g :=
  TauCeti.natDegree_realWeilPolynomial
    (by rw [← hs.natDegree_eq, hP.monic.coeff_natDegree]; exact one_ne_zero)

/-- Every complex root of the real Weil polynomial of a symmetric Weil polynomial is a real number
in `[-2 √q, 2 √q]`. Unlike `TauCeti.isWeilPolynomial_iff_realWeilPolynomial`, this includes the case
`q = 0`. -/
theorem IsWeilPolynomial.im_eq_zero_and_abs_re_le_of_mem_aroots_realWeilPolynomial
    (hP : IsWeilPolynomial q P) (hs : IsWeilSymmetric q g P) {z : ℂ}
    (hz : z ∈ (realWeilPolynomial q g P).aroots ℂ) : z.im = 0 ∧ |z.re| ≤ 2 * √q := by
  rcases q.eq_zero_or_pos with rfl | hq
  · obtain ⟨n, rfl⟩ := isWeilPolynomial_zero_iff_exists_eq_X_pow.1 hP
    obtain rfl : n = 2 * g := by simpa using hs.natDegree_eq
    obtain rfl : z = 0 := by
      rw [realWeilPolynomial_zero_X_pow] at hz
      exact eq_zero_of_pow_eq_zero (by simpa using (mem_aroots.1 hz).2)
    simp
  · exact (isWeilPolynomial_iff_realWeilPolynomial hq hs hP.monic).1 hP z hz

/-- **The real Weil polynomial of a symmetric Weil polynomial splits over `ℝ`.** -/
theorem IsWeilPolynomial.splits_realWeilPolynomial (hP : IsWeilPolynomial q P)
    (hs : IsWeilSymmetric q g P) :
    ((realWeilPolynomial q g P).map (algebraMap ℤ ℝ)).Splits := by
  refine splits_of_aeval_ne_zero_of_im_pos fun z hz h0 ↦ hz.ne' ?_
  rw [aeval_map_algebraMap] at h0
  exact (hP.im_eq_zero_and_abs_re_le_of_mem_aroots_realWeilPolynomial hs
    (mem_aroots.2 ⟨(hP.monic_realWeilPolynomial hs).ne_zero, h0⟩)).1

/-- The real Weil polynomial of a symmetric Weil polynomial of genus `g` has `g` real roots, counted
with multiplicity. -/
theorem IsWeilPolynomial.card_aroots_realWeilPolynomial (hP : IsWeilPolynomial q P)
    (hs : IsWeilSymmetric q g P) : ((realWeilPolynomial q g P).aroots ℝ).card = g := by
  rw [aroots_def, ← (hP.splits_realWeilPolynomial hs).natDegree_eq_card_roots,
    (hP.monic_realWeilPolynomial hs).natDegree_map, hP.natDegree_realWeilPolynomial hs]

/-- The real roots of the real Weil polynomial of a symmetric Weil polynomial have absolute value at
most `2 √q`. -/
theorem IsWeilPolynomial.abs_le_of_mem_aroots_realWeilPolynomial (hP : IsWeilPolynomial q P)
    (hs : IsWeilSymmetric q g P) {x : ℝ} (hx : x ∈ (realWeilPolynomial q g P).aroots ℝ) :
    |x| ≤ 2 * √q := by
  obtain ⟨h0, hx⟩ := mem_aroots.1 hx
  simpa using (hP.im_eq_zero_and_abs_re_le_of_mem_aroots_realWeilPolynomial hs (z := x)
    (mem_aroots.2 ⟨h0, by rw [← Complex.coe_algebraMap, aeval_algebraMap_apply, hx,
      map_zero]⟩)).2

/-- **The quadratic factorization of a symmetric Weil polynomial.** Over `ℝ`, a `q`-symmetric Weil
`q`-polynomial of genus `g` is the product of the `g` polynomials `X ^ 2 - x X + q`, where `x` runs
over the roots of its real Weil polynomial with multiplicity. -/
theorem IsWeilPolynomial.map_eq_prod_quadratic (hP : IsWeilPolynomial q P)
    (hs : IsWeilSymmetric q g P) :
    P.map (algebraMap ℤ ℝ) = (((realWeilPolynomial q g P).aroots ℝ).map fun x ↦
      X ^ 2 - C x * X + C (q : ℝ)).prod := by
  have hsp := hP.splits_realWeilPolynomial hs
  have hm := (hP.monic_realWeilPolynomial hs).map (algebraMap ℤ ℝ)
  have h := weilLift_prod_X_sub_C (q : ℝ) ((realWeilPolynomial q g P).aroots ℝ)
  rw [hP.card_aroots_realWeilPolynomial hs, aroots_def, ← hsp.eq_prod_roots_of_monic hm] at h
  rw [aroots_def, ← h]
  conv_lhs => rw [hP.eq_weilLift_realWeilPolynomial hs, map_weilLift, map_natCast]

/-- **The power sums of a symmetric Weil polynomial.** The `r`-th power sum of the roots of `P` is
the sum of the Dickson values `D_r(x)`, where `D_r = dickson 1 q r` and `x` runs over the roots of
the real Weil polynomial with multiplicity. -/
theorem IsWeilPolynomial.weilPowerSum_eq_sum_dickson (hP : IsWeilPolynomial q P)
    (hs : IsWeilSymmetric q g P) (r : ℕ) :
    ((weilPowerSum hP.monic r : ℤ) : ℝ) =
      (((realWeilPolynomial q g P).aroots ℝ).map fun x ↦ (dickson 1 (q : ℝ) r).eval x).sum := by
  rw [← eq_intCast (algebraMap ℤ ℝ), map_weilPowerSum]
  simp only [hP.map_eq_prod_quadratic hs]
  rw [weilPowerSum_multiset_prod _ fun x ↦ monic_X_sq_sub_C_mul_X_add_C x (q : ℝ)]
  simp only [weilPowerSum_X_sq_sub_C_mul_X_add_C]

/-- The next-to-leading coefficient of the real Weil polynomial is that of `P`: the sum of the roots
of `P` is the sum of the roots of its real Weil polynomial. -/
theorem IsWeilPolynomial.nextCoeff_realWeilPolynomial (hP : IsWeilPolynomial q P)
    (hs : IsWeilSymmetric q g P) : (realWeilPolynomial q g P).nextCoeff = P.nextCoeff := by
  have h := hP.weilPowerSum_eq_sum_dickson hs 1
  have h' := (hP.splits_realWeilPolynomial hs).nextCoeff_eq_neg_sum_roots_of_monic
    ((hP.monic_realWeilPolynomial hs).map _)
  rw [nextCoeff_map (algebraMap ℤ ℝ).injective_int, eq_intCast] at h'
  simp only [dickson_one, eval_X, Multiset.map_id', aroots_def, weilPowerSum_one] at h
  have : ((realWeilPolynomial q g P).nextCoeff : ℝ) = P.nextCoeff := by
    push_cast at h
    linarith
  exact_mod_cast this

end TauCeti
