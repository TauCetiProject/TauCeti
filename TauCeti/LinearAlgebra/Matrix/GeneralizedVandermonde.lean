/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.RuleOfSigns
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Generalized Vandermonde matrices at positive points

Over a linearly ordered field, the generalized Vandermonde matrix `(xᵢ ^ aⱼ)` with distinct
exponents `aⱼ` and distinct positive points `xᵢ` is nonsingular: the monomials `x ^ aⱼ` form a
Chebyshev system on the positive half-line. The points must be positive: for the exponents `0, 2`
and the points `1, -1` the matrix is singular.

The proof is Descartes' rule of signs. A nonzero polynomial has fewer sign variations than
monomials, hence fewer positive roots than monomials.

## Main statements

* `Polynomial.countP_roots_pos_lt_card_support`: a nonzero polynomial has fewer positive roots,
  counted with multiplicity, than monomials.
* `Matrix.det_of_pow_ne_zero`: the generalized Vandermonde determinant does not vanish.
* `Matrix.existsUnique_forall_sum_mul_pow_eq`: the weights `w` on the points are determined by the
  moments `∑ᵢ wᵢ xᵢ ^ aⱼ`, which can be prescribed.

## References

* S. Karlin, W. J. Studden, *Tchebycheff Systems: With Applications in Analysis and Statistics*,
  Interscience, 1966.
-/

public section

namespace Polynomial

/-- A nonzero polynomial has fewer sign variations than monomials. -/
theorem signVariations_lt_card_support {R : Type*} [Semiring R] [LinearOrder R] {p : R[X]}
    (hp : p ≠ 0) : p.signVariations < p.support.card := by
  induction h : p.support.card generalizing p with
  | zero => exact absurd (card_support_eq_zero.1 h) hp
  | succ n ih =>
    rcases eq_or_ne p.eraseLead 0 with h0 | h0
    · have := p.signVariations_le_eraseLead_succ
      rw [← p.eraseLead_add_monomial_natDegree_leadingCoeff, h0, zero_add]
      simp
    · have hcard := card_support_eraseLead' h
      exact p.signVariations_le_eraseLead_succ.trans_lt (Nat.succ_lt_succ (ih h0 hcard))

/-- A nonzero polynomial over a linearly ordered domain has fewer positive roots, counted with
multiplicity, than monomials. -/
theorem countP_roots_pos_lt_card_support {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {p : R[X]} (hp : p ≠ 0) :
    p.roots.countP (0 < ·) < p.support.card :=
  p.roots_countP_pos_le_signVariations.trans_lt (signVariations_lt_card_support hp)

end Polynomial

namespace Matrix

open Polynomial

variable {ι R : Type*} [Fintype ι] [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  {x : ι → R} {a : ι → ℕ}

/-- A combination `∑ⱼ cⱼ x ^ aⱼ` of `n` monomials with distinct exponents that vanishes at `n`
distinct positive points is zero. -/
theorem eq_zero_of_forall_sum_mul_pow_eq_zero (hx : ∀ i, 0 < x i) (hxi : Function.Injective x)
    (ha : Function.Injective a) {c : ι → R} (h : ∀ i, ∑ j, c j * x i ^ a j = 0) : c = 0 := by
  classical
  let p : R[X] := ∑ j, monomial (a j) (c j)
  have hp (k : ℕ) : p.coeff k = ∑ j, if k = a j then c j else 0 := by
    simp only [p, finsetSum_coeff, coeff_monomial, Finsupp.single_apply]
  have hcoeff (j : ι) : p.coeff (a j) = c j := by
    simp [hp, ha.eq_iff]
  have hroot (i : ι) : p.eval (x i) = 0 := by simpa [p, eval_finsetSum] using h i
  suffices hp0 : p = 0 by
    ext j
    rw [← hcoeff, hp0, coeff_zero, Pi.zero_apply]
  by_contra hp0
  -- `p` has at most `n` monomials and at least `n` positive roots.
  have hsupp : p.support.card ≤ Fintype.card ι := by
    refine (Finset.card_le_card (t := Finset.univ.image a) fun k hk ↦ ?_).trans
      Finset.card_image_le
    by_contra hk'
    refine mem_support_iff.1 hk ?_
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hk'
    simp [hp, fun j ↦ Ne.symm (hk' j)]
  have hroots : Fintype.card ι ≤ p.roots.countP (0 < ·) := by
    rw [← Finset.card_univ, ← Finset.card_image_of_injective _ hxi, Multiset.countP_eq_card_filter]
    refine Multiset.card_le_card (Finset.val_le_iff_val_subset.2 fun y hy ↦ ?_)
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
    exact Multiset.mem_filter.2 ⟨(mem_roots hp0).2 (hroot i), hx i⟩
  exact (countP_roots_pos_lt_card_support hp0).not_ge (hsupp.trans hroots)

/-- **Generalized Vandermonde determinant.** For distinct positive points `xᵢ` and distinct
exponents `aⱼ` in a linearly ordered commutative ring, the determinant of `(xᵢ ^ aⱼ)` is not
zero. -/
theorem det_of_pow_ne_zero [DecidableEq ι] (hx : ∀ i, 0 < x i) (hxi : Function.Injective x)
    (ha : Function.Injective a) : (of fun i j ↦ x i ^ a j).det ≠ 0 := by
  intro hdet
  obtain ⟨c, hc, h⟩ := exists_mulVec_eq_zero_iff.2 hdet
  refine hc (eq_zero_of_forall_sum_mul_pow_eq_zero hx hxi ha fun i ↦ ?_)
  simpa [mulVec, dotProduct, mul_comm] using congrFun h i

/-- **Weights with prescribed moments.** For distinct positive points `xᵢ` and as many distinct
exponents `aⱼ` in a linearly ordered field, there are unique weights `wᵢ` with
`∑ᵢ wᵢ xᵢ ^ aⱼ = bⱼ` for every `j`. -/
theorem existsUnique_forall_sum_mul_pow_eq {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {x : ι → K} (hx : ∀ i, 0 < x i) (hxi : Function.Injective x)
    (ha : Function.Injective a) (b : ι → K) : ∃! w : ι → K, ∀ j, ∑ i, w i * x i ^ a j = b j := by
  classical
  have hu := (isUnit_iff_isUnit_det _).2 (det_of_pow_ne_zero hx hxi ha).isUnit
  have hbij : Function.Bijective fun w ↦ w ᵥ* of fun i j ↦ x i ^ a j :=
    ⟨vecMul_injective_iff_isUnit.2 hu, vecMul_surjective_iff_isUnit.2 hu⟩
  simpa [funext_iff, vecMul, dotProduct] using hbij.existsUnique b

end Matrix
