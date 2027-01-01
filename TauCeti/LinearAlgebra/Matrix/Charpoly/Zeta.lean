/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Charpoly.Projective
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Newton
public import TauCeti.RingTheory.PowerSeries.Log.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo
import TauCeti.RingTheory.PowerSeries.Geometric.Basic

/-!
# The trace–determinant formula and Lefschetz zeta functions

For a square matrix `A` over a commutative ring, the generating series of the traces of its powers
is the logarithmic derivative of `det (1 - X A) = Matrix.charpolyRev A`:

`(∑ₖ tr (A ^ (k + 1)) Xᵏ) det (1 - X A) = -d/dX det (1 - X A)`.

This is the generating-function form of Newton's identities
(`Matrix.mul_coeff_charpolyRev_eq_neg_sum`), and it holds over every commutative ring. Over a
`ℚ`-algebra it integrates to the **trace–determinant formula**

`log det (1 - X A) = -∑ₖ tr (A ^ k) Xᵏ / k`,  `exp (∑ₖ tr (A ^ k) Xᵏ / k) = det (1 - X A)⁻¹`.

The same holds for an endomorphism `f` of a finite free module, with `det (1 - X f)` the reverse
of its characteristic polynomial.

The formula computes the zeta function of a map from its action on homology. If `φ` acts on the
homology groups `Hᵢ` by `fᵢ`, its Lefschetz numbers are `L (φ ^ k) = ∑ᵢ (-1) ^ i tr (fᵢ ^ k)`, and
its homological zeta function `exp (∑ₖ L (φ ^ k) Xᵏ / k)` is the alternating product

`exp (∑ₖ L (φ ^ k) Xᵏ / k) = ∏ᵢ det (1 - X fᵢ) ^ (-1) ^ (i + 1)`

(`Finset.subst_exp_mul_prod_even_eq_prod_odd`, stated without inverses). The left side is
defined for every map, whether or not its fixed points are isolated; when they are, and all the
iterates are nondegenerate, the Lefschetz fixed point theorem identifies `L (φ ^ k)` with the
signed count of the fixed points of `φ ^ k`, and the left side becomes the dynamical zeta
function. For instance, Arnold's cat map acts on `H₀`, `H₁` and `H₂` of the torus by `1`, `P` and
`det P = 1`, so its homological zeta function is `det (1 - X P) / (1 - X) ^ 2`.

For a `2 × 2` matrix `A`, the alternating sum of traces is a determinant,
`1 - tr (A ^ n) + det (A ^ n) = det (1 - A ^ n)`, so the zeta function of a map of a closed oriented
surface of genus one acting on `H₁` by `A` is

`exp (∑ₙ det (1 - A ^ n) Xⁿ / n) = det (1 - X A) / ((1 - X) (1 - det A X))`

(`Matrix.subst_exp_det_one_sub_pow_mul_fin_two`). When `det A = 1` this is
`det (1 - X A) / (1 - X) ^ 2`, whose coefficient of `Xⁿ` is `n det (1 - A)` for `n ≠ 0`
(`Matrix.coeff_subst_exp_det_one_sub_pow_fin_two_of_det_eq_one`).

## Main results

* `Matrix.mk_trace_pow_succ_mul_charpolyRev`: Newton's identities as the power series identity
  `(∑ₖ tr (A ^ (k + 1)) Xᵏ) det (1 - X A) = -d/dX det (1 - X A)`.
* `LinearMap.mk_projectiveTrace_pow_succ_mul_projectiveCharpolyRev`: the same identity for an
  endomorphism of a finite projective module.
* `Matrix.logOf_charpolyRev`: `log det (1 - X A) = -∑ₖ tr (A ^ k) Xᵏ / k`.
* `Matrix.subst_exp_mul_charpolyRev`, `Matrix.subst_exp_eq_inv_charpolyRev`: the trace–determinant
  formula `exp (∑ₖ tr (A ^ k) Xᵏ / k) = det (1 - X A)⁻¹`.
* `LinearMap.logOf_reverse_charpoly`, `LinearMap.subst_exp_mul_reverse_charpoly`,
  `LinearMap.subst_exp_eq_inv_reverse_charpoly`: the same for an endomorphism of a finite free
  module.
* `Finset.subst_exp_mul_prod_even_eq_prod_odd`, `Finset.subst_exp_eq_prod_odd_mul_inv`: the
  alternating product formula for a finite family of endomorphisms with assigned degrees.
  For a family indexed by `Fin (n + 1)`, take `s = Finset.univ` and `d = Fin.val`.
* `Matrix.subst_exp_det_one_sub_pow_mul_fin_two`: for a `2 × 2` matrix,
  `exp (∑ₙ det (1 - A ^ n) Xⁿ / n) = det (1 - X A) / ((1 - X) (1 - det A X))`.
* `Matrix.coeff_coe_charpolyRev_mul_mk_one_sq_fin_two`: for `det A = 1` and `n ≠ 0`, the
  coefficient of `Xⁿ` in `det (1 - X A) / (1 - X) ^ 2` is `n det (1 - A)`.
* `Matrix.subst_exp_det_one_sub_pow_fin_two_of_det_eq_one`,
  `Matrix.coeff_subst_exp_det_one_sub_pow_fin_two_of_det_eq_one`: for `det A = 1`, the same series
  is `det (1 - X A) / (1 - X) ^ 2`, with coefficients `n det (1 - A)` for `n ≠ 0`.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford (1995), Ch. I,
  §2, (2.10′).
* M. Hutchings, *Reidemeister torsion in generalized Morse theory*, Forum Math. 14 (2002),
  209–244, Example 1.9 (the mapping-torus zeta function and its determinant formula).
-/

public section

open PowerSeries Finset

namespace Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- The power series `det (1 - X A)` has constant coefficient one. -/
theorem constantCoeff_coe_charpolyRev (A : Matrix n n R) :
    constantCoeff (A.charpolyRev : R⟦X⟧) = 1 := by
  rw [Polynomial.constantCoeff_coe, coeff_charpolyRev_zero]

/-- **Newton's identities as a power series identity.** The generating series of the traces of
the positive powers of `A` is minus the logarithmic derivative of `det (1 - X A)`:
`(∑ₖ tr (A ^ (k + 1)) Xᵏ) det (1 - X A) = -d/dX det (1 - X A)`. -/
theorem mk_trace_pow_succ_mul_charpolyRev (A : Matrix n n R) :
    (mk fun k ↦ (A ^ (k + 1)).trace) * (A.charpolyRev : R⟦X⟧) =
      -d⁄dX (A.charpolyRev : R⟦X⟧) := by
  ext r
  have h := A.mul_coeff_charpolyRev_eq_neg_sum (r + 1)
  push_cast at h
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, map_neg, coeff_derivative,
    Polynomial.coeff_coe, mul_comm _ ((r : R) + 1), h, neg_neg]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [coeff_mk, Polynomial.coeff_coe, mul_comm]

variable [Algebra ℚ R]

/-- **The logarithm of `det (1 - X A)`** is `-∑ₖ tr (A ^ k) Xᵏ / k`. -/
theorem logOf_charpolyRev (A : Matrix n n R) :
    logOf (A.charpolyRev : R⟦X⟧) = mk fun k ↦ (k : ℚ)⁻¹ • -(A ^ k).trace := by
  have hneg : (mk fun k ↦ -(A ^ (k + 1)).trace : R⟦X⟧) = -mk fun k ↦ (A ^ (k + 1)).trace := by
    ext k
    simp
  rw [logOf_eq_mk_iff (constantCoeff_coe_charpolyRev A), hneg, neg_mul,
    mk_trace_pow_succ_mul_charpolyRev, neg_neg]

/-- **The trace–determinant formula** `exp (∑ₖ tr (A ^ k) Xᵏ / k) = det (1 - X A)⁻¹`, stated
without inverses. -/
theorem subst_exp_mul_charpolyRev (A : Matrix n n R) :
    (exp R).subst (mk fun k ↦ (k : ℚ)⁻¹ • (A ^ k).trace) * (A.charpolyRev : R⟦X⟧) = 1 := by
  have hL : constantCoeff (mk fun k ↦ (k : ℚ)⁻¹ • (A ^ k).trace : R⟦X⟧) = 0 := by simp
  rw [← logOf_inj (by rw [map_mul, constantCoeff_subst_exp hL, constantCoeff_coe_charpolyRev,
      one_mul]) constantCoeff_one,
    logOf_mul (constantCoeff_subst_exp hL) (constantCoeff_coe_charpolyRev A), logOf_subst_exp hL,
    logOf_charpolyRev, logOf_one]
  ext k
  simp

/-- **The trace–determinant formula** over a field of characteristic zero:
`exp (∑ₖ tr (A ^ k) Xᵏ / k) = det (1 - X A)⁻¹`. -/
theorem subst_exp_eq_inv_charpolyRev {K : Type*} [Field K] [Algebra ℚ K] (A : Matrix n n K) :
    (exp K).subst (mk fun k ↦ (k : ℚ)⁻¹ • (A ^ k).trace) = (A.charpolyRev : K⟦X⟧)⁻¹ :=
  (PowerSeries.eq_inv_iff_mul_eq_one (by rw [constantCoeff_coe_charpolyRev]; exact one_ne_zero)).2
    A.subst_exp_mul_charpolyRev

/-! ### Matrices of size two -/

section FinTwo

variable {A : Matrix (Fin 2) (Fin 2) R}

/-- **The Lefschetz zeta function of a `2 × 2` matrix.** For a `2 × 2` matrix `A`,
`exp (∑ₙ det (1 - A ^ n) Xⁿ / n) = det (1 - X A) / ((1 - X) (1 - det A X))`, stated without
inverses. If `A` is the action of a map of a closed oriented surface on its first homology, so
that the map acts by `1` on `H₀` and by `det A` on `H₂`, then `det (1 - A ^ n)` is the Lefschetz
number of the `n`-th iterate. -/
theorem subst_exp_det_one_sub_pow_mul_fin_two (A : Matrix (Fin 2) (Fin 2) R) :
    (exp R).subst (mk fun n ↦ (n : ℚ)⁻¹ • (1 - A ^ n).det) * ((1 - X) * (1 - C A.det * X)) =
      (A.charpolyRev : R⟦X⟧) := by
  -- `det (1 - A ^ n) = 1 + (det A) ^ n - tr (A ^ n)`, and the traces satisfy the Cayley–Hamilton
  -- recurrence, so this is the rationality of an exponential of power sums.
  have hdet (n : ℕ) : (1 - A ^ n).det = 1 + A.det ^ n - (A ^ n).trace := by
    rw [det_one_sub_fin_two, det_pow]
    ring
  simp_rw [hdet]
  rw [PowerSeries.subst_exp_mul_one_sub_X_mul_one_sub_C_mul_X A.trace A.det
    (by simp [trace_one]) (by simp) (trace_pow_add_two_fin_two A), charpolyRev_fin_two]
  simp

/-- **The Lefschetz zeta function of a `2 × 2` matrix of determinant one** is
`exp (∑ₙ det (1 - A ^ n) Xⁿ / n) = det (1 - X A) / (1 - X) ^ 2`. -/
theorem subst_exp_det_one_sub_pow_fin_two_of_det_eq_one (hA : A.det = 1) :
    (exp R).subst (mk fun n ↦ (n : ℚ)⁻¹ • (1 - A ^ n).det) =
      (A.charpolyRev : R⟦X⟧) * PowerSeries.mk 1 ^ 2 := by
  have h := subst_exp_det_one_sub_pow_mul_fin_two A
  rw [hA, map_one, one_mul] at h
  rw [← h, mul_assoc, ← sq, ← mul_pow, mul_comm (1 - X), mk_one_mul_one_sub_eq_one, one_pow,
    mul_one]

omit [Algebra ℚ R] in
/-- For a `2 × 2` matrix `A` of determinant one and `n ≠ 0`, the coefficient of `Xⁿ` in
`det (1 - X A) / (1 - X) ^ 2 = det (1 - X A) (∑ Xᵏ) ^ 2` is `n det (1 - A)`. -/
theorem coeff_coe_charpolyRev_mul_mk_one_sq_fin_two (hA : A.det = 1) {n : ℕ} (hn : n ≠ 0) :
    coeff n ((A.charpolyRev : R⟦X⟧) * PowerSeries.mk 1 ^ 2) = n * (1 - A).det := by
  rw [Polynomial.coeff_coe_mul_mk_one_sq _ ((natDegree_charpolyRev_le A).trans (by simp; omega)),
    eval_one_charpolyRev, charpolyRev_fin_two, det_one_sub_fin_two, hA]
  simp only [map_one, one_mul, Polynomial.derivative_add, Polynomial.derivative_sub,
    Polynomial.derivative_one, Polynomial.derivative_C_mul_X, Polynomial.derivative_X_pow,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero]
  ring

/-- **The coefficients of the Lefschetz zeta function of a `2 × 2` matrix of determinant one.**
For `n ≠ 0`, the coefficient of `Xⁿ` in `exp (∑ₙ det (1 - A ^ n) Xⁿ / n)` is `n det (1 - A)`. -/
theorem coeff_subst_exp_det_one_sub_pow_fin_two_of_det_eq_one (hA : A.det = 1) {n : ℕ}
    (hn : n ≠ 0) :
    coeff n ((exp R).subst (mk fun n ↦ (n : ℚ)⁻¹ • (1 - A ^ n).det)) = (n : R) * (1 - A).det := by
  rw [subst_exp_det_one_sub_pow_fin_two_of_det_eq_one hA,
    coeff_coe_charpolyRev_mul_mk_one_sq_fin_two hA hn]

end FinTwo

end Matrix

namespace LinearMap

section Projective

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
  [Module.Projective R M]

/-- **Newton's identities for a finite projective module.** The generating series of the traces of
the positive powers of `f` is minus the logarithmic derivative of `det (1 - X f)`:
`(∑ₖ tr (f ^ (k + 1)) Xᵏ) det (1 - X f) = -d/dX det (1 - X f)`. -/
theorem mk_projectiveTrace_pow_succ_mul_projectiveCharpolyRev (f : Module.End R M) :
    (PowerSeries.mk fun k ↦ projectiveTrace R M (f ^ (k + 1))) * (projectiveCharpolyRev f : R⟦X⟧) =
      -d⁄dX (projectiveCharpolyRev f : R⟦X⟧) := by
  obtain ⟨n, π, σ, -, -, h⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  have hσ : (σ ∘ₗ f ∘ₗ π) ∘ₗ σ = σ ∘ₗ f := by rw [comp_assoc, comp_assoc, h, comp_id]
  have hpow (k : ℕ) : (σ ∘ₗ f ∘ₗ π : Module.End R (Fin n → R)) ^ (k + 1) =
      (σ ∘ₗ (f ^ (k + 1) : Module.End R M)) ∘ₗ π := by
    rw [pow_succ, Module.End.mul_eq_comp, ← comp_assoc, Module.End.commute_pow_left_of_commute hσ,
      pow_succ, Module.End.mul_eq_comp, comp_assoc, comp_assoc, comp_assoc]
  rw [projectiveCharpolyRev_eq_charpolyRev_toMatrix (Pi.basisFun R (Fin n)) π σ h,
    ← Matrix.mk_trace_pow_succ_mul_charpolyRev]
  congr 3 with k
  rw [LinearMap.toMatrix_pow, ← trace_eq_matrix_trace, hpow, ← projectiveTrace_eq_trace,
    projectiveTrace_cyclic, ← comp_assoc, h, id_comp]

end Projective

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Free R M]
  [Module.Finite R M]

/-- The power series `det (1 - X f)` has constant coefficient one. -/
theorem constantCoeff_coe_reverse_charpoly (f : Module.End R M) :
    constantCoeff (f.charpoly.reverse : R⟦X⟧) = 1 := by
  rw [charpoly_def, Matrix.reverse_charpoly, Matrix.constantCoeff_coe_charpolyRev]

/-- A finite product of power series `det (1 - X fᵢ)` has constant coefficient one. -/
theorem constantCoeff_prod_coe_reverse_charpoly {ι : Type*} (s : Finset ι) {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)] [∀ i, Module.Free R (V i)]
    [∀ i, Module.Finite R (V i)] (f : ∀ i, Module.End R (V i)) :
    constantCoeff (∏ i ∈ s, ((f i).charpoly.reverse : R⟦X⟧)) = 1 := by
  rw [map_prod]
  exact Finset.prod_eq_one fun i _ ↦ constantCoeff_coe_reverse_charpoly (f i)

variable [Algebra ℚ R]

/-- **The logarithm of `det (1 - X f)`** for an endomorphism `f` of a finite free module is
`-∑ₖ tr (f ^ k) Xᵏ / k`. -/
theorem logOf_reverse_charpoly (f : Module.End R M) :
    logOf (f.charpoly.reverse : R⟦X⟧) =
      PowerSeries.mk fun k ↦ (k : ℚ)⁻¹ • -trace R M (f ^ k) := by
  rw [charpoly_def, Matrix.reverse_charpoly]
  simp only [trace_eq_matrix_trace R (Module.Free.chooseBasis R M), ← LinearMap.toMatrix_pow]
  exact Matrix.logOf_charpolyRev _

/-- **The trace–determinant formula** `exp (∑ₖ tr (f ^ k) Xᵏ / k) = det (1 - X f)⁻¹` for an
endomorphism `f` of a finite free module, stated without inverses. -/
theorem subst_exp_mul_reverse_charpoly (f : Module.End R M) :
    (exp R).subst (PowerSeries.mk fun k ↦ (k : ℚ)⁻¹ • trace R M (f ^ k)) *
      (f.charpoly.reverse : R⟦X⟧) = 1 := by
  rw [charpoly_def, Matrix.reverse_charpoly]
  simp only [trace_eq_matrix_trace R (Module.Free.chooseBasis R M), ← LinearMap.toMatrix_pow]
  exact Matrix.subst_exp_mul_charpolyRev _

/-- **The trace–determinant formula** `exp (∑ₖ tr (f ^ k) Xᵏ / k) = det (1 - X f)⁻¹` for an
endomorphism `f` of a finite-dimensional vector space over a field of characteristic zero. -/
theorem subst_exp_eq_inv_reverse_charpoly {K V : Type*} [Field K] [Algebra ℚ K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (f : Module.End K V) :
    (exp K).subst (PowerSeries.mk fun k ↦ (k : ℚ)⁻¹ • trace K V (f ^ k)) =
      (f.charpoly.reverse : K⟦X⟧)⁻¹ :=
  (PowerSeries.eq_inv_iff_mul_eq_one
    (by rw [constantCoeff_coe_reverse_charpoly]; exact one_ne_zero)).2
    f.subst_exp_mul_reverse_charpoly

end LinearMap

namespace Finset

open LinearMap

variable {ι : Type*} (s : Finset ι) (d : ι → ℕ) {V : ι → Type*} [∀ i, AddCommGroup (V i)]

/-- **The homological zeta function of a graded endomorphism.** For each label `i ∈ s`, let `fᵢ`
act on a finite free module `Vᵢ` in degree `d i`. Distinct labels may have the same degree.
With `L k = ∑_{i ∈ s} (-1) ^ (d i) tr (fᵢ ^ k)`, the series `exp (∑ₖ L k Xᵏ / k)` multiplied
by the factors `det (1 - X fᵢ)` of even degree is the product of the factors of odd degree. -/
theorem subst_exp_mul_prod_even_eq_prod_odd {R : Type*} [CommRing R] [Algebra ℚ R]
    [∀ i, Module R (V i)] [∀ i, Module.Free R (V i)] [∀ i, Module.Finite R (V i)]
    (f : ∀ i, Module.End R (V i)) :
    (exp R).subst
        (PowerSeries.mk fun k ↦ (k : ℚ)⁻¹ • ∑ i ∈ s, (-1) ^ d i * trace R (V i) (f i ^ k)) *
        ∏ i ∈ s with Even (d i), ((f i).charpoly.reverse : R⟦X⟧) =
      ∏ i ∈ s with Odd (d i), ((f i).charpoly.reverse : R⟦X⟧) := by
  set L : R⟦X⟧ :=
    PowerSeries.mk fun k ↦ (k : ℚ)⁻¹ • ∑ i ∈ s, (-1) ^ d i * trace R (V i) (f i ^ k)
  have hL : constantCoeff L = 0 := by
    simp [L]
  have hc (t : Finset ι) := constantCoeff_prod_coe_reverse_charpoly t f
  rw [← logOf_inj (by rw [map_mul, constantCoeff_subst_exp hL, hc, one_mul]) (hc _),
    logOf_mul (constantCoeff_subst_exp hL) (hc _), logOf_subst_exp hL,
    logOf_prod fun i _ ↦ constantCoeff_coe_reverse_charpoly (f i),
    logOf_prod fun i _ ↦ constantCoeff_coe_reverse_charpoly (f i)]
  simp only [logOf_reverse_charpoly]
  -- Compare coefficients: the terms of even degree cancel, those of odd degree remain.
  ext k
  simp only [L, map_add, map_sum, coeff_mk, neg_one_pow_eq_ite, ite_mul, one_mul, neg_one_mul,
    sum_ite, Nat.not_even_iff_odd, smul_add, _root_.smul_neg, smul_sum, sum_neg_distrib]
  abel

/-- **The homological zeta function of a graded endomorphism** over a field of characteristic
zero. For `L k = ∑_{i ∈ s} (-1) ^ (d i) tr (fᵢ ^ k)`, the series `exp (∑ₖ L k Xᵏ / k)` is the
product of `det (1 - X fᵢ)` for `d i` odd divided by the product for `d i` even. -/
theorem subst_exp_eq_prod_odd_mul_inv {K : Type*} [Field K] [Algebra ℚ K] [∀ i, Module K (V i)]
    [∀ i, FiniteDimensional K (V i)] (f : ∀ i, Module.End K (V i)) :
    (exp K).subst
        (PowerSeries.mk fun k ↦ (k : ℚ)⁻¹ • ∑ i ∈ s, (-1) ^ d i * trace K (V i) (f i ^ k)) =
      (∏ i ∈ s with Odd (d i), ((f i).charpoly.reverse : K⟦X⟧)) *
        (∏ i ∈ s with Even (d i), ((f i).charpoly.reverse : K⟦X⟧))⁻¹ :=
  (PowerSeries.eq_mul_inv_iff_mul_eq
    (by rw [constantCoeff_prod_coe_reverse_charpoly]; exact one_ne_zero)).2
    (s.subst_exp_mul_prod_even_eq_prod_odd d f)

end Finset
