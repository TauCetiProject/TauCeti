/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Polynomial.Path
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Matrix products and polynomial tests on paths

A degree bound on the entries of a matrix path gives a degree bound on
each polynomial test, uniform under multiplication by a fixed matrix.
Linear measurements and coordinates in a subspace preserve the degree bound.
-/

public section

open Polynomial TauCeti.Polynomial

variable {ι κ σ : Type*} {d e : ℕ}

namespace TauCeti.Polynomial

/-- The degree bound for the scalar product is the sum of the two bounds. -/
theorem IsPolynomialPath.exists_polynomial_dotProduct [Fintype ι] {v w : ℝ → ι → ℝ}
    (hv : IsPolynomialPath d v) (hw : IsPolynomialPath e w) :
    ∃ p : ℝ[X], p.natDegree ≤ d + e ∧ ∀ t, p.eval t = _root_.dotProduct (v t) (w t) := by
  choose p hp hv' using hv.exists_polynomial
  choose q hq hw' using hw.exists_polynomial
  refine ⟨∑ i, p i * q i, ?_, fun t ↦ ?_⟩
  · apply natDegree_sum_le_of_forall_le
    exact fun i _ ↦ natDegree_mul_le.trans (Nat.add_le_add (hp i) (hq i))
  · simp [eval_finsetSum, hv', hw', _root_.dotProduct]

/-- Each row of a polynomial matrix path has the same degree bound. -/
theorem IsPolynomialPath.matrix_row {M : ℝ → Matrix ι κ ℝ}
    (hM : IsPolynomialPath d (fun t ↦ Function.uncurry (M t))) (i : ι) :
    IsPolynomialPath d (fun t ↦ M t i) :=
  ⟨fun j ↦ hM.exists_polynomial (i, j)⟩

/-- Each column of a polynomial matrix path has the same degree bound. -/
theorem IsPolynomialPath.matrix_col {M : ℝ → Matrix ι κ ℝ}
    (hM : IsPolynomialPath d (fun t ↦ Function.uncurry (M t))) (j : κ) :
    IsPolynomialPath d (fun t i ↦ M t i j) :=
  ⟨fun i ↦ hM.exists_polynomial (i, j)⟩

/-- Multiplication by a polynomial matrix path sends a fixed vector to a
polynomial path of the same degree bound. -/
theorem IsPolynomialPath.mulVec [Fintype κ] {M : ℝ → Matrix ι κ ℝ}
    (hM : IsPolynomialPath d (fun t ↦ Function.uncurry (M t))) (v : κ → ℝ) :
    IsPolynomialPath d (fun t ↦ (M t).mulVec v) :=
  ⟨fun i ↦ (hM.matrix_row i).exists_polynomial_dotProduct (IsPolynomialPath.const v)⟩

/-- The degree bound for matrix products is the sum of the two bounds. -/
theorem IsPolynomialPath.matrix_mul [Fintype κ] {M : ℝ → Matrix ι κ ℝ}
    {N : ℝ → Matrix κ σ ℝ}
    (hM : IsPolynomialPath d (fun t ↦ Function.uncurry (M t)))
    (hN : IsPolynomialPath e (fun t ↦ Function.uncurry (N t))) :
    IsPolynomialPath (d + e) (fun t ↦ Function.uncurry (M t * N t)) :=
  ⟨fun ⟨i, j⟩ ↦ (hM.matrix_row i).exists_polynomial_dotProduct (hN.matrix_col j)⟩

/-- Substituting a path of degree at most `d` into a polynomial of total
degree `k` gives a univariate polynomial of degree at most `k * d`. -/
theorem IsPolynomialPath.exists_polynomial_mvPolynomial_eval {f : ℝ → ι → ℝ}
    (hf : IsPolynomialPath d f) (P : MvPolynomial ι ℝ) :
    ∃ q : ℝ[X], q.natDegree ≤ P.totalDegree * d ∧
      ∀ t, q.eval t = MvPolynomial.eval (f t) P := by
  choose p hdeg he using hf.exists_polynomial
  refine ⟨MvPolynomial.aeval p P, MvPolynomial.aeval_natDegree_le P le_rfl p hdeg, fun t ↦ ?_⟩
  -- The substitution formula gives an evaluation homomorphism composed with `C`.
  -- Replace this composition by the identity before simplifying the coordinates.
  have hC : (evalRingHom t).comp C = RingHom.id ℝ := by ext; simp
  rw [MvPolynomial.aeval_def, Polynomial.algebraMap_eq, MvPolynomial.polynomial_eval_eval₂, hC]
  simp only [he, MvPolynomial.eval₂_id]

/-- Linear functionals preserve the degree bound of a coordinate path. -/
theorem IsPolynomialPath.exists_polynomial_linearMap {Q : ℝ → ι → ℝ}
    (hQ : IsPolynomialPath d Q) (f : (ι → ℝ) →ₗ[ℝ] ℝ) :
    ∃ p : ℝ[X], p.natDegree ≤ d ∧ ∀ t, p.eval t = f (Q t) := by
  choose p hp he using hQ.exists_polynomial
  -- The degree bound gives a finite sum even for infinitely many coordinates.
  let v : ℕ → ι → ℝ := fun k i ↦ (p i).coeff k
  have hsum (t : ℝ) : Q t = ∑ k ∈ Finset.range (d + 1), t ^ k • v k := by
    funext i
    rw [← he i t, eval_eq_sum_range' (Nat.lt_succ_of_le (hp i))]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v, mul_comm]
  refine ⟨∑ k ∈ Finset.range (d + 1), monomial k (f (v k)), ?_, fun t ↦ ?_⟩
  · apply natDegree_sum_le_of_forall_le
    exact fun k hk ↦ (natDegree_monomial_le _).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
  · rw [hsum, map_sum]
    simp only [eval_finsetSum, eval_monomial, map_smul, smul_eq_mul, mul_comm]

/-- If a path has polynomial coordinates under an injective linear map, its
coordinates in any basis have the same degree bound. -/
theorem IsPolynomialPath.basis_repr {W : Type*}
    [AddCommGroup W] [Module ℝ W] {v : ℝ → W}
    (e : W →ₗ[ℝ] (ι → ℝ)) (he : Function.Injective e)
    (hv : IsPolynomialPath d (fun t ↦ e (v t))) (b : Module.Basis σ ℝ W) :
    IsPolynomialPath d (fun t i ↦ b.repr (v t) i) := by
  obtain ⟨g, hg⟩ := e.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr he)
  refine ⟨fun i ↦ ?_⟩
  obtain ⟨p, hp, h⟩ := hv.exists_polynomial_linearMap ((b.coord i).comp g)
  refine ⟨p, hp, fun t ↦ ?_⟩
  rw [h, LinearMap.comp_apply, ← LinearMap.comp_apply g e, hg, LinearMap.id_apply,
    Module.Basis.coord_apply]

end TauCeti.Polynomial
