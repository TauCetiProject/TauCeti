/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Polynomial.Path
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ToLin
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

/-- Linear functionals preserve the degree bound of a finite coordinate path. -/
theorem IsPolynomialPath.exists_polynomial_linearMap [Finite ι] {Q : ℝ → ι → ℝ}
    (hQ : IsPolynomialPath d Q) (f : (ι → ℝ) →ₗ[ℝ] ℝ) :
    ∃ p : ℝ[X], p.natDegree ≤ d ∧ ∀ t, p.eval t = f (Q t) := by
  classical
  let _ := Fintype.ofFinite ι
  let w : ι → ℝ := fun i ↦ f (Pi.single i 1)
  obtain ⟨p, hp, he⟩ := hQ.exists_polynomial_dotProduct (IsPolynomialPath.const w)
  refine ⟨p, hp, fun t ↦ ?_⟩
  rw [he, _root_.dotProduct]
  conv_rhs => rw [pi_eq_sum_univ' (Q t), map_sum]
  simp only [map_smul, smul_eq_mul, w]

/-- Linear measurements of a matrix path preserve the degree bound. -/
theorem IsPolynomialPath.apply_matrix_linear [Finite ι] [Finite κ]
    {M : ℝ → Matrix ι κ ℝ} (hM : IsPolynomialPath d (fun t ↦ Function.uncurry (M t)))
    (f : Matrix ι κ ℝ →ₗ[ℝ] ℝ) :
    ∃ p : ℝ[X], p.natDegree ≤ d ∧ ∀ t, p.eval t = f (M t) := by
  let e : (ι × κ → ℝ) ≃ₗ[ℝ] Matrix ι κ ℝ :=
    (LinearEquiv.curry ℝ ℝ ι κ).trans (Matrix.ofLinearEquiv ℝ)
  exact hM.exists_polynomial_linearMap (f.comp e.toLinearMap)

/-- If a path in a subspace has polynomial coordinates in the ambient space,
it has the same degree bound in any basis of the subspace. -/
theorem IsPolynomialPath.submodule_coordinates [Finite ι] {E : Type*}
    [AddCommGroup E] [Module ℝ E] {W : Submodule ℝ E} {v : ℝ → W}
    (e : E ≃ₗ[ℝ] (ι → ℝ)) (hv : IsPolynomialPath d (fun t ↦ e (v t).val))
    (b : Module.Basis σ ℝ W) :
    IsPolynomialPath d (fun t i ↦ b.repr (v t) i) := by
  refine ⟨fun i ↦ ?_⟩
  obtain ⟨f, hf⟩ := (b.coord i).exists_extend
  obtain ⟨p, hp, he⟩ := hv.exists_polynomial_linearMap (f.comp e.symm.toLinearMap)
  refine ⟨p, hp, fun t ↦ ?_⟩
  rw [he, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  exact congrArg (fun g : W →ₗ[ℝ] ℝ ↦ g (v t)) hf

end TauCeti.Polynomial
