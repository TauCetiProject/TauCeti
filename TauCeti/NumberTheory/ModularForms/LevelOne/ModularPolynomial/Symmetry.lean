/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LevelOne.ModularPolynomial.FunctionField
public import TauCeti.LinearAlgebra.Matrix.PrimitiveRepsCard
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.BivariatePolynomial

/-!
# Symmetry and bidegree of the classical modular polynomial

For $n > 1$, the integral modular polynomial $Φ_n$ is symmetric and monic in both variables.
For every positive $n$, its bidegree is $(ψ(n), ψ(n))$, where $ψ$ is the Dedekind psi function.
At level one, $Φ_1(X,Y) = Y-X$ changes sign when the variables are exchanged.

## Provenance

The divisibility and diagonal arguments adapt Xiangmiao Yin's formalization of
[Cox, Theorem 11.18(iii)](https://github.com/SmwYin/XYin/blob/4a4dad60387ca9cda6ce6cf258a42a3438fc7d6e/XYin/PhD/Cox/Arithmetic.lean).
-/

public noncomputable section

open FixedDetMatrices Matrix.GeneralLinearGroup Polynomial
open TauCeti.RiemannSurface TauCeti.RiemannSurface.MeromorphicFunction
open scoped Polynomial.Bivariate

namespace TauCeti.ModularForm

private theorem modularPolynomial_dvd_swap (n : ℕ) [NeZero n] :
    modularPolynomial n ∣ Bivariate.swap (modularPolynomial n) := by
  let p := Bivariate.swap (modularPolynomial n)
  let q := p.map (mapRingHom (Int.castRingHom ℂ))
  have hmem : q ∈ RingHom.ker (aevalAeval (R := ℂ) meromorphicJ
      (meromorphicJTransform (scaleGL n) val_det_scaleGL_pos)).toRingHom := by
    rw [RingHom.mem_ker]
    apply MeromorphicFunction.ext
    intro τ
    have h := aevalAeval_apply_of_eq_coe (f := meromorphicJ)
      (g := meromorphicJTransform (scaleGL n) val_det_scaleGL_pos) (t := τ) (x := j τ)
      (by simp) (meromorphicJTransform_apply ..) q
    dsimp only [q] at h
    rw [coe_aevalAeval_eq_evalEval, ← eval₂_eval₂RingHom_apply] at h
    have hz := aevalAeval_j_scaleGL_smul_swap_modularPolynomial (n := n) τ
    rw [aevalAeval_eq_eval₂] at hz
    simpa using h.trans (congrArg ((↑) : ℂ → OnePoint ℂ) hz)
  rw [ker_aevalAeval_j_scaleGL_smul_eq_span_modularPolynomial, Ideal.mem_span_singleton] at hmem
  exact (map_dvd_map (mapRingHom (Int.castRingHom ℂ)) (map_injective _ Int.cast_injective)
    (monic_modularPolynomial n)).mp hmem

private theorem modularPolynomial_not_anti {n : ℕ} [NeZero n] (hn : 1 < n) :
    Bivariate.swap (modularPolynomial n) ≠ -modularPolynomial n := by
  intro hanti
  have hdiag := congrArg (aevalAeval (X : ℤ[X]) X) hanti
  rw [Bivariate.aevalAeval_swap, map_neg, aevalAeval_eq_eval₂, aeval_X_left] at hdiag
  have hdiv : Y - C X ∣ modularPolynomial n :=
    dvd_iff_isRoot.mpr (CharZero.eq_neg_self_iff.mp hdiag)
  set f := mapRingHom (Int.castRingHom ℂ) with hf
  have hprime : Prime ((modularPolynomial n).map f) := by
    apply (Ideal.span_singleton_prime ((monic_modularPolynomial n).map f).ne_zero).mp
    rw [hf, ← ker_aevalAeval_j_scaleGL_smul_eq_span_modularPolynomial]
    exact RingHom.ker_isPrime _
  have hdiv' : Y - C X ∣ (modularPolynomial n).map f := by
    simpa [f] using map_dvd f hdiv
  obtain hunit | hassoc := hprime.irreducible.dvd_iff.mp hdiv'
  · exact not_isUnit_X_sub_C X hunit
  · have hdeg := natDegree_le_of_dvd hassoc.dvd (monic_X_sub_C X).ne_zero
    rw [natDegree_X_sub_C, (monic_modularPolynomial n).natDegree_map,
      natDegree_modularPolynomial] at hdeg
    exact (one_lt_card_primitiveReps hn).not_ge hdeg

private theorem modularPolynomial_associated_swap (n : ℕ) [NeZero n] :
    Associated (modularPolynomial n) (Bivariate.swap (modularPolynomial n)) := by
  have hdiv := modularPolynomial_dvd_swap n
  have hdiv' : Bivariate.swap (modularPolynomial n) ∣ modularPolynomial n := by
    simpa only [Bivariate.swap_swap_apply] using _root_.map_dvd Bivariate.swap hdiv
  exact associated_of_dvd_dvd hdiv hdiv'

/-- The integral modular polynomial is symmetric under exchanging its variables at levels
greater than one. -/
theorem swap_modularPolynomial {n : ℕ} [NeZero n] (hn : 1 < n) :
    Bivariate.swap (modularPolynomial n) = modularPolynomial n := by
  obtain ⟨u, hu⟩ := modularPolynomial_associated_swap n
  obtain ⟨q, hq, hqu⟩ := Polynomial.isUnit_iff.mp u.isUnit
  obtain ⟨z, hz, rfl⟩ := Polynomial.isUnit_iff.mp hq
  rcases Int.isUnit_iff.mp hz with rfl | rfl
  · simpa [← hqu] using hu.symm
  · exfalso
    apply modularPolynomial_not_anti hn
    calc
      Bivariate.swap (modularPolynomial n) = modularPolynomial n * ↑u := hu.symm
      _ = modularPolynomial n * (-1) := congrArg (modularPolynomial n * ·) (by simp [← hqu])
      _ = -modularPolynomial n := mul_neg_one (modularPolynomial n)

/-- Above level one the transposed modular polynomial is monic. -/
theorem monic_swap_modularPolynomial {n : ℕ} [NeZero n] (hn : 1 < n) :
    (Bivariate.swap (modularPolynomial n)).Monic := by
  rw [swap_modularPolynomial hn]
  exact monic_modularPolynomial n

/-- The degree in the inner variable, computed as the outer degree of the transpose,
counts the primitive representatives of determinant `n`. -/
@[simp] theorem natDegree_swap_modularPolynomial (n : ℕ) [NeZero n] :
    (Bivariate.swap (modularPolynomial n)).natDegree = (primitiveReps (n : ℤ)).card := by
  exact (natDegree_eq_of_degree_eq
    (degree_eq_degree_of_associated (modularPolynomial_associated_swap n).symm)).trans
    (natDegree_modularPolynomial n)

/-- The integral modular polynomial has bidegree $(ψ(n),ψ(n))$. -/
theorem bidegree_modularPolynomial (n : ℕ) [NeZero n] :
    ((modularPolynomial n).natDegree : ℤ) = ArithmeticFunction.dedekindPsi n ∧
    ((Bivariate.swap (modularPolynomial n)).natDegree : ℤ) = ArithmeticFunction.dedekindPsi n := by
  rw [natDegree_modularPolynomial, natDegree_swap_modularPolynomial, card_primitiveReps,
    Int.natAbs_natCast]
  exact ⟨rfl, rfl⟩

end TauCeti.ModularForm
