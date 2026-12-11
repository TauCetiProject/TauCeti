/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import TauCeti.RingTheory.MvPolynomial.LinearSubst
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.LinearAlgebra.Matrix.MvPolynomial

/-!
# Analyticity of the substitution of standard vectors

A square matrix `g` acts on polynomials by the substitution of standard vectors
`TauCeti.polynomialAction g`, sending `X j` to `∑ᵢ gᵢⱼ X i`. Each coefficient of
`polynomialAction g p` is a polynomial in the entries of `g`: it is obtained by substituting the
entries of `g` into the corresponding coefficient of the substitution by the generic matrix
`Matrix.mvPolynomialX`. Hence it depends analytically on `g`. This is what makes the polynomial
representations of the general linear group holomorphic.

## Main results

* `AnalyticAt.coeff_polynomialAction`: if the entries of a family of matrices `M` are analytic
  at `x`, then so is every coefficient of `polynomialAction (M y) p`.
-/

public section

open MvPolynomial

variable {𝕜 E σ : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [Fintype σ]

/-- If the entries of a family of square matrices `M` are analytic at `x`, then every coefficient
of the substitution of standard vectors `polynomialAction (M y) p` is analytic at `x`. -/
theorem AnalyticAt.coeff_polynomialAction {M : E → Matrix σ σ 𝕜} {x : E}
    (hM : ∀ i j, AnalyticAt 𝕜 (fun y ↦ M y i j) x) (p : MvPolynomial σ 𝕜) (s : σ →₀ ℕ) :
    AnalyticAt 𝕜 (fun y ↦ (TauCeti.polynomialAction (M y) p).coeff s) x := by
  -- The coefficient is the corresponding coefficient of the substitution by the generic matrix,
  -- evaluated at the entries of `M y`.
  set P := TauCeti.polynomialAction (Matrix.mvPolynomialX σ σ 𝕜) (map C p) with hP
  refine (AnalyticAt.aeval_mvPolynomial (f := fun y (q : σ × σ) ↦ M y q.1 q.2)
    (fun q ↦ hM q.1 q.2) (P.coeff s)).congr (Filter.Eventually.of_forall fun y ↦ ?_)
  set f : MvPolynomial (σ × σ) 𝕜 →+* 𝕜 :=
    (aeval (R := 𝕜) fun q : σ × σ ↦ M y q.1 q.2).toRingHom
  have hX : (Matrix.mvPolynomialX σ σ 𝕜).map f = M y := Matrix.mvPolynomialX_map_eval₂ _ (M y)
  have hp : map f (map C p) = p := by
    rw [map_map]
    exact (congrArg (map · p) (RingHom.ext fun a ↦ by simp [f])).trans (map_id p)
  refine (coeff_map f P s).symm.trans ?_
  beta_reduce
  rw [hP, TauCeti.polynomialAction_eq_linearSubst_transpose, map_linearSubst,
    Matrix.transpose_map, hX, hp, TauCeti.polynomialAction_eq_linearSubst_transpose]
