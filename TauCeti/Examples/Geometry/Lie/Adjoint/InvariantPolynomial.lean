/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.InvariantPolynomial
public import TauCeti.Analysis.Matrix.Normed
import TauCeti.Geometry.Lie.Adjoint.Units.Basic

/-!
# Invariant polynomials on real matrices

Checks of `TauCeti.Lie.invariantPolynomials` for the general linear group `GL_n(ℝ)`, the units of
the algebra of real `n × n` matrices, whose Lie algebra is the space of all matrices.

* The polarization of `P(X) = tr(X²)` is `(X, Y) ↦ tr(XY)`, so its value at `(X, X)` is `P(X)`, with
  no factor `1/2!` (`TauCeti.Examples.InvariantPolynomial.trace_sq_polarization`).
* The linear form `X ↦ X₁₁` on the `2 × 2` matrices is not an invariant polynomial
  (`TauCeti.Examples.InvariantPolynomial.entry_notMem_invariantPolynomials`): conjugation by the
  coordinate swap takes `diag(1, 0)` to `diag(0, 1)`.
-/

public section

noncomputable section

open Matrix TauCeti.Lie
open scoped Manifold ContDiff Matrix.Norms.Operator

namespace TauCeti.Examples.InvariantPolynomial

-- Use the operator-norm matrix topology for the general linear Lie group.
attribute [local instance] Matrix.linftyOpTopologicalSpace

variable {n : ℕ}

/-- The differential at the identity of the inclusion of the units of a complete normed algebra is
the identity. -/
theorem mvfderiv_coeHom_one {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    (X : R) : mvfderiv 𝓘(ℝ, R) (Units.coeHom R) (1 : Rˣ) X = X := by
  have hd : MDifferentiableAt 𝓘(ℝ, R) 𝓘(ℝ, R) (Units.val : Rˣ → R) 1 :=
    (Units.contMDiff_val (n := 1)).mdifferentiableAt one_ne_zero
  have hv : writtenInExtChartAt 𝓘(ℝ, R) 𝓘(ℝ, R) (1 : Rˣ) (Units.val : Rˣ → R)
      =ᶠ[nhds (extChartAt 𝓘(ℝ, R) (1 : Rˣ) 1)] id := by
    filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℝ, R)) (1 : Rˣ)] with x hx
    exact (extChartAt 𝓘(ℝ, R) (1 : Rˣ)).right_inv hx
  have h : mfderiv 𝓘(ℝ, R) 𝓘(ℝ, R) (Units.val : Rˣ → R) 1 = ContinuousLinearMap.id ℝ R := by
    rw [hd.mfderiv, modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ, hv.fderiv_eq]
    exact fderiv_id
  exact DFunLike.congr_fun h X

/-- The polarization of `X ↦ tr(X²)` on `𝔤𝔩_n(ℝ)` is `(X, Y) ↦ tr(XY)`. -/
theorem trace_sq_polarization (X Y : Matrix (Fin n) (Fin n) ℝ) :
    (traceInvariantPolynomial (I := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ))
        (Units.coeHom (Matrix (Fin n) (Fin n) ℝ))
        (LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin n) ℝ ℝ))
        (fun a b ↦ Matrix.trace_mul_comm a b) 2).val ![X, Y] = (X * Y).trace := by
  refine (traceInvariantPolynomial_two_apply _ _ _ X Y).trans ?_
  rw [mvfderiv_coeHom_one, mvfderiv_coeHom_one]
  rfl

/-- The linear form `X ↦ X₁₁` on the `2 × 2` matrices, as a multilinear map of one argument. -/
def entry : (Matrix (Fin 2) (Fin 2) ℝ) [×1]→L[ℝ] ℝ :=
  (LinearMap.toContinuousLinearMap
    (Matrix.entryLinearMap ℝ ℝ (0 : Fin 2) (0 : Fin 2))).compContinuousMultilinearMap
      (ContinuousMultilinearMap.ofSubsingleton ℝ (Matrix (Fin 2) (Fin 2) ℝ) _ (0 : Fin 1)
        (ContinuousLinearMap.id ℝ _))

@[simp]
theorem entry_apply (v : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) : entry v = v 0 0 0 := (rfl)

/-- **The entry `X ↦ X₁₁` on `𝔤𝔩₂(ℝ)` is not `Ad`-invariant**: the coordinate swap conjugates
`diag(1, 0)` to `diag(0, 1)`, which changes the value from `1` to `0`. -/
theorem entry_notMem_invariantPolynomials :
    entry ∉
      invariantPolynomials 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) (Matrix (Fin 2) (Fin 2) ℝ)ˣ ℝ 1 := by
  intro h
  let s : (Matrix (Fin 2) (Fin 2) ℝ)ˣ :=
    ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩
  have hs := (mem_invariantPolynomials_iff.1 h).2 s fun _ ↦ !![1, 0; 0, 0]
  have hconj : adjointContinuousLinearMap (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)) s
      (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) =
        (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) := by
    refine ((tangentAd_apply s _).symm.trans (tangentAd_units s _)).trans ?_
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [s, Units.inv_mk]
  have h₀ := (congrFun (congrFun hconj 0) 0).symm.trans
    ((entry_apply _).symm.trans (hs.trans (entry_apply _)))
  simp at h₀

end TauCeti.Examples.InvariantPolynomial
