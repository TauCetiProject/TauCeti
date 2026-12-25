/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.InvariantPolynomial
public import TauCeti.Analysis.Matrix.Normed
public import TauCeti.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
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

/-- The polarization of `X ↦ tr(X²)` on `𝔤𝔩_n(ℝ)` is `(X, Y) ↦ tr(XY)`. -/
theorem trace_sq_polarization (X Y : Matrix (Fin n) (Fin n) ℝ) :
    (traceInvariantPolynomial (I := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ))
        (Units.coeHom (Matrix (Fin n) (Fin n) ℝ))
        (LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin n) ℝ ℝ))
        (fun a b ↦ Matrix.trace_mul_comm a b) 2).val ![X, Y] = (X * Y).trace := by
  refine (traceInvariantPolynomial_two_apply _ _ _ X Y).trans ?_
  -- `Units.coeHom` is the inclusion `Units.val`, whose derivative is the identity.
  have h (Z : Matrix (Fin n) (Fin n) ℝ) : mvfderiv 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)
      (Units.coeHom (Matrix (Fin n) (Fin n) ℝ)) 1 Z = Z :=
    (DFunLike.congr_fun (Units.mvfderiv_val (𝕜 := ℝ) (R := Matrix (Fin n) (Fin n) ℝ) 1) Z).trans
      (ContinuousLinearMap.id_apply Z)
  rw [h, h, LinearMap.coe_toContinuousLinearMap', Matrix.traceLinearMap_apply]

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
