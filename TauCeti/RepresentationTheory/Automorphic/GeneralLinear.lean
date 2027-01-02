/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Units.GeneralLinear
public import TauCeti.RepresentationTheory.Automorphic.DerivedAction

/-!
# Right differentiation of smooth functions of finite level on `GLₙ(ℝ) × D`

For `G = GLₙ(ℝ)`, the complexified Lie algebra `ℂ ⊗ Lie(G)` acting on the smooth functions of finite
level on `G × D` (`TauCeti.adelicSmoothFunctions.derivedAction`) is the Lie algebra `𝔤𝔩ₙ(ℂ)` of
complex matrices. This file transports the action, so that these functions form a module for
`𝔤𝔩ₙ(ℂ)`, and operators defined for `𝔤𝔩₂(ℂ)`-modules, such as `TauCeti.gl2Casimir`, apply to them.
A real matrix `X` acts by differentiation along `s ↦ x exp (s X)`.

## Main definitions

* `TauCeti.adelicSmoothFunctions.matrixDerivedAction n D`: the action of `𝔤𝔩ₙ(ℂ)`, which is also the
  bracket of the Lie module structure `TauCeti.adelicSmoothFunctions.instLieModuleMatrix`.

## Main results

* `TauCeti.adelicSmoothFunctions.hasDerivAt_apply_mul_expUnit_smul_zero`: for the units of a normed
  algebra, the derived action of `X` differentiates along `s ↦ x exp (s X)`, at `s = 0`, and
  `TauCeti.adelicSmoothFunctions.hasDerivAt_apply_mul_expUnit_smul`: the same at every `s`.
* `TauCeti.adelicSmoothFunctions.hasDerivAt_apply_mul_expUnit_smul_zero_lie_map_algebraMap`: the
  bracket with a real matrix `X` differentiates along `s ↦ x exp (s X)`, at `s = 0`.
* `TauCeti.adelicSmoothFunctions.norm_alternating_sum_apply_mul_expUnit_le`: iterated
  differences along `s ↦ x exp (s X)` are bounded by iterated derivatives.
* `TauCeti.adelicSmoothFunctions.isCenterFinite_matrix_iff`: finiteness under the centre of the
  enveloping algebra may be tested for `𝔤𝔩ₙ(ℂ)`.

## Implementation notes

The Lie group structure on `GLₙ(ℝ)` is the one of the units of the normed algebra of matrices, for
the `ℓ²` operator norm: `open scoped Matrix.Norms.L2Operator` together with the local instance
`Matrix.l2OpNormedAlgebraReal`. The bracket on matrices is the commutator, through the local
instance `LieRing.ofAssociativeRing`.
-/

public section

noncomputable section

open Matrix
open scoped ContDiff Manifold MatrixGroups Matrix.Norms.L2Operator TensorProduct

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.adelicSmoothFunctions

section Units

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
  {D : Type*} [Group D] [TopologicalSpace D]

/-- On the units of a complete normed real algebra `R`, the derivative of `s ↦ f (x exp (s X), t)`
at any `s` is the value of the derived action of `X : R` on `f` at `(x exp (s X), t)`. -/
theorem hasDerivAt_apply_mul_expUnit_smul (X : R)
    (f : adelicSmoothFunctions 𝓘(ℝ, R) Rˣ D) (x : Rˣ) (t : D) (s : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f.val (x * TauCeti.expUnit (s • X), t))
      ((derivedAction 𝓘(ℝ, R) Rˣ D
        (1 ⊗ₜ[ℝ] (X : GroupLieAlgebra 𝓘(ℝ, R) Rˣ)) f).val (x * expUnit (s • X), t)) s := by
  -- The Lie algebra of `Rˣ` is definitionally `R`, with the same real scalar action.
  have hexp (r : ℝ) : expUnit (r • X) = mulInvariantExp (I := 𝓘(ℝ, R)) (G := Rˣ)
      (r • (X : GroupLieAlgebra 𝓘(ℝ, R) Rˣ)) := (mulInvariantExp_eq_expUnit (r • X)).symm
  simp only [hexp]
  exact hasDerivAt_apply_mul_mulInvariantExp_smul (I := 𝓘(ℝ, R)) (G := Rˣ) X f x t s

/-- On the units of a complete normed real algebra `R`, the derived action of `X : R` differentiates
the archimedean component along `s ↦ x exp (s X)`. -/
theorem hasDerivAt_apply_mul_expUnit_smul_zero (X : R)
    (f : adelicSmoothFunctions 𝓘(ℝ, R) Rˣ D) (x : Rˣ) (t : D) :
    HasDerivAt (fun s : ℝ ↦ f.val (x * TauCeti.expUnit (s • X), t))
      ((derivedAction 𝓘(ℝ, R) Rˣ D
        (1 ⊗ₜ[ℝ] (X : GroupLieAlgebra 𝓘(ℝ, R) Rˣ)) f).val (x, t)) 0 := by
  simpa only [zero_smul, expUnit_zero, mul_one] using
    hasDerivAt_apply_mul_expUnit_smul X f x t 0

/-- **Iterated differences along a one-parameter subgroup.** On the units of a complete normed real
algebra `R`, the alternating `N`-th difference of `s ↦ f (x exp (s X), t)` at the integers
`0, …, N` is bounded by any bound for the `N`-th iterated derivative of `f` along `X` at the points
`(x exp (s X), t)` with `0 ≤ s ≤ N`. -/
theorem norm_alternating_sum_apply_mul_expUnit_le (X : R)
    (f : adelicSmoothFunctions 𝓘(ℝ, R) Rˣ D) (x : Rˣ) (t : D) (N : ℕ) {B : ℝ}
    (hB : ∀ s ∈ Set.Icc (0 : ℝ) N, ‖(((derivedAction 𝓘(ℝ, R) Rˣ D
      (1 ⊗ₜ[ℝ] (X : GroupLieAlgebra 𝓘(ℝ, R) Rˣ))) ^ N) f).val (x * expUnit (s • X), t)‖ ≤ B) :
    ‖∑ j ∈ Finset.range (N + 1),
      (-1 : ℂ) ^ j * N.choose j * f.val (x * expUnit ((j : ℝ) • X), t)‖ ≤ B := by
  -- The Lie algebra of `Rˣ` is definitionally `R`, with the same real scalar action.
  have hexp (r : ℝ) : expUnit (r • X) = mulInvariantExp (I := 𝓘(ℝ, R)) (G := Rˣ)
      (r • (X : GroupLieAlgebra 𝓘(ℝ, R) Rˣ)) := (mulInvariantExp_eq_expUnit (r • X)).symm
  simp only [hexp] at hB ⊢
  exact norm_alternating_sum_apply_mul_mulInvariantExp_le (I := 𝓘(ℝ, R)) (G := Rˣ) X f x t N hB

end Units

attribute [local instance] Matrix.l2OpNormedAlgebraReal

variable (n : Type*) [Fintype n] [DecidableEq n] (D : Type*) [Group D] [TopologicalSpace D]

/-- **The derived action of `𝔤𝔩ₙ(ℂ)`** on the smooth functions of finite level on `GLₙ(ℝ) × D`: the
derived action of the complexified Lie algebra of `GLₙ(ℝ)`, transported to complex matrices. -/
def matrixDerivedAction : Matrix n n ℂ →ₗ⁅ℂ⁆
    Module.End ℂ (adelicSmoothFunctions 𝓘(ℝ, Matrix n n ℝ) (GL n ℝ) D) :=
  (derivedAction 𝓘(ℝ, Matrix n n ℝ) (GL n ℝ) D).comp
    (Lie.complexGroupLieAlgebraGLLieEquiv n).symm.toLieHom

variable {n D}

/-- The action of a complex matrix is the derived action of the corresponding element of the
complexified Lie algebra. -/
theorem matrixDerivedAction_apply (M : Matrix n n ℂ) :
    matrixDerivedAction n D M = derivedAction 𝓘(ℝ, Matrix n n ℝ) (GL n ℝ) D
      ((Lie.complexGroupLieAlgebraGLLieEquiv n).symm M) :=
  (rfl)

/-- Use the derived action as the bracket of `𝔤𝔩ₙ(ℂ)` with functions on `GLₙ(ℝ) × D`. -/
instance instLieRingModuleMatrix :
    LieRingModule (Matrix n n ℂ) (adelicSmoothFunctions 𝓘(ℝ, Matrix n n ℝ) (GL n ℝ) D) :=
  LieRingModule.compLieHom _ (matrixDerivedAction n D)

/-- The smooth functions of finite level on `GLₙ(ℝ) × D` form a complex Lie module for `𝔤𝔩ₙ(ℂ)`. -/
instance instLieModuleMatrix :
    LieModule ℂ (Matrix n n ℂ) (adelicSmoothFunctions 𝓘(ℝ, Matrix n n ℝ) (GL n ℝ) D) :=
  LieModule.compLieHom _ (matrixDerivedAction n D)

/-- Rewrite the bracket with a complex matrix in terms of the operator `matrixDerivedAction`. -/
theorem lie_eq_matrixDerivedAction (M : Matrix n n ℂ)
    (f : adelicSmoothFunctions 𝓘(ℝ, Matrix n n ℝ) (GL n ℝ) D) :
    ⁅M, f⁆ = matrixDerivedAction n D M f :=
  (rfl)

/-- Finiteness under the centre of `U(𝔤𝔩ₙ(ℂ))` is finiteness under the centre of the enveloping
algebra of the complexified Lie algebra of `GLₙ(ℝ)`. -/
theorem isCenterFinite_matrix_iff {f : adelicSmoothFunctions 𝓘(ℝ, Matrix n n ℝ) (GL n ℝ) D} :
    UniversalEnvelopingAlgebra.IsCenterFinite ℂ (Matrix n n ℂ) f ↔
      UniversalEnvelopingAlgebra.IsCenterFinite ℂ
        (ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, Matrix n n ℝ) (GL n ℝ)) f := by
  refine ⟨fun hf ↦ hf.map_of_map_lie (Lie.complexGroupLieAlgebraGLLieEquiv n).symm .id
      fun M v ↦ ?_,
    fun hf ↦ hf.map_of_map_lie (Lie.complexGroupLieAlgebraGLLieEquiv n) .id fun X v ↦ ?_⟩
  · rw [LinearMap.id_apply, LinearMap.id_apply, lie_eq_matrixDerivedAction,
      matrixDerivedAction_apply, lie_eq_derivedAction]
  · rw [LinearMap.id_apply, LinearMap.id_apply, lie_eq_matrixDerivedAction,
      matrixDerivedAction_apply, LieEquiv.symm_apply_apply, lie_eq_derivedAction]

/-- The bracket with a real matrix `X` is the derived action of `1 ⊗ X`. -/
theorem lie_map_algebraMap_eq_derivedAction (X : Matrix n n ℝ)
    (f : adelicSmoothFunctions 𝓘(ℝ, Matrix n n ℝ) (GL n ℝ) D) :
    ⁅X.map (algebraMap ℝ ℂ), f⁆ = derivedAction 𝓘(ℝ, Matrix n n ℝ) (GL n ℝ) D
      (1 ⊗ₜ[ℝ] (X : GroupLieAlgebra 𝓘(ℝ, Matrix n n ℝ) (GL n ℝ))) f := by
  rw [lie_eq_matrixDerivedAction, matrixDerivedAction_apply]
  -- `X` is used as an element of the Lie algebra of `GLₙ(ℝ)`, which is definitionally
  -- `Matrix n n ℝ`; `rw` does not see through this identification.
  exact congrArg (derivedAction 𝓘(ℝ, Matrix n n ℝ) (GL n ℝ) D · f)
    (Lie.complexGroupLieAlgebraGLLieEquiv_symm_map X)

/-- **A real matrix `X` acts by differentiation along `s ↦ x exp (s X)`**, with the finite component
fixed. -/
theorem hasDerivAt_apply_mul_expUnit_smul_zero_lie_map_algebraMap (X : Matrix n n ℝ)
    (f : adelicSmoothFunctions 𝓘(ℝ, Matrix n n ℝ) (GL n ℝ) D) (x : GL n ℝ) (t : D) :
    HasDerivAt (fun s : ℝ ↦ f.val (x * TauCeti.expUnit (s • X), t))
      ((⁅X.map (algebraMap ℝ ℂ), f⁆ : adelicSmoothFunctions 𝓘(ℝ, Matrix n n ℝ) (GL n ℝ) D).val
        (x, t)) 0 := by
  rw [lie_map_algebraMap_eq_derivedAction]
  exact hasDerivAt_apply_mul_expUnit_smul_zero X f x t

end TauCeti.adelicSmoothFunctions
