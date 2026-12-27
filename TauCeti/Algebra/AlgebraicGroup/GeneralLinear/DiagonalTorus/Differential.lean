/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Adjoint.RootSpace
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Differential

/-!
# The differential of the diagonal torus of the general linear group

The differential of the inclusion of the diagonal torus in `GL_n` is a map from the Lie algebra of
the torus to the `n × n` matrices. Its image contains the diagonal matrix units: `E_aa` is the
differential of the cocharacter `t ↦ diag(1, …, t, …, 1)` with `t` at the place `a`.

## Main result

* `TauCeti.GeneralLinear.matrixUnitTangent_self_mem_range_dualCotangentMap`: the image of the
  differential contains `E_aa`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Example 21.6.
-/

public section

universe u

namespace TauCeti.GeneralLinear

variable {R : Type u} [CommRing R] {n : ℕ}

/-- The diagonal matrix unit `E_aa` is in the image of the differential of the diagonal torus of
`GL_n`. -/
theorem matrixUnitTangent_self_mem_range_dualCotangentMap (a : Fin n) :
    matrixUnitTangent (k := R) a a ∈ LinearMap.range
      (Derivation.dualCotangentMap (diagonalTorusCoordinateMap (R := R) (N := n)).hom) := by
  -- `E_aa` is the image of the tangent vector `1` of `𝔾ₘ` under the cocharacter `ψ` of the torus
  -- with weight `1` at `a` and `0` elsewhere.
  let ψ := SplitTorus.cocharEquiv.symm
    fun b : ULift.{u} (Fin n) ↦ (Pi.single a 1 : Fin n → ℤ) b.down
  have hψ : ((BialgHom.id R _).cocharacter ψ).comp
      (diagonalTorusCoordinateMap (R := R) (N := n)).hom = weightCocharacter (Pi.single a 1) := by
    rw [BialgHom.cocharacter_id_comp, cocharacter_diagonalTorusCoordinateMap_cocharEquiv_symm]
  refine ⟨(Derivation.cotangentLinearEquiv (R := R) (B := R)).symm
    (derivationComp (B := R) ((BialgHom.id R _).cocharacter ψ)
      ((MultiplicativeGroup.tangentLinearEquiv (R := R) (B := R)).symm 1)), ?_⟩
  rw [Derivation.dualCotangentMap_cotangentLinearEquiv_symm, ← LinearMap.comp_apply,
    ← derivationComp_comp, hψ]
  apply (cotangentDualMatrixEquiv (k := R) (n := n)).injective
  rw [cotangentDualMatrixEquiv_matrixUnitTangent, cotangentDualMatrixEquiv_apply,
    LinearEquiv.apply_symm_apply, tangentMatrix_derivationComp_weightCocharacter,
    LinearEquiv.apply_symm_apply, ← Matrix.diagonal_single]
  exact congrArg Matrix.diagonal (funext fun b ↦ by simp [Pi.single_apply])

end TauCeti.GeneralLinear
