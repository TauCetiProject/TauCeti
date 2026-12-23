/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Matrix
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Geometry.Lie.Subgroup.Unitary.LieAlgebra
public import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Unitary

/-!
# The Lie algebra of `O(n)` in the complex matrices

The Lie algebra of the real orthogonal group `O(n)` consists of the skew-symmetric real matrices
(`Unitary.lieAlgebraEquiv`). This file defines the homomorphism of real Lie algebras
`Lie O(n) → 𝔤𝔩ₙ(ℂ)` obtained by regarding a real matrix as a complex one, which is the differential
at `1` of the inclusion of `O(n)` in the complex matrices. It is the differentiated inclusion
`Lie K → 𝔤` for the pair `(𝔤𝔩ₙ(ℂ), O(n))` of `GLₙ(ℝ)`, with respect to which
`(𝔤𝔩ₙ(ℂ), O(n))`-modules are compatible (`TauCeti.GKModule.IsCompatible`).

## Main declarations

* `TauCeti.orthogonalLieInclusion n`: the inclusion `Lie O(n) → 𝔤𝔩ₙ(ℂ)`.
* `TauCeti.orthogonalLieInclusion_lie`: it preserves brackets.
* `TauCeti.trace_orthogonalLieInclusion`: its image consists of matrices of trace zero.
* `TauCeti.mfderiv_orthogonalComplexMatrix_one_apply`: it is the differential at `1` of
  `g ↦ TauCeti.orthogonalComplexMatrix g`.
-/

public section

noncomputable section

open Manifold Matrix
open scoped ContDiff Matrix.Norms.Operator

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti

attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar

variable {n : Type*} [Fintype n] [DecidableEq n]

variable (n) in
/-- The inclusion `Lie O(n) → 𝔤𝔩ₙ(ℂ)`: a tangent vector at `1` is a real skew-symmetric matrix,
regarded as a complex matrix. It is the differential at `1` of the inclusion of `O(n)` in the
complex matrices (`TauCeti.mfderiv_orthogonalComplexMatrix_one_apply`) and it preserves brackets
(`TauCeti.orthogonalLieInclusion_lie`). -/
def orthogonalLieInclusion :
    GroupLieAlgebra (Unitary.model (Matrix n n ℝ)) (orthogonalGroup n ℝ) →ₗ[ℝ] Matrix n n ℂ :=
  (Complex.ofRealAm.mapMatrix (m := n)).toLinearMap ∘ₗ
    (skewAdjoint.lieSubalgebra ℝ (Matrix n n ℝ)).toSubmodule.subtype ∘ₗ
      (Unitary.lieAlgebraEquiv (Matrix n n ℝ)).toLinearEquiv.toLinearMap

/-- The entries of the complex matrix of a tangent vector are those of its real matrix. -/
@[simp]
theorem orthogonalLieInclusion_apply
    (ξ : GroupLieAlgebra (Unitary.model (Matrix n n ℝ)) (orthogonalGroup n ℝ)) :
    orthogonalLieInclusion n ξ =
      (Unitary.lieAlgebraEquiv (Matrix n n ℝ) ξ : Matrix n n ℝ).map (↑) :=
  (rfl)

/-- The inclusion `Lie O(n) → 𝔤𝔩ₙ(ℂ)` is a homomorphism of real Lie algebras. -/
theorem orthogonalLieInclusion_lie
    (ξ η : GroupLieAlgebra (Unitary.model (Matrix n n ℝ)) (orthogonalGroup n ℝ)) :
    orthogonalLieInclusion n ⁅ξ, η⁆ =
      ⁅orthogonalLieInclusion n ξ, orthogonalLieInclusion n η⁆ := by
  simp only [orthogonalLieInclusion_apply, LieEquiv.map_lie, LieSubalgebra.coe_bracket]
  exact (Complex.ofRealAm.mapMatrix (m := n)).toLieHom.map_lie _ _

/-- The matrices in the image of `Lie O(n) → 𝔤𝔩ₙ(ℂ)` have trace zero, since they are
skew-symmetric. -/
theorem trace_orthogonalLieInclusion
    (ξ : GroupLieAlgebra (Unitary.model (Matrix n n ℝ)) (orthogonalGroup n ℝ)) :
    (orthogonalLieInclusion n ξ).trace = 0 := by
  have h := congrArg Matrix.trace <| skewAdjoint.mem_iff.1 <| skewAdjoint.mem_lieSubalgebra.1
    (Unitary.lieAlgebraEquiv (Matrix n n ℝ) ξ).property
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, trace_transpose, trace_neg,
    self_eq_neg] at h
  rw [orthogonalLieInclusion_apply]
  simp only [trace, diag_apply, map_apply] at h ⊢
  exact_mod_cast h

/-- **`TauCeti.orthogonalLieInclusion` is the differentiated inclusion**: it is the differential at
`1` of the map `O(n) → 𝔤𝔩ₙ(ℂ)` taking `g` to its complex matrix. -/
theorem mfderiv_orthogonalComplexMatrix_one_apply
    (ξ : GroupLieAlgebra (Unitary.model (Matrix n n ℝ)) (orthogonalGroup n ℝ)) :
    mfderiv (Unitary.model (Matrix n n ℝ)) 𝓘(ℝ, Matrix n n ℂ)
      (fun g : orthogonalGroup n ℝ ↦ (orthogonalComplexMatrix g : Matrix n n ℂ)) 1 ξ =
        orthogonalLieInclusion n ξ := by
  let L : Matrix n n ℝ →L[ℝ] Matrix n n ℂ :=
    (Complex.ofRealAm.mapMatrix (m := n)).toLinearMap.toContinuousLinearMap
  have hL (A : Matrix n n ℝ) : L A = A.map (↑) := by
    simp only [L, LinearMap.coe_toContinuousLinearMap', AlgHom.toLinearMap_apply,
      AlgHom.mapMatrix_apply, Complex.ofRealAm_coe]
  have h := mfderiv_congr (I := Unitary.model (Matrix n n ℝ)) (I' := 𝓘(ℝ, Matrix n n ℂ)) (x := 1)
    (f := fun g : orthogonalGroup n ℝ ↦ (orthogonalComplexMatrix g : Matrix n n ℂ))
    (f' := fun g ↦ L g) (funext fun g ↦ by rw [coe_orthogonalComplexMatrix, hL])
  refine ((DFunLike.congr_fun h ξ).trans
    (Unitary.mfderiv_comp_val_one_apply L.differentiableAt ξ)).trans ?_
  rw [L.fderiv, hL, orthogonalLieInclusion_apply]

end TauCeti
