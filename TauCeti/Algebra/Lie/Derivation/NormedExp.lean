/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Derivation.Basic
public import Mathlib.Algebra.Lie.AdjointAction.Derivation
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.Algebra.Lie.Hom
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Normed.Algebra.Derivation.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# The exponential of a derivation of a finite-dimensional real or complex Lie algebra

Let `L` be a finite-dimensional Lie algebra over `𝕜 = ℝ` or `ℂ` and `D` a derivation of `L`. The
exponential series `exp D = ∑ Dⁿ / n!` converges in the endomorphisms of `L`, whatever norm is
used, and its sum is an automorphism of the Lie algebra `L`, by the Leibniz rule. This file defines
it as `LieDerivation.normedExp D : L ≃ₗ⁅𝕜⁆ L`. No nilpotency is assumed, unlike for Mathlib's
`LieDerivation.exp`; and `L` carries no norm or topology, the exponential being characterized by its
matrix: in every basis of `L`, the matrix of `D.normedExp` is the matrix exponential of the matrix
of `D` (`LieDerivation.toMatrix_normedExp`).

For `D = ad x` this is the inner automorphism `e^{ad x}` of `L`.

## Main definitions

* `LieDerivation.normedExp`: the exponential of a derivation, as a Lie algebra automorphism.

## Main results

* `LieDerivation.toMatrix_normedExp`: the matrix of `D.normedExp` in a basis is the matrix
  exponential of the matrix of `D`.
* `LieDerivation.eq_normedExp_of_toMatrix_eq`: that property in one basis determines `D.normedExp`.
* `LieDerivation.normedExp_apply_of_apply_eq_smul`: if `D x = μ • x`, then
  `D.normedExp x = NormedSpace.exp μ • x`.
* `LieDerivation.symm_normedExp`: the inverse of `D.normedExp` is `(-D).normedExp`.
* `LieEquiv.conj_normedExp_ad`: an isomorphism `e` carries `e^{ad x}` to `e^{ad (e x)}`.
-/

public section

open Module

namespace LieDerivation

variable {𝕜 L : Type*} [RCLike 𝕜] [LieRing L] [LieAlgebra 𝕜 L] [FiniteDimensional 𝕜 L]

variable (𝕜 L) in
/-- An auxiliary norm on `L`, transported from coordinates, in which exponentials are computed. -/
@[reducible]
private noncomputable def auxNormedAddCommGroup : NormedAddCommGroup L :=
  NormedAddCommGroup.induced L _ (finBasis 𝕜 L).equivFun (finBasis 𝕜 L).equivFun.injective

variable (𝕜 L) in
/-- The normed space structure of `auxNormedAddCommGroup`. -/
@[reducible]
private noncomputable def auxNormedSpace :
    let _ := auxNormedAddCommGroup 𝕜 L
    NormedSpace 𝕜 L :=
  let _ := auxNormedAddCommGroup 𝕜 L
  NormedSpace.induced 𝕜 L _ (finBasis 𝕜 L).equivFun

/-- **The exponential of a derivation** `D` of a finite-dimensional Lie algebra over `ℝ` or `ℂ`, as
an automorphism of the Lie algebra. It is computed for an auxiliary norm on `L`; it does not depend
on the norm, since its matrix in every basis is the matrix exponential of the matrix of `D`
(`LieDerivation.toMatrix_normedExp`). For a nilpotent `D` compare Mathlib's
`LieDerivation.exp`. -/
noncomputable def normedExp (D : LieDerivation 𝕜 L L) : L ≃ₗ⁅𝕜⁆ L :=
  let _ := auxNormedAddCommGroup 𝕜 L
  let _ := auxNormedSpace 𝕜 L
  have : CompleteSpace L := FiniteDimensional.completeSpace 𝕜 L
  let D' : L →L[𝕜] L := LinearMap.toContinuousLinearMap (D : L →ₗ[𝕜] L)
  { D'.expEquiv.toLinearEquiv with
    map_lie' := fun {v w} ↦ by
      -- The bracket, as a continuous bilinear map.
      let br : L →L[𝕜] L →L[𝕜] L := LinearMap.toContinuousLinearMap
        ((LinearMap.toContinuousLinearMap : Module.End 𝕜 L ≃ₗ[𝕜] (L →L[𝕜] L)).toLinearMap ∘ₗ
          (LieAlgebra.ad 𝕜 L : L →ₗ[𝕜] Module.End 𝕜 L))
      have hbr (v w : L) : br v w = ⁅v, w⁆ := by simp [br]
      have h := ContinuousLinearMap.exp_apply_apply_of_leibniz br (D₁ := D') (D₂ := D') (D₃ := D')
        (fun a b ↦ by simp [hbr, D', D.apply_lie_eq_add, add_comm]) v w
      simpa [hbr] using h }

/-- `D.normedExp` is the operator exponential of `D` for the auxiliary norm. -/
private theorem normedExp_apply (D : LieDerivation 𝕜 L L) (x : L) :
    let _ := auxNormedAddCommGroup 𝕜 L
    let _ := auxNormedSpace 𝕜 L
    D.normedExp x = NormedSpace.exp (LinearMap.toContinuousLinearMap (D : L →ₗ[𝕜] L)) x :=
  let _ := auxNormedAddCommGroup 𝕜 L
  let _ := auxNormedSpace 𝕜 L
  have : CompleteSpace L := FiniteDimensional.completeSpace 𝕜 L
  (LinearMap.toContinuousLinearMap (D : L →ₗ[𝕜] L)).expEquiv_apply x

/-- **The matrix of the exponential of a derivation.** In every basis of `L`, the matrix of
`D.normedExp` is the matrix exponential of the matrix of `D`. -/
theorem toMatrix_normedExp (D : LieDerivation 𝕜 L L) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι 𝕜 L) :
    LinearMap.toMatrix b b (D.normedExp : L →ₗ[𝕜] L) =
      NormedSpace.exp (LinearMap.toMatrix b b (D : L →ₗ[𝕜] L)) := by
  let _ := auxNormedAddCommGroup 𝕜 L
  let _ := auxNormedSpace 𝕜 L
  have h : (D.normedExp : L →ₗ[𝕜] L) =
      (NormedSpace.exp (LinearMap.toContinuousLinearMap (D : L →ₗ[𝕜] L)) : L →L[𝕜] L) :=
    LinearMap.ext D.normedExp_apply
  rw [h]
  exact ContinuousLinearMap.toMatrix_exp b (LinearMap.toContinuousLinearMap (D : L →ₗ[𝕜] L))

/-- The exponential of a derivation `D` is determined by its matrix in one basis: a Lie algebra
automorphism whose matrix in some basis is the matrix exponential of the matrix of `D` is
`D.normedExp`. -/
theorem eq_normedExp_of_toMatrix_eq {D : LieDerivation 𝕜 L L} {φ : L ≃ₗ⁅𝕜⁆ L} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (b : Basis ι 𝕜 L)
    (h : LinearMap.toMatrix b b (φ : L →ₗ[𝕜] L) =
      NormedSpace.exp (LinearMap.toMatrix b b (D : L →ₗ[𝕜] L))) : φ = D.normedExp :=
  LieEquiv.ext fun x ↦ LinearMap.congr_fun
    ((LinearMap.toMatrix b b).injective (h.trans (D.toMatrix_normedExp b).symm)) x

/-- **The exponential of a derivation acts exponentially on eigenvectors**: if `D x = μ • x`, then
`D.normedExp x = NormedSpace.exp μ • x`. -/
theorem normedExp_apply_of_apply_eq_smul (D : LieDerivation 𝕜 L L) {x : L} {μ : 𝕜}
    (hx : D x = μ • x) : D.normedExp x = NormedSpace.exp μ • x := by
  let _ := auxNormedAddCommGroup 𝕜 L
  let _ := auxNormedSpace 𝕜 L
  have : CompleteSpace L := FiniteDimensional.completeSpace 𝕜 L
  exact (D.normedExp_apply x).trans <| ContinuousLinearMap.exp_apply_of_apply_eq_smul
    (LinearMap.toContinuousLinearMap (D : L →ₗ[𝕜] L)) hx

/-- The exponential of a derivation fixes its kernel. -/
theorem normedExp_apply_of_apply_eq_zero (D : LieDerivation 𝕜 L L) {x : L} (hx : D x = 0) :
    D.normedExp x = x := by
  simpa using D.normedExp_apply_of_apply_eq_smul (μ := 0) (by rw [hx, zero_smul])

/-- The exponential of the zero derivation is the identity. -/
@[simp]
theorem normedExp_zero : (0 : LieDerivation 𝕜 L L).normedExp = LieEquiv.refl :=
  LieEquiv.ext fun _ ↦ normedExp_apply_of_apply_eq_zero _ rfl

/-- The inverse of the exponential of `D` is the exponential of `-D`. -/
theorem symm_normedExp (D : LieDerivation 𝕜 L L) : D.normedExp.symm = (-D).normedExp := by
  let _ := auxNormedAddCommGroup 𝕜 L
  let _ := auxNormedSpace 𝕜 L
  have : CompleteSpace L := FiniteDimensional.completeSpace 𝕜 L
  refine LieEquiv.ext fun x ↦ ?_
  rw [LieEquiv.symm_apply_eq]
  -- `exp (-D)` is the inverse of the operator `exp D`.
  let D' := LinearMap.toContinuousLinearMap (D : L →ₗ[𝕜] L)
  have h : LinearMap.toContinuousLinearMap ((-D : LieDerivation 𝕜 L L) : L →ₗ[𝕜] L) = -D' := by
    ext
    simp [D']
  rw [normedExp_apply, normedExp_apply, h, ← D'.expEquiv_symm_apply, ← D'.expEquiv_apply,
    D'.expEquiv.apply_symm_apply]

variable {L' : Type*} [LieRing L'] [LieAlgebra 𝕜 L'] [FiniteDimensional 𝕜 L']

/-- **Transport of the exponential of a derivation.** If an isomorphism `e : L ≃ L'` intertwines the
derivations `D` and `D'`, then it carries the exponential of `D` to that of `D'`. -/
theorem _root_.LieEquiv.conj_normedExp (e : L ≃ₗ⁅𝕜⁆ L') {D : LieDerivation 𝕜 L L}
    {D' : LieDerivation 𝕜 L' L'} (h : ∀ x, D' (e x) = e (D x)) :
    e.conj D.normedExp = D'.normedExp := by
  let b := finBasis 𝕜 L
  refine eq_normedExp_of_toMatrix_eq (b.map e.toLinearEquiv) ?_
  have h₁ : LinearMap.toMatrix (b.map e.toLinearEquiv) (b.map e.toLinearEquiv)
      (e.conj D.normedExp : L' →ₗ[𝕜] L') =
        LinearMap.toMatrix b b (D.normedExp : L →ₗ[𝕜] L) := by
    ext i j
    simp only [LinearMap.toMatrix_apply, Basis.map_apply, Basis.map_repr]
    exact congrArg (fun y ↦ b.repr y i)
      (show e.symm (e.conj D.normedExp (e (b j))) = D.normedExp (b j) by simp)
  have h₂ : LinearMap.toMatrix (b.map e.toLinearEquiv) (b.map e.toLinearEquiv)
      (D' : L' →ₗ[𝕜] L') = LinearMap.toMatrix b b (D : L →ₗ[𝕜] L) := by
    ext i j
    simp only [LinearMap.toMatrix_apply, Basis.map_apply, Basis.map_repr]
    exact congrArg (fun y ↦ b.repr y i) (show e.symm (D' (e (b j))) = D (b j) by simp [h])
  rw [h₁, h₂, toMatrix_normedExp]

/-- An isomorphism `e` of Lie algebras carries the inner automorphism `e^{ad x}` to
`e^{ad (e x)}`. -/
theorem _root_.LieEquiv.conj_normedExp_ad (e : L ≃ₗ⁅𝕜⁆ L') (x : L) :
    e.conj (ad 𝕜 L x).normedExp = (ad 𝕜 L' (e x)).normedExp :=
  e.conj_normedExp fun y ↦ by simpa using (e.map_lie x y).symm

end LieDerivation
