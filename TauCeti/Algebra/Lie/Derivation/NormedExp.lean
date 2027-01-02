/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Derivation.Basic
public import Mathlib.Algebra.Lie.AdjointAction.Derivation
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.Topology.Algebra.Lie.Automorphism
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Matrix.Exponential.EuclideanCLM
import TauCeti.Analysis.Normed.Algebra.Derivation.Exponential
import TauCeti.Analysis.Normed.Algebra.NilpotentExponential.Basic
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.LinearAlgebra.Matrix.ToLin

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

* `LieDerivation.linearEquiv_normedExp_apply`: `D.normedExp` is the operator exponential of `D` for
  every norm on `L`.
* `LieDerivation.lieEquivToUnits_normedExp`: in the realization of the automorphisms of `L` as
  units of an operator algebra, `D.normedExp` is the operator exponential of `D`.
* `LinearEquiv.exists_lieDerivation_iff_forall_exp_smul`: an operator is a derivation exactly
  when its one-parameter group consists of automorphisms.
* `LieDerivation.toMatrix_normedExp`: the matrix of `D.normedExp` in a basis is the matrix
  exponential of the matrix of `D`.
* `LieDerivation.eq_normedExp_of_toMatrix_eq`: that property in one basis determines `D.normedExp`.
* `Module.Basis.exists_lieDerivation_toMatrix_eq_iff_forall_exp_smul`: in a basis, a matrix is the
  matrix of a derivation exactly when its one-parameter group consists of matrices of automorphisms.
* `LieDerivation.normedExp_eq_exp`: for a nilpotent derivation, `D.normedExp` is Mathlib's finite
  exponential `LieDerivation.exp`.
* `LieDerivation.normedExp_apply_of_apply_eq_smul`: if `D x = μ • x`, then
  `D.normedExp x = NormedSpace.exp μ • x`.
* `LieDerivation.symm_normedExp`: the inverse of `D.normedExp` is `(-D).normedExp`.
* `LieDerivation.hasDerivAt_normedExp_smul_apply`: the derivative of `t ↦ exp (t D) x` is
  `exp (t D) (D x)`, read through a linear map to a normed space.
* `LieDerivation.eq_of_forall_normedExp_smul_eq`: a derivation is determined by its one-parameter
  group.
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
(`LieDerivation.toMatrix_normedExp`). For a nilpotent `D` it is Mathlib's `LieDerivation.exp`
(`LieDerivation.normedExp_eq_exp`). -/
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

/-- A linear map intertwining a derivation with a bounded operator on a Banach space
also intertwines their exponentials. -/
theorem linearMap_normedExp_apply_eq_exp (D : LieDerivation 𝕜 L L) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] (f : L →ₗ[𝕜] E)
    {A : E →L[𝕜] E} (h : ∀ x, A (f x) = f (D x)) (x : L) :
    f (D.normedExp x) = NormedSpace.exp A (f x) := by
  let _ := auxNormedAddCommGroup 𝕜 L
  let _ := auxNormedSpace 𝕜 L
  have : CompleteSpace L := FiniteDimensional.completeSpace 𝕜 L
  rw [D.normedExp_apply x]
  exact DFunLike.congr_fun (ContinuousLinearMap.comp_exp_of_comp_eq
    (LinearMap.toContinuousLinearMap f)
    (A := LinearMap.toContinuousLinearMap (D : L →ₗ[𝕜] L)) (B := A)
    (ContinuousLinearMap.ext fun y ↦ (h y).symm)) x

/-- **`D.normedExp` is the operator exponential of `D`**, for every norm: if a linear equivalence
`e` of `L` with a normed space `E` intertwines `D` with the operator `A` of `E`, then it intertwines
`D.normedExp` with `exp A`. For `E = L` with some norm and `e` the identity, `D.normedExp` is the
exponential of `D` as an operator on that normed space. -/
theorem linearEquiv_normedExp_apply (D : LieDerivation 𝕜 L L) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (e : L ≃ₗ[𝕜] E) {A : E →L[𝕜] E} (h : ∀ x, A (e x) = e (D x)) (x : L) :
    e (D.normedExp x) = NormedSpace.exp A (e x) := by
  have : FiniteDimensional 𝕜 E := Module.Finite.equiv e
  have : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  exact D.linearMap_normedExp_apply_eq_exp e.toLinearMap h x

/-- In the realization of the automorphisms of `L` as units of the algebra of operators on a normed
space `E`, the exponential of a derivation `D` is the exponential of the operator `A` of `E`
corresponding to `D`. -/
theorem lieEquivToUnits_normedExp (D : LieDerivation 𝕜 L L) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] (e : L ≃ₗ[𝕜] E) {A : E →L[𝕜] E}
    (h : ∀ x, A (e x) = e (D x)) :
    (e.lieEquivToUnits D.normedExp : E →L[𝕜] E) = NormedSpace.exp A :=
  ContinuousLinearMap.ext fun x ↦ by simp [D.linearEquiv_normedExp_apply e h]

/-- **The one-parameter groups of automorphisms are generated by the derivations**: the operators
`exp (t A)` are Lie algebra automorphisms for all scalars `t` exactly when `A` is a derivation. As
`L` carries no topology, `A` is an operator on a normed space `E`, and `e` is a linear equivalence
of `L` with `E`; for `E = L` with some norm, `e` is the identity. -/
theorem _root_.LinearEquiv.exists_lieDerivation_iff_forall_exp_smul {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (e : L ≃ₗ[𝕜] E) {A : E →L[𝕜] E} :
    (∃ D : LieDerivation 𝕜 L L, ∀ x, A (e x) = e (D x)) ↔
      ∀ t : 𝕜, ∃ g : L ≃ₗ⁅𝕜⁆ L, ∀ x, NormedSpace.exp (t • A) (e x) = e (g x) := by
  refine ⟨fun ⟨D, hD⟩ t ↦ ⟨(t • D).normedExp, fun x ↦
    ((t • D).linearEquiv_normedExp_apply e (fun y ↦ by simp [hD]) x).symm⟩, fun hA ↦ ?_⟩
  have : FiniteDimensional 𝕜 E := Module.Finite.equiv e
  have : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  -- The bracket, as a continuous bilinear map on `E`.
  let β : E →L[𝕜] E →L[𝕜] E := LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : Module.End 𝕜 E ≃ₗ[𝕜] (E →L[𝕜] E)).toLinearMap ∘ₗ
      e.conj.toLinearMap ∘ₗ (LieAlgebra.ad 𝕜 L : L →ₗ[𝕜] Module.End 𝕜 L) ∘ₗ e.symm.toLinearMap)
  have hβ (x y : L) : β (e x) (e y) = e ⁅x, y⁆ := by simp [β, LinearEquiv.conj_apply]
  have hleib (x y : L) : A (β (e x) (e y)) = β (A (e x)) (e y) + β (e x) (A (e y)) := by
    refine ContinuousLinearMap.leibniz_of_forall_exp_smul_apply_apply β fun t ↦ ?_
    obtain ⟨g, hg⟩ := hA t
    rw [hβ, hg, hg, hg, hβ, LieEquiv.map_lie]
  let D₀ : L →ₗ[𝕜] L := e.symm.toLinearMap ∘ₗ (A : E →ₗ[𝕜] E) ∘ₗ e.toLinearMap
  have hD₀ (x : L) : A (e x) = e (D₀ x) := by simp [D₀]
  refine ⟨⟨D₀, fun x y ↦ e.injective ?_⟩, hD₀⟩
  rw [← hD₀, ← hβ, hleib, hD₀, hD₀, hβ, hβ, ← map_add, ← lie_skew (D₀ x) y, neg_add_eq_sub]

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

omit [FiniteDimensional 𝕜 L] in
open Matrix in
/-- **The one-parameter groups of automorphisms are generated by the derivations**, in matrix
form: in a basis `b` of `L`, a matrix `Z` is the matrix of a derivation exactly when every
`exp (t • Z)` is the matrix of a Lie algebra automorphism. -/
theorem _root_.Module.Basis.exists_lieDerivation_toMatrix_eq_iff_forall_exp_smul {ι : Type*}
    [Fintype ι] [DecidableEq ι] (b : Basis ι 𝕜 L) {Z : Matrix ι ι 𝕜} :
    (∃ D : LieDerivation 𝕜 L L, LinearMap.toMatrix b b (D : L →ₗ[𝕜] L) = Z) ↔
      ∀ t : 𝕜, ∃ g : L ≃ₗ⁅𝕜⁆ L,
        NormedSpace.exp (t • Z) = LinearMap.toMatrix b b (g : L →ₗ[𝕜] L) := by
  have : FiniteDimensional 𝕜 L := .of_basis b
  refine ⟨fun ⟨D, hD⟩ t ↦ ⟨(t • D).normedExp, ?_⟩, fun hZ ↦ ?_⟩
  · rw [toMatrix_normedExp, coe_smul_linearMap, map_smul, hD]
  let e : L ≃ₗ[𝕜] EuclideanSpace 𝕜 ι := b.equivFun.trans (WithLp.linearEquiv 2 𝕜 (ι → 𝕜)).symm
  have he (x : L) : e x = WithLp.toLp 2 (b.equivFun x) := by
    simp [e]
  have hmul (f : Module.End 𝕜 L) (x : L) :
      LinearMap.toMatrix b b f *ᵥ b.equivFun x = b.equivFun (f x) := by
    simpa using LinearMap.toMatrix_mulVec_repr b b f x
  obtain ⟨D, hD⟩ := (e.exists_lieDerivation_iff_forall_exp_smul
    (A := Matrix.toEuclideanCLM (n := ι) (𝕜 := 𝕜) Z)).mpr fun t ↦ by
      obtain ⟨g, hg⟩ := hZ t
      refine ⟨g, fun x ↦ ?_⟩
      rw [← map_smul, ← Matrix.toEuclideanCLM_exp, hg, he, he, Matrix.toEuclideanCLM_toLp, hmul]
      simp
  refine ⟨D, Matrix.ext_iff_mulVec.2 fun v ↦ ?_⟩
  obtain ⟨x, rfl⟩ := b.equivFun.surjective v
  have h := congr_arg WithLp.ofLp (hD x)
  rw [he, he, Matrix.ofLp_toEuclideanCLM] at h
  rw [hmul]
  simpa using h.symm

/-- **For a nilpotent derivation, the analytic exponential is the finite exponential**
`LieDerivation.exp` of Mathlib. -/
theorem normedExp_eq_exp [Module ℚ L] (D : LieDerivation 𝕜 L L) (h : IsNilpotent D.toLinearMap) :
    D.normedExp = D.exp h := by
  let b := finBasis 𝕜 L
  have h' : IsNilpotent (LinearMap.toMatrixAlgEquiv b D.toLinearMap) := h.map _
  refine (eq_normedExp_of_toMatrix_eq b ?_).symm
  rw [exp_apply, ← LinearMap.toMatrixAlgEquiv_eq_toMatrix, ← LinearMap.toMatrixAlgEquiv_eq_toMatrix,
    h.map_exp (LinearMap.toMatrixAlgEquiv b), h'.normedSpace_exp_eq_exp]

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
@[simp]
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

/-- **The derivative of a one-parameter group of automorphisms.** The orbit `s ↦ exp (s D) x` has
derivative `exp (t D) (D x)` at `t`. As `L` carries no topology, this is stated after applying a
linear map `f` from `L` to a normed space. -/
theorem hasDerivAt_normedExp_smul_apply (D : LieDerivation 𝕜 L L) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] (f : L →ₗ[𝕜] F) (x : L) (t : 𝕜) :
    HasDerivAt (fun s : 𝕜 ↦ f ((s • D).normedExp x)) (f ((t • D).normedExp (D x))) t := by
  let _ := auxNormedAddCommGroup 𝕜 L
  let _ := auxNormedSpace 𝕜 L
  have : CompleteSpace L := FiniteDimensional.completeSpace 𝕜 L
  let D' := LinearMap.toContinuousLinearMap (D : L →ₗ[𝕜] L)
  have hD' (s : 𝕜) :
      LinearMap.toContinuousLinearMap ((s • D : LieDerivation 𝕜 L L) : L →ₗ[𝕜] L) = s • D' := by
    ext
    simp [D']
  have h (s : 𝕜) (y : L) : (s • D).normedExp y = NormedSpace.exp (s • D') y := by
    rw [normedExp_apply, hD']
  simp only [h]
  simpa [D', Function.comp_def] using
    (LinearMap.toContinuousLinearMap f).hasFDerivAt.comp_hasDerivAt t
      (D'.hasDerivAt_exp_smul_apply t x)

/-- A derivation is determined by the one-parameter group `t ↦ exp (t D)` it generates. -/
theorem eq_of_forall_normedExp_smul_eq {D D' : LieDerivation 𝕜 L L}
    (h : ∀ t : 𝕜, (t • D).normedExp = (t • D').normedExp) : D = D' := by
  refine LieDerivation.ext fun x ↦ (finBasis 𝕜 L).equivFun.injective ?_
  have hD := D.hasDerivAt_normedExp_smul_apply (finBasis 𝕜 L).equivFun.toLinearMap x 0
  simp only [h] at hD
  simpa using hD.unique (D'.hasDerivAt_normedExp_smul_apply (finBasis 𝕜 L).equivFun.toLinearMap x 0)

variable {L' : Type*} [LieRing L'] [LieAlgebra 𝕜 L'] [FiniteDimensional 𝕜 L']

/-- A linear map intertwining two derivations also intertwines their exponentials. -/
theorem linearMap_normedExp_apply (D : LieDerivation 𝕜 L L) {D' : LieDerivation 𝕜 L' L'}
    (f : L →ₗ[𝕜] L') (h : ∀ x, D' (f x) = f (D x)) (x : L) :
    f (D.normedExp x) = D'.normedExp (f x) := by
  let _ := auxNormedAddCommGroup 𝕜 L'
  let _ := auxNormedSpace 𝕜 L'
  have : CompleteSpace L' := FiniteDimensional.completeSpace 𝕜 L'
  rw [D'.normedExp_apply]
  exact D.linearMap_normedExp_apply_eq_exp f
    (A := LinearMap.toContinuousLinearMap (D' : L' →ₗ[𝕜] L')) h x

/-- **Transport of the exponential of a derivation.** If an isomorphism `e : L ≃ L'` intertwines the
derivations `D` and `D'`, then it carries the exponential of `D` to that of `D'`. -/
theorem _root_.LieEquiv.conj_normedExp (e : L ≃ₗ⁅𝕜⁆ L') {D : LieDerivation 𝕜 L L}
    {D' : LieDerivation 𝕜 L' L'} (h : ∀ x, D' (e x) = e (D x)) :
    e.conj D.normedExp = D'.normedExp := by
  refine LieEquiv.ext fun y ↦ ?_
  rw [LieEquiv.conj_apply]
  exact (D.linearMap_normedExp_apply e.toLinearEquiv.toLinearMap (D' := D') h
    (e.symm y)).trans (congrArg D'.normedExp (e.apply_symm_apply y))

/-- An isomorphism `e` of Lie algebras carries the inner automorphism `e^{ad x}` to
`e^{ad (e x)}`. -/
@[simp]
theorem _root_.LieEquiv.conj_normedExp_ad (e : L ≃ₗ⁅𝕜⁆ L') (x : L) :
    e.conj (ad 𝕜 L x).normedExp = (ad 𝕜 L' (e x)).normedExp :=
  e.conj_normedExp fun y ↦ by simpa using (e.map_lie x y).symm

end LieDerivation
