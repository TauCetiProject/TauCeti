/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Algebra.BigOperators.Finset.Pairs
public import Mathlib.Algebra.Star.UnitaryStarAlgAut
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.Topology.UniformSpace.Matrix
import TauCeti.Data.Matrix.DotProduct
import TauCeti.Topology.Algebra.Module.Determinant
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic

/-!
# Frobenius geometry and unitary conjugation on self-adjoint matrix subspaces

For `[RCLike 𝕜]`, `selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) 𝕜)` is the real symmetric
subspace at `𝕜 = ℝ` and the complex Hermitian subspace at `𝕜 = ℂ`. This file equips it uniformly
over `𝕜` with the ambient Frobenius norm and real inner product `⟪A, B⟫ = RCLike.re tr(B * A)` on
the subtype uniformity, builds `Matrix.UnitaryGroup.selfAdjointConj` as a real linear isometry
equivalence, and reads the subspace in real diagonal and strict upper coordinates. The Borel
structure and `volume` live in `TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.Basic`.

## Main declarations

* `TauCeti.selfAdjointMatrixNormedAddCommGroup`, `TauCeti.selfAdjointMatrixInnerProductSpace`.
* `selfAdjoint.coe_inner`, `selfAdjoint.isHermitian_coe`, `selfAdjoint.conjTranspose_coe`,
  `selfAdjoint.inner_eq_rclike_re_trace_mul`, `selfAdjoint.norm_sq_eq_rclike_re_trace_sq`.
* `selfAdjoint.inner_eq_re_star_dotProduct_mulVec_of_coe_eq_vecMulVec`: the inner product with a
  rank-one matrix `v v*` is the quadratic form at `v`.
* `Matrix.UnitaryGroup.selfAdjointConj`.
* `TauCeti.selfAdjointRealEquiv`: when `RCLike.I = 0`, the self-adjoint matrices over `𝕜` are the
  real symmetric matrices.
* `TauCeti.selfAdjointCoordinates` reads the real diagonal and strict upper entries.
* `TauCeti.selfAdjointDiagonal` embeds real diagonal entries as a self-adjoint diagonal matrix.
* `TauCeti.unitaryConjCoordinates` expresses unitary conjugation in these coordinates.
* `TauCeti.selfAdjointBasis`, indexed by `TauCeti.SelfAdjointCoordIndex`: the real basis dual to
  the real parts of the diagonal entries and the real coordinates of the entries above it.
-/

public section

noncomputable section

open Module
open scoped ComplexConjugate Matrix RealInnerProductSpace

namespace TauCeti
section instances
variable (p : ℕ) (𝕜 : Type*) [RCLike 𝕜]

/-! Scoped in `TauCeti.SelfAdjointMatrix` (and re-exported globally at `ℝ` and `ℂ`) so the global
`ℝ` instance elaborates `selfAdjoint.submodule` with `Real.instAddCommMonoid` rather than
`RCLike.toNormedAddCommGroup` and avoids `[RCLike ?𝕜]` branching on `ESeminormedAddMonoid`. -/

section Norm

variable (ι : Type*) [Fintype ι]

/-- The real self-adjoint matrix subspace over `𝕜` carries the ambient Frobenius norm rebuilt on
the subtype uniformity. -/
@[expose, instance_reducible] def selfAdjointMatrixNormedAddCommGroup :
    NormedAddCommGroup (selfAdjoint.submodule ℝ (Matrix (ι) (ι) 𝕜)) :=
  letI : NormedAddCommGroup (Matrix (ι) (ι) 𝕜) := Matrix.frobeniusNormedAddCommGroup
  letI base := Submodule.normedAddCommGroup (selfAdjoint.submodule ℝ (Matrix (ι) (ι) 𝕜))
  { base with toMetricSpace := base.toMetricSpace.replaceUniformity rfl }

end Norm

attribute [local instance] selfAdjointMatrixNormedAddCommGroup

/-- The real self-adjoint matrix subspace over `𝕜` carries the real Frobenius inner product
(`selfAdjoint.inner_eq_rclike_re_trace_mul`). -/
@[expose, instance_reducible] def selfAdjointMatrixInnerProductSpace :
    InnerProductSpace ℝ (selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) 𝕜)) :=
  letI : NormedAddCommGroup (Matrix (Fin p) (Fin p) 𝕜) := Matrix.frobeniusNormedAddCommGroup
  letI : NormedSpace ℝ (Matrix (Fin p) (Fin p) 𝕜) := Matrix.frobeniusNormedSpace
  letI : InnerProductSpace ℝ (Matrix (Fin p) (Fin p) 𝕜) := Matrix.frobeniusInnerProductSpace
  { __ := (inferInstance : Module ℝ (selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) 𝕜)))
    norm_smul_le r A := norm_smul_le r (A : Matrix (Fin p) (Fin p) 𝕜)
    inner A B := ⟪(A : Matrix (Fin p) (Fin p) 𝕜), (B : Matrix (Fin p) (Fin p) 𝕜)⟫
    norm_sq_eq_re_inner A :=
      InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℝ) (A : Matrix (Fin p) (Fin p) 𝕜)
    conj_inner_symm A B :=
      InnerProductSpace.conj_inner_symm (𝕜 := ℝ) (A : Matrix (Fin p) (Fin p) 𝕜) ↑B
    add_left A B C := by
      rw [Submodule.coe_add]
      exact InnerProductSpace.add_left (𝕜 := ℝ) (A : Matrix (Fin p) (Fin p) 𝕜) ↑B ↑C
    smul_left A B r := Matrix.frobenius_inner_smul_left r (A : Matrix (Fin p) (Fin p) 𝕜) ↑B }

attribute [local instance] selfAdjointMatrixInnerProductSpace

/-- Uniform additive group structure on the self-adjoint matrix subspace over `𝕜`. -/
theorem selfAdjointMatrixIsUniformAddGroup :
    IsUniformAddGroup (selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) 𝕜)) :=
  SeminormedAddCommGroup.to_isUniformAddGroup

/-- Second-countable topology on the self-adjoint matrix subspace over `𝕜`. -/
theorem selfAdjointMatrixSecondCountableTopology :
    SecondCountableTopology (selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) 𝕜)) :=
  letI : ProperSpace (selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) 𝕜)) :=
    FiniteDimensional.proper ℝ _
  secondCountable_of_proper

/-- Completeness of the self-adjoint matrix subspace over `𝕜`. -/
theorem selfAdjointMatrixCompleteSpace :
    CompleteSpace (selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) 𝕜)) :=
  FiniteDimensional.completeSpace ℝ _

/-- Continuous extended norm on the self-adjoint matrix subspace over `𝕜`. -/
@[expose, instance_reducible] def selfAdjointMatrixContinuousENorm :
    ContinuousENorm (selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) 𝕜)) :=
  ESeminormedAddMonoid.toContinuousENorm

namespace SelfAdjointMatrix
attribute [scoped instance] selfAdjointMatrixNormedAddCommGroup selfAdjointMatrixInnerProductSpace
  selfAdjointMatrixIsUniformAddGroup selfAdjointMatrixSecondCountableTopology
  selfAdjointMatrixCompleteSpace selfAdjointMatrixContinuousENorm
end SelfAdjointMatrix
end instances
end TauCeti

open scoped TauCeti.SelfAdjointMatrix

namespace selfAdjoint
variable {𝕜 : Type*} [RCLike 𝕜] {p : ℕ}

open scoped Matrix.Norms.Frobenius in
/-- The inner product on the self-adjoint subspace is the ambient real Frobenius inner product. -/
@[simp] theorem coe_inner (A B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) 𝕜)) :
    ⟪A, B⟫ = ⟪(A : Matrix (Fin p) (Fin p) 𝕜), (B : Matrix (Fin p) (Fin p) 𝕜)⟫ := (rfl)

/-- Every element of `selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) 𝕜)` is a Hermitian matrix. -/
theorem isHermitian_coe (A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) 𝕜)) :
    (A : Matrix (Fin p) (Fin p) 𝕜).IsHermitian := A.property

/-- Every element of the self-adjoint matrix subspace equals its conjugate transpose. -/
@[simp] theorem conjTranspose_coe (A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) 𝕜)) :
    (A : Matrix (Fin p) (Fin p) 𝕜)ᴴ = (A : Matrix (Fin p) (Fin p) 𝕜) := (isHermitian_coe A).eq

/-- Swapping indices conjugates the entry of an element of the self-adjoint matrix subspace. -/
theorem conj_coe_apply (A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) 𝕜)) (i j : Fin p) :
    conj ((A : Matrix (Fin p) (Fin p) 𝕜) j i) = (A : Matrix (Fin p) (Fin p) 𝕜) i j := by
  simpa using (isHermitian_coe A).apply i j

open scoped Matrix.Norms.Frobenius in
/-- The real Frobenius pairing on self-adjoint matrices is the real trace of their product. -/
theorem inner_eq_rclike_re_trace_mul {ι : Type*} [Fintype ι]
    (A Θ : selfAdjoint.submodule ℝ (Matrix ι ι 𝕜)) :
    ⟪A, Θ⟫ = RCLike.re ((Θ : Matrix ι ι 𝕜) * (A : Matrix ι ι 𝕜)).trace := by
  -- The submodule inherits the ambient inner product.
  change ⟪(A : Matrix ι ι 𝕜), (Θ : Matrix ι ι 𝕜)⟫ = _
  rw [Matrix.frobenius_real_inner_eq_re_inner (𝕜 := 𝕜),
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul, A.property.isHermitian.eq,
    Matrix.trace_mul_comm]

open scoped Matrix.Norms.Frobenius in
/-- The real Frobenius inner product of `v v*` with a Hermitian matrix `X` is `re (v* X v)`. -/
theorem inner_eq_re_star_dotProduct_mulVec_of_coe_eq_vecMulVec {ι : Type*} [Fintype ι]
    {P : selfAdjoint.submodule ℝ (Matrix ι ι 𝕜)} {v : ι → 𝕜}
    (hP : (P : Matrix ι ι 𝕜) = Matrix.vecMulVec v (star v))
    (X : selfAdjoint.submodule ℝ (Matrix ι ι 𝕜)) :
    ⟪P, X⟫ = RCLike.re (star v ⬝ᵥ (X : Matrix ι ι 𝕜) *ᵥ v) := by
  rw [inner_eq_rclike_re_trace_mul, hP, Matrix.trace_mul_comm,
    Matrix.dotProduct_mulVec_eq_trace_vecMulVec_mul]

/-- On the self-adjoint matrix subspace over `𝕜`, `‖A‖ ^ 2 = RCLike.re tr(A ^ 2)`. -/
theorem norm_sq_eq_rclike_re_trace_sq (A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) 𝕜)) :
    ‖A‖ ^ 2 = RCLike.re (((A : Matrix (Fin p) (Fin p) 𝕜) ^ 2).trace) := by
  rw [← real_inner_self_eq_norm_sq, sq]
  exact inner_eq_rclike_re_trace_mul A A

end selfAdjoint

namespace Matrix.UnitaryGroup
section Algebra
variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

/-- Unitary conjugation `A ↦ U * A * Uᴴ` as a real linear isometry equivalence of
`selfAdjoint.submodule ℝ (Matrix ι ι 𝕜)`. -/
def selfAdjointConj (U : Matrix.unitaryGroup ι 𝕜) :
    selfAdjoint.submodule ℝ (Matrix ι ι 𝕜) ≃ₗᵢ[ℝ]
      selfAdjoint.submodule ℝ (Matrix ι ι 𝕜) :=
  let e := Unitary.conjStarAlgAut ℝ (Matrix ι ι 𝕜) U
  { toLinearEquiv := LinearEquiv.ofLinearMap
      (e.toAlgEquiv.toLinearMap.restrict (p := selfAdjoint.submodule ℝ (Matrix ι ι 𝕜))
        fun _ hA ↦ IsSelfAdjoint.conjugate hA U)
      (e.symm.toAlgEquiv.toLinearMap.restrict
        (p := selfAdjoint.submodule ℝ (Matrix ι ι 𝕜))
        fun _ hA ↦ by rw [Unitary.conjStarAlgAut_symm]; exact IsSelfAdjoint.conjugate hA (star U))
      (LinearMap.ext fun A ↦ Subtype.ext (e.apply_symm_apply A.val))
      (LinearMap.ext fun A ↦ Subtype.ext (e.symm_apply_apply A.val))
    norm_map' A := by
      let _ : NormedAddCommGroup (Matrix ι ι 𝕜) := Matrix.frobeniusNormedAddCommGroup
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      have hsq := Matrix.frobenius_norm_sq_conj_unitary
        (star (U : Matrix ι ι 𝕜)) (A : Matrix ι ι 𝕜) (star U).property
      rwa [star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose] at hsq }

/-- Ambient matrix coercion of `Matrix.UnitaryGroup.selfAdjointConj`. -/
@[simp] theorem coe_selfAdjointConj_apply (U : Matrix.unitaryGroup ι 𝕜)
    (A : selfAdjoint.submodule ℝ (Matrix ι ι 𝕜)) :
    (selfAdjointConj U A : Matrix ι ι 𝕜) =
      (U : Matrix ι ι 𝕜) * A * (U : Matrix ι ι 𝕜)ᴴ := by rfl

/-- Unitary conjugation of self-adjoint matrices is jointly continuous in the matrix and frame. -/
theorem continuous_selfAdjointConj :
    Continuous fun q : selfAdjoint.submodule ℝ (Matrix ι ι 𝕜) ×
      Matrix.unitaryGroup ι 𝕜 ↦ selfAdjointConj q.2 q.1 := by
  refine Continuous.subtype_mk (f := fun q : selfAdjoint.submodule ℝ (Matrix ι ι 𝕜) ×
    Matrix.unitaryGroup ι 𝕜 ↦
    (selfAdjointConj q.2 q.1 : Matrix ι ι 𝕜)) ?_ _
  simp only [coe_selfAdjointConj_apply]
  fun_prop

/-- Ambient matrix coercion of the inverse of `Matrix.UnitaryGroup.selfAdjointConj`. -/
@[simp] theorem coe_selfAdjointConj_symm_apply (U : Matrix.unitaryGroup ι 𝕜)
    (A : selfAdjoint.submodule ℝ (Matrix ι ι 𝕜)) :
    ((selfAdjointConj U).symm A : Matrix ι ι 𝕜) =
      (U : Matrix ι ι 𝕜)ᴴ * A * (U : Matrix ι ι 𝕜) := by rfl

/-- Conjugating by the identity unitary matrix is the identity isometry. -/
@[simp] theorem selfAdjointConj_one :
    selfAdjointConj (1 : Matrix.unitaryGroup ι 𝕜) = LinearIsometryEquiv.refl ℝ _ :=
  LinearIsometryEquiv.ext fun _ ↦ Subtype.ext <| by simp

/-- Unitary conjugation is a left action of `Matrix.unitaryGroup`. -/
theorem selfAdjointConj_mul (U V : Matrix.unitaryGroup ι 𝕜) :
    selfAdjointConj (U * V) = (selfAdjointConj V).trans (selfAdjointConj U) :=
  LinearIsometryEquiv.ext fun A ↦ Subtype.ext <| by
    simpa only [coe_selfAdjointConj_apply, LinearIsometryEquiv.trans_apply,
      Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_eq_conjTranspose] using
      Unitary.conjStarAlgAut_mul_apply (S := ℝ) U V (A : Matrix ι ι 𝕜)

/-- Conjugating by a product applies the two conjugations in turn. -/
theorem selfAdjointConj_mul_apply (U V : Matrix.unitaryGroup ι 𝕜)
    (A : selfAdjoint.submodule ℝ (Matrix ι ι 𝕜)) :
    selfAdjointConj (U * V) A = selfAdjointConj U (selfAdjointConj V A) := by
  rw [selfAdjointConj_mul, LinearIsometryEquiv.trans_apply]

/-- Conjugating by `U⁻¹` is the inverse linear isometry equivalence. -/
@[simp] theorem selfAdjointConj_inv (U : Matrix.unitaryGroup ι 𝕜) :
    selfAdjointConj U⁻¹ = (selfAdjointConj U).symm :=
  LinearIsometryEquiv.ext fun _ ↦ Subtype.ext <| by
    rw [coe_selfAdjointConj_apply, coe_selfAdjointConj_symm_apply, ← Unitary.star_eq_inv,
      Unitary.coe_star, star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]

end Algebra

end Matrix.UnitaryGroup

namespace TauCeti

open Matrix

namespace SelfAdjointMatrix

variable {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}

/-- The exponential of the negative real trace, the damping factor of the gamma integral.
This is written `etr(-X)` in Muirhead’s convention. -/
def etr (X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) : ℝ :=
  Real.exp (-RCLike.re (X : Matrix (Fin m) (Fin m) 𝕜).trace)

/-- The trace formula for `etr`. -/
theorem etr_def (X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
    etr X = Real.exp (-RCLike.re (X : Matrix (Fin m) (Fin m) 𝕜).trace) := (rfl)

/-- The damping factor is strictly positive everywhere. -/
theorem etr_pos (X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) : 0 < etr X := by
  rw [etr_def]
  exact Real.exp_pos _

/-- The damping factor converts sums to products. -/
theorem etr_add (X Y : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
    etr (X + Y) = etr X * etr Y := by
  simp [etr_def, Real.exp_add, mul_comm]

/-- The damping factor at zero. -/
@[simp] theorem etr_zero :
    etr (0 : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) = 1 := by
  simp [etr_def]

/-- The exponential of the negative trace is continuous. -/
@[fun_prop] theorem continuous_etr : Continuous (etr (𝕜 := 𝕜) (m := m)) := by
  unfold etr
  fun_prop

end SelfAdjointMatrix

section RealEquiv

variable {𝕜 ι : Type*} [RCLike 𝕜]

/-- When `RCLike.I = 0`, so that `𝕜` is a copy of `ℝ`, reading the real parts of the entries
identifies the self-adjoint matrices over `𝕜` with the real symmetric matrices. -/
def selfAdjointRealEquiv (h : (RCLike.I : 𝕜) = 0) :
    selfAdjoint.submodule ℝ (Matrix ι ι 𝕜) ≃ₗ[ℝ] selfAdjoint.submodule ℝ (Matrix ι ι ℝ) where
  toFun A := ⟨(A : Matrix ι ι 𝕜).map RCLike.re, isHermitian_iff_isSelfAdjoint.1 <|
    (isHermitian_iff_isSelfAdjoint.2 A.property).map _ fun z ↦ by
      rw [RCLike.star_def, RCLike.conj_re, star_trivial]⟩
  invFun B := ⟨(B : Matrix ι ι ℝ).map (↑), isHermitian_iff_isSelfAdjoint.1 <|
    (isHermitian_iff_isSelfAdjoint.2 B.property).map _ fun r ↦ by
      rw [star_trivial, RCLike.star_def, RCLike.conj_ofReal]⟩
  map_add' A B := by
    ext1
    simp only [Submodule.coe_add, Matrix.map_add _ (map_add RCLike.re)]
  map_smul' c A := by
    ext i j
    simp [RCLike.smul_re]
  left_inv A := by
    ext i j
    -- Since `I = 0`, every element of `𝕜` is the coercion of its real part.
    simpa [h] using RCLike.re_add_im ((A : Matrix ι ι 𝕜) i j)
  right_inv B := by
    ext i j
    exact RCLike.ofReal_re _

/-- `TauCeti.selfAdjointRealEquiv` takes the real parts of the entries. -/
@[simp]
theorem coe_selfAdjointRealEquiv_apply (h : (RCLike.I : 𝕜) = 0)
    (A : selfAdjoint.submodule ℝ (Matrix ι ι 𝕜)) :
    (selfAdjointRealEquiv h A : Matrix ι ι ℝ) = (A : Matrix ι ι 𝕜).map RCLike.re :=
  (rfl)

/-- The inverse of `TauCeti.selfAdjointRealEquiv` coerces the entries into `𝕜`. -/
@[simp]
theorem coe_selfAdjointRealEquiv_symm_apply (h : (RCLike.I : 𝕜) = 0)
    (B : selfAdjoint.submodule ℝ (Matrix ι ι ℝ)) :
    ((selfAdjointRealEquiv h).symm B : Matrix ι ι 𝕜) = (B : Matrix ι ι ℝ).map (↑) :=
  (rfl)

end RealEquiv

variable {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]

/-- Real diagonal coordinates paired with strict upper-triangular entries. -/
abbrev SelfAdjointCoordinates (n : ℕ) (𝕜 : Type*) := (Fin n → ℝ) × (FinStrictUpper n → 𝕜)

/-- Read the real parts of the diagonal and the entries strictly above it. -/
def selfAdjointCoordinatesLinearMap :
    Matrix (Fin n) (Fin n) 𝕜 →L[ℝ] SelfAdjointCoordinates n 𝕜 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ (fun i ↦ RCLike.re (A i i), fun ij ↦ A ij.val.1 ij.val.2)
      map_add' := fun A B ↦ by ext <;> simp
      map_smul' := fun c A ↦ by ext <;> simp [RCLike.smul_re] }

/-- The diagonal coordinate is the real part of the corresponding diagonal entry. -/
@[simp] theorem selfAdjointCoordinatesLinearMap_fst (A : Matrix (Fin n) (Fin n) 𝕜) (i : Fin n) :
    (selfAdjointCoordinatesLinearMap A).1 i = RCLike.re (A i i) := (rfl)

/-- The second component reads the corresponding strict upper entry. -/
@[simp] theorem selfAdjointCoordinatesLinearMap_snd (A : Matrix (Fin n) (Fin n) 𝕜)
    (ij : FinStrictUpper n) :
    (selfAdjointCoordinatesLinearMap A).2 ij = A ij.val.1 ij.val.2 := (rfl)

/-- On the self-adjoint subspace, the real diagonal and strict upper coordinates
determine the matrix by conjugate reflection. -/
def selfAdjointCoordinates :
    selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) 𝕜) ≃L[ℝ] SelfAdjointCoordinates n 𝕜 :=
  LinearEquiv.toContinuousLinearEquiv
    { selfAdjointCoordinatesLinearMap.toLinearMap.comp (selfAdjoint.submodule ℝ _).subtype with
      invFun := fun x ↦ ⟨Matrix.of fun i j ↦
        if hij : i < j then x.2 ⟨(i, j), hij⟩
        else if hji : j < i then star (x.2 ⟨(j, i), hji⟩)
        else (x.1 i : 𝕜), by
          refine Matrix.IsHermitian.ext fun i j ↦ ?_
          rcases lt_trichotomy i j with h | rfl | h
          · simp [h, h.not_gt]
          · simp
          · simp [h, h.not_gt]⟩
      left_inv := fun A ↦ Subtype.ext (by
        ext i j
        rcases lt_trichotomy i j with h | rfl | h
        · simp [h]
        · simpa using RCLike.conj_eq_iff_re.mp ((selfAdjoint.isHermitian_coe A).apply i i)
        · simpa [h, h.not_gt] using (selfAdjoint.isHermitian_coe A).apply i j)
      right_inv := fun x ↦ by
        apply Prod.ext
        · funext i
          simp
        · funext ij
          simp [ij.property] }

/-- Evaluating the self-adjoint coordinate equivalence uses the ambient coordinate map. -/
theorem selfAdjointCoordinates_apply
    (A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) 𝕜)) :
    selfAdjointCoordinates A = selfAdjointCoordinatesLinearMap (A : Matrix (Fin n) (Fin n) 𝕜) :=
  (rfl)

/-- The inverse coordinate map restores the real diagonal. -/
@[simp] theorem coe_selfAdjointCoordinates_symm_apply_diag
    (x : SelfAdjointCoordinates n 𝕜) (i : Fin n) :
    (selfAdjointCoordinates.symm x : Matrix (Fin n) (Fin n) 𝕜) i i = (x.1 i : 𝕜) := by
  simp [selfAdjointCoordinates]

/-- The inverse coordinate map reads a strict upper entry from the second component. -/
@[simp] theorem coe_selfAdjointCoordinates_symm_apply_of_lt
    (x : SelfAdjointCoordinates n 𝕜) {i j : Fin n} (h : i < j) :
    (selfAdjointCoordinates.symm x : Matrix (Fin n) (Fin n) 𝕜) i j = x.2 ⟨(i, j), h⟩ := by
  simp [selfAdjointCoordinates, h]

/-- The lower entries of the inverse coordinate map are conjugate reflections. -/
@[simp] theorem coe_selfAdjointCoordinates_symm_apply_of_gt
    (x : SelfAdjointCoordinates n 𝕜) {i j : Fin n} (h : j < i) :
    (selfAdjointCoordinates.symm x : Matrix (Fin n) (Fin n) 𝕜) i j = star (x.2 ⟨(j, i), h⟩) := by
  simp [selfAdjointCoordinates, h, h.not_gt]

/-- In independent coordinates the squared Frobenius norm counts each strict upper entry twice. -/
theorem norm_sq_selfAdjointCoordinates_symm (x : SelfAdjointCoordinates n 𝕜) :
    ‖selfAdjointCoordinates.symm x‖ ^ 2 =
      (∑ i, x.1 i ^ 2) + 2 * ∑ ij, ‖x.2 ij‖ ^ 2 := by
  let A := selfAdjointCoordinates.symm x
  have hsymm (i j : Fin n) :
      ‖(A : Matrix (Fin n) (Fin n) 𝕜) i j‖ ^ 2 = ‖(A : Matrix (Fin n) (Fin n) 𝕜) j i‖ ^ 2 := by
    rw [← selfAdjoint.conj_coe_apply A i j, RCLike.norm_conj]
  have h := re_trace_mul_conjTranspose_self (A : Matrix (Fin n) (Fin n) 𝕜)
  rw [selfAdjoint.conjTranspose_coe] at h
  rw [selfAdjoint.norm_sq_eq_rclike_re_trace_sq, sq, h, sum_symmetric_pairs _ hsymm,
    two_nsmul, ← two_mul]
  congr 1
  · simp [A]
  · congr 1
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    rw [coe_selfAdjointCoordinates_symm_apply_of_lt x ij.property]

/-- The self-adjoint diagonal matrix with the given real diagonal entries, as the matrix whose
diagonal coordinates are these entries and whose strict upper coordinates vanish. -/
def selfAdjointDiagonal :
    (Fin n → ℝ) →L[ℝ] selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) 𝕜) :=
  selfAdjointCoordinates.symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ (Fin n → ℝ) (FinStrictUpper n → 𝕜))

/-- The self-adjoint diagonal has the given diagonal coordinates and no strict upper ones. -/
@[simp] theorem selfAdjointCoordinates_selfAdjointDiagonal (d : Fin n → ℝ) :
    selfAdjointCoordinates (selfAdjointDiagonal (𝕜 := 𝕜) d) = (d, 0) :=
  selfAdjointCoordinates.apply_symm_apply _

/-- Ambient matrix formula for the self-adjoint diagonal. -/
@[simp] theorem coe_selfAdjointDiagonal (d : Fin n → ℝ) :
    (selfAdjointDiagonal (𝕜 := 𝕜) d : Matrix (Fin n) (Fin n) 𝕜) = diagonal fun i ↦ (d i : 𝕜) := by
  ext i j
  rcases lt_trichotomy i j with h | rfl | h
  · simp [selfAdjointDiagonal, h, h.ne]
  · simp [selfAdjointDiagonal]
  · simp [selfAdjointDiagonal, h, h.ne']

/-- Two unitary frames conjugate a simple real diagonal to the same matrix exactly when
their relative unitary is diagonal. -/
theorem _root_.Matrix.UnitaryGroup.selfAdjointConj_diagonal_eq_iff {d : Fin n → ℝ}
    (hd : Function.Injective d) (U V : unitaryGroup (Fin n) 𝕜) :
    Matrix.UnitaryGroup.selfAdjointConj U (selfAdjointDiagonal d) =
      Matrix.UnitaryGroup.selfAdjointConj V (selfAdjointDiagonal d) ↔
      Matrix.IsDiag ((star V * U : unitaryGroup (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜) := by
  rw [← Subtype.coe_inj]
  simpa only [Matrix.UnitaryGroup.coe_selfAdjointConj_apply, coe_selfAdjointDiagonal,
    Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def] using
    (conjStarAlgAut_diagonal_eq_conjStarAlgAut_iff (RCLike.ofReal_injective.comp hd) U V)

/-- The coordinates of a unitary conjugate read the ambient conjugated matrix. -/
theorem selfAdjointCoordinates_selfAdjointConj (U : unitaryGroup (Fin n) 𝕜)
    (A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) 𝕜)) :
    selfAdjointCoordinates (UnitaryGroup.selfAdjointConj U A) =
      selfAdjointCoordinatesLinearMap (Unitary.conjStarAlgAut ℝ _ U A.val) := by
  rw [selfAdjointCoordinates_apply, UnitaryGroup.coe_selfAdjointConj_apply,
    Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]

/-- Coordinate change induced by conjugation with a unitary frame. -/
def unitaryConjCoordinates (U : unitaryGroup (Fin n) 𝕜) :
    SelfAdjointCoordinates n 𝕜 ≃L[ℝ] SelfAdjointCoordinates n 𝕜 :=
  selfAdjointCoordinates.symm.trans
    ((UnitaryGroup.selfAdjointConj U).toLinearEquiv.toContinuousLinearEquiv.trans
      selfAdjointCoordinates)

/-- The conjugation in self-adjoint matrix coordinates has absolute determinant one. -/
theorem abs_det_unitaryConjCoordinates (U : unitaryGroup (Fin n) 𝕜) :
    |(unitaryConjCoordinates U).toContinuousLinearMap.det| = 1 := by
  let T := UnitaryGroup.selfAdjointConj U
  -- Conjugating the real linear isometry by a coordinate equivalence preserves its determinant.
  rw [unitaryConjCoordinates, ← ContinuousLinearEquiv.comp_coe, ← ContinuousLinearEquiv.comp_coe,
    ContinuousLinearMap.comp_assoc, ContinuousLinearMap.det_conj, ContinuousLinearMap.det,
    ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap,
    LinearEquiv.toLinearEquiv_toContinuousLinearEquiv]
  -- In an orthonormal basis the isometry has an orthogonal matrix, whose determinant is a unit.
  let b := stdOrthonormalBasis ℝ (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) 𝕜))
  rw [← LinearMap.det_toMatrix b.toBasis, ← Real.norm_eq_abs]
  exact CStarRing.norm_of_mem_unitary (det_of_mem_unitary (T.toMatrix_mem_unitaryGroup b b))

/-- The unitary coordinate change reads the coordinates of the unitary conjugate of the
self-adjoint matrix with the given coordinates. -/
theorem unitaryConjCoordinates_apply (U : unitaryGroup (Fin n) 𝕜) (x : SelfAdjointCoordinates n 𝕜) :
    unitaryConjCoordinates U x =
      selfAdjointCoordinatesLinearMap
        (Unitary.conjStarAlgAut ℝ _ U
          (selfAdjointCoordinates.symm x : Matrix (Fin n) (Fin n) 𝕜)) := by
  rw [unitaryConjCoordinates, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.trans_apply,
    LinearEquiv.coe_toContinuousLinearEquiv', LinearIsometryEquiv.coe_toLinearEquiv,
    selfAdjointCoordinates_selfAdjointConj]

/-- Conjugating the coordinates of a self-adjoint matrix gives the coordinates of its
unitary conjugate. -/
@[simp] theorem unitaryConjCoordinates_selfAdjointCoordinates
    (U : unitaryGroup (Fin n) 𝕜) (A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) 𝕜)) :
    unitaryConjCoordinates U (selfAdjointCoordinates A) =
      selfAdjointCoordinates (UnitaryGroup.selfAdjointConj U A) := by
  rw [unitaryConjCoordinates, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.trans_apply,
    LinearEquiv.coe_toContinuousLinearEquiv', LinearIsometryEquiv.coe_toLinearEquiv]

/-- The unitary coordinate change of the coordinates of a unitary conjugate reads the
coordinates of the conjugate by the product of the two frames. -/
theorem unitaryConjCoordinates_selfAdjointCoordinatesLinearMap_conjStarAlgAut
    (U V : unitaryGroup (Fin n) 𝕜) (A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) 𝕜)) :
    unitaryConjCoordinates U
        (selfAdjointCoordinatesLinearMap (Unitary.conjStarAlgAut ℝ _ V A.val)) =
      selfAdjointCoordinatesLinearMap (Unitary.conjStarAlgAut ℝ _ (U * V) A.val) := by
  rw [← selfAdjointCoordinates_selfAdjointConj, unitaryConjCoordinates_selfAdjointCoordinates,
    ← UnitaryGroup.selfAdjointConj_mul_apply, selfAdjointCoordinates_selfAdjointConj]

/-! ### A real basis of the self-adjoint matrices -/

/-- The indices of the real coordinates of a self-adjoint `n × n` matrix over `𝕜`: the diagonal
positions, and the positions above the diagonal paired with the members of `finBasis ℝ 𝕜`. -/
abbrev SelfAdjointCoordIndex (n : ℕ) (𝕜 : Type*) [RCLike 𝕜] :=
  Fin n ⊕ (Σ _ : FinStrictUpper n, Fin (finrank ℝ 𝕜))

namespace SelfAdjointCoordIndex

/-- The matrix position `(i, j)`, with `i ≤ j`, of a real coordinate. -/
def position : SelfAdjointCoordIndex n 𝕜 → Fin n × Fin n
  | .inl i => (i, i)
  | .inr s => s.1.val

/-- A diagonal coordinate sits at its diagonal position. -/
@[simp]
theorem position_inl (i : Fin n) : position (.inl i : SelfAdjointCoordIndex n 𝕜) = (i, i) := (rfl)

/-- A coordinate above the diagonal sits at its pair of indices. -/
@[simp]
theorem position_inr (s : Σ _ : FinStrictUpper n, Fin (finrank ℝ 𝕜)) :
    position (.inr s : SelfAdjointCoordIndex n 𝕜) = s.1.val := (rfl)

/-- The position of a real coordinate is on or above the diagonal. -/
theorem position_le (r : SelfAdjointCoordIndex n 𝕜) : (position r).1 ≤ (position r).2 := by
  rcases r with i | s
  · exact le_rfl
  · exact s.1.property.le

end SelfAdjointCoordIndex

open SelfAdjointCoordIndex

/-- The basis of the self-adjoint matrices dual to their real coordinates: the real part of each
diagonal entry, and the coordinates in `finBasis ℝ 𝕜` of each entry above the diagonal. -/
def selfAdjointBasis :
    Basis (SelfAdjointCoordIndex n 𝕜) ℝ (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) 𝕜)) :=
  ((Pi.basisFun ℝ (Fin n)).prod (Pi.basis fun _ ↦ finBasis ℝ 𝕜)).map
    selfAdjointCoordinates.symm.toLinearEquiv

/-- A diagonal basis vector has a single unit diagonal coordinate. -/
theorem selfAdjointBasis_inl (i : Fin n) :
    selfAdjointBasis (𝕜 := 𝕜) (.inl i) = selfAdjointCoordinates.symm (Pi.single i 1, 0) := by
  rw [selfAdjointBasis, Basis.map_apply]
  apply congrArg selfAdjointCoordinates.symm
  exact Prod.ext (by simp [Pi.basisFun_apply]) (by simp)

/-- An off-diagonal basis vector places a real basis element of `𝕜` above the diagonal
and its conjugate below. -/
theorem selfAdjointBasis_inr (s : Σ _ : FinStrictUpper n, Fin (finrank ℝ 𝕜)) :
    selfAdjointBasis (.inr s) =
      selfAdjointCoordinates.symm (0, Pi.single s.1 (finBasis ℝ 𝕜 s.2)) := by
  rw [selfAdjointBasis, Basis.map_apply]
  apply congrArg selfAdjointCoordinates.symm
  exact Prod.ext (by simp) (by simp [Pi.basis_apply])

/-- The coordinate of `selfAdjointBasis` at a diagonal position is the real part of the entry. -/
@[simp]
theorem selfAdjointBasis_repr_inl (X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) 𝕜))
    (i : Fin n) :
    selfAdjointBasis.repr X (.inl i) = RCLike.re ((X : Matrix (Fin n) (Fin n) 𝕜) i i) := by
  simp [selfAdjointBasis, selfAdjointCoordinates_apply]

/-- The coordinates of `selfAdjointBasis` above the diagonal are those of the entry in
`finBasis ℝ 𝕜`. -/
@[simp]
theorem selfAdjointBasis_repr_inr (X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) 𝕜))
    (s : Σ _ : FinStrictUpper n, Fin (finrank ℝ 𝕜)) :
    selfAdjointBasis.repr X (.inr s) =
      (finBasis ℝ 𝕜).repr ((X : Matrix (Fin n) (Fin n) 𝕜) s.1.val.1 s.1.val.2) s.2 := by
  simp [selfAdjointBasis, selfAdjointCoordinates_apply]

/-- A real coordinate only depends on the entry at its position. -/
theorem selfAdjointBasis_repr_eq_mul
    {X Y : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) 𝕜)} {a : ℝ}
    {r : SelfAdjointCoordIndex n 𝕜}
    (h : (X : Matrix (Fin n) (Fin n) 𝕜) (position r).1 (position r).2 =
      a • (Y : Matrix (Fin n) (Fin n) 𝕜) (position r).1 (position r).2) :
    selfAdjointBasis.repr X r = a * selfAdjointBasis.repr Y r := by
  rcases r with i | s
  · simpa [RCLike.smul_re] using congrArg RCLike.re h
  · simpa using congrArg (fun z ↦ (finBasis ℝ 𝕜).repr z s.2) h

/-- On and above the diagonal, a vector of `selfAdjointBasis` vanishes outside its position. -/
theorem selfAdjointBasis_apply_eq_zero {s : SelfAdjointCoordIndex n 𝕜} {i j : Fin n}
    (hij : i ≤ j) (h : position s ≠ (i, j)) :
    (selfAdjointBasis s : Matrix (Fin n) (Fin n) 𝕜) i j = 0 := by
  have hz (r : SelfAdjointCoordIndex n 𝕜) (hr : position r = (i, j)) :
      selfAdjointBasis.repr (selfAdjointBasis s) r = 0 := by
    rw [Basis.repr_self, Finsupp.single_eq_of_ne (show r ≠ s from fun e ↦ h (e ▸ hr))]
  rcases hij.eq_or_lt with rfl | hlt
  · have hd := hz (.inl i) rfl
    rw [selfAdjointBasis_repr_inl] at hd
    rw [← RCLike.conj_eq_iff_re.1 (selfAdjoint.conj_coe_apply (selfAdjointBasis s) i i), hd,
      RCLike.ofReal_zero]
  · apply (finBasis ℝ 𝕜).repr.injective
    ext c
    rw [map_zero, _root_.zero_apply]
    exact (selfAdjointBasis_repr_inr _ ⟨⟨(i, j), hlt⟩, c⟩).symm.trans (hz _ rfl)

end TauCeti
