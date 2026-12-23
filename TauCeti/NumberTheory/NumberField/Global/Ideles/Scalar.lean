/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unique
import TauCeti.NumberTheory.NumberField.Global.Adeles.Haar.Prod
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Scalar

/-!
# Scalar matrices of ideles

Let `R` be a Dedekind domain with fraction field `K`, for example the ring of integers of a number
field. An idele `x` of `K` acts on `𝔸^p`, for `𝔸` the adele ring, by a scalar matrix in `GL_p(𝔸)`.
Here it is given by its components in `GL_p(K_∞)` and in `GL_p(𝔸_f)`, the form in which adelic Levi
elements take their arguments.

## Main definitions

* `TauCeti.GlobalNumberFields.ideleScalar`: the scalar matrix of an idele.

## Main results

* `TauCeti.GlobalNumberFields.ofInfiniteIdele_det_mul_ofFiniteIdele_det_ideleScalar`: its
  determinant, as an idele, is `x ^ |p|`.
* `TauCeti.GlobalNumberFields.ideleScalar_mul_scalar_mul_ideleScalar`: the scalar matrix of an adele
  `α` times those of the ideles `x` and `y` is the scalar matrix of `α x y`.
* `TauCeti.GlobalNumberFields.ideleScalar_unitEmbedding`: the scalar matrix of a principal idele is
  a scalar matrix over `K`.
* `TauCeti.GlobalNumberFields.ideleScalar_surjective`: every element of `GL_1(𝔸)` is the scalar
  matrix of an idele.
* `TauCeti.GlobalNumberFields.continuous_ideleScalar`: the scalar matrix of an idele depends
  continuously on it.
* `Matrix.GeneralLinearGroup.det_map_algebraMap_adeleRing`: determinants commute with the
  diagonal embedding into the adeles.
-/

public section
noncomputable section

open IsDedekindDomain Matrix NumberField

namespace TauCeti.GlobalNumberFields

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- The determinant of a diagonally embedded matrix is the principal idele of its determinant. -/
theorem _root_.Matrix.GeneralLinearGroup.det_map_algebraMap_adeleRing
    {n : Type*} [Fintype n] [DecidableEq n] (g : GL n K) :
    GeneralLinearGroup.det (GeneralLinearGroup.map (algebraMap K (AdeleRing R K)) g) =
      IdeleGroup.unitEmbedding R K (GeneralLinearGroup.det g) := by
  rw [GeneralLinearGroup.map_det]
  apply Units.ext
  rw [IdeleGroup.val_unitEmbedding_apply, Units.coe_map, MonoidHom.coe_ofClass]

variable (R K) in
/-- The scalar matrix of an idele `x` in `GL_p(𝔸)`, given by its archimedean and its finite
component. -/
def ideleScalar (p : Type*) [Fintype p] [DecidableEq p] :
    IdeleGroup R K →* GL p (InfiniteAdeleRing K) × GL p (FiniteAdeleRing R K) :=
  (prodEquivGL p (InfiniteAdeleRing K) (FiniteAdeleRing R K)).toMonoidHom.comp
    (GeneralLinearGroup.scalar p)

variable {p : Type*} [Fintype p] [DecidableEq p]

/-- The archimedean component of the scalar matrix of `x` is the scalar matrix of `x_∞`. -/
@[simp]
theorem coe_ideleScalar_fst (x : IdeleGroup R K) :
    ((ideleScalar R K p x).1 : Matrix p p _) = scalar p (x : AdeleRing R K).1 := by
  rw [ideleScalar, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, prodEquivGL_apply_fst]
  simp [Matrix.diagonal_map]

/-- The finite component of the scalar matrix of `x` is the scalar matrix of `x_f`. -/
@[simp]
theorem coe_ideleScalar_snd (x : IdeleGroup R K) :
    ((ideleScalar R K p x).2 : Matrix p p _) = scalar p (x : AdeleRing R K).2 := by
  rw [ideleScalar, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, prodEquivGL_apply_snd]
  simp [Matrix.diagonal_map]

/-- The product of the scalar matrices of an idele `x`, an adele `α` and an idele `y` is the scalar
matrix of `α x y`. -/
theorem ideleScalar_mul_scalar_mul_ideleScalar (x y : IdeleGroup R K) (α : AdeleRing R K) :
    (((ideleScalar R K p x).1 : Matrix p p _) * scalar p α.1 *
        ((ideleScalar R K p y).1 : Matrix p p _),
      ((ideleScalar R K p x).2 : Matrix p p _) * scalar p α.2 *
        ((ideleScalar R K p y).2 : Matrix p p _)) =
      (scalar p (α * (x * y : IdeleGroup R K)).1,
        scalar p (α * (x * y : IdeleGroup R K)).2) := by
  simp only [coe_ideleScalar_fst, coe_ideleScalar_snd, ← map_mul, Units.val_mul,
    AdeleRing.fst_mul, AdeleRing.snd_mul, mul_left_comm, mul_assoc]

/-- The determinant of the scalar matrix of `x` in `GL_p(𝔸)` is `x ^ |p|`. -/
@[simp]
theorem ofInfiniteIdele_det_mul_ofFiniteIdele_det_ideleScalar
    (x : IdeleGroup R K) :
    IdeleGroup.ofInfiniteIdele R K (GeneralLinearGroup.det (ideleScalar R K p x).1) *
        IdeleGroup.ofFiniteIdele R K (GeneralLinearGroup.det (ideleScalar R K p x).2) =
      x ^ Fintype.card p := by
  rw [← GeneralLinearGroup.det_prodEquivGL_symm_adeleRing, ideleScalar, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply, GeneralLinearGroup.det_scalar]

/-- The scalar matrix of a principal idele `x` is the image of the scalar matrix of `x` over `K`. -/
theorem ideleScalar_unitEmbedding (x : Kˣ) :
    ideleScalar R K p (IdeleGroup.unitEmbedding R K x) =
      (GeneralLinearGroup.map (algebraMap K (InfiniteAdeleRing K)) (GeneralLinearGroup.scalar p x),
        GeneralLinearGroup.map (algebraMap K (FiniteAdeleRing R K))
          (GeneralLinearGroup.scalar p x)) := by
  refine Prod.ext (Units.ext ?_) (Units.ext ?_) <;> simp [Matrix.diagonal_map]

/-- Every invertible matrix of size one over the adeles is the scalar matrix of an idele. -/
theorem ideleScalar_surjective [Unique p] : Function.Surjective (ideleScalar R K p) := by
  rw [ideleScalar, MonoidHom.coe_comp]
  exact (prodEquivGL p _ _).surjective.comp fun a ↦ ⟨_, (GeneralLinearGroup.eq_scalar_det a).symm⟩

/-- The scalar matrix of an idele depends continuously on the idele. -/
@[continuity, fun_prop]
theorem continuous_ideleScalar : Continuous (ideleScalar R K p) := by
  rw [ideleScalar, MonoidHom.coe_comp]
  exact continuous_prodEquivGL.comp GeneralLinearGroup.continuous_scalar

end TauCeti.GlobalNumberFields
