/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Basic

/-!
# Scalar matrices of ideles

An idele `x` of a number field `K` acts on `𝔸_K^p` by a scalar matrix in `GL_p(𝔸_K)`. Here it is
given by its components in `GL_p(K_∞)` and in `GL_p(𝔸_{K,f})`, the form in which adelic Levi
elements take their arguments.

## Main definitions

* `TauCeti.GlobalNumberFields.ideleScalar`: the scalar matrix of an idele.

## Main results

* `TauCeti.GlobalNumberFields.ofInfiniteIdele_mul_ofFiniteIdele_toFiniteIdele`: an idele is the
  product of its infinite and its finite part.
* `TauCeti.GlobalNumberFields.ofInfiniteIdele_det_mul_ofFiniteIdele_det_ideleScalar`: its
  determinant, as an idele, is `x ^ |p|`.
* `TauCeti.GlobalNumberFields.ideleScalar_mul_scalar_mul_ideleScalar`: the scalar matrix of an adele
  `α` times those of the ideles `x` and `y` is the scalar matrix of `α x y`.
-/

public section
noncomputable section

open Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

/-- An idele is the product of its infinite and its finite part, each extended by `1`. -/
theorem ofInfiniteIdele_mul_ofFiniteIdele_toFiniteIdele (x : IdeleGroup (𝓞 K) K) :
    IdeleGroup.ofInfiniteIdele (𝓞 K) K (Units.map (MonoidHom.fst _ _) x) *
      IdeleGroup.ofFiniteIdele (𝓞 K) K (IdeleGroup.toFiniteIdele (𝓞 K) K x) = x := by
  refine Units.ext ?_
  rw [Units.val_mul, IdeleGroup.coe_ofInfiniteIdele, IdeleGroup.coe_ofFiniteIdele,
    IdeleGroup.coe_toFiniteIdele]
  exact Prod.fst_mul_snd (x : AdeleRing (𝓞 K) K)

variable (K) in
/-- The scalar matrix of an idele `x` in `GL_p(𝔸)`, given by its archimedean and its finite
component. -/
def ideleScalar (p : Type*) [Fintype p] [DecidableEq p] :
    IdeleGroup (𝓞 K) K →* GL p (InfiniteAdeleRing K) × GL p 𝔸ᶠ[K] :=
  ((GeneralLinearGroup.scalar p).comp (Units.map (MonoidHom.fst _ _))).prod
    ((GeneralLinearGroup.scalar p).comp (IdeleGroup.toFiniteIdele (𝓞 K) K))

variable {p : Type*} [Fintype p] [DecidableEq p]

/-- The archimedean component of the scalar matrix of `x` is the scalar matrix of `x_∞`. -/
@[simp]
theorem coe_ideleScalar_fst (x : IdeleGroup (𝓞 K) K) :
    ((ideleScalar K p x).1 : Matrix p p _) = scalar p (x : AdeleRing (𝓞 K) K).1 :=
  (rfl)

/-- The finite component of the scalar matrix of `x` is the scalar matrix of `x_f`. -/
@[simp]
theorem coe_ideleScalar_snd (x : IdeleGroup (𝓞 K) K) :
    ((ideleScalar K p x).2 : Matrix p p _) = scalar p (x : AdeleRing (𝓞 K) K).2 :=
  congrArg (scalar p) (IdeleGroup.coe_toFiniteIdele (𝓞 K) K x)

/-- The product of the scalar matrices of an idele `x`, an adele `α` and an idele `y` is the scalar
matrix of `α x y`. -/
theorem ideleScalar_mul_scalar_mul_ideleScalar (x y : IdeleGroup (𝓞 K) K) (α : AdeleRing (𝓞 K) K) :
    (((ideleScalar K p x).1 : Matrix p p _) * scalar p α.1 *
        ((ideleScalar K p y).1 : Matrix p p _),
      ((ideleScalar K p x).2 : Matrix p p _) * scalar p α.2 *
        ((ideleScalar K p y).2 : Matrix p p _)) =
      (scalar p (α * (x * y : IdeleGroup (𝓞 K) K)).1,
        scalar p (α * (x * y : IdeleGroup (𝓞 K) K)).2) := by
  simp only [coe_ideleScalar_fst, coe_ideleScalar_snd, ← map_mul, Units.val_mul,
    AdeleRing.fst_mul, AdeleRing.snd_mul, mul_left_comm, mul_assoc]

/-- The determinant of the scalar matrix of `x` in `GL_p(𝔸)` is `x ^ |p|`. -/
@[simp]
theorem ofInfiniteIdele_det_mul_ofFiniteIdele_det_ideleScalar
    (x : IdeleGroup (𝓞 K) K) :
    IdeleGroup.ofInfiniteIdele (𝓞 K) K (GeneralLinearGroup.det (ideleScalar K p x).1) *
        IdeleGroup.ofFiniteIdele (𝓞 K) K (GeneralLinearGroup.det (ideleScalar K p x).2) =
      x ^ Fintype.card p := by
  simp only [ideleScalar, MonoidHom.prod_apply, MonoidHom.comp_apply,
    GeneralLinearGroup.det_scalar, map_pow, ← mul_pow,
    ofInfiniteIdele_mul_ofFiniteIdele_toFiniteIdele]

end TauCeti.GlobalNumberFields
