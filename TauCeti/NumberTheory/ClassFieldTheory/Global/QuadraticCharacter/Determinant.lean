/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.QuadraticCharacter
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Determinant
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.ContinuousDet
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Determinant
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-!
# The quadratic character of `GL_n` over the adeles

Let `E/F` be a quadratic extension of number fields and `η_{E/F}` the quadratic idele character
of `F` (`TauCeti.ClassFieldTheory.quadraticIdeleCharacter`). For a finite index type `n`, the
composite `g ↦ η_{E/F}(det g)` is a continuous character of `GL_n(𝔸_F)`
(`TauCeti.ClassFieldTheory.quadraticIdeleCharacterDet`). It is trivial on `GL_n(F)`, because the
determinant of a rational matrix is a principal idele and `η_{E/F}` is trivial on principal
ideles.

This is the adelic form of the local construction `Continuous.normCharacterDet`.

The complex-valued character `HeckeCharacter.compDet n (quadraticHeckeCharacter F E)` pulls
back the quadratic Hecke character along the determinant.

## Main definitions

* `TauCeti.ClassFieldTheory.quadraticIdeleCharacterDet F E n`: the character `g ↦ η_{E/F}(det g)`
  of `GL_n(𝔸_F)`, for a quadratic extension `E/F` of number fields and a finite index type `n`.

## Main results

* `TauCeti.ClassFieldTheory.quadraticIdeleCharacterDet_apply`: the character evaluates as
  `η_{E/F}(det g)`.
* `TauCeti.ClassFieldTheory.quadraticIdeleCharacterDet_map`: the character is trivial on
  `GL_n(F)`.
* `TauCeti.ClassFieldTheory.compDet_quadraticHeckeCharacter_eq_one_iff`: the complex-valued
  determinant character takes the value `1` at `g` exactly when the idele class of `det g` is a
  norm from `E`.

## References

* J. S. Milne, *Class Field Theory*, Chapter V, Proposition 5.2 and Theorem 5.3.
-/

public noncomputable section

open NumberField
open scoped MatrixGroups NumberField.AdeleRing

namespace TauCeti.ClassFieldTheory

section Sign

variable (F : Type) [Field F] [NumberField F] (E : Type) [Field E] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] (n : Type*) [Fintype n] [DecidableEq n]

/-- For a quadratic extension `E/F` of number fields and a finite index type `n`, the quadratic
idele character of the determinant, as a continuous character of `GL_n(𝔸_F)`. -/
def quadraticIdeleCharacterDet : GL n 𝔸[F] →ₜ* ℤˣ :=
  .comp ⟨quadraticIdeleCharacter F E, continuous_quadraticIdeleCharacter F E⟩
    (Matrix.GeneralLinearGroup.continuousDet n 𝔸[F])

/-- For a quadratic extension `E/F` of number fields and a finite index type `n`, the quadratic
character of `GL_n(𝔸_F)` evaluates as the quadratic idele character of the determinant. -/
@[simp]
theorem quadraticIdeleCharacterDet_apply (g : GL n 𝔸[F]) :
    quadraticIdeleCharacterDet F E n g = quadraticIdeleCharacter F E g.det := by
  rw [quadraticIdeleCharacterDet, ContinuousMonoidHom.comp_toFun, ContinuousMonoidHom.coe_mk,
    Matrix.GeneralLinearGroup.continuousDet_apply]

/-- For a quadratic extension `E/F` of number fields and a finite index type `n`, the quadratic
character of `GL_n(𝔸_F)` is trivial on the image of `GL_n(F)`. -/
theorem quadraticIdeleCharacterDet_map (Y : GL n F) :
    quadraticIdeleCharacterDet F E n (Matrix.GeneralLinearGroup.map (algebraMap F 𝔸[F]) Y) =
      1 := by
  rw [quadraticIdeleCharacterDet_apply, Matrix.GeneralLinearGroup.det_map_eq_unitEmbedding,
    quadraticIdeleCharacter_unitEmbedding]

end Sign

open GlobalNumberFields Matrix.GeneralLinearGroup

variable (F : Type) [Field F] [NumberField F]
variable (E : Type*) [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]

/-- An adelic matrix lies in the kernel of the quadratic determinant character exactly
when its determinant class is a norm from `E`. -/
theorem compDet_quadraticHeckeCharacter_eq_one_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : GL ι 𝔸[F]) :
    HeckeCharacter.compDet ι (quadraticHeckeCharacter F E) g = 1 ↔
      (QuotientGroup.mk (det g) : IdeleClassGroup (𝓞 F) F) ∈
        (ideleClassNormMap F E : IdeleClassGroup (𝓞 E) E →* IdeleClassGroup (𝓞 F) F).range := by
  rw [HeckeCharacter.compDet_apply, ← ker_quadraticHeckeCharacter, MonoidHom.mem_ker,
    MonoidHom.coe_ofClass]

end TauCeti.ClassFieldTheory
