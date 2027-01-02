/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Hermitian.Congruence
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Inversion of hermitian matrices

Let `E` be a commutative ring with an involution `star`. The inverse of a hermitian matrix over `E`
is hermitian, so matrix inversion restricts to the hermitian matrices. This file defines the
restriction, `TauCeti.SelfAdjointMatrix.hermInv`, as a self-map of `selfAdjoint.submodule F`, the
hermitian matrices as a module over a semiring `F` of scalars fixed by the involution. It relates
it to the congruence action `Matrix.selfAdjointConjugate` and, over a partially ordered field, to
the positive definite matrices.

The proof of `bijOn_hermInv` adapts the real symmetric case
`TauCeti.bijOn_symmetricInv` from
`TauCeti/MeasureTheory/Measure/SymmetricMatrix/Inv.lean` at revision `fedcf53fffc`.

## Main declarations

* `TauCeti.SelfAdjointMatrix.hermInv`: matrix inversion on the hermitian matrices.
* `TauCeti.SelfAdjointMatrix.hermInv_hermInv`: it is an involution at the invertible matrices.
* `TauCeti.SelfAdjointMatrix.bijOn_hermInv`: it is a bijection of the set of positive definite
  matrices onto itself.
* `Matrix.hermInv_selfAdjointConjugate`: `(C * X * Cᴴ)⁻¹` is the congruence of `X⁻¹` by `(C⁻¹)ᴴ`.
-/

public section

open Matrix

namespace TauCeti.SelfAdjointMatrix

variable {n : Type*} [Fintype n] [DecidableEq n]

section CommRing

variable {F E : Type*} [Semiring F] [StarMul F] [TrivialStar F] [CommRing E] [StarRing E]
  [Module F E] [StarModule F E]

/-- Matrix inversion as a self-map of the hermitian matrices. It inherits from Mathlib's matrix
inverse the value `0` at the matrices that are not invertible. -/
noncomputable def hermInv (X : selfAdjoint.submodule F (Matrix n n E)) :
    selfAdjoint.submodule F (Matrix n n E) :=
  ⟨(X : Matrix n n E)⁻¹, IsHermitian.inv X.property⟩

/-- The underlying matrix of `hermInv X` is the inverse of that of `X`. -/
@[simp]
theorem coe_hermInv (X : selfAdjoint.submodule F (Matrix n n E)) :
    (hermInv X : Matrix n n E) = (X : Matrix n n E)⁻¹ :=
  (rfl)

/-- Inversion is an involution at an invertible matrix. -/
@[simp]
theorem hermInv_hermInv {X : selfAdjoint.submodule F (Matrix n n E)}
    (hX : IsUnit (X : Matrix n n E).det) : hermInv (hermInv X) = X :=
  Subtype.ext <| by rw [coe_hermInv, coe_hermInv, nonsing_inv_nonsing_inv _ hX]

end CommRing

/-- Over a partially ordered field, inversion is a bijection of the set of positive definite
matrices onto itself. -/
theorem bijOn_hermInv {F E : Type*} [Semiring F] [StarMul F] [TrivialStar F] [Field E]
    [PartialOrder E] [StarRing E] [Module F E] [StarModule F E] :
    Set.BijOn hermInv {X : selfAdjoint.submodule F (Matrix n n E) | (X : Matrix n n E).PosDef}
      {X | (X : Matrix n n E).PosDef} := by
  have hmaps : Set.MapsTo hermInv
      {X : selfAdjoint.submodule F (Matrix n n E) | (X : Matrix n n E).PosDef}
      {X | (X : Matrix n n E).PosDef} := fun X hX ↦ by
    simpa using hX
  have hinv : Set.LeftInvOn hermInv hermInv
      {X : selfAdjoint.submodule F (Matrix n n E) | (X : Matrix n n E).PosDef} := fun X hX ↦
    hermInv_hermInv ((isUnit_iff_isUnit_det _).1 (PosDef.isUnit hX))
  exact Set.InvOn.bijOn ⟨hinv, hinv⟩ hmaps hmaps

end TauCeti.SelfAdjointMatrix

namespace Matrix

open TauCeti.SelfAdjointMatrix

variable {n : Type*} [Fintype n] [DecidableEq n] {F E : Type*} [Field F] [StarMul F]
  [TrivialStar F] [CommRing E] [StarRing E] [Algebra F E] [StarModule F E]

/-- Inversion takes the congruence by `C` to the congruence by the adjoint of `C⁻¹`. No
invertibility is needed. -/
@[simp]
theorem hermInv_selfAdjointConjugate (C : Matrix n n E)
    (X : selfAdjoint.submodule F (Matrix n n E)) :
    hermInv (selfAdjointConjugate F C X) = selfAdjointConjugate F (C⁻¹)ᴴ (hermInv X) :=
  Subtype.ext <| by
    simp only [coe_hermInv, coe_selfAdjointConjugate_apply, mul_inv_rev,
      conjTranspose_conjTranspose, conjTranspose_nonsing_inv, Matrix.mul_assoc]

end Matrix
