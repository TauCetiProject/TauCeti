/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.CentralPhase
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ArchimedeanCoordinates.CMType
import TauCeti.LinearAlgebra.Matrix.ConjTranspose

/-!
# Archimedean coordinates of a rational matrix of columns

For a framed Hermitian space `V` with adelic frame `x_V` and a rational matrix of columns `X`, the
coordinates `x_V⁻¹ X` at an infinite place `w`, read through a CM type `Φ`, form a complex matrix.
Its Gram matrix for the form `diag(s)` is the image under `Φ_w` of the Gram matrix of `X`. For one
column this is `TauCeti.FramedHermitianSpace.star_dotProduct_signMatrix_mulVec_cmArchCoordsAt`.

## Main results

* `TauCeti.FramedHermitianSpace.conjTranspose_mul_signMatrix_mul_map_rationalFrameCoords_fst`: the
  Gram matrix of the coordinates of `X` at an infinite place.
-/

public section

open Matrix NumberField TauCeti.GlobalNumberFields

namespace TauCeti.FramedHermitianSpace

variable {E ι b : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

/-- The coordinates of a rational matrix `X` at the infinite place `w`, read through `Φ_w`, have
Gram matrix `Φ_w(Xᴴ J X)` for the form `diag(s)`. -/
theorem conjTranspose_mul_signMatrix_mul_map_rationalFrameCoords_fst (Φ : CMType E)
    (w : InfinitePlace E) (X : Matrix ι b E) :
    ((V.rationalFrameCoords X).1.map (Φ.infiniteAdeleToComplex w))ᴴ * Fock.signMatrix s *
        (V.rationalFrameCoords X).1.map (Φ.infiniteAdeleToComplex w) =
      (Xᴴ * V.gram * X).map (Φ.embedding w) := by
  have h_pairing := congrArg (Matrix.prodEquiv _ _ _ _) (V.pairing_rationalFrameCoords X X)
  rw [Equiv.apply_symm_apply, prodEquiv_map_algebraMap, Prod.mk.injEq] at h_pairing
  have h_sign : Fock.signMatrix s = (diagonal fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)).map
      (Φ.infiniteAdeleToComplex w) := by
    simp [Fock.signMatrix_eq_diagonal, diagonal_map]
  rw [h_sign, conjTranspose_map_mul_mul (Φ.infiniteAdeleToComplex_star w),
    h_pairing.1, Matrix.map_map]
  exact congrArg _ (funext (Φ.infiniteAdeleToComplex_algebraMap w))

end TauCeti.FramedHermitianSpace
