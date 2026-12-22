/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.RationalVectors
import TauCeti.LinearAlgebra.Basis.ToMatrix

/-!
# Finite coordinates of the rational vectors of a basis

Let `V` be a hermitian space over a CM field `E` with an adelic frame `x = (x_∞, x_f)`. For a
basis `b` of `E^ι` over `E`, the matrix whose columns are the finite coordinates `x_f⁻¹ b_j` of the
rational vectors of the `b_j` is invertible over the finite adeles: it is `x_f⁻¹` times the change
of basis matrix of `b`.

## Main results

* `TauCeti.FramedHermitianSpace.isUnit_of_snd_rationalVectors`: the matrix of finite coordinates
  of the rational vectors of a basis is invertible.

## Attribution

Ported from the invertibility step of `New.Space.mul_coordMatrix_ne_zero` in
`src/Lib/Weil/DualPair/ShortIsotropicVectors.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean).
-/

public section

open Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

/-- For a basis `b` of `E^ι` over `E`, the matrix whose `j`-th column is the finite coordinate
vector `x_f⁻¹ b_j` of the rational vector of `b_j` is invertible. -/
theorem isUnit_of_snd_rationalVectors (b : Module.Basis ι E (ι → E)) :
    IsUnit (of fun i j ↦ (V.rationalVectors (b j)).2 i) := by
  -- The matrix is `x_f⁻¹ B` for the change of basis matrix `B` from the standard basis to `b`.
  have h : (of fun i j ↦ (V.rationalVectors (b j)).2 i) = (↑V.frame.2⁻¹ : Matrix ι ι 𝔸ᶠ[E]) *
      ((Pi.basisFun E ι).toMatrix b).map (algebraMap E 𝔸ᶠ[E]) := by
    ext i j
    simp [rationalVectors_apply, Matrix.mul_apply, mulVec, dotProduct,
      Module.Basis.toMatrix_apply]
  rw [h]
  exact (Units.isUnit _).mul ((Pi.basisFun E ι).isUnit_toMatrix_map b _)

end TauCeti.FramedHermitianSpace
