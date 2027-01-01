/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Scalar matrices of determinant one

The scalar matrix `z` of size `|ι|` has determinant `z ^ |ι|`, so it has determinant one exactly
when `z` is a `|ι|`-th root of unity. This file bundles these matrices as a homomorphism from the
roots of unity to `SL ι R`. For nonempty `ι` it is the inverse of Mathlib's
`Matrix.SpecialLinearGroup.center_equiv_rootsOfUnity'`, followed by the inclusion of the center.
For empty `ι` every unit is a `0`-th root of unity, and the homomorphism is trivial.

## Main definitions

* `TauCeti.Matrix.SpecialLinearGroup.scalarRootsOfUnity`: the homomorphism from the `|ι|`-th roots
  of unity to `SL ι R` given by scalar matrices.

## Main results

* `TauCeti.Matrix.SpecialLinearGroup.toGL_eq_scalar_iff`: a determinant-one matrix is the scalar
  matrix `z` exactly when `z` is a root of unity and the matrix is its image.
-/

public section

open Matrix

namespace TauCeti.Matrix.SpecialLinearGroup

variable (ι R : Type*) [Fintype ι] [DecidableEq ι] [CommRing R]

/-- **The scalar matrices of determinant one**, as a homomorphism from the `|ι|`-th roots of unity
of `R` to `SL ι R`. -/
def scalarRootsOfUnity :
    rootsOfUnity (Fintype.card ι) R →* _root_.Matrix.SpecialLinearGroup ι R :=
  _root_.Matrix.SpecialLinearGroup.toGLKerEquiv.symm.toMonoidHom.comp
    (((_root_.Matrix.GeneralLinearGroup.scalar ι).comp
      (rootsOfUnity (Fintype.card ι) R).subtype).codRestrict _ fun z => by
        simpa [MonoidHom.mem_ker] using (mem_rootsOfUnity _ _).mp z.property)

variable {ι R}

/-- In `GL ι R`, the image of a root of unity `z` is the scalar matrix `z`. -/
@[simp]
theorem toGL_scalarRootsOfUnity (z : rootsOfUnity (Fintype.card ι) R) :
    _root_.Matrix.SpecialLinearGroup.toGL (scalarRootsOfUnity ι R z) =
      _root_.Matrix.GeneralLinearGroup.scalar ι (z : Rˣ) := by
  rw [← _root_.Matrix.SpecialLinearGroup.toGLKerEquiv_apply_coe]
  simp [scalarRootsOfUnity]

/-- The underlying matrix of the image of a root of unity `z` is the scalar matrix `z`. -/
@[simp]
theorem coe_scalarRootsOfUnity (z : rootsOfUnity (Fintype.card ι) R) :
    (scalarRootsOfUnity ι R z : Matrix ι ι R) = Matrix.scalar ι ((z : Rˣ) : R) :=
  congrArg Units.val (toGL_scalarRootsOfUnity z)

/-- **A determinant-one matrix is the scalar matrix `z`** exactly when `z` is a `|ι|`-th root of
unity and the matrix is its image under
`TauCeti.Matrix.SpecialLinearGroup.scalarRootsOfUnity`. -/
theorem toGL_eq_scalar_iff {s : _root_.Matrix.SpecialLinearGroup ι R} {z : Rˣ} :
    _root_.Matrix.SpecialLinearGroup.toGL s = _root_.Matrix.GeneralLinearGroup.scalar ι z ↔
      ∃ hz : z ∈ rootsOfUnity (Fintype.card ι) R, scalarRootsOfUnity ι R ⟨z, hz⟩ = s := by
  refine ⟨fun h => ?_, ?_⟩
  · have hz : z ∈ rootsOfUnity (Fintype.card ι) R := by
      simpa [eq_comm] using congrArg _root_.Matrix.GeneralLinearGroup.det h
    exact ⟨hz, _root_.Matrix.SpecialLinearGroup.toGL_injective
      ((toGL_scalarRootsOfUnity _).trans h.symm)⟩
  · rintro ⟨hz, rfl⟩
    exact toGL_scalarRootsOfUnity _

end TauCeti.Matrix.SpecialLinearGroup
