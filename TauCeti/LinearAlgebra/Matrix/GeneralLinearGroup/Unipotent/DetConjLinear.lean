/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Determinant.Block
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Det.ConjLinear
import TauCeti.LinearAlgebra.Charpoly.Nilpotent
import TauCeti.LinearAlgebra.End.Restrict

/-!
# Determinants of unipotent scaled conjugation

For a unipotent matrix over a reduced commutative ring, scaled conjugation
has determinant one on each invariant submodule. Right multiplication by
such a matrix preserves the projected determinant on that submodule.
-/

public section

open Matrix Module LinearMap

namespace TauCeti

variable {ι k : Type*} [Fintype ι] [DecidableEq ι] [CommRing k] [IsReduced k]
  {D : Submodule k (Matrix ι ι k)} {u : GeneralLinearGroup ι k}

/-- Scaled conjugation by a unipotent matrix has determinant one on every
invariant submodule. -/
theorem det_restrict_detConjLinear_eq_one_of_isNilpotent_sub_one (hn : IsNilpotent (u.val - 1))
    (hu : ∀ v ∈ D, detConjLinear u v ∈ D) :
    LinearMap.det ((detConjLinear u).restrict hu) = 1 := by
  apply LinearMap.det_eq_one_of_isNilpotent_sub_one
  apply Module.End.isNilpotent_restrict_sub_one hu
  rw [detConjLinear_eq_conjLinear_of_det_eq_one (Matrix.det_eq_one_of_isNilpotent_sub_one hn)]
  exact Units.isNilpotent_conjLinear_sub_one k hn

/-- If conjugation by a unipotent matrix preserves `D`, right multiplication
by that matrix preserves the projected determinant for every map to `D`. -/
theorem _root_.LinearMap.blockDet_detConjLinear_mul_of_isNilpotent_sub_one
    (π : Matrix ι ι k →ₗ[k] D)
    (x : GeneralLinearGroup ι k) (hn : IsNilpotent (u.val - 1))
    (hu : ∀ v ∈ D, Units.conjLinear k u v ∈ D) :
    blockDet π (detConjLinear (x * u)) = blockDet π (detConjLinear x) := by
  have h (v) (hv : v ∈ D) := detConjLinear_mem_iff.mpr (hu v hv)
  rw [map_mul, End.mul_eq_comp, blockDet_comp _ _ h,
    det_restrict_detConjLinear_eq_one_of_isNilpotent_sub_one hn h, one_mul]

end TauCeti
