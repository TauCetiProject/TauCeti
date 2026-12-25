/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Basic

import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# Congruence subgroups of the special linear group

Under the identification `TauCeti.SpecialLinear.pointsMulEquiv` of the points of `SLₙ` with
determinant-one matrices, the congruence subgroup of level `I` is the classical principal
congruence subgroup `{g ∈ SLₙ(A) : g ≡ 1 mod I}`, the kernel of reduction of matrix entries modulo
`I`. This is the special linear counterpart of `TauCeti.GeneralLinear.map_congruenceSubgroup`.

## Main declarations

* `TauCeti.SpecialLinear.map_congruenceSubgroup`: the image of the congruence subgroup of level
  `I` is the kernel of `Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk I)`.
* `TauCeti.SpecialLinear.mem_congruenceSubgroup_iff`: a point lies in the congruence subgroup of
  level `I` exactly when its matrix is congruent to the identity matrix entrywise modulo `I`.
-/

public section

namespace TauCeti

namespace SpecialLinear

variable {R : Type*} [CommRing R] (n : ℕ) {A : Type*} [CommRing A] [Algebra R A]

/-- Under `pointsMulEquiv`, the congruence subgroup of level `I` of `SLₙ` is the kernel of the
reduction map `SLₙ(A) → SLₙ(A ⧸ I)`. -/
theorem map_congruenceSubgroup (I : Ideal A) :
    (HopfAlgebra.congruenceSubgroup R (coordinateHopfAlgebra R n) I).map
        (pointsMulEquiv (R := R) (A := A) n).toMonoidHom =
      (Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk I)).ker := by
  ext g
  rw [Subgroup.mem_map_equiv, HopfAlgebra.mem_congruenceSubgroup_iff_mapValue_eq_one,
    MonoidHom.mem_ker, ← (pointsMulEquiv (R := R) (A := A ⧸ I) n).map_eq_one_iff,
    pointsMulEquiv_mapValue, MulEquiv.apply_symm_apply, Ideal.Quotient.mkₐ_toRingHom]

/-- A point of `SLₙ` lies in the congruence subgroup of level `I` exactly when its matrix is
congruent to the identity matrix entrywise modulo `I`. -/
theorem mem_congruenceSubgroup_iff {I : Ideal A}
    {x : WithConv (coordinateHopfAlgebra R n →ₐ[R] A)} :
    x ∈ HopfAlgebra.congruenceSubgroup R (coordinateHopfAlgebra R n) I ↔
      ∀ i j, (pointsMulEquiv (R := R) (A := A) n x : Matrix (Fin n) (Fin n) A) i j -
        (1 : Matrix (Fin n) (Fin n) A) i j ∈ I := by
  rw [← Subgroup.mem_map_iff_mem (f := (pointsMulEquiv (R := R) (A := A) n).toMonoidHom)
    (pointsMulEquiv (R := R) (A := A) n).injective, map_congruenceSubgroup,
    MulEquiv.coe_toMonoidHom]
  exact Matrix.SpecialLinearGroup.mem_ker_map_quotientMk_iff

end SpecialLinear

end TauCeti
