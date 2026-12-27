/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.SpecialLinearGroup

import TauCeti.Algebra.Group.Subgroup.Ker
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Perfect

/-!
# The special linear group of a module

Supplements to `Mathlib.LinearAlgebra.SpecialLinearGroup`, about the basis-free special linear
group `SpecialLinearGroup R V` of the automorphisms of determinant one of an `R`-module `V`, and
its image `SpecialLinearGroup.toGeneralLinearGroup` in the general linear group.

Over a field of characteristic other than `2`, the special linear group of a finite-dimensional
vector space has no subgroup of index two (`Subgroup.index_specialLinearGroup_ne_two`), as is the
case for the matrix group. Whether the image of a homomorphism `ρ : G →* GL(V)` contains `SL(V)`
does not change under transport along a linear equivalence
(`SpecialLinearGroup.range_toGeneralLinearGroup_le_range_comp_congrLinearEquiv_iff`). These are
the two facts used to compare the images of Galois representations that differ by a quadratic
character, read on isomorphic modules.

## Main results

* `Subgroup.index_specialLinearGroup_ne_two`: absence of index-two subgroups over a field of
  characteristic other than `2`.
* `SpecialLinearGroup.range_toGeneralLinearGroup_le_range_comp_congrLinearEquiv_iff`: a
  homomorphism to `GL(V)` has image containing `SL(V)` exactly when its transport along a linear
  equivalence `V ≃ W` has image containing `SL(W)`.
-/

public section

namespace Subgroup

/-- Over a field of characteristic other than `2`, the special linear group of a
finite-dimensional vector space has no subgroup of index `2`. This is
`Subgroup.index_matrixSpecialLinearGroup_ne_two` read through a basis. -/
theorem index_specialLinearGroup_ne_two {F V : Type*} [Field F] [NeZero (2 : F)] [AddCommGroup V]
    [Module F V] [Module.Finite F V] (H : Subgroup (SpecialLinearGroup F V)) : H.index ≠ 2 := by
  let e := Matrix.SpecialLinearGroup.toLin_equiv (Module.finBasis F V)
  rw [← H.index_comap_of_surjective (f := e.toMonoidHom) e.surjective]
  exact index_matrixSpecialLinearGroup_ne_two _

end Subgroup

namespace SpecialLinearGroup

variable {R V W G : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W]
  [Module R W] [Group G]

/-- **Transport along a linear equivalence preserves containing the special linear group.** For
`e : V ≃ₗ[R] W` and `ρ : G →* GL(V)`, the image of `ρ` transported to `GL(W)` along `e` contains
`SL(W)` exactly when the image of `ρ` contains `SL(V)`. -/
theorem range_toGeneralLinearGroup_le_range_comp_congrLinearEquiv_iff (e : V ≃ₗ[R] W)
    (ρ : G →* LinearMap.GeneralLinearGroup R V) :
    (toGeneralLinearGroup (R := R) (V := W)).range ≤
        ((LinearMap.GeneralLinearGroup.congrLinearEquiv e).toMonoidHom.comp ρ).range ↔
      (toGeneralLinearGroup (R := R) (V := V)).range ≤ ρ.range := by
  have hc : (LinearMap.GeneralLinearGroup.congrLinearEquiv e).toMonoidHom.comp
      toGeneralLinearGroup = toGeneralLinearGroup.comp (congr_linearEquiv e).toMonoidHom := by
    ext u x
    simp [coe_toGeneralLinearGroup_apply]
  rw [← Subgroup.map_le_map_iff_of_injective
      (f := (LinearMap.GeneralLinearGroup.congrLinearEquiv e).toMonoidHom)
      (LinearMap.GeneralLinearGroup.congrLinearEquiv e).injective, MonoidHom.map_range,
    MonoidHom.map_range, hc,
    MonoidHom.range_comp_of_surjective toGeneralLinearGroup _ (congr_linearEquiv e).surjective]

end SpecialLinearGroup
