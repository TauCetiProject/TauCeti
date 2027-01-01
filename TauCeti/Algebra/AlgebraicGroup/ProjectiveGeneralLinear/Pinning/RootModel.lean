/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.RootGroups
public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.DiagonalTorus.Dual
public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Pinning.Basic

/-!
# `PGL_n` is the dual group of `SL_n`

The standard pinning of `PGL_{r+1}` over a field, in every characteristic, realizes the diagonal
based root datum: the character lattice of the diagonal torus is the root lattice, with basis
`ε_i - ε_r` for `i < r`, the simple roots for the upper triangular Borel subgroup are the
`ε_i - ε_{i+1}`, and the Weyl group is the symmetric group.

This based root datum is isomorphic to the dual of that of `SL_{r+1}`
(`TauCeti.ProjectiveGeneralLinear.diagonalRootDatumEquivSLFlip`). So the same torus and
Borel subgroup realize the dual of the based root datum of `SL_{r+1}`: the group `PGL_{r+1}` is the
dual group of `SL_{r+1}`. For the dual group of `PGL_{r+1}` see
`TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Pinning.RootModel`.

## Main definitions

* `TauCeti.ProjectiveGeneralLinear.rootModel`: the standard torus and Borel subgroup of
  `PGL_{r+1}` realize the diagonal based root datum.
* `TauCeti.ProjectiveGeneralLinear.dualRootModel`: they also realize the dual of the based root
  datum of `SL_{r+1}`.

## Main results

* `TauCeti.ProjectiveGeneralLinear.dualRootModel_characterEquiv_apply` and
  `TauCeti.ProjectiveGeneralLinear.dualRootModel_characterEquiv_symm_apply`: the identification of
  the cocharacters of the torus of `SL_{r+1}` with the characters of the torus of `PGL_{r+1}`.

## References

* B. Conrad, *Reductive group schemes*, Theorem 6.1.17.
* A. Borel, *Automorphic L-functions*, §2.
-/

public section

noncomputable section

namespace TauCeti.ProjectiveGeneralLinear

universe u

variable (k : Type u) [Field k] (r : ℕ)

/-- **The standard pinning of `PGL_{r+1}` realizes the diagonal based root datum**, over every
field. The identification of the weight lattice with the characters of the torus is the
identity. -/
def rootModel : (standardPinning k r).torus.RootModel (standardPinning k r).borel
    (diagonalRootBase.{u} r) :=
  ((rootGroups r k).rootModel ⟨k, inferInstance, inferInstance,
    (standardPinning k r).reductive.connectedSpace_baseChange k⟩
    ((rootGroups r k).isSimpleRoot_root_iff
    UpperTriangular.rootGroups_rootVector_mem_lieSubalgebra_iff)).copy
    (standardPinning_torus k r) (standardPinning_borel k r)

/-- The weights of the diagonal root datum are the characters of the diagonal torus. -/
@[simp]
theorem rootModel_characterEquiv : (rootModel k r).characterEquiv = .refl ℤ _ := by
  rw [rootModel, SplitMaximalTorus.RootModel.copy_characterEquiv,
    SplitMaximalTorus.RootGroups.rootModel_characterEquiv]

/-- **`PGL_{r+1}` is the dual group of `SL_{r+1}`**: over every field, the standard pinning of
`PGL_{r+1}` realizes the dual of the diagonal based root datum of `SL_{r+1}`. -/
def dualRootModel : (standardPinning k r).torus.RootModel (standardPinning k r).borel
    (SpecialLinear.diagonalRootBase.{u} r).flip :=
  (rootModel k r).map (diagonalRootDatumEquivSLFlip r)
    (diagonalRootBase_map_diagonalRootDatumEquivSLFlip r)

/-- The dual realization takes a cocharacter `y` of the diagonal torus of `SL_{r+1}` to the
character of the diagonal torus of `PGL_{r+1}` with exponents `y_i - y_{i-1}`, where
`y_{-1} = 0`. -/
@[simp]
theorem dualRootModel_characterEquiv_apply (y : ULift.{u} (Fin r) → ℤ) (i : ULift.{u} (Fin r)) :
    (dualRootModel k r).characterEquiv y i =
      y i - if 0 < (i.down : ℕ) then y ⟨⟨i.down - 1, by omega⟩⟩ else 0 := by
  rw [dualRootModel, SplitMaximalTorus.RootModel.map_characterEquiv, rootModel_characterEquiv,
    LinearEquiv.trans_apply, LinearEquiv.refl_apply,
    diagonalRootDatumEquivSLFlip_weightEquiv_symm_apply]

/-- The character of the diagonal torus of `PGL_{r+1}` with exponents `x` comes from the
cocharacter of the diagonal torus of `SL_{r+1}` with exponents `∑_{j ≤ i} x_j`. -/
@[simp]
theorem dualRootModel_characterEquiv_symm_apply (x : ULift.{u} (Fin r) →₀ ℤ)
    (i : ULift.{u} (Fin r)) :
    (dualRootModel k r).characterEquiv.symm x i = ∑ j with j ≤ i, x j := by
  rw [dualRootModel, SplitMaximalTorus.RootModel.map_characterEquiv, rootModel_characterEquiv,
    LinearEquiv.symm_trans_apply, LinearEquiv.refl_symm, LinearEquiv.refl_apply,
    LinearEquiv.symm_symm, RootPairing.Equiv.weightEquiv_apply,
    diagonalRootDatumEquivSLFlip_weightMap_apply]

end TauCeti.ProjectiveGeneralLinear
