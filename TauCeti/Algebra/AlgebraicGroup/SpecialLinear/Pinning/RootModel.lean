/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Basic
public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.DiagonalTorus.Dual
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Pinning.Basic
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.DiagonalTorus.WeylGroup.Scheme

/-!
# `SL_n` is the dual group of `PGL_n`

The standard pinning of `SL_{r+1}` over a ring `R` with connected spectrum, for example `R = ℤ`,
realizes the diagonal based root datum: the character lattice of the diagonal torus is the weight
lattice, the roots are the differences `e_i - e_j`, the simple roots for the upper triangular Borel
subgroup are the `e_i - e_{i+1}`, and the Weyl group is the symmetric group.

This based root datum is isomorphic to the dual of that of `PGL_{r+1}`
(`TauCeti.SpecialLinear.diagonalRootDatumEquivPGLFlip`). So the same torus and
Borel subgroup realize the dual of the based root datum of `PGL_{r+1}`: the group `SL_{r+1}` is the
dual group of `PGL_{r+1}`.

## Main definitions

* `TauCeti.SpecialLinear.rootModel`: the standard torus and Borel subgroup of `SL_{r+1}` realize
  the diagonal based root datum.
* `TauCeti.SpecialLinear.dualRootModel`: they also realize the dual of the based root datum of
  `PGL_{r+1}`.

## Main results

* `TauCeti.SpecialLinear.dualRootModel_characterEquiv_apply` and
  `TauCeti.SpecialLinear.dualRootModel_characterEquiv_symm_apply`: the identification of the
  cocharacters of the torus of `PGL_{r+1}` with the characters of the torus of `SL_{r+1}`.

## References

* B. Conrad, *Reductive group schemes*, Theorem 6.1.17.
* A. Borel, *Automorphic L-functions*, §2.
* The file follows the case of `GL_n` in
  `TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Pinning.RootModel`.
-/

public section

noncomputable section

namespace TauCeti.SpecialLinear

universe u

variable (R : Type u) [CommRing R] [Nontrivial R] [ConnectedSpace (PrimeSpectrum R)] (r : ℕ)

/-- **The standard pinning of `SL_{r+1}` realizes the diagonal based root datum**, over every ring
with connected spectrum. The identification of the weight lattice with the characters of the torus
is the identity. -/
def rootModel : (standardPinning R r).torus.RootModel (standardPinning R r).borel
    (diagonalRootBase.{u} r) where
  characterEquiv := .refl ℤ _
  range_root_eq := by
    simp only [standardPinning_torus, splitMaximalTorus_coordinateMap]
    exact range_ofAdd_diagonalRootDatum_root_eq_nontrivialAdjointWeights
  isSimpleRoot_root_iff i := by
    simp only [standardPinning_torus, standardPinning_borel]
    exact isSimpleRoot_diagonalRoot_iff i
  weylGroupEquiv := (MulEquiv.subgroupCongr (by
    simp only [standardPinning_torus, splitMaximalTorus_coordinateMap])).trans
      (diagonalTorusWeylGroupMulEquivWeylGroup.{u} (R := R))
  weylGroupEquiv_apply w x := by
    rw [MulEquiv.trans_apply, diagonalTorusWeylGroupMulEquivWeylGroup_smul]
    -- The identification of weights with characters is the identity by definition.
    exact congrArg (fun v : MulAut _ ↦ Multiplicative.toAdd (v (.ofAdd x)))
      (MulEquiv.subgroupCongr_apply _ w)

/-- The weights of the diagonal root datum are the characters of the diagonal torus. -/
@[simp]
theorem rootModel_characterEquiv : (rootModel R r).characterEquiv = .refl ℤ _ := (rfl)

/-- **`SL_{r+1}` is the dual group of `PGL_{r+1}`**: over every ring with connected spectrum, the
standard pinning of `SL_{r+1}` realizes the dual of the diagonal based root datum of `PGL_{r+1}`. -/
def dualRootModel : (standardPinning R r).torus.RootModel (standardPinning R r).borel
    (ProjectiveGeneralLinear.diagonalRootBase.{u} r).flip :=
  (rootModel R r).map (diagonalRootDatumEquivPGLFlip r)
    (diagonalRootBase_map_diagonalRootDatumEquivPGLFlip r)

/-- The dual realization takes a cocharacter `y` of the diagonal torus of `PGL_{r+1}` to the
character of the diagonal torus of `SL_{r+1}` with exponents `y_i - y_{i+1}`, where `y_r = 0`. -/
@[simp]
theorem dualRootModel_characterEquiv_apply (y : ULift.{u} (Fin r) → ℤ) (i : ULift.{u} (Fin r)) :
    (dualRootModel R r).characterEquiv y i =
      y i - if h : (i.down : ℕ) + 1 < r then y ⟨⟨i.down + 1, h⟩⟩ else 0 := by
  rw [dualRootModel, SplitMaximalTorus.RootModel.map_characterEquiv, rootModel_characterEquiv,
    LinearEquiv.trans_apply, LinearEquiv.refl_apply,
    diagonalRootDatumEquivPGLFlip_weightEquiv_symm_apply]

/-- The character of the diagonal torus of `SL_{r+1}` with exponents `x` comes from the cocharacter
of the diagonal torus of `PGL_{r+1}` with exponents `∑_{j ≥ i} x_j`. -/
@[simp]
theorem dualRootModel_characterEquiv_symm_apply (x : ULift.{u} (Fin r) →₀ ℤ)
    (i : ULift.{u} (Fin r)) :
    (dualRootModel R r).characterEquiv.symm x i = ∑ j with i ≤ j, x j := by
  rw [dualRootModel, SplitMaximalTorus.RootModel.map_characterEquiv, rootModel_characterEquiv,
    LinearEquiv.symm_trans_apply, LinearEquiv.refl_symm, LinearEquiv.refl_apply,
    LinearEquiv.symm_symm, RootPairing.Equiv.weightEquiv_apply,
    diagonalRootDatumEquivPGLFlip_weightMap_apply]

end TauCeti.SpecialLinear
