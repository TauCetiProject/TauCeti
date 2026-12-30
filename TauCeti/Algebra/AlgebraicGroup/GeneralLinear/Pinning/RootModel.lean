/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Pinning.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.SelfDual
public import TauCeti.Algebra.AlgebraicGroup.Pinning.RootModel.TorusEmbedding
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Adjoint
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.TwoWeylCocharacter
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.WeylGroup

/-!
# `GL_n` is its own dual group

The standard pinning of `GL_{n+1}` over a ring `R` with connected spectrum, for example `R = ℤ`,
realizes the diagonal based root datum: characters of the diagonal torus are integer vectors, the
roots are the differences `e_i - e_j`, the simple roots for the upper triangular Borel subgroup are
the `e_i - e_{i+1}`, and the Weyl group is the symmetric group.

The based root datum of `GL_{n+1}` is isomorphic to its dual. So the same torus and Borel subgroup
realize the dual based root datum as well: `GL_{n+1}` is a dual group of itself.

## Main definitions

* `TauCeti.GeneralLinear.rootModel`: the standard torus and Borel subgroup of `GL_{n+1}` realize the
  diagonal based root datum.
* `TauCeti.GeneralLinear.dualRootModel`: they also realize the dual based root datum.

## Main results

* `TauCeti.GeneralLinear.dualRootModel_characterEquiv_apply`: the dual realization takes a
  cocharacter `y : ℤ^{n+1}` of the diagonal torus to the character with the same coordinates.
* `TauCeti.GeneralLinear.pointsMulEquiv_rootModel_cocharacterPoints`: the cocharacter with
  coordinates `y` is `u ↦ diag(u ^ y₀, …, u ^ yₙ)`.
* `TauCeti.GeneralLinear.pointsMulEquiv_rootModel_cocharacterPoints_twoWeylVector`: the cocharacter
  `2ρ^∨` is `u ↦ diag(u ^ n, u ^ (n - 2), …, u ^ (-n))`.

## References

* B. Conrad, *Reductive group schemes*, Theorem 6.1.17.
* A. Borel, *Automorphic L-functions*, §2.
-/

public section

noncomputable section

open RootPairing WithConv

namespace TauCeti.GeneralLinear

universe u

variable (R : Type u) [CommRing R] [Nontrivial R] [ConnectedSpace (PrimeSpectrum R)] (n : ℕ)

/-- **The standard pinning of `GL_{n+1}` realizes the diagonal based root datum**, over every
ring with connected spectrum. The identification of the weight lattice with the
characters of the torus is the identity. -/
def rootModel : (standardPinning R n).torus.RootModel (standardPinning R n).borel
    (diagonalRootBase.{u} n) where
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
    -- The identification of weights with characters is the identity.
    rw [LinearEquiv.refl_apply, LinearEquiv.refl_apply]
    exact congrArg (fun v : MulAut _ ↦ Multiplicative.toAdd (v (.ofAdd x)))
      (MulEquiv.subgroupCongr_apply _ w)

/-- The weights of the diagonal root datum are the characters of the diagonal torus. -/
@[simp]
theorem rootModel_characterEquiv : (rootModel R n).characterEquiv = .refl ℤ _ := (rfl)

/-- **`GL_{n+1}` is its own dual group**: over every ring with connected spectrum, the
standard pinning of `GL_{n+1}` also realizes the dual of the diagonal based root datum. -/
def dualRootModel : (standardPinning R n).torus.RootModel (standardPinning R n).borel
    (diagonalRootBase.{u} n).flip :=
  (rootModel R n).map (diagonalRootDatumEquivFlip (n + 1))
    (diagonalRootBase_map_diagonalRootDatumEquivFlip n)

/-- The dual realization takes a cocharacter of the diagonal torus of `GL_{n+1}` to the character
with the same coordinates. -/
@[simp]
theorem dualRootModel_characterEquiv_apply (y : ULift.{u} (Fin (n + 1)) → ℤ) :
    ⇑((dualRootModel R n).characterEquiv y) = y := by
  rw [dualRootModel, SplitMaximalTorus.RootModel.map_characterEquiv, rootModel_characterEquiv,
    LinearEquiv.trans_apply, LinearEquiv.refl_apply, ← diagonalRootDatumEquivFlip_weightMap_apply,
    RootPairing.Equiv.weightMap_weightEquiv_symm]

/-- The character of the diagonal torus of `GL_{n+1}` with coordinates `f` comes from the
cocharacter with the same coordinates. -/
@[simp]
theorem dualRootModel_characterEquiv_symm_apply (f : ULift.{u} (Fin (n + 1)) →₀ ℤ) :
    (dualRootModel R n).characterEquiv.symm f = ⇑f := by
  rw [← dualRootModel_characterEquiv_apply R n ((dualRootModel R n).characterEquiv.symm f),
    LinearEquiv.apply_symm_apply]

/-! ### Points of the torus and its cocharacters -/

/-- The point of the diagonal torus of `GL_{n+1}` with character `t` is the diagonal matrix whose
entries are the values of `t` at the coordinate characters. -/
theorem pointsMulEquiv_rootModel_torusPoints {A : Type*} [CommRing A] [Algebra R A]
    (t : Multiplicative (ULift.{u} (Fin (n + 1)) →₀ ℤ) →* Aˣ) :
    pointsMulEquiv (n + 1) ((rootModel R n).torusPoints t) =
      Matrix.GeneralLinearGroup.diagonal fun i ↦ t (.ofAdd (.single ⟨i⟩ 1)) := by
  have h := mapPointsFunctor_diagonalTorusCoordinateMap_app (N := n + 1) (CommAlgCat.of R A)
    ((rootModel R n).torusPointsMulEquiv t)
  rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply] at h
  have h' : (rootModel R n).torusPoints t =
      diagonalTorusPoints ((rootModel R n).torusPointsMulEquiv t) := by
    have hc : (standardPinning R n).torus.coordinateMap =
        diagonalTorusCoordinateMap (R := R) (N := n + 1) := by
      rw [standardPinning_torus, splitMaximalTorus_coordinateMap]
    rw [← h]
    ext f
    rw [SplitMaximalTorus.RootModel.torusPoints_apply, hc, ofConv_toConv, AlgHom.comp_apply,
      BialgHom.coe_toAlgHom]
  rw [h', pointsMulEquiv_diagonalTorusPoints]
  refine congrArg _ (funext fun i ↦ ?_)
  rw [diagonalTorusCoordinates_apply, SplitTorus.pointsMulEquiv_eq_freeAbelianCharEquiv,
    freeAbelianCharEquiv_apply,
    SplitMaximalTorus.RootModel.pointsMulEquiv_torusPointsMulEquiv, rootModel_characterEquiv,
    LinearEquiv.refl_symm, LinearEquiv.refl_apply]

/-- The cocharacter of the diagonal torus of `GL_{n+1}` with coordinates `y` is
`u ↦ diag(u ^ y₀, …, u ^ yₙ)`. -/
theorem pointsMulEquiv_rootModel_cocharacterPoints {A : Type*} [CommRing A] [Algebra R A]
    (y : ULift.{u} (Fin (n + 1)) → ℤ) (u : Aˣ) :
    pointsMulEquiv (n + 1) ((rootModel R n).cocharacterPoints y u) =
      Matrix.GeneralLinearGroup.diagonal fun i ↦ u ^ y ⟨i⟩ := by
  rw [SplitMaximalTorus.RootModel.cocharacterPoints_apply, pointsMulEquiv_rootModel_torusPoints]
  refine congrArg _ (funext fun i ↦ ?_)
  rw [RootPairing.cocharacterHom_apply, diagonalRootDatum_toLinearMap]
  simp

/-- **The cocharacter `2ρ^∨` of `GL_{n+1}`** is `u ↦ diag(u ^ n, u ^ (n - 2), …, u ^ (-n))`. For
`n = 1` it is `u ↦ diag(u, u⁻¹)`, so it takes values in `SL₂` and acts on the standard
representation with the eigenvalues `u` and `u⁻¹`. -/
theorem pointsMulEquiv_rootModel_cocharacterPoints_twoWeylVector {A : Type*} [CommRing A]
    [Algebra R A] (u : Aˣ) :
    pointsMulEquiv (n + 1) ((rootModel R n).cocharacterPoints
        (twoWeylVector (diagonalRootDatum.{u} (n + 1)).flip
          (diagonalRootBase.{u} n).flip) u) =
      Matrix.GeneralLinearGroup.diagonal fun i : Fin (n + 1) ↦ u ^ (n - 2 * (i : ℕ) : ℤ) := by
  rw [pointsMulEquiv_rootModel_cocharacterPoints,
    ← RootPairing.cocharEquiv_twoWeylCocharacter (diagonalRootBase.{u} n)
      (diagonalRootDatum_toLinearMap _)]
  simp only [cocharEquiv_twoWeylCocharacter_diagonalRootBase_apply]

end TauCeti.GeneralLinear
