/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralSpin.SelfDual
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.PinnedAction
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Similitude.Pinning
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Weyl.Basic

/-!
# `GSp₄` is its own dual group

The standard pinning of `GSp₂ₘ` over a ring `R` with connected spectrum, for example `R = ℤ`,
realizes the based root datum `TauCeti.gspBase` of `GSp₂ₘ`: characters of the diagonal torus are
pairs of an integer vector and an exponent of the multiplier, and the Weyl group of the torus over
`R` is that of the root datum.

The based root datum of `GSp₄` is isomorphic to its dual
(`TauCeti.gspBase_map_gspFourRootDatumEquivFlip`). So the torus and the Borel subgroup of the
standard pinning of `GSp₄` realize the dual based root datum as well: `GSp₄` is a dual group of
itself. The dual root datum of `GSp₄` is that of `GSpin₅` (`TauCeti.flip_gspRootDatum`), and in the
dual realization the multiplier of `GSp₄` is the Clifford norm of `GSpin₅`.

## Main definitions

In the namespace `TauCeti.SymplecticSimilitude`:

* `rootModel`: the standard torus and Borel subgroup of `GSp₂ₘ` realize its based root datum.
* `dualRootModel`: those of `GSp₄` also realize the dual based root datum.
* `splitDualRootModel`: the same for the dual of `TauCeti.SymplecticSimilitude.splitBase`, the base
  of the absolute root datum of `GSp₄`.

## Main results

* `rootModel_characterEquiv` and `dualRootModel_characterEquiv`: the identifications of the weight
  lattices with the characters of the diagonal torus.
* `rootModel_simpleRootVector`: the simple root vectors of the standard model are the differentials
  of the root subgroups of the simple roots.
* `dualRootModel_simpleRootVector_difference` and `dualRootModel_simpleRootVector_positiveLong`: the
  dual model has the same two simple root vectors, in the opposite order.
* `coe_pointsMulEquiv_rootModel_torusPoints` and `coe_pointsMulEquiv_dualRootModel_torusPoints`: the
  torus embeddings of the two models, as diagonal similitudes.
* `splitDualRootModel_characterEquiv`, `splitDualRootModel_torusPoints` and
  `splitDualRootModel_simpleRootVector`: `splitDualRootModel` has the same characters, torus
  embedding and simple root vectors as `dualRootModel`.
* `dualRootModel_eq_map` and `splitDualRootModel_eq_map`: the two dual models as transports. An
  action lifts to them in this form, by `TauCeti.SplitMaximalTorus.RootModel.PinnedAction.map`.

## References

* V. Pilloni, *Higher coherent cohomology and p-adic modular forms of singular weights*, §5.1.1.
* B. Conrad, *Reductive Group Schemes* (2014), Theorem 6.1.17.
-/

public section

noncomputable section

open Matrix

namespace TauCeti.SymplecticSimilitude

universe u

variable (R : Type u) [CommRing R] [ConnectedSpace (PrimeSpectrum R)] (m : ℕ)

/-- The standard pinning of `GSp₂ₘ` realizes the based root datum on the character lattice of the
diagonal torus. -/
private def splitRootModel :
    (standardPinning R m).torus.RootModel (standardPinning R m).borel (splitBase.{u} m) where
  characterEquiv := .refl ℤ _
  range_root_eq := by
    have : Nontrivial R := PrimeSpectrum.nonempty_iff_nontrivial.mp inferInstance
    rw [standardPinning_torus]
    exact (rootGroups R m).nontrivialAdjointWeights_eq_range_root.symm
  isSimpleRoot_root_iff := by
    have : Nontrivial R := PrimeSpectrum.nonempty_iff_nontrivial.mp inferInstance
    rw [standardPinning_torus, standardPinning_borel]
    exact (rootGroups R m).isSimpleRoot_root_iff fun p ↦
      rootGroups_rootVector_mem_lieSubalgebra_borelHopfIdeal_iff p
  weylGroupEquiv := (MulEquiv.subgroupCongr (by simp only [standardPinning_torus])).trans
    (BialgHom.weylGroupEquiv (M := ULift.{u} (Fin (m + 1)) →₀ ℤ)
      ((rootGroups R m).weylGroup_eq_map_weylGroup_of_reductive (standardPinning R m).reductive))
  weylGroupEquiv_apply w x := by
    rw [MulEquiv.trans_apply, LinearEquiv.refl_apply, LinearEquiv.refl_apply,
      BialgHom.weylGroupEquiv_smul]
    exact congrArg (fun v : MulAut _ ↦ Multiplicative.toAdd (v (.ofAdd x)))
      (MulEquiv.subgroupCongr_apply _ w)

/-- **The standard pinning of `GSp₂ₘ` realizes its based root datum** `TauCeti.gspBase`, over every
ring with connected spectrum. -/
def rootModel :
    (standardPinning R m).torus.RootModel (standardPinning R m).borel (gspBase.{u} m) :=
  (splitRootModel R m).map (RootPairing.Equiv.symm _ _ (splitRootDatumEquiv m))
    (splitBase_map_symm_splitRootDatumEquiv m)

/-- The identification of the weight lattice of `TauCeti.gspRootDatum` with the characters of the
diagonal torus is `latticeEquiv`. -/
@[simp]
theorem rootModel_characterEquiv : (rootModel R m).characterEquiv = latticeEquiv m := by
  rw [rootModel, SplitMaximalTorus.RootModel.map_characterEquiv, splitRootModel]
  ext1 x
  apply (latticeEquiv m).symm.injective
  simp

/-- **The simple root vectors of the standard model of `GSp₂ₘ`** are the differentials of the root
subgroups of the simple roots. -/
@[simp]
theorem rootModel_simpleRootVector (i : (gspBase.{u} m).support) :
    (rootModel R m).simpleRootVector i =
      Derivation.cotangentLinearEquiv.symm ((rootGroups R m).rootVector i) := by
  obtain ⟨i, hi⟩ := i
  obtain ⟨j, rfl⟩ := (mem_gspBase_support m i).mp hi
  rw [SplitMaximalTorus.RootModel.simpleRootVector_eq_rootVector, ← standardPinning_rootVector]
  congr 1
  refine Subtype.ext ?_
  dsimp only
  rw [standardPinningSimpleRootEquiv_apply, rootModel_characterEquiv,
    ← toGspCharacterLattice_rootWeight, latticeEquiv_toGspCharacterLattice]

variable {R m} in
/-- The torus embedding of the standard model of `GSp₂ₘ` sends a homomorphism `t` on the weights to
the diagonal similitude of the values of `t` on the weights of the standard representation, with
multiplier the value of `t` on the multiplier weight. -/
theorem coe_pointsMulEquiv_rootModel_torusPoints {A : Type*} [CommRing A] [Algebra R A]
    (t : Multiplicative ((ULift.{u} (Fin m) →₀ ℤ) × ℤ) →* Aˣ) :
    (pointsMulEquiv R m A ((rootModel R m).torusPoints t) : GL (Fin (m + m)) A × Aˣ) =
      (GeneralLinearGroup.diagonal fun k ↦
          t (.ofAdd (toGspCharacterLattice m (letterWeight (finSumFinEquiv.symm k)))),
        t (.ofAdd (0, 1))) := by
  let f := (rootModel R m).torusPointsMulEquiv t
  have hf : (rootModel R m).torusPoints t =
      BialgHom.mapDomain (splitTorusCoordinateMap R m).hom f := by
    ext x
    rw [SplitMaximalTorus.RootModel.torusPoints_apply, BialgHom.mapDomain_apply_apply]
    -- The torus of the pinning occurs in the type of `f`, so it cannot be rewritten in place.
    exact congrArg (fun π : coordinateHopfAlgebra R m ⟶ _ ↦ f.ofConv (π.hom x))
      ((congrArg SplitMaximalTorus.coordinateMap (standardPinning_torus R m)).trans
        (splitMaximalTorus_coordinateMap R m))
  have hval (wt : Weight m) : torusCharacter (SplitTorus.pointsMulEquiv f)
      (weightEquiv.{u} m wt) = t (.ofAdd (toGspCharacterLattice m wt)) := by
    rw [← SplitTorus.charOfPoint_weightCharacter, SplitTorus.weightCharacter_coe,
      ← DiagonalizableGroup.pointsMulEquiv_apply,
      SplitMaximalTorus.RootModel.pointsMulEquiv_torusPointsMulEquiv, rootModel_characterEquiv,
      latticeEquiv_symm_apply, AddEquiv.symm_apply_apply]
  have hmul : toGspCharacterLattice.{u} m (multiplierWeight m) = (0, 1) := by
    ext <;> simp
  rw [hf, coe_pointsMulEquiv_mapDomain_splitTorusCoordinateMap,
    ← torusCharacter_weightEquiv_multiplierWeight (SplitTorus.pointsMulEquiv f), hval, hmul]
  exact congrArg (Prod.mk · _) (congrArg _ (funext fun k ↦ hval _))

/-- **`GSp₄` is its own dual group**: over every ring with connected spectrum, the standard pinning
of `GSp₄` also realizes the dual of its based root datum. -/
def dualRootModel :
    (standardPinning R 2).torus.RootModel (standardPinning R 2).borel (gspBase.{u} 2).flip :=
  (rootModel R 2).map gspFourRootDatumEquivFlip gspBase_map_gspFourRootDatumEquivFlip

/-- The dual realization is the transport of the standard one along the self-duality of the based
root datum. -/
theorem dualRootModel_eq_map :
    dualRootModel R = (rootModel R 2).map gspFourRootDatumEquivFlip
      gspBase_map_gspFourRootDatumEquivFlip :=
  (rfl)

/-- The dual realization takes a cocharacter `y` of the diagonal torus of `GSp₄` to the character
`x` with `gspFourDualityEquiv x = y`. -/
@[simp]
theorem dualRootModel_characterEquiv :
    (dualRootModel R).characterEquiv = gspFourDualityEquiv.symm.trans (latticeEquiv 2) := by
  rw [dualRootModel, SplitMaximalTorus.RootModel.map_characterEquiv, rootModel_characterEquiv,
    weightEquiv_gspFourRootDatumEquivFlip]

/-- In the dual model of `GSp₄`, the simple root vector of the index of `ε₁ - ε₂` is the
differential of the root subgroup of the long simple root `2ε₂ - ε₀`. -/
@[simp]
theorem dualRootModel_simpleRootVector_difference (h) :
    (dualRootModel R).simpleRootVector ⟨.difference 0 1 zero_ne_one, h⟩ =
      Derivation.cotangentLinearEquiv.symm ((rootGroups R 2).rootVector (.positiveLong 1)) := by
  rw [dualRootModel, SplitMaximalTorus.RootModel.map_simpleRootVector _ _ _
    ⟨.positiveLong 1, mem_gspBase_two_support.mpr (.inr rfl)⟩ _
    indexEquiv_gspFourRootDatumEquivFlip_positiveLong, rootModel_simpleRootVector]

/-- In the dual model of `GSp₄`, the simple root vector of the index of `2ε₂ - ε₀` is the
differential of the root subgroup of the short simple root `ε₁ - ε₂`. -/
@[simp]
theorem dualRootModel_simpleRootVector_positiveLong (h) :
    (dualRootModel R).simpleRootVector ⟨.positiveLong 1, h⟩ =
      Derivation.cotangentLinearEquiv.symm
        ((rootGroups R 2).rootVector (.difference 0 1 zero_ne_one)) := by
  rw [dualRootModel, SplitMaximalTorus.RootModel.map_simpleRootVector _ _ _
    ⟨.difference 0 1 zero_ne_one, mem_gspBase_two_support.mpr (.inl rfl)⟩ _
    indexEquiv_gspFourRootDatumEquivFlip_difference, rootModel_simpleRootVector]

variable {R} in
/-- The torus embedding of the dual model of `GSp₄` sends a homomorphism `s` on the cocharacters to
the diagonal similitude of the values of `s` on the images of the weights of the standard
representation under `gspFourDualityEquiv`. Its multiplier is the value of `s` on the character
`Υ = 2ε₀ + ε₁ + ε₂` of `GSpin₅`. -/
theorem coe_pointsMulEquiv_dualRootModel_torusPoints {A : Type*} [CommRing A] [Algebra R A]
    (s : Multiplicative ((ULift.{u} (Fin 2) → ℤ) × ℤ) →* Aˣ) :
    (pointsMulEquiv R 2 A ((dualRootModel R).torusPoints s) : GL (Fin (2 + 2)) A × Aˣ) =
      (GeneralLinearGroup.diagonal fun k ↦ s (.ofAdd (gspFourDualityEquiv
          (toGspCharacterLattice 2 (letterWeight (finSumFinEquiv.symm k))))),
        s (.ofAdd (gspinOddUpsilon 2))) := by
  rw [dualRootModel, SplitMaximalTorus.RootModel.map_torusPoints,
    coe_pointsMulEquiv_rootModel_torusPoints, weightEquiv_gspFourRootDatumEquivFlip,
    ← gspFourDualityEquiv_multiplier]
  -- The two sides evaluate the composite of `s` with the lattice map.
  rfl

/-- **`GSp₄` is its own dual group**, for the root datum on the character lattice of the diagonal
torus: the standard pinning of `GSp₄` realizes the dual of `TauCeti.SymplecticSimilitude.splitBase`,
which is the base of the absolute root datum of `GSp₄` over a field
(`TauCeti.SymplecticSimilitude.base_absoluteRootData`). -/
def splitDualRootModel :
    (standardPinning R 2).torus.RootModel (standardPinning R 2).borel (splitBase.{u} 2).flip :=
  (dualRootModel R).map (RootPairing.Equiv.symm _ _ (splitRootDatumEquiv 2)).flip
    (RootPairing.Base.map_flip_eq_of_map_eq (splitBase_map_symm_splitRootDatumEquiv 2))

/-- The dual realization for `splitBase` is the transport of `dualRootModel` along the inverse of
`splitRootDatumEquiv`, flipped. -/
theorem splitDualRootModel_eq_map :
    splitDualRootModel R =
      (dualRootModel R).map (RootPairing.Equiv.symm _ _ (splitRootDatumEquiv 2)).flip
        (RootPairing.Base.map_flip_eq_of_map_eq (splitBase_map_symm_splitRootDatumEquiv 2)) :=
  (rfl)

/-- The two dual realizations identify the cocharacters of the diagonal torus of `GSp₄` with its
characters in the same way. -/
@[simp]
theorem splitDualRootModel_characterEquiv :
    (splitDualRootModel R).characterEquiv = gspFourDualityEquiv.symm.trans (latticeEquiv 2) := by
  rw [splitDualRootModel, SplitMaximalTorus.RootModel.map_characterEquiv,
    RootPairing.Equiv.flip_symm, RootPairing.Equiv.weightEquiv_symm_flip,
    splitRootDatumEquiv_coweightEquiv, LinearEquiv.symm_symm, dualRootModel_characterEquiv,
    LinearEquiv.refl_trans]

/-- The two dual realizations have the same torus embedding. -/
@[simp]
theorem splitDualRootModel_torusPoints {A : Type*} [CommSemiring A] [Algebra R A]
    (s : Multiplicative ((ULift.{u} (Fin 2) → ℤ) × ℤ) →* Aˣ) :
    (splitDualRootModel R).torusPoints s = (dualRootModel R).torusPoints s := by
  rw [splitDualRootModel, SplitMaximalTorus.RootModel.map_torusPoints,
    RootPairing.Equiv.flip_symm, RootPairing.Equiv.weightEquiv_symm_flip,
    splitRootDatumEquiv_coweightEquiv]
  refine congrArg _ (MonoidHom.ext fun x ↦ ?_)
  simp

/-- The two dual realizations have the same simple root vectors. -/
@[simp]
theorem splitDualRootModel_simpleRootVector (i : (splitBase.{u} 2).flip.support) :
    (splitDualRootModel R).simpleRootVector i =
      (dualRootModel R).simpleRootVector ⟨i, by simpa using i.property⟩ :=
  SplitMaximalTorus.RootModel.map_simpleRootVector _ _ _ _ _ (by simp)

end TauCeti.SymplecticSimilitude
