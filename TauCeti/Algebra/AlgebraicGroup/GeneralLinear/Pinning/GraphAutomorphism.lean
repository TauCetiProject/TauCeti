/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.GraphAutomorphism
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Pinning.RootModel
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Opposition
public import TauCeti.LinearAlgebra.RootSystem.Opposition.Action
import TauCeti.LinearAlgebra.RootSystem.DualAction.Cocharacter

/-!
# The quasi-split unitary action on the pinned general linear group

Let `E / F` be a separable quadratic extension with quadratic character `ε`. The quasi-split
unitary group of `E / F` in `n + 1` variables has the absolute root datum of `GL_{n+1}`, and an
element `γ` of the Galois group with `ε γ = -1` acts on the characters by
`(x_0, …, x_n) ↦ (-x_n, …, -x_0)`. This is the opposition automorphism of the based root datum.

This file lifts this action, and its dual, to the pinned group `GL_{n+1}` over every ring `R` with
connected spectrum: `γ` acts by the graph automorphism `g ↦ Q (g⁻¹)ᵀ Q⁻¹`, where `Q` is the
antidiagonal matrix with entries `1, -1, 1, …` from the top row. The automorphism preserves the
diagonal torus, the upper triangular Borel subgroup and the set of simple root vectors. As `GL_n` is
its own dual group, the lift of the dual action is the action of the Galois group on the dual group
of the quasi-split unitary group. The construction uses only a homomorphism `ε` to `{1, -1}`. For a
continuous `ε`, the quasi-split unitary group and its Galois action on characters are in
`TauCeti.Algebra.AlgebraicGroup.GeneralLinear.QuasiSplitUnitary`.

## Main definitions

* `TauCeti.GeneralLinear.unitaryPinnedAction`: the lift of the action through `ε` and the
  opposition automorphism to the pinned group `GL_{n+1}`.
* `TauCeti.GeneralLinear.unitaryDualPinnedAction`: the lift of the dual action.

## Main results

* `TauCeti.GeneralLinear.dualCotangentMap_typeAGraphCoordinateIso_matrixUnitTangent`: the
  differential permutes the simple root vectors.
* `TauCeti.GeneralLinear.splitMaximalTorus_coordinateMap_comp_typeAGraphAction`: the restriction of
  the action to the diagonal torus.

## References

* B. Conrad, *Reductive Group Schemes* (2014), Examples 7.1.5 and 7.1.10.
* A. Borel, *Automorphic L-functions*, §§1–2.
-/

public section

noncomputable section

open CategoryTheory WithConv RootPairing TauCeti.CommHopfAlgCat

namespace TauCeti.GeneralLinear

universe u

section Differential

variable {R : Type u} [CommRing R] {r : ℕ}

/-- **The differential of the graph automorphism permutes the simple root vectors**: it sends the
matrix unit of the `i`-th simple root to the matrix unit of the simple root `i.rev`. -/
@[simp]
theorem dualCotangentMap_typeAGraphCoordinateIso_matrixUnitTangent (i : Fin r) :
    Derivation.dualCotangentMap (typeAGraphCoordinateIso R r).hom.hom
        (matrixUnitTangent i.castSucc i.succ) =
      matrixUnitTangent (k := R) i.rev.castSucc i.rev.succ := by
  apply (Derivation.cotangentLinearEquiv (R := R) (B := R)).injective
  rw [← cotangentDual_rootSubgroup_unit (Fin.castSucc_lt_succ (i := i)).ne,
    ← cotangentDual_rootSubgroup_unit (Fin.castSucc_lt_succ (i := i.rev)).ne,
    Derivation.cotangentLinearEquiv_dualCotangentMap, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply, ← typeAGraphCoordinateIso_hom_comp_rootSubgroupCoordinateMap,
    CommHopfAlgCat.hom_comp, derivationComp_comp, LinearMap.comp_apply]

end Differential

section PinnedAction

variable (R : Type u) [CommRing R] [Nontrivial R] [ConnectedSpace (PrimeSpectrum R)] (n : ℕ)

variable {Q : Type*} [Monoid Q] (ε : Q →* ℤˣ)

/-- **The quasi-split unitary action on the pinned group `GL_{n+1}`.** The action of `Q` through a
sign `ε` and the graph automorphism lifts the action through `ε` and the opposition automorphism on
the based root datum. -/
def unitaryPinnedAction :
    (rootModel R n).PinnedAction ((diagonalRootBase.{u} n).oppositionAction.comp ε) where
  coordinate := (typeAGraphAction R n).comp ε
  pointsAction_torusPoints_universal q := by
    apply (pointsMulEquiv (n + 1)).injective
    rcases Int.units_eq_one_or (ε q) with h | h
    · simp [pointsAction_comp, h]
    · -- The inverse of the based automorphism of `q` is the opposition automorphism.
      have hq : ((diagonalRootBase.{u} n).basedAut.subtype
          ((diagonalRootBase.{u} n).oppositionAction.comp ε q))⁻¹ =
            oppositionAut _ (diagonalRootBase n) := by
        rw [MonoidHom.comp_apply, h, ← map_inv, ← map_inv, Int.units_inv_eq_self,
          Base.oppositionAction_neg_one, Subgroup.subtype_apply]
      rw [pointsMulEquiv_pointsAction_typeAGraphAction_comp, h, typeAGraphMulAut_neg_one,
        pointsMulEquiv_rootModel_torusPoints, pointsMulEquiv_rootModel_torusPoints,
        typeAGraphAutomorphism_diagGL]
      refine congrArg _ (funext fun i ↦ ?_)
      rw [dualAction_weightRepresentation_apply, hq, toAdd_ofAdd, oppositionAut_smul_single,
        ofAdd_neg, map_inv]
  coordinate_mem_borel_iff q f := by
    rw [MonoidHom.comp_apply, standardPinning_borel]
    rcases Int.units_eq_one_or (ε q) with h | h
    · simp [h]
    · rw [h, typeAGraphAction_neg_one]
      dsimp only
      exact typeAGraphCoordinateIso_hom_mem_definingHopfIdeal_iff
  dualCotangentMap_simpleRootVector q i := by
    obtain ⟨j, rfl⟩ := (diagonalSupportEquiv.{u} n).symm.surjective i
    have hj := coe_diagonalSupportEquiv_symm.{u} n j
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, rootModel_simpleRootVector R n _ hj]
    rcases Int.units_eq_one_or (ε q) with h | h
    · rw [h, map_one, map_one, map_one, Equiv.Perm.one_apply, rootModel_simpleRootVector R n _ hj]
      simp
    · rw [rootModel_simpleRootVector R n _ (j := j.rev) (by simp [h]), h, typeAGraphAction_neg_one]
      dsimp only
      rw [typeAGraphCoordinateIso_inv]
      exact dualCotangentMap_typeAGraphCoordinateIso_matrixUnitTangent j

/-- The action on the coordinate algebra is the action through `ε` and the graph automorphism. -/
@[simp]
theorem unitaryPinnedAction_coordinate :
    (unitaryPinnedAction R n ε).coordinate = (typeAGraphAction R n).comp ε :=
  (rfl)

omit [Nontrivial R] in
/-- **The action through the graph automorphism on the diagonal torus**: on the characters of the
torus, a sign acts through the opposition automorphism of the based root datum. -/
theorem splitMaximalTorus_coordinateMap_comp_typeAGraphAction (u : ℤˣ) :
    (splitMaximalTorus R (n + 1)).coordinateMap.hom.comp
        (typeAGraphAction R n u).asIso.hom.hom =
      (MonoidAlgebra.mapDomainBialgHom R (AddMonoidHom.toMultiplicative
        ((diagonalRootBase.{u} n).oppositionAction u :
          (diagonalRootDatum (n + 1)).Aut).weightEquiv.toAddMonoidHom)).comp
        (splitMaximalTorus R (n + 1)).coordinateMap.hom := by
  have : Nontrivial R := PrimeSpectrum.nonempty_iff_nontrivial.mp inferInstance
  have h := (unitaryPinnedAction R n (.id ℤˣ)).coordinateMap_comp_coordinate u
  have hχ : ((rootModel R n).characterAut
      ((diagonalRootBase.{u} n).oppositionAction u : (diagonalRootDatum (n + 1)).Aut)).toMonoidHom =
        AddMonoidHom.toMultiplicative ((diagonalRootBase.{u} n).oppositionAction u :
          (diagonalRootDatum (n + 1)).Aut).weightEquiv.toAddMonoidHom := by
    refine MonoidHom.ext fun x ↦ ((rootModel R n).characterAut_apply _ x.toAdd).trans ?_
    rw [rootModel_characterEquiv]
    -- The identification of weights with characters is the identity, and an automorphism acts on
    -- weights through its weight equivalence by definition.
    rfl
  rw [MonoidHom.comp_apply, MonoidHom.id_apply, hχ, unitaryPinnedAction_coordinate,
    MonoidHom.comp_id] at h
  simpa only [standardPinning_torus] using h

/-- **The dual of the quasi-split unitary action.** The action of `Q` through a sign `ε` and the
graph automorphism lifts the dual of the action through `ε` and the opposition automorphism, for
`GL_{n+1}` as its own dual group. -/
def unitaryDualPinnedAction :
    (dualRootModel R n).PinnedAction
      ((diagonalRootBase.{u} n).dualGaloisAction
        ((diagonalRootBase.{u} n).oppositionAction.comp ε)) :=
  (unitaryPinnedAction R n ε).map (diagonalRootDatumEquivFlip (n + 1))
    (diagonalRootBase_map_diagonalRootDatumEquivFlip n) (dualRootModel_eq_map R n).symm fun q ↦ by
      rw [Base.dualGaloisAction_comp, Base.dualGaloisAction_oppositionAction, MonoidHom.comp_apply,
        MonoidHom.comp_apply, ← Base.coe_oppositionAction_map,
        diagonalRootBase_map_diagonalRootDatumEquivFlip]

/-- The action on the dual group is the action through `ε` and the graph automorphism. -/
@[simp]
theorem unitaryDualPinnedAction_coordinate :
    (unitaryDualPinnedAction R n ε).coordinate = (typeAGraphAction R n).comp ε :=
  (SplitMaximalTorus.RootModel.PinnedAction.map_coordinate ..).trans
    (unitaryPinnedAction_coordinate R n ε)

end PinnedAction

end TauCeti.GeneralLinear
