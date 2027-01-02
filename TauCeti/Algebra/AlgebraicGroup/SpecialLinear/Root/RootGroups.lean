/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.DiagonalTorus.Coroot.Points
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Basic
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.DiagonalTorus.Coroot.Simple
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Root.Differential
import TauCeti.Algebra.Lie.SpecialLinear.Root.Basis
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection.Opposite

/-!
# Root groups of the diagonal torus of `SL_{r+1}`

The root subgroups `x_{ij} : 𝔾ₐ → SL_{r+1}` form a system of root groups for the diagonal split
maximal torus of `SL_{r+1}` and its root datum over every commutative ring. They send an element
`a` to the matrix `1 + a E_{ij}`. The diagonal torus and the root groups account for the coroot
and off-diagonal vectors of `TauCeti.specialLinearRootBasis`, respectively.

## Main definitions

* `TauCeti.SpecialLinear.rootGroups`: the system of root groups of `SL_{r+1}`.

## Main results

* `TauCeti.SpecialLinear.rootGroups_rootHom`: the coordinate map for each root group.
* `TauCeti.SpecialLinear.rootGroups_rootPoints`: the root groups of `SL_{r+1}` on points.

## References

* B. Conrad, *Reductive group schemes*, Panoramas et Synthèses 42–43, SMF, 2014,
  Theorem 4.2.6, formula (4.2.1), for the rank-one relation on opposite root groups.
* The construction follows `TauCeti.GeneralLinear.rootGroups` by the Tau Ceti contributors and
  Richard Eager. The conversion from semirings to rings in the conjugation proof follows
  the Tau Ceti contributors' `hasConjugationWeight_splitFormRootSubgroupCoordinateMap`.
-/

public section

open TauCeti TauCeti.AdditiveGroup

universe u v

namespace TauCeti.SpecialLinear

variable (R : Type u) [CommRing R]

/-- The images of the torus and root-subgroup tangent maps span `Lie SL_{r+1}`. -/
private theorem range_sup_iSup_range_eq_top (r : ℕ) :
    LinearMap.range (Derivation.dualCotangentMap (splitMaximalTorus R r).coordinateMap.hom) ⊔
      ⨆ p : SplitTorus.CoordinateRootIndex (Fin (r + 1)), LinearMap.range
        (Derivation.dualCotangentMap (rootSubgroupCoordinateMap (R := R) p.property).hom) =
      ⊤ := by
  let E := (Derivation.cotangentLinearEquiv (R := R)
      (A := coordinateHopfAlgebra R (r + 1)) (B := R)).trans
    (tangentLieEquivSl (R := R) (B := R) (r + 1)).toLinearEquiv
  have hE {K : Type u} [CommRing K] [Bialgebra R K]
      (φ : coordinateHopfAlgebra R (r + 1) →ₐc[R] K)
      (d : Derivation R K (Bialgebra.CounitAlgebra R K R)) :
      E (Derivation.dualCotangentMap φ (Derivation.cotangentLinearEquiv.symm d)) =
        tangentMatrix (r + 1) (derivationComp (B := R) φ d) := by
    simp only [E, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
      Derivation.cotangentLinearEquiv_dualCotangentMap]
    exact tangentLieEquivSl_apply _ _
  apply Submodule.map_injective_of_injective (f := E.toLinearMap) E.injective
  rw [Submodule.map_top, LinearMap.range_eq_top.mpr E.surjective]
  apply (Submodule.eq_top_iff_forall_basis_mem (specialLinearRootBasis r R)).mpr
  rintro (i | p)
  · rw [specialLinearRootBasis_inl, specialLinearCorootBasis_apply]
    refine Submodule.map_mono le_sup_left ?_
    rw [splitMaximalTorus_coordinateMap]
    let d := (MultiplicativeGroup.tangentLinearEquiv (R := R) (B := R)).symm 1
    let g := (BialgHom.id R _).cocharacter
      (FunLike.evalAddMonoidHom (ULift.{u} (Fin r) →₀ ℤ) (ULift.up i)).toMultiplicative
    have hg : g.comp (diagonalTorusCoordinateMap r R).hom = simpleCorootCocharacter r R i := by
      rw [BialgHom.cocharacter_id_comp, simpleCorootCocharacter_def]
    refine ⟨_, ⟨Derivation.dualCotangentMap g (Derivation.cotangentLinearEquiv.symm d), rfl⟩, ?_⟩
    rw [← LinearMap.comp_apply (Derivation.dualCotangentMap _),
      ← Derivation.dualCotangentMap_comp, hg]
    exact (hE (simpleCorootCocharacter r R i) d).trans
      ((tangentMatrix_derivationComp_simpleCorootCocharacter i d).trans
        (by rw [LinearEquiv.apply_symm_apply]))
  · rw [specialLinearRootBasis_inr]
    refine Submodule.map_mono (le_sup_of_le_right (le_iSup_of_le p le_rfl)) ?_
    let d := (AdditiveGroup.gaTangentLinearEquiv (R := R) (B := R)).symm
      (specialLinearRootSign r R p.val.1 p.val.2)
    refine ⟨_, ⟨Derivation.cotangentLinearEquiv.symm d, rfl⟩, ?_⟩
    refine (hE _ d).trans ((tangentMatrix_derivationComp_rootSubgroup p.property d).trans ?_)
    rw [LinearEquiv.apply_symm_apply]
    apply Subtype.ext
    simp only [specialLinearSignedRoot_val, LieAlgebra.SpecialLinear.val_single]

/-- **The root groups of `SL_{r+1}`**: the root subgroups `x_{ij}` of the diagonal split maximal
torus, over every commutative ring. -/
noncomputable def rootGroups (r : ℕ) :
    (splitMaximalTorus R r).RootGroups (diagonalRootDatum.{u} r) where
  rootHom p := rootSubgroupCoordinateMap (R := R) p.property
  rootHom_surjective p := rootSubgroupCoordinateMap_surjective p.property
  hasConjugationWeight p := by
    rw [splitMaximalTorus_coordinateMap]
    refine BialgHom.hasConjugationWeight_iff_forall.mpr fun A _ _ t a ↦ ?_
    -- The criterion quantifies over semirings. The map from `R` supplies additive inverses.
    let : CommRing A := (algebraMap R A).commSemiringToCommRing
    rw [mapDomain_diagonalTorusCoordinateMap, mapDomain_rootSubgroupCoordinateMap,
      ← mul_inv_eq_iff_eq_mul]
    rw [diagonalTorusPoints_mul_rootSubgroupPoints_mul_inv_eq_root,
      DiagonalizableGroup.charOfPoint_apply_coe, MulEquiv.apply_symm_apply, toAdd_ofAdd]
    -- The induced ring on `A` has the original semiring structure used by `gaPointsMulEquiv`.
    rfl
  range_sup_iSup_range_eq_top := range_sup_iSup_range_eq_top R r
  mapDomain_mul_opposite p A _ _ a b c hc := by
    apply (pointsMulEquiv (R := R) (A := A) (r + 1)).injective
    have hp : (diagonalRootDatum.{u} r).reflectionPerm p p =
        ⟨(p.val.2, p.val.1), p.property.symm⟩ :=
      Subtype.ext (by simp only [diagonalRootDatum_reflectionPerm,
        SplitTorus.coordinatePermRootIndex_coe, Equiv.swap_apply_left, Equiv.swap_apply_right])
    rw [hp, mapDomain_rootSubgroupCoordinateMap, mapDomain_rootSubgroupCoordinateMap]
    simp only [map_mul]
    repeat rw [pointsMulEquiv_rootSubgroupPoints]
    rw [pointsMulEquiv_corootPoints]
    simp only [MulEquiv.apply_symm_apply, toAdd_ofAdd]
    exact Matrix.SpecialLinearGroup.transvection_mul_transvection_eq_mul_diag2nUnit_mul
      p.property a b c hc

/-- The root group of `SL_{r+1}` indexed by `(i, j)` is the root subgroup `x_{ij}`. -/
@[simp]
theorem rootGroups_rootHom (r : ℕ) (p : SplitTorus.CoordinateRootIndex (Fin (r + 1))) :
    (rootGroups R r).rootHom p = rootSubgroupCoordinateMap (R := R) p.property :=
  (rfl)

/-- On points, the root group of `SL_{r+1}` indexed by `(i, j)` is the root subgroup `x_{ij}`. -/
@[simp]
theorem rootGroups_rootPoints (r : ℕ) (p : SplitTorus.CoordinateRootIndex (Fin (r + 1)))
    {A : Type v} [CommRing A] [Algebra R A] (a : A) :
    (rootGroups R r).rootPoints p (.ofAdd a) =
      rootSubgroupPoints p.property (gaPointsMulEquiv.symm (.ofAdd a)) := by
  rw [SplitMaximalTorus.RootGroups.rootPoints_ofAdd, rootGroups_rootHom,
    mapDomain_rootSubgroupCoordinateMap]

end TauCeti.SpecialLinear
