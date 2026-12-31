/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.RootVector
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.RootSubgroup.Differential
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Similitude.Root.Subgroup
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Similitude.Tangent
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Weight
import TauCeti.LinearAlgebra.RootSystem.HomInvariance
import TauCeti.Logic.Equiv.Set

/-!
# The root groups of `GSp₂ₘ`

The root subgroups of `GSp₂ₘ` form a system of root groups `TauCeti.SplitMaximalTorus.RootGroups`
for the diagonal torus, over every commutative ring. The root datum is that of `GSp₂ₘ`,
`TauCeti.gspRootDatum`, with its character lattice written as the character lattice
`ℤ^{m+1}` of the diagonal torus.

## Main declarations

In the namespace `TauCeti.SymplecticSimilitude`:

* `splitRootDatum`: the root datum of `GSp₂ₘ` on the character lattice of the diagonal torus, with
  `splitRootDatum_root`, `splitRootDatum_coroot`, `splitRootDatum_toLinearMap_latticeEquiv` and
  `splitRootDatum_reflectionPerm`.
* `splitRootDatumEquiv`: the equivalence from `TauCeti.gspRootDatum` to `splitRootDatum`; it gives
  the reducedness of `splitRootDatum` and its base `splitBase`, with
  `gspBase_map_splitRootDatumEquiv`, `splitBase_map_symm_splitRootDatumEquiv`, `splitBase_isPos_iff`
  and the numbering `splitBaseSupportEquiv` of its members.
* `coe_pointsMulEquiv_corootPoints`: the coroots on points.
* `rootGroups`: the system of root groups of `GSp₂ₘ`.
* `rootGroups_rootVector`: the root vectors of `GSp₂ₘ` are the images of those of `Sp₂ₘ`, with
  `submatrix_tangentMatrix_rootGroups_rootVector` and `tangentMultiplier_rootGroups_rootVector` for
  their matrices and multipliers.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXII, Théorème 1.1 and
  Notations 1.3.
* J. S. Milne, *Algebraic Groups* (2017), §24.6, for the root subgroups of `Sp₂ₘ`.
-/

public section

open CategoryTheory Matrix WithConv
open TauCeti.AdditiveGroup (gaPointsMulEquiv)
open TauCeti.GLSymplecticFin (RootSubgroupIndex)

namespace TauCeti.SymplecticSimilitude

universe u w

/-! ### The root datum on the character lattice of the diagonal torus -/

section RootDatum

variable (m : ℕ)

/-- The character lattice of `TauCeti.gspRootDatum` as the character lattice `ℤ^{m+1}` of the
diagonal torus: `(x, k)` goes to the exponent vector of the weight `k e_t + ∑ᵢ xᵢ eᵢ`. -/
noncomputable def latticeEquiv :
    ((ULift.{u} (Fin m) →₀ ℤ) × ℤ) ≃ₗ[ℤ] (ULift.{u} (Fin (m + 1)) →₀ ℤ) :=
  ((toGspCharacterLattice.{u} m).symm.trans (weightEquiv.{u} m)).toIntLinearEquiv

/-- The lattice comparison goes through the weight lattice. -/
theorem latticeEquiv_apply (x : (ULift.{u} (Fin m) →₀ ℤ) × ℤ) :
    latticeEquiv m x = weightEquiv.{u} m ((toGspCharacterLattice.{u} m).symm x) :=
  (rfl)

/-- The inverse of the lattice comparison goes through the weight lattice. -/
theorem latticeEquiv_symm_apply (x : ULift.{u} (Fin (m + 1)) →₀ ℤ) :
    (latticeEquiv m).symm x = toGspCharacterLattice.{u} m ((weightEquiv.{u} m).symm x) :=
  (rfl)

/-- The lattice comparison sends the image of a weight in the lattice of `TauCeti.gspRootDatum` to
its exponent vector. -/
@[simp]
theorem latticeEquiv_toGspCharacterLattice (wt : Weight m) :
    latticeEquiv m (toGspCharacterLattice.{u} m wt) = weightEquiv.{u} m wt := by
  rw [latticeEquiv_apply, AddEquiv.symm_apply_apply]

/-- **The root datum of `GSp₂ₘ` on the character lattice of its diagonal torus.** -/
noncomputable def splitRootDatum :
    RootDatum (RootSubgroupIndex m) (ULift.{u} (Fin (m + 1)) →₀ ℤ)
      ((ULift.{u} (Fin m) → ℤ) × ℤ) :=
  (gspRootDatum.{u} m).map (Equiv.refl _) (latticeEquiv m) (LinearEquiv.refl ℤ _)

variable {m}

/-- The roots of `GSp₂ₘ` are the weights `rootWeight` of the diagonal torus on its root
subgroups. -/
@[simp]
theorem splitRootDatum_root (root : RootSubgroupIndex m) :
    (splitRootDatum.{u} m).root root = weightEquiv.{u} m (rootWeight root) := by
  have h : (splitRootDatum.{u} m).root root = latticeEquiv m ((gspRootDatum.{u} m).root root) := by
    simp [splitRootDatum, RootPairing.map]
  rw [h, ← toGspCharacterLattice_rootWeight, latticeEquiv_toGspCharacterLattice]

/-- The coroots of `GSp₂ₘ` are those of `TauCeti.gspRootDatum`. -/
@[simp]
theorem splitRootDatum_coroot (root : RootSubgroupIndex m) :
    (splitRootDatum.{u} m).coroot root = (gspRootDatum.{u} m).coroot root := by
  simp [splitRootDatum, RootPairing.map]

/-- The pairing of `splitRootDatum` is that of `TauCeti.gspRootDatum`, read through the comparison
of the character lattices. -/
@[simp]
theorem splitRootDatum_toLinearMap_latticeEquiv (x : (ULift.{u} (Fin m) →₀ ℤ) × ℤ)
    (y : (ULift.{u} (Fin m) → ℤ) × ℤ) :
    (splitRootDatum.{u} m).toLinearMap (latticeEquiv m x) y =
      (gspRootDatum.{u} m).toLinearMap x y := by
  simp [splitRootDatum, RootPairing.map]

/-- The pairing of a weight with a coroot of `GSp₂ₘ`. -/
theorem splitRootDatum_toLinearMap_weightEquiv_coroot (wt : Weight m)
    (root : RootSubgroupIndex m) :
    (splitRootDatum.{u} m).toLinearMap (weightEquiv.{u} m wt)
      ((splitRootDatum.{u} m).coroot root) = ∑ i, wt.2 i * root.corootVector i := by
  rw [← latticeEquiv_toGspCharacterLattice, splitRootDatum_toLinearMap_latticeEquiv,
    splitRootDatum_coroot,
    gspRootDatum_toLinearMap_apply, gspRootDatum_coroot, mul_zero, add_zero,
    SplitTorus.dotPairing_apply, Finsupp.sum_fintype _ _ fun _ ↦ zero_mul _]
  refine Fintype.sum_equiv Equiv.ulift _ _ fun i ↦ ?_
  simp only [toGspCharacterLattice_apply_fst_apply, Symplectic.diagonalRootDatum_coroot_apply,
    Equiv.ulift_apply]

/-- The pairing of the weights of the standard representation with a coroot. -/
theorem splitRootDatum_toLinearMap_letterWeight_coroot (x : Fin m ⊕ Fin m)
    (root : RootSubgroupIndex m) :
    (splitRootDatum.{u} m).toLinearMap (weightEquiv.{u} m (letterWeight x))
      ((splitRootDatum.{u} m).coroot root) = root.corootExponent x := by
  rw [splitRootDatum_toLinearMap_weightEquiv_coroot]
  rcases x with i | i <;> simp [Pi.single_apply]

/-- The pairing of the multiplier with a coroot is zero. -/
theorem splitRootDatum_toLinearMap_multiplierWeight_coroot (root : RootSubgroupIndex m) :
    (splitRootDatum.{u} m).toLinearMap (weightEquiv.{u} m (multiplierWeight m))
      ((splitRootDatum.{u} m).coroot root) = 0 := by
  rw [splitRootDatum_toLinearMap_weightEquiv_coroot]
  simp

/-- The reflections of `splitRootDatum` permute the roots as those of `TauCeti.gspRootDatum` do. -/
@[simp]
theorem splitRootDatum_reflectionPerm (root : RootSubgroupIndex m) :
    (splitRootDatum.{u} m).reflectionPerm root = (gspRootDatum.{u} m).reflectionPerm root := by
  ext1
  simp [splitRootDatum, RootPairing.map]

/-- The reflection in a root exchanges it with the opposite root. -/
theorem splitRootDatum_reflectionPerm_self (root : RootSubgroupIndex m) :
    (splitRootDatum.{u} m).reflectionPerm root root = root.opposite := by
  simp

variable (m)

/-- **The root datum on the character lattice of the diagonal torus is that of `GSp₂ₘ`**: the
equivalence from `TauCeti.gspRootDatum` given by `latticeEquiv` on characters and by the identity on
cocharacters and on the indices of the roots. -/
noncomputable def splitRootDatumEquiv : (gspRootDatum.{u} m).Equiv (splitRootDatum.{u} m) where
  weightMap := latticeEquiv m
  coweightMap := LinearMap.id
  indexEquiv := Equiv.refl _
  weight_coweight_transpose :=
    LinearMap.ext₂ fun y x ↦ splitRootDatum_toLinearMap_latticeEquiv x y
  root_weightMap := by
    ext1 root
    simp only [Function.comp_apply, LinearEquiv.coe_toLinearMap, Equiv.refl_apply,
      splitRootDatum_root, ← toGspCharacterLattice_rootWeight, latticeEquiv_toGspCharacterLattice]
  coroot_coweightMap := by
    ext1 root
    simp only [Function.comp_apply, LinearMap.id_apply, Equiv.refl_symm, Equiv.refl_apply,
      splitRootDatum_coroot]
  bijective_weightMap := (latticeEquiv m).bijective
  bijective_coweightMap := Function.bijective_id

/-- On characters, `splitRootDatumEquiv` is the lattice comparison `latticeEquiv`. -/
@[simp]
theorem splitRootDatumEquiv_weightMap :
    (splitRootDatumEquiv.{u} m).weightMap = (latticeEquiv.{u} m).toLinearMap :=
  (rfl)

/-- On cocharacters, `splitRootDatumEquiv` is the identity. -/
@[simp]
theorem splitRootDatumEquiv_coweightMap :
    (splitRootDatumEquiv.{u} m).coweightMap = LinearMap.id :=
  (rfl)

/-- On characters, the linear equivalence of `splitRootDatumEquiv` is `latticeEquiv`. -/
@[simp]
theorem splitRootDatumEquiv_weightEquiv :
    (splitRootDatumEquiv.{u} m).weightEquiv = latticeEquiv m :=
  LinearEquiv.ext fun x ↦ by simp

/-- On cocharacters, the linear equivalence of `splitRootDatumEquiv` is the identity. -/
@[simp]
theorem splitRootDatumEquiv_coweightEquiv :
    (splitRootDatumEquiv.{u} m).coweightEquiv = .refl ℤ _ :=
  LinearEquiv.ext fun y ↦ by simp

/-- `splitRootDatumEquiv` keeps the indices of the roots. -/
@[simp]
theorem splitRootDatumEquiv_indexEquiv :
    (splitRootDatumEquiv.{u} m).indexEquiv = Equiv.refl _ :=
  (rfl)

/-- The root datum of `GSp₂ₘ` on the character lattice of its diagonal torus is reduced. -/
instance instIsReducedSplitRootDatum : (splitRootDatum.{u} m).IsReduced :=
  (splitRootDatumEquiv m).isReduced

/-- **The base of `GSp₂ₘ` on the character lattice of its diagonal torus**: the image of
`TauCeti.gspBase`. -/
noncomputable def splitBase : (splitRootDatum.{u} m).Base :=
  (gspBase m).map (splitRootDatumEquiv m)

/-- `splitRootDatumEquiv` carries `TauCeti.gspBase` to `splitBase`. -/
@[simp]
theorem gspBase_map_splitRootDatumEquiv :
    (gspBase.{u} m).map (splitRootDatumEquiv m) = splitBase m :=
  (rfl)

/-- The inverse of `splitRootDatumEquiv` carries `splitBase` to `TauCeti.gspBase`. -/
@[simp]
theorem splitBase_map_symm_splitRootDatumEquiv :
    (splitBase.{u} m).map (RootPairing.Equiv.symm _ _ (splitRootDatumEquiv m)) = gspBase m := by
  rw [splitBase, RootPairing.Base.map_symm_map]

/-- The simple roots of `splitBase` have the same indices as those of `TauCeti.gspBase`. -/
@[simp]
theorem splitBase_support : (splitBase.{u} m).support = (gspBase.{u} m).support := by
  classical
  rw [splitBase, RootPairing.Base.support_map_eq, splitRootDatumEquiv_indexEquiv, Equiv.coe_refl,
    Finset.image_id]

/-- The positive roots of `splitBase` have the same indices as those of `TauCeti.gspBase`. -/
@[simp]
theorem splitBase_isPos_iff (root : RootSubgroupIndex m) :
    (splitBase.{u} m).IsPos root ↔ (gspBase.{u} m).IsPos root := by
  rw [splitBase]
  simpa only [splitRootDatumEquiv_indexEquiv, Equiv.refl_apply] using
    (gspBase.{u} m).isPos_map_iff (splitRootDatumEquiv m) root

/-- **The numbering of the simple roots of `GSp₂ₘ`**: the numbers `0, …, m - 1` go to the indices
`TauCeti.Symplectic.diagonalSimpleRootIndex` of the simple roots
`e₁ - e₂, …, eₘ₋₁ - eₘ, 2eₘ - e_t`, in this order. -/
noncomputable def splitBaseSupportEquiv : Fin m ≃ (splitBase.{u} m).support :=
  (Equiv.Set.univ (Fin m)).symm.trans <|
    ((bijOn_diagonalSimpleRootIndex_gspBase.{u} m).equiv _).trans <|
      Equiv.subtypeEquivRight fun p ↦ by rw [splitBase_support, Finset.mem_coe]

/-- The simple root with number `i` has index `TauCeti.Symplectic.diagonalSimpleRootIndex m i`. -/
@[simp]
theorem coe_splitBaseSupportEquiv_apply (i : Fin m) :
    (splitBaseSupportEquiv.{u} m i : RootSubgroupIndex m) =
      Symplectic.diagonalSimpleRootIndex m i := by
  rw [splitBaseSupportEquiv, Equiv.trans_apply, Equiv.trans_apply,
    Equiv.subtypeEquivRight_apply_coe]
  exact (bijOn_diagonalSimpleRootIndex_gspBase.{u} m).equiv_apply _

end RootDatum

/-! ### The coroots on points -/

section Coroot

variable {R : Type u} [CommRing R] {m : ℕ} {A : Type w} [CommRing A] [Algebra R A]

/-- **The coroots of `GSp₂ₘ` on points**: the coroot of `α` sends `c` to the diagonal similitude
with multiplier `1` and with the entries `c ^ ±⟨eᵢ, α^∨⟩` at the `i`-th hyperbolic pair. The
attribute is `simp↓` so that `simp` applies it before it rewrites the arguments of the left side. -/
@[simp↓]
theorem coe_pointsMulEquiv_corootPoints (root : RootSubgroupIndex m) (c : Aˣ) :
    (pointsMulEquiv R m A ((splitMaximalTorus R m).corootPoints (splitRootDatum.{u} m) root c) :
        GL (Fin (m + m)) A × Aˣ) =
      (GeneralLinearGroup.diagonal fun k ↦ c ^ root.corootExponent (finSumFinEquiv.symm k), 1) := by
  rw [SplitMaximalTorus.corootPoints_def, SplitMaximalTorus.cocharacter_def,
    splitMaximalTorus_coordinateMap, BialgHom.pointsHom_cocharacter]
  set ψ := (splitRootDatum.{u} m).toLinearMap.coweightCocharacter
    ((splitRootDatum.{u} m).coroot root)
  set t := DiagonalizableGroup.cocharPoints ψ
    ((DiagonalizableGroup.pointsMulEquiv (R := R)).symm (zpowersHom Aˣ c)) with ht
  have hval (wt : Weight m) : torusCharacter (SplitTorus.pointsMulEquiv t) (weightEquiv.{u} m wt) =
      c ^ (splitRootDatum.{u} m).toLinearMap (weightEquiv.{u} m wt)
        ((splitRootDatum.{u} m).coroot root) := by
    rw [← SplitTorus.charOfPoint_weightCharacter, SplitTorus.weightCharacter_coe,
      ← DiagonalizableGroup.pointsMulEquiv_apply, ht,
      DiagonalizableGroup.pointsMulEquiv_cocharPoints_symm_zpowersHom,
      LinearMap.pairing_coweightCocharacter, toAdd_ofAdd]
  rw [coe_pointsMulEquiv_mapDomain_splitTorusCoordinateMap,
    ← torusCharacter_weightEquiv_multiplierWeight (SplitTorus.pointsMulEquiv t), hval,
    splitRootDatum_toLinearMap_multiplierWeight_coroot, zpow_zero]
  refine congrArg (Prod.mk · 1) (congrArg _ (funext fun k ↦ ?_))
  rw [hval, splitRootDatum_toLinearMap_letterWeight_coroot]

end Coroot

/-! ### The root groups -/

section RootGroups

variable (R : Type u) [CommRing R] (m : ℕ)

/-- **The system of root groups of `GSp₂ₘ`** for its diagonal torus: the root subgroups of `Sp₂ₘ`,
as similitudes with multiplier `1`. -/
noncomputable def rootGroups : (splitMaximalTorus R m).RootGroups (splitRootDatum.{u} m) where
  rootHom := rootSubgroupCoordinateMap R
  rootHom_surjective := rootSubgroupCoordinateMap_surjective R
  hasConjugationWeight root := by
    rw [splitRootDatum_root]
    exact hasConjugationWeight_rootSubgroupCoordinateMap R root
  range_sup_iSup_range_eq_top := by
    rw [splitMaximalTorus_coordinateMap]
    exact range_splitTorus_sup_iSup_range_rootSubgroup_eq_top R m
  mapDomain_mul_opposite root A _ _ a b c hc := by
    rw [splitRootDatum_reflectionPerm_self]
    have hpoint (r : RootSubgroupIndex m) (x : A) :
        (pointsMulEquiv R m A (BialgHom.mapDomain (A := A) (rootSubgroupCoordinateMap R r).hom
          (gaPointsMulEquiv.symm (.ofAdd x))) : GL (Fin (m + m)) A × Aˣ) =
          (((r.hom (R := A) (.ofAdd x) : GLSymplecticFin m A) : GL (Fin (m + m)) A), 1) := by
      rw [coe_pointsMulEquiv_mapDomain_rootSubgroupCoordinateMap, MulEquiv.apply_symm_apply]
    apply (pointsMulEquiv R m A).injective
    apply Subtype.ext
    rw [map_mul, map_mul, map_mul, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_mul,
      coe_pointsMulEquiv_corootPoints, hpoint, hpoint, hpoint, hpoint]
    simp only [Prod.mk_mul_mk, mul_one]
    exact congrArg (Prod.mk · 1) (root.hom_mul_hom_opposite a b c hc)

/-- The root groups of `GSp₂ₘ` are its root subgroups. -/
@[simp]
theorem rootGroups_rootHom (root : RootSubgroupIndex m) :
    (rootGroups R m).rootHom root = rootSubgroupCoordinateMap R root :=
  (rfl)

variable {R m}

/-- The root group of `GSp₂ₘ` for the root `α` sends `a` to the similitude `(x_α(a), 1)`. The
attribute is `simp↓` so that `simp` applies it before it rewrites the arguments of the left side. -/
@[simp↓]
theorem coe_pointsMulEquiv_rootGroups_rootPoints (root : RootSubgroupIndex m) {A : Type w}
    [CommRing A] [Algebra R A] (a : A) :
    (pointsMulEquiv R m A ((rootGroups R m).rootPoints root (.ofAdd a)) :
        GL (Fin (m + m)) A × Aˣ) =
      (((root.hom (R := A) (.ofAdd a) : GLSymplecticFin m A) : GL (Fin (m + m)) A), 1) := by
  rw [SplitMaximalTorus.RootGroups.rootPoints_ofAdd, rootGroups_rootHom,
    coe_pointsMulEquiv_mapDomain_rootSubgroupCoordinateMap, MulEquiv.apply_symm_apply]

/-- **The root vectors of `GSp₂ₘ` are the images of those of `Sp₂ₘ`** under the differential of the
inclusion `Sp₂ₘ → GSp₂ₘ`. -/
theorem rootGroups_rootVector (root : RootSubgroupIndex m) :
    (rootGroups R m).rootVector root =
      derivationComp (B := R)
        (ConstantFormSimilitude.kernelInclusionCoordinateMap R (m + m) (JFin m R)).hom
        (Symplectic.rootVector root) := by
  rw [SplitMaximalTorus.RootGroups.rootVector_def, rootGroups_rootHom,
    rootSubgroupCoordinateMap_def, _root_.CommHopfAlgCat.hom_comp, derivationComp_comp,
    LinearMap.comp_apply, Symplectic.rootVector_def]

/-- The matrix of a root vector of `GSp₂ₘ` is the root matrix with parameter `1`. -/
@[simp]
theorem submatrix_tangentMatrix_rootGroups_rootVector (root : RootSubgroupIndex m) :
    (ConstantFormSimilitude.tangentMatrix (B := R) ((rootGroups R m).rootVector root)).submatrix
      finSumFinEquiv finSumFinEquiv = root.tangentMatrix 1 := by
  rw [SplitMaximalTorus.RootGroups.rootVector_def, rootGroups_rootHom,
    submatrix_tangentMatrix_rootSubgroup, LinearEquiv.apply_symm_apply]

/-- The scalar of a root vector of `GSp₂ₘ` is zero. -/
@[simp]
theorem tangentMultiplier_rootGroups_rootVector (root : RootSubgroupIndex m) :
    ConstantFormSimilitude.tangentMultiplier (B := R) ((rootGroups R m).rootVector root) = 0 := by
  rw [SplitMaximalTorus.RootGroups.rootVector_def, rootGroups_rootHom,
    tangentMultiplier_rootSubgroup]

end RootGroups

end TauCeti.SymplecticSimilitude
