/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Basic
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.RootSubgroup.Opposite
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Similitude.RootSubgroup
import TauCeti.Algebra.AlgebraicGroup.Symplectic.Similitude.Tangent
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Weight

/-!
# The root groups of `GSp₂ₘ`

The root subgroups of `GSp₂ₘ` form a system of root groups `TauCeti.SplitMaximalTorus.RootGroups`
for the diagonal torus, over every commutative ring. The root datum is that of `GSp₂ₘ`,
`TauCeti.gspRootDatum`, with its character lattice written as the character lattice
`ℤ^{m+1}` of the diagonal torus.

## Main declarations

In the namespace `TauCeti.SymplecticSimilitude`:

* `splitRootDatum`: the root datum of `GSp₂ₘ` on the character lattice of the diagonal torus, with
  `splitRootDatum_root` and `splitRootDatum_reflectionPerm_self`.
* `coe_pointsMulEquiv_corootPoints`: the coroots on points.
* `rootGroups`: the system of root groups of `GSp₂ₘ`.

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

/-- The character lattice of `TauCeti.gspRootDatum` as the weight lattice of `GSp₂ₘ`. -/
private noncomputable def weightLatticeEquiv :
    ((ULift.{u} (Fin m) →₀ ℤ) × ℤ) ≃+ Weight m where
  toFun x := (x.2, fun i ↦ x.1 (ULift.up i))
  invFun wt := (Finsupp.equivFunOnFinite.symm fun i ↦ wt.2 i.down, wt.1)
  left_inv x := by ext <;> simp
  right_inv wt := by ext <;> simp
  map_add' x y := by ext <;> simp

/-- The character lattice of `TauCeti.gspRootDatum` as the character lattice `ℤ^{m+1}` of the
diagonal torus: `(x, k)` goes to the exponent vector of the weight `k e_t + ∑ᵢ xᵢ eᵢ`. -/
noncomputable def latticeEquiv :
    ((ULift.{u} (Fin m) →₀ ℤ) × ℤ) ≃ₗ[ℤ] (ULift.{u} (Fin (m + 1)) →₀ ℤ) :=
  ((weightLatticeEquiv m).trans (weightEquiv.{u} m)).toIntLinearEquiv

/-- The lattice comparison goes through the weight lattice. -/
theorem latticeEquiv_apply (x : (ULift.{u} (Fin m) →₀ ℤ) × ℤ) :
    latticeEquiv m x = weightEquiv.{u} m (x.2, fun i ↦ x.1 (ULift.up i)) :=
  (rfl)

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
  rw [h, latticeEquiv_apply]
  congr 1
  cases root with
  | positiveLong i =>
    rw [rootWeight_positiveLong, gspRootDatum_root_positiveLong]
    ext <;> simp [Finsupp.single_apply, Pi.single_apply, ULift.ext_iff, eq_comm]
  | negativeLong i =>
    rw [rootWeight_negativeLong, gspRootDatum_root_negativeLong]
    ext <;> simp [Finsupp.single_apply, Pi.single_apply, ULift.ext_iff, eq_comm]
  | difference i j hij =>
    rw [rootWeight_difference, gspRootDatum_root_difference]
    ext <;> simp [Finsupp.single_apply, Pi.single_apply, ULift.ext_iff, eq_comm]
  | positiveSum i j hij =>
    rw [rootWeight_positiveSum, gspRootDatum_root_positiveSum]
    ext <;> simp [Finsupp.single_apply, Pi.single_apply, ULift.ext_iff, eq_comm]
  | negativeSum i j hij =>
    rw [rootWeight_negativeSum, gspRootDatum_root, Symplectic.diagonalRootDatum_root_negativeSum]
    ext <;> simp [Finsupp.single_apply, Pi.single_apply, ULift.ext_iff, eq_comm]

/-- The coroots of `GSp₂ₘ` are those of `TauCeti.gspRootDatum`. -/
@[simp]
theorem splitRootDatum_coroot (root : RootSubgroupIndex m) :
    (splitRootDatum.{u} m).coroot root = (gspRootDatum.{u} m).coroot root := by
  simp [splitRootDatum, RootPairing.map]

/-- The pairing of a weight with a coroot of `GSp₂ₘ`. -/
theorem splitRootDatum_toLinearMap_weightEquiv_coroot (wt : Weight m)
    (root : RootSubgroupIndex m) :
    (splitRootDatum.{u} m).toLinearMap (weightEquiv.{u} m wt)
      ((splitRootDatum.{u} m).coroot root) = ∑ i, wt.2 i * root.corootVector i := by
  have h : weightEquiv.{u} m wt =
      latticeEquiv m (Finsupp.equivFunOnFinite.symm fun i ↦ wt.2 i.down, wt.1) := by
    rw [latticeEquiv_apply]
    rfl
  have hmap (x : (ULift.{u} (Fin m) →₀ ℤ) × ℤ) (y : (ULift.{u} (Fin m) → ℤ) × ℤ) :
      (splitRootDatum.{u} m).toLinearMap (latticeEquiv m x) y =
        (gspRootDatum.{u} m).toLinearMap x y := by
    simp [splitRootDatum, RootPairing.map]
  rw [h, hmap, splitRootDatum_coroot, gspRootDatum_toLinearMap_apply, gspRootDatum_coroot,
    mul_zero, add_zero, SplitTorus.dotPairing_apply, Finsupp.sum_fintype _ _ fun _ ↦ zero_mul _]
  refine Fintype.sum_equiv Equiv.ulift _ _ fun i ↦ ?_
  exact congrArg (wt.2 i.down * ·) (Symplectic.diagonalRootDatum_coroot_apply root i)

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

/-- The weight of the opposite root is the negative of the weight of the root. -/
@[simp]
theorem rootWeight_opposite (root : RootSubgroupIndex m) :
    rootWeight root.opposite = -rootWeight root := by
  cases root <;> simp only [RootSubgroupIndex.opposite_positiveLong,
    RootSubgroupIndex.opposite_negativeLong, RootSubgroupIndex.opposite_difference,
    RootSubgroupIndex.opposite_positiveSum, RootSubgroupIndex.opposite_negativeSum,
    rootWeight_positiveLong, rootWeight_negativeLong, rootWeight_difference,
    rootWeight_positiveSum, rootWeight_negativeSum] <;> abel

/-- The reflection in a root exchanges it with the opposite root. -/
@[simp]
theorem splitRootDatum_reflectionPerm_self (root : RootSubgroupIndex m) :
    (splitRootDatum.{u} m).reflectionPerm root root = root.opposite := by
  apply (splitRootDatum.{u} m).root.injective
  rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, splitRootDatum_root,
    splitRootDatum_root, rootWeight_opposite, map_neg]

end RootDatum

/-! ### The coroots on points -/

section Coroot

variable {R : Type u} [CommRing R] {m : ℕ} {A : Type w} [CommRing A] [Algebra R A]

/-- **The coroots of `GSp₂ₘ` on points**: the coroot of `α` sends `c` to the diagonal similitude
with multiplier `1` and with the entries `c ^ ±⟨eᵢ, α^∨⟩` at the `i`-th hyperbolic pair. -/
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
    apply (pointsMulEquiv R m A).injective
    apply Subtype.ext
    rw [map_mul, map_mul, map_mul, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_mul,
      coe_pointsMulEquiv_corootPoints, coe_pointsMulEquiv_mapDomain_rootSubgroupCoordinateMap,
      coe_pointsMulEquiv_mapDomain_rootSubgroupCoordinateMap,
      coe_pointsMulEquiv_mapDomain_rootSubgroupCoordinateMap,
      coe_pointsMulEquiv_mapDomain_rootSubgroupCoordinateMap, MulEquiv.apply_symm_apply,
      MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply,
      Prod.mk_mul_mk, Prod.mk_mul_mk, Prod.mk_mul_mk, mul_one, mul_one]
    exact congrArg (Prod.mk · 1) (root.hom_mul_hom_opposite a b c hc)

/-- The root groups of `GSp₂ₘ` are its root subgroups. -/
@[simp]
theorem rootGroups_rootHom (root : RootSubgroupIndex m) :
    (rootGroups R m).rootHom root = rootSubgroupCoordinateMap R root :=
  (rfl)

variable {R m}

/-- The root group of `GSp₂ₘ` for the root `α` sends `a` to the similitude `(x_α(a), 1)`. -/
theorem coe_pointsMulEquiv_rootGroups_rootPoints (root : RootSubgroupIndex m) {A : Type u}
    [CommRing A] [Algebra R A] (a : A) :
    (pointsMulEquiv R m A ((rootGroups R m).rootPoints root (.ofAdd a)) :
        GL (Fin (m + m)) A × Aˣ) =
      (((root.hom (R := A) (.ofAdd a) : GLSymplecticFin m A) : GL (Fin (m + m)) A), 1) := by
  rw [SplitMaximalTorus.RootGroups.rootPoints_ofAdd, rootGroups_rootHom,
    coe_pointsMulEquiv_mapDomain_rootSubgroupCoordinateMap, MulEquiv.apply_symm_apply]

end RootGroups

end TauCeti.SymplecticSimilitude
