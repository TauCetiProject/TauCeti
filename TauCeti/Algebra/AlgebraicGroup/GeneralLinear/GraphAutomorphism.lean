/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Action
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.InnerConjugation
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Points.Iso
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.InverseTranspose
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Subgroup
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.Basic
public import TauCeti.GroupTheory.GroupAction.Involution
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.GraphAutomorphism

/-!
# The type-A graph automorphism on the general linear group scheme

Over every commutative ring `R`, the automorphism `g ↦ Q (g⁻¹)ᵀ Q⁻¹` of the group scheme
`GL_{r+1}`, where `Q` is the antidiagonal matrix with entries `1, -1, 1, …` from the top row, is
the composite of inverse transpose and the inner automorphism of `Q`. This file defines the
corresponding automorphism of the coordinate Hopf algebra. On points with values in any
`R`-algebra it is `TauCeti.typeAGraphAutomorphism`.

The automorphism is an involution. It preserves the upper triangular Borel subgroup and exchanges
the root subgroups of the `i`-th and the `(r - 1 - i)`-th simple root, without changing their
parameters.

## Main definitions

* `TauCeti.GeneralLinear.typeAGraphCoordinateIso`: the graph automorphism on coordinates.
* `TauCeti.GeneralLinear.typeAGraphAction`: the action of `{1, -1}` on `GL_{r+1}` in which `-1`
  acts by the graph automorphism.

## Main results

* `TauCeti.GeneralLinear.pointsMulEquiv_comp_typeAGraphCoordinateIso`: its effect on points.
* `TauCeti.GeneralLinear.typeAGraphCoordinateIso_hom_comp_self`: it is an involution.
* `TauCeti.GeneralLinear.typeAGraphCoordinateIso_hom_comp_rootSubgroupCoordinateMap`: its effect
  on the simple root subgroups.
* `TauCeti.GeneralLinear.typeAGraphCoordinateIso_hom_mem_definingHopfIdeal_iff`: it preserves the
  upper triangular subgroup.
* `TauCeti.GeneralLinear.pointsMulEquiv_pointsAction_typeAGraphAction`: on points, the action is
  `TauCeti.typeAGraphMulAut`.

## References

* B. Conrad, *Reductive Group Schemes* (2014), Example 7.1.10.
-/

public section

open CategoryTheory WithConv TauCeti.CommHopfAlgCat

namespace TauCeti.GeneralLinear

universe u v

variable (R : Type u) [CommRing R] (r : ℕ)

/-- **The type-`A` graph automorphism in coordinates.** The coordinate Hopf-algebra automorphism of
`GL_{r+1}` over `R` corresponding to the automorphism `g ↦ Q (g⁻¹)ᵀ Q⁻¹` of group schemes, where
`Q` is the signed reversal matrix `TauCeti.typeAGraphConjugator`. -/
noncomputable def typeAGraphCoordinateIso :
    coordinateHopfAlgebra R (r + 1) ≅ coordinateHopfAlgebra R (r + 1) :=
  CommHopfAlgCat.innerConjugationIso _
      ((pointsMulEquiv (r + 1)).symm (typeAGraphConjugator r R)) ≪≫
    inverseTransposeCoordinateIso R (r + 1)

/-- **On points with values in any algebra, the coordinate automorphism is the graph automorphism
of matrices.** -/
theorem pointsMulEquiv_comp_typeAGraphCoordinateIso (A : Type v) [CommRing A] [Algebra R A]
    (f : WithConv (coordinateHopfAlgebra R (r + 1) →ₐ[R] A)) :
    pointsMulEquiv (r + 1) (toConv (f.ofConv.comp ((typeAGraphCoordinateIso R r).hom.hom :
        coordinateHopfAlgebra R (r + 1) →ₐ[R] coordinateHopfAlgebra R (r + 1)))) =
      typeAGraphAutomorphism r A (pointsMulEquiv (r + 1) f) := by
  let H := coordinateHopfAlgebra R (r + 1)
  let c := (pointsMulEquiv (R := R) (A := R) (r + 1)).symm (typeAGraphConjugator r R)
  let x := toConv (f.ofConv.comp ((inverseTransposeCoordinateIso R (r + 1)).hom.hom : H →ₐ[R] H))
  have hcomp : toConv (f.ofConv.comp ((typeAGraphCoordinateIso R r).hom.hom : H →ₐ[R] H)) =
      toConv (x.ofConv.comp (HopfAlgebra.pointConjugationAlgHom c)) := by
    rw [← CommHopfAlgCat.innerConjugationIso_hom_toAlgHom]
    -- Composition of the coordinate maps is associative by definition.
    rfl
  have hc : pointsMulEquiv (r + 1) (AlgHom.mapValue (Algebra.ofId R A) c) =
      typeAGraphConjugator r A := by
    rw [pointsMulEquiv_mapValue, MulEquiv.apply_symm_apply]
    exact map_typeAGraphConjugator (algebraMap R A) r
  rw [hcomp, HopfAlgebra.comp_pointConjugationAlgHom, map_mul, map_mul, map_inv, hc,
    pointsMulEquiv_toConv_comp_inverseTransposeCoordinateIso, typeAGraphAutomorphism_apply]

variable {R r}

/-- **The graph automorphism is an involution**, in coordinates. -/
@[reassoc (attr := simp)]
theorem typeAGraphCoordinateIso_hom_comp_self :
    (typeAGraphCoordinateIso R r).hom ≫ (typeAGraphCoordinateIso R r).hom =
      𝟙 (coordinateHopfAlgebra R (r + 1)) := by
  refine CommHopfAlgCat.hom_ext_of_apply_points (fun A ↦ pointsMulEquiv (R := R) (A := A) (r + 1))
    (fun A ↦ (pointsMulEquiv (r + 1)).injective) fun A x ↦ ?_
  rw [CommHopfAlgCat.hom_comp, BialgHom.comp_toAlgHom, ← AlgHom.comp_assoc,
    ← ofConv_toConv (x.ofConv.comp _), pointsMulEquiv_comp_typeAGraphCoordinateIso,
    pointsMulEquiv_comp_typeAGraphCoordinateIso, typeAGraphAutomorphism_typeAGraphAutomorphism,
    CommHopfAlgCat.hom_id_eq_bialgHom_id, BialgHom.id_toAlgHom, AlgHom.comp_id, toConv_ofConv]

/-- The inverse of the graph automorphism is itself. -/
@[simp]
theorem typeAGraphCoordinateIso_inv :
    (typeAGraphCoordinateIso R r).inv = (typeAGraphCoordinateIso R r).hom := by
  rw [← cancel_epi (typeAGraphCoordinateIso R r).hom, Iso.hom_inv_id,
    typeAGraphCoordinateIso_hom_comp_self]

/-- An identity between elementary matrices gives an identity between root subgroups. -/
private theorem typeAGraphCoordinateIso_hom_comp_rootSubgroupCoordinateMap_of_transvectionUnit
    {i j k l : Fin (r + 1)} (hij : i ≠ j) (hkl : k ≠ l)
    (h : ∀ (A : Type u) [CommRing A] (c : A),
      typeAGraphAutomorphism r A (transvectionUnit hij c) = transvectionUnit hkl c) :
    (typeAGraphCoordinateIso R r).hom ≫ rootSubgroupCoordinateMap (R := R) hij =
      rootSubgroupCoordinateMap (R := R) hkl := by
  refine CommHopfAlgCat.hom_ext_of_apply_points (fun A ↦ pointsMulEquiv (R := R) (A := A) (r + 1))
    (fun A ↦ (pointsMulEquiv (r + 1)).injective) fun A x ↦ ?_
  have hroot {a b : Fin (r + 1)} (hab : a ≠ b) :
      pointsMulEquiv (r + 1)
          (toConv (x.ofConv.comp (rootSubgroupCoordinateMap (R := R) hab).hom.toAlgHom)) =
        transvectionUnit hab (AdditiveGroup.gaPointsMulEquiv x).toAdd := by
    rw [← pointsMulEquiv_rootSubgroupPoints, ← mapDomain_rootSubgroupCoordinateMap,
      BialgHom.mapDomain_apply]
  have hx := pointsMulEquiv_comp_typeAGraphCoordinateIso R r A
    (toConv (x.ofConv.comp (rootSubgroupCoordinateMap (R := R) hij).hom.toAlgHom))
  rw [hroot, h, ← hroot] at hx
  exact hx

/-- The graph automorphism exchanges the root subgroups of the positive simple roots `i` and
`i.rev` without changing their parameters. -/
@[reassoc (attr := simp)]
theorem typeAGraphCoordinateIso_hom_comp_rootSubgroupCoordinateMap (i : Fin r) :
    (typeAGraphCoordinateIso R r).hom ≫
        rootSubgroupCoordinateMap (R := R) (Fin.castSucc_lt_succ (i := i)).ne =
      rootSubgroupCoordinateMap (R := R) (Fin.castSucc_lt_succ (i := i.rev)).ne :=
  typeAGraphCoordinateIso_hom_comp_rootSubgroupCoordinateMap_of_transvectionUnit _ _
    fun _ _ ↦ typeAGraphAutomorphism_transvectionUnit r i

/-- The graph automorphism exchanges the root subgroups of the negative simple roots `i` and
`i.rev` without changing their parameters. -/
@[reassoc (attr := simp)]
theorem typeAGraphCoordinateIso_hom_comp_rootSubgroupCoordinateMap_lower (i : Fin r) :
    (typeAGraphCoordinateIso R r).hom ≫
        rootSubgroupCoordinateMap (R := R) (Fin.castSucc_lt_succ (i := i)).ne' =
      rootSubgroupCoordinateMap (R := R) (Fin.castSucc_lt_succ (i := i.rev)).ne' :=
  typeAGraphCoordinateIso_hom_comp_rootSubgroupCoordinateMap_of_transvectionUnit _ _
    fun _ _ ↦ typeAGraphAutomorphism_transvectionUnit_lower r i

private theorem typeAGraphCoordinateIso_hom_mem_definingHopfIdeal
    {x : coordinateHopfAlgebra R (r + 1)} (hx : x ∈ UpperTriangular.definingHopfIdeal R (r + 1)) :
    (typeAGraphCoordinateIso R r).hom.hom x ∈ UpperTriangular.definingHopfIdeal R (r + 1) := by
  let I := UpperTriangular.definingHopfIdeal R (r + 1)
  -- Test on the universal point of the upper triangular subgroup.
  let q : coordinateHopfAlgebra R (r + 1) ⟶ CommHopfAlgCat.quotient _ I :=
    CommHopfAlgCat.mkQuotient _ I
  have hq := (CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ I
    (CommAlgCat.of R (CommHopfAlgCat.quotient _ I)) (toConv q.hom.toAlgHom)).mpr
      fun y hy ↦ (CommHopfAlgCat.mkQuotient_eq_zero_iff _ _ y).mpr hy
  rw [UpperTriangular.mem_definingPointsSubgroup_iff,
    ← typeAGraphAutomorphism_mem_upperTriangularGroup_iff,
    ← pointsMulEquiv_comp_typeAGraphCoordinateIso,
    ← UpperTriangular.mem_definingPointsSubgroup_iff] at hq
  exact (CommHopfAlgCat.mkQuotient_eq_zero_iff _ _ _).mp
    ((CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mp hq x hx)

/-- **The graph automorphism preserves the upper triangular subgroup** as a subgroup scheme, over
every commutative ring. -/
@[simp]
theorem typeAGraphCoordinateIso_hom_mem_definingHopfIdeal_iff
    {x : coordinateHopfAlgebra R (r + 1)} :
    (typeAGraphCoordinateIso R r).hom.hom x ∈ UpperTriangular.definingHopfIdeal R (r + 1) ↔
      x ∈ UpperTriangular.definingHopfIdeal R (r + 1) := by
  refine ⟨fun h ↦ ?_, typeAGraphCoordinateIso_hom_mem_definingHopfIdeal⟩
  have hx := typeAGraphCoordinateIso_hom_mem_definingHopfIdeal h
  rwa [← CommHopfAlgCat.comp_apply, typeAGraphCoordinateIso_hom_comp_self] at hx

section Action

variable (R : Type u) [CommRing R] (r : ℕ)

/-- **The action of `{1, -1}` on `GL_{r+1}`** in which `-1` acts by the graph automorphism. -/
noncomputable def typeAGraphAction : ℤˣ →* Aut (coordinateHopfAlgebra R (r + 1)) :=
  intUnitsHomOfMulSelfEqOne (.of (typeAGraphCoordinateIso R r)) <| by
    ext1
    exact Iso.ext typeAGraphCoordinateIso_hom_comp_self

@[simp]
theorem typeAGraphAction_neg_one :
    typeAGraphAction R r (-1) = .of (typeAGraphCoordinateIso R r) :=
  intUnitsHomOfMulSelfEqOne_neg_one _ _

variable {R r}

/-- **On points, `typeAGraphAction` is the action through the graph automorphism
`g ↦ Q (g⁻¹)ᵀ Q⁻¹` of matrices.** -/
theorem pointsMulEquiv_pointsAction_typeAGraphAction (A : Type*) [CommRing A] [Algebra R A]
    (u : ℤˣ) (x : WithConv (coordinateHopfAlgebra R (r + 1) →ₐ[R] A)) :
    pointsMulEquiv (r + 1) (pointsAction (typeAGraphAction R r) A u x) =
      typeAGraphMulAut r A u (pointsMulEquiv (r + 1) x) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp only [map_one, MulAut.one_apply]
  · rw [typeAGraphMulAut_neg_one, ← pointsMulEquiv_comp_typeAGraphCoordinateIso,
      pointsAction_apply, ← map_inv, BialgHom.mapDomain_apply, Int.units_inv_eq_self,
      typeAGraphAction_neg_one]

/-- On points, an element `q` acts through a sign `ε` and `typeAGraphAction` as the sign `ε q` acts
on matrices. -/
theorem pointsMulEquiv_pointsAction_typeAGraphAction_comp {Q : Type*} [Monoid Q] (ε : Q →* ℤˣ)
    (A : Type*) [CommRing A] [Algebra R A] (q : Q)
    (x : WithConv (coordinateHopfAlgebra R (r + 1) →ₐ[R] A)) :
    pointsMulEquiv (r + 1) (pointsAction ((typeAGraphAction R r).comp ε) A q x) =
      typeAGraphMulAut r A (ε q) (pointsMulEquiv (r + 1) x) := by
  rw [pointsAction_comp, MonoidHom.comp_apply, pointsMulEquiv_pointsAction_typeAGraphAction]

end Action

end TauCeti.GeneralLinear
