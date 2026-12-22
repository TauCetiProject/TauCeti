/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.FilteredColimits
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stable.Functor

/-!
# `GL_∞`, `E_∞` and `K₁` commute with filtered colimits of rings

Let `c` be a colimit cocone over a filtered diagram `F` of rings, which may be noncommutative.
An element of `GL_∞(c.pt)` is an invertible matrix of some finite size, so it comes from a stage
of the diagram, and two elements of `GL_∞(F.obj i)` which agree in the colimit already agree at
a later stage. The same holds for the stable elementary subgroup `E_∞`: a
product of finitely many elementary matrices over the colimit lifts factor by factor to a common
stage, so it lifts to a product of elementary matrices and not only to an invertible matrix.

These statements say that the functors `R ↦ GL_∞(R)` and `R ↦ E_∞(R)` preserve filtered
colimits. So does `R ↦ K₁(R)`, because abelianization is a left adjoint. In particular a matrix
over `F.obj i` whose class in `K₁(c.pt)` is trivial has trivial class in `K₁(F.obj j)` for some
later stage `j`. No transition map is assumed to be injective.

## Main results

* `CategoryTheory.Limits.IsColimit.exists_stableGeneralLinearGroup_lift`,
  `CategoryTheory.Limits.IsColimit.exists_stableElementarySubgroup_lift`,
  `CategoryTheory.Limits.IsColimit.exists_algebraicK1_lift`: every element of `GL_∞`, `E_∞` or
  `K₁` of the colimit comes from a stage.
* `CategoryTheory.Limits.IsColimit.exists_stableGeneralLinearGroup_map_eq`,
  `CategoryTheory.Limits.IsColimit.exists_stableElementarySubgroup_map_eq`,
  `CategoryTheory.Limits.IsColimit.exists_algebraicK1_map_eq`: elements of a stage with the same
  image in the colimit have the same image at a later stage.
* `TauCeti.preservesFilteredColimits_stableGeneralLinearGroupFunctor`,
  `TauCeti.preservesFilteredColimits_stableElementarySubgroupFunctor`,
  `TauCeti.preservesFilteredColimits_algebraicK1Functor`: the three functors preserve filtered
  colimits.

## References

* C. Weibel, *The K-book: An Introduction to Algebraic K-theory*, GSM 145 (2013), Chapter III, §1,
  for `GL_∞`, `E_∞` and `K₁` of a ring.
-/

public section

open CategoryTheory CategoryTheory.Limits Matrix TauCeti

universe v u

namespace CategoryTheory.Limits.IsColimit

variable {J : Type v} [SmallCategory J] [IsFiltered J] {F : J ⥤ RingCat.{max v u}} {c : Cocone F}

/-- A filtered colimit of rings is a colimit of the underlying semirings. -/
private noncomputable def mapCoconeSemiRing (hc : IsColimit c) :
    IsColimit ((forget₂ RingCat SemiRingCat).mapCocone c) :=
  let : PreservesFilteredColimitsOfSize.{v, v} (forget₂ RingCat.{max v u} SemiRingCat) :=
    preservesFilteredColimitsOfSize_shrink _
  isColimitOfPreserves _ hc

omit [IsFiltered J] in
/-- Moving an element of `GL_∞` to a later stage does not change its image in the colimit. -/
private theorem map_ι_map {i j : J} (f : i ⟶ j) (x : StableGeneralLinearGroup (F.obj i)) :
    StableGeneralLinearGroup.map (B := c.pt) (c.ι.app j).hom
        (StableGeneralLinearGroup.map (F.map f).hom x) =
      StableGeneralLinearGroup.map (B := c.pt) (c.ι.app i).hom x := by
  rw [StableGeneralLinearGroup.map_map, ← RingCat.hom_comp, c.w]

/-! ## The stable general linear group -/

/-- Every element of `GL_∞` of a filtered colimit of rings comes from `GL_∞` of some stage. -/
theorem exists_stableGeneralLinearGroup_lift (hc : IsColimit c)
    (x : StableGeneralLinearGroup c.pt) :
    ∃ (i : J) (y : StableGeneralLinearGroup (F.obj i)),
      StableGeneralLinearGroup.map (B := c.pt) (c.ι.app i).hom y = x := by
  obtain ⟨n, u, rfl⟩ := StableGeneralLinearGroup.exists_of x
  obtain ⟨i, v, hv⟩ := (mapCoconeSemiRing hc).exists_generalLinearGroup_lift u
  refine ⟨i, .of _ n v, ?_⟩
  rw [StableGeneralLinearGroup.map_of]
  exact congrArg _ hv

/-- Two elements of `GL_∞` of a stage which agree in `GL_∞` of the filtered colimit already agree
in `GL_∞` of a later stage. -/
theorem exists_stableGeneralLinearGroup_map_eq (hc : IsColimit c) {i : J}
    {x y : StableGeneralLinearGroup (F.obj i)}
    (h : StableGeneralLinearGroup.map (B := c.pt) (c.ι.app i).hom x =
      StableGeneralLinearGroup.map (B := c.pt) (c.ι.app i).hom y) :
    ∃ (j : J) (f : i ⟶ j), StableGeneralLinearGroup.map (F.map f).hom x =
      StableGeneralLinearGroup.map (F.map f).hom y := by
  obtain ⟨n, u, v, rfl, rfl⟩ := StableGeneralLinearGroup.exists_of₂ x y
  rw [StableGeneralLinearGroup.map_of, StableGeneralLinearGroup.map_of] at h
  obtain ⟨j, f, hf⟩ := (mapCoconeSemiRing hc).exists_generalLinearGroup_map_eq (x := u) (y := v)
    (StableGeneralLinearGroup.of_injective (A := c.pt) n h)
  refine ⟨j, f, ?_⟩
  rw [StableGeneralLinearGroup.map_of, StableGeneralLinearGroup.map_of]
  exact congrArg _ hf

/-! ## The stable elementary subgroup -/

/-- Every element of `E_∞` of a filtered colimit of rings comes from `E_∞` of some stage. -/
theorem exists_stableElementarySubgroup_lift (hc : IsColimit c)
    (x : StableGeneralLinearGroup.elementarySubgroup c.pt) :
    ∃ (i : J) (y : StableGeneralLinearGroup.elementarySubgroup (F.obj i)),
      StableGeneralLinearGroup.elementarySubgroupMap (B := c.pt) (c.ι.app i).hom y = x := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨n, u, hu, rfl⟩ := StableGeneralLinearGroup.mem_elementarySubgroup_iff.1 hx
  obtain ⟨i, v, hv, h⟩ := hc.exists_elementarySubgroup_lift hu
  refine ⟨i, ⟨.of _ n v, StableGeneralLinearGroup.of_mem_elementarySubgroup hv⟩, Subtype.ext ?_⟩
  rw [StableGeneralLinearGroup.coe_elementarySubgroupMap, StableGeneralLinearGroup.map_of]
  exact congrArg (StableGeneralLinearGroup.of c.pt n) h

/-- Two elements of `E_∞` of a stage which agree in `E_∞` of the filtered colimit already agree
in `E_∞` of a later stage. -/
theorem exists_stableElementarySubgroup_map_eq (hc : IsColimit c) {i : J}
    {x y : StableGeneralLinearGroup.elementarySubgroup (F.obj i)}
    (h : StableGeneralLinearGroup.elementarySubgroupMap (B := c.pt) (c.ι.app i).hom x =
      StableGeneralLinearGroup.elementarySubgroupMap (B := c.pt) (c.ι.app i).hom y) :
    ∃ (j : J) (f : i ⟶ j), StableGeneralLinearGroup.elementarySubgroupMap (F.map f).hom x =
      StableGeneralLinearGroup.elementarySubgroupMap (F.map f).hom y := by
  simp only [Subtype.ext_iff, StableGeneralLinearGroup.coe_elementarySubgroupMap] at h ⊢
  exact hc.exists_stableGeneralLinearGroup_map_eq h

/-! ## Algebraic `K₁` -/

/-- Every class in `K₁` of a filtered colimit of rings comes from `K₁` of some stage. -/
theorem exists_algebraicK1_lift (hc : IsColimit c) (x : AlgebraicK1 c.pt) :
    ∃ (i : J) (y : AlgebraicK1 (F.obj i)), AlgebraicK1.map (B := c.pt) (c.ι.app i).hom y = x := by
  obtain ⟨g, rfl⟩ := Group.Abelianization.surjective_of _ x
  obtain ⟨i, y, rfl⟩ := hc.exists_stableGeneralLinearGroup_lift g
  exact ⟨i, .of y, AlgebraicK1.map_of _ y⟩

/-- Two classes in `K₁` of a stage which agree in `K₁` of the filtered colimit already agree in
`K₁` of a later stage. -/
theorem exists_algebraicK1_map_eq (hc : IsColimit c) {i : J} {x y : AlgebraicK1 (F.obj i)}
    (h : AlgebraicK1.map (B := c.pt) (c.ι.app i).hom x =
      AlgebraicK1.map (B := c.pt) (c.ι.app i).hom y) :
    ∃ (j : J) (f : i ⟶ j),
      AlgebraicK1.map (F.map f).hom x = AlgebraicK1.map (F.map f).hom y := by
  obtain ⟨g, hg⟩ := Group.Abelianization.surjective_of _ (x / y)
  -- The image of `g` in the colimit is stably elementary, so it lifts to some `e` in `E_∞`.
  have hmem : StableGeneralLinearGroup.map (B := c.pt) (c.ι.app i).hom g ∈
      StableGeneralLinearGroup.elementarySubgroup c.pt := by
    rw [← AlgebraicK1.of_eq_one_iff, ← AlgebraicK1.map_of, hg, map_div, h, div_self']
  obtain ⟨j, e, he⟩ := hc.exists_stableElementarySubgroup_lift ⟨_, hmem⟩
  replace he : StableGeneralLinearGroup.map (B := c.pt) (c.ι.app j).hom e =
      StableGeneralLinearGroup.map (B := c.pt) (c.ι.app i).hom g := by
    simpa using congrArg Subtype.val he
  -- At a common later stage the images of `g` and `e` agree.
  let p := IsFiltered.leftToMax i j
  let q := IsFiltered.rightToMax i j
  obtain ⟨k, r, hr⟩ := hc.exists_stableGeneralLinearGroup_map_eq
    (x := StableGeneralLinearGroup.map (F.map q).hom e)
    (y := StableGeneralLinearGroup.map (F.map p).hom g) (by rw [map_ι_map, map_ι_map, he])
  have hg' : StableGeneralLinearGroup.map (F.map (p ≫ r)).hom g ∈
      StableGeneralLinearGroup.elementarySubgroup (F.obj k) := by
    rw [F.map_comp, RingCat.hom_comp, ← StableGeneralLinearGroup.map_map, ← hr,
      StableGeneralLinearGroup.map_map, ← StableGeneralLinearGroup.coe_elementarySubgroupMap]
    exact Subtype.property _
  refine ⟨k, p ≫ r, ?_⟩
  rwa [← div_eq_one, ← map_div, ← hg, AlgebraicK1.map_of, AlgebraicK1.of_eq_one_iff]

end CategoryTheory.Limits.IsColimit

namespace TauCeti

/-- **The stable general linear group commutes with filtered colimits of rings.** -/
instance preservesFilteredColimits_stableGeneralLinearGroupFunctor :
    PreservesFilteredColimits stableGeneralLinearGroupFunctor.{u} where
  preserves_filtered_colimits _ _ _ := ⟨fun {F} ↦ ⟨fun {c} hc ↦ by
    refine ⟨GrpCat.isColimitOfJointlySurjective _ (fun x ↦ ?_) fun i x y h ↦ ?_⟩
    · obtain ⟨i, y, hy⟩ := hc.exists_stableGeneralLinearGroup_lift
        ((stableGeneralLinearGroupFunctorObjIso c.pt).hom x)
      refine ⟨i, (stableGeneralLinearGroupFunctorObjIso (F.obj i)).inv y, ?_⟩
      rw [Functor.mapCocone_ι_app, stableGeneralLinearGroupFunctor_map_objIso_inv, hy,
        Iso.hom_inv_id_apply]
    · rw [Functor.mapCocone_ι_app] at h
      have h' := congrArg (stableGeneralLinearGroupFunctorObjIso c.pt).hom h
      rw [stableGeneralLinearGroupFunctor_map_objIso_hom,
        stableGeneralLinearGroupFunctor_map_objIso_hom] at h'
      obtain ⟨j, f, hf⟩ := hc.exists_stableGeneralLinearGroup_map_eq
        (x := (stableGeneralLinearGroupFunctorObjIso (F.obj i)).hom x)
        (y := (stableGeneralLinearGroupFunctorObjIso (F.obj i)).hom y) h'
      refine ⟨j, f, ?_⟩
      rw [Functor.comp_map,
        ← Iso.hom_inv_id_apply (stableGeneralLinearGroupFunctorObjIso (F.obj i)) x,
        ← Iso.hom_inv_id_apply (stableGeneralLinearGroupFunctorObjIso (F.obj i)) y,
        stableGeneralLinearGroupFunctor_map_objIso_inv,
        stableGeneralLinearGroupFunctor_map_objIso_inv, hf]⟩⟩

/-- **The stable elementary subgroup commutes with filtered colimits of rings.** -/
instance preservesFilteredColimits_stableElementarySubgroupFunctor :
    PreservesFilteredColimits stableElementarySubgroupFunctor.{u} where
  preserves_filtered_colimits _ _ _ := ⟨fun {F} ↦ ⟨fun {c} hc ↦ by
    refine ⟨GrpCat.isColimitOfJointlySurjective _ (fun x ↦ ?_) fun i x y h ↦ ?_⟩
    · obtain ⟨i, y, hy⟩ := hc.exists_stableElementarySubgroup_lift
        ((stableElementarySubgroupFunctorObjIso c.pt).hom x)
      refine ⟨i, (stableElementarySubgroupFunctorObjIso (F.obj i)).inv y, ?_⟩
      rw [Functor.mapCocone_ι_app, stableElementarySubgroupFunctor_map_objIso_inv, hy,
        Iso.hom_inv_id_apply]
    · rw [Functor.mapCocone_ι_app] at h
      have h' := congrArg (stableElementarySubgroupFunctorObjIso c.pt).hom h
      rw [stableElementarySubgroupFunctor_map_objIso_hom,
        stableElementarySubgroupFunctor_map_objIso_hom] at h'
      obtain ⟨j, f, hf⟩ := hc.exists_stableElementarySubgroup_map_eq
        (x := (stableElementarySubgroupFunctorObjIso (F.obj i)).hom x)
        (y := (stableElementarySubgroupFunctorObjIso (F.obj i)).hom y) h'
      refine ⟨j, f, ?_⟩
      rw [Functor.comp_map,
        ← Iso.hom_inv_id_apply (stableElementarySubgroupFunctorObjIso (F.obj i)) x,
        ← Iso.hom_inv_id_apply (stableElementarySubgroupFunctorObjIso (F.obj i)) y,
        stableElementarySubgroupFunctor_map_objIso_inv,
        stableElementarySubgroupFunctor_map_objIso_inv, hf]⟩⟩

/-- **Algebraic `K₁` commutes with filtered colimits of rings.** -/
instance preservesFilteredColimits_algebraicK1Functor :
    PreservesFilteredColimits algebraicK1Functor.{u} := by
  have := GrpCat.abelianizeAdj.{u}.leftAdjoint_preservesColimits
  exact ⟨fun J _ _ ↦ preservesColimitsOfShape_of_natIso
    stableGeneralLinearGroupFunctorCompAbelianizeIso⟩

end TauCeti
