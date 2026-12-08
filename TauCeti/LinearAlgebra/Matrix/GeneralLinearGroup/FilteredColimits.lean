/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.CategoryTheory.Adjunction.Limits
public import TauCeti.LinearAlgebra.Matrix.FilteredColimits
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stable

/-!
# Stable general linear groups and filtered colimits

An invertible matrix over a filtered colimit of rings descends at its original size. Its entries
and the entries of its inverse descend to a common stage, and the two inverse identities hold
at a later stage. Likewise, equality of two matrices is detected at a later stage.

This gives preservation of filtered colimits for the stable general linear group. The stable
elementary subgroup also preserves filtered colimits, using its identification with the
commutator subgroup (Whitehead's lemma, Weibel, *The K-book*, Chapter III, Lemma 1.3.3).
Algebraic K₁ preserves filtered colimits by `GrpCat.abelianizeAdj`.
-/

public section

open CategoryTheory CategoryTheory.Limits
open scoped commutatorElement

universe u

namespace Matrix

variable {J : Type u} [SmallCategory J] [IsFiltered J]
  {F : J ⥤ SemiRingCat.{u}} {c : Cocone F}

namespace GeneralLinearGroup

/-- An invertible matrix over a filtered colimit of semirings lifts to an invertible matrix of the
same size at some stage. -/
theorem exists_lift_of_isColimit (hc : IsColimit c) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : GL ι c.pt) :
    ∃ (i : J) (y : GL ι (F.obj i)), Units.map (c.ι.app i).hom.mapMatrix.toMonoidHom y = x := by
  obtain ⟨i, M, hM⟩ := exists_lift_family_of_isColimit hc
    (fun b : Bool ↦ if b then (↑x : Matrix ι ι c.pt) else ↑x⁻¹)
  have hval : (c.ι.app i).hom.mapMatrix (M true) = (x : Matrix ι ι c.pt) := by
    simpa using hM true
  have hinv : (c.ι.app i).hom.mapMatrix (M false) = (↑x⁻¹ : Matrix ι ι c.pt) := by
    simpa using hM false
  have hmul (b : Bool) :
      (c.ι.app i).hom.mapMatrix (M b * M (!b)) = (c.ι.app i).hom.mapMatrix 1 := by
    rw [map_mul, map_one]
    cases b
    · simpa only [Bool.not_false, hval, hinv] using x.inv_mul
    · simpa only [Bool.not_true, hval, hinv] using x.mul_inv
  obtain ⟨j, f, hf⟩ := exists_map_family_eq_of_isColimit hc hmul
  let g : Matrix ι ι (F.obj i) →+* Matrix ι ι (F.obj j) := (F.map f).hom.mapMatrix
  have hprod (b : Bool) : g (M b) * g (M (!b)) = 1 := by
    rw [← map_mul, ← map_one g]
    exact hf b
  refine ⟨j, ⟨g (M true), g (M false), hprod true, hprod false⟩, Units.ext ?_⟩
  have hcomp := congrArg (fun k : F.obj i ⟶ c.pt ↦
    (k.hom.mapMatrix : Matrix ι ι (F.obj i) →+* Matrix ι ι c.pt)) (c.w f)
  exact (DFunLike.congr_fun hcomp (M true)).trans hval

/-- Two invertible matrices at the same stage that agree over the colimit already agree
after mapping to a later stage. -/
theorem exists_map_eq_of_isColimit (hc : IsColimit c) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i : J} {x y : GL ι (F.obj i)}
    (h : Units.map (c.ι.app i).hom.mapMatrix.toMonoidHom x =
      Units.map (c.ι.app i).hom.mapMatrix.toMonoidHom y) :
    ∃ (j : J) (f : i ⟶ j),
      Units.map (F.map f).hom.mapMatrix.toMonoidHom x =
        Units.map (F.map f).hom.mapMatrix.toMonoidHom y := by
  have hmat := congrArg (Units.val : GL ι c.pt → Matrix ι ι c.pt) h
  obtain ⟨j, f, hf⟩ := exists_map_family_eq_of_isColimit hc (fun _ : Unit ↦ hmat)
  exact ⟨j, f, Units.ext (hf ())⟩

end GeneralLinearGroup
end Matrix

namespace TauCeti.StableGeneralLinearGroup

/-- The stable general linear group as a functor from rings to groups, acting on a ring
homomorphism by applying it to the entries of each finite matrix. -/
-- Expose the object carrier so cocone legs can be applied directly to stable matrices.
@[expose]
noncomputable def functor : RingCat.{u} ⥤ GrpCat.{u} where
  obj R := GrpCat.of (StableGeneralLinearGroup R)
  map f := GrpCat.ofHom (map f.hom)
  map_id _ := GrpCat.hom_ext map_id
  map_comp f g := GrpCat.hom_ext (map_comp f.hom g.hom)

/-- The object of the stable general linear group functor at a ring. -/
@[simp]
theorem functor_obj (R : RingCat.{u}) : functor.obj R = GrpCat.of (StableGeneralLinearGroup R) :=
  (rfl)

/-- The map of the stable general linear group functor is entrywise. -/
@[simp]
theorem functor_map_hom {R S : RingCat.{u}} (f : R ⟶ S) :
    (functor.map f).hom = map f.hom :=
  (rfl)

variable {J : Type u} [SmallCategory J] [IsFiltered J]
  {F : J ⥤ RingCat.{u}} {c : Cocone F}

/-- Each stable invertible matrix over the colimit of a filtered diagram of rings comes from
a stage of the diagram. -/
theorem exists_lift_of_isColimit (hc : IsColimit c) (x : StableGeneralLinearGroup c.pt) :
    ∃ (i : J) (y : StableGeneralLinearGroup (F.obj i)), map (c.ι.app i).hom y = x := by
  obtain ⟨n, g, rfl⟩ := exists_of x
  let ht := isColimitOfPreserves (forget₂ RingCat SemiRingCat) hc
  obtain ⟨i, h, hh⟩ := Matrix.GeneralLinearGroup.exists_lift_of_isColimit ht g
  refine ⟨i, of (F.obj i) n h, ?_⟩
  rw [map_of]
  exact congrArg (of c.pt n) hh

/-- Two stable invertible matrices at the same stage that agree over the colimit already
agree after mapping to a later stage. -/
theorem exists_map_eq_of_isColimit (hc : IsColimit c) {i : J}
    {x y : StableGeneralLinearGroup (F.obj i)}
    (h : map (c.ι.app i).hom x = map (c.ι.app i).hom y) :
    ∃ (j : J) (f : i ⟶ j), map (F.map f).hom x = map (F.map f).hom y := by
  obtain ⟨n, g, k, rfl, rfl⟩ := exists_of₂ x y
  simp only [map_of, (of_injective n).eq_iff] at h
  let ht := isColimitOfPreserves (forget₂ RingCat SemiRingCat) hc
  obtain ⟨j, f, hf⟩ := Matrix.GeneralLinearGroup.exists_map_eq_of_isColimit ht h
  refine ⟨j, f, ?_⟩
  simp only [map_of]
  exact congrArg (of (F.obj j) n) hf

/-- The stable general linear group preserves filtered colimits of rings. -/
instance preservesFilteredColimits_functor : PreservesFilteredColimits functor.{u} where
  preserves_filtered_colimits _ _ _ := by
    constructor
    intro F
    constructor
    intro c hc
    let G := forget GrpCat
    have : HasColimit (F ⋙ functor) :=
      ⟨_, GrpCat.FilteredColimits.colimitCoconeIsColimit _⟩
    have := reflectsColimit_of_reflectsIsomorphisms (F ⋙ functor) G
    refine ⟨isColimitOfReflects G ?_⟩
    refine Types.FilteredColimit.isColimitOf' _ _ ?_ ?_
    · intro x
      obtain ⟨i, y, hy⟩ := exists_lift_of_isColimit hc x
      exact ⟨i, y, hy.symm⟩
    · intro i x y h
      exact exists_map_eq_of_isColimit hc h

/-- The stable elementary subgroup as a functor from rings to groups. -/
-- Expose the object carrier so cocone legs can be applied directly to elementary elements.
@[expose]
noncomputable def elementarySubgroupFunctor : RingCat.{u} ⥤ GrpCat.{u} where
  obj R := GrpCat.of (elementarySubgroup R)
  map f := GrpCat.ofHom (elementarySubgroupMap f.hom)
  map_id _ := GrpCat.hom_ext elementarySubgroupMap_id
  map_comp f g := GrpCat.hom_ext (elementarySubgroupMap_comp f.hom g.hom)

/-- The object of the stable elementary group functor at a ring. -/
@[simp]
theorem elementarySubgroupFunctor_obj (R : RingCat.{u}) :
    elementarySubgroupFunctor.obj R = GrpCat.of (elementarySubgroup R) :=
  (rfl)

/-- The map of the stable elementary group functor is the restriction of the entrywise map. -/
@[simp]
theorem elementarySubgroupFunctor_map_hom {R S : RingCat.{u}} (f : R ⟶ S) :
    (elementarySubgroupFunctor.map f).hom = elementarySubgroupMap f.hom :=
  (rfl)

/-- Each element of the stable elementary subgroup over the colimit of a filtered diagram of
rings comes from the stable elementary subgroup at some stage. -/
theorem exists_lift_elementarySubgroup_of_isColimit (hc : IsColimit c)
    (x : elementarySubgroup c.pt) :
    ∃ (i : J) (y : elementarySubgroup (F.obj i)), elementarySubgroupMap (c.ι.app i).hom y = x := by
  let H (i : J) : Subgroup (StableGeneralLinearGroup c.pt) :=
    (elementarySubgroup (F.obj i)).map (map (c.ι.app i).hom)
  have hle {i j : J} (f : i ⟶ j) : H i ≤ H j := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := hz
    refine ⟨map (F.map f).hom y, map_elementarySubgroup_le _ ⟨y, hy, rfl⟩, ?_⟩
    rw [map_map]
    exact congrArg (fun k : F.obj i ⟶ c.pt ↦ map k.hom y) (c.w f)
  have hdir : Directed (· ≤ ·) H := by
    intro i j
    exact ⟨IsFiltered.max i j, hle (IsFiltered.leftToMax i j), hle (IsFiltered.rightToMax i j)⟩
  have : Nonempty J := IsFiltered.nonempty
  have hsup : elementarySubgroup c.pt ≤ ⨆ i, H i := by
    rw [elementarySubgroup_eq_commutator, commutator_eq_closure, Subgroup.closure_le]
    intro z hz
    obtain ⟨a, b, rfl⟩ := mem_commutatorSet_iff.mp hz
    let ht := isColimitOfPreserves (forget GrpCat) (isColimitOfPreserves functor hc)
    obtain ⟨i, a', b', ha, hb⟩ := Types.FilteredColimit.jointly_surjective_of_isColimit₂ ht a b
    let g : StableGeneralLinearGroup (F.obj i) := a'
    let h : StableGeneralLinearGroup (F.obj i) := b'
    have hmem : ⁅g, h⁆ ∈ elementarySubgroup (F.obj i) := by
      rw [elementarySubgroup_eq_commutator, commutator_eq_closure]
      exact Subgroup.subset_closure (commutator_mem_commutatorSet _ _)
    refine Subgroup.mem_iSup_of_mem i ⟨⁅g, h⁆, hmem, ?_⟩
    rw [map_commutatorElement]
    exact congrArg₂ (fun (a b : StableGeneralLinearGroup c.pt) ↦ ⁅a, b⁆) ha hb
  obtain ⟨i, y, hy, hxy⟩ := (Subgroup.mem_iSup_of_directed hdir).mp (hsup x.property)
  exact ⟨i, ⟨y, hy⟩, Subtype.ext ((coe_elementarySubgroupMap _ _).trans hxy)⟩

/-- The stable elementary subgroup preserves filtered colimits of rings. -/
instance preservesFilteredColimits_elementarySubgroupFunctor :
    PreservesFilteredColimits elementarySubgroupFunctor.{u} where
  preserves_filtered_colimits _ _ _ := by
    constructor
    intro F
    constructor
    intro c hc
    let G := forget GrpCat
    have : HasColimit (F ⋙ elementarySubgroupFunctor) :=
      ⟨_, GrpCat.FilteredColimits.colimitCoconeIsColimit _⟩
    have := reflectsColimit_of_reflectsIsomorphisms (F ⋙ elementarySubgroupFunctor) G
    refine ⟨isColimitOfReflects G (Types.FilteredColimit.isColimitOf' _ _ ?_ ?_)⟩
    · intro x
      obtain ⟨i, y, hy⟩ := exists_lift_elementarySubgroup_of_isColimit hc x
      exact ⟨i, y, hy.symm⟩
    · intro i x y h
      have hsub : elementarySubgroupMap (c.ι.app i).hom x =
          elementarySubgroupMap (c.ι.app i).hom y := h
      have hval := (coe_elementarySubgroupMap _ _).symm.trans
        ((congrArg Subtype.val hsub).trans (coe_elementarySubgroupMap _ _))
      obtain ⟨j, f, hf⟩ := exists_map_eq_of_isColimit hc hval
      have heq : elementarySubgroupMap (F.map f).hom x =
          elementarySubgroupMap (F.map f).hom y :=
        Subtype.ext ((coe_elementarySubgroupMap _ _).trans
          (hf.trans (coe_elementarySubgroupMap _ _).symm))
      exact ⟨j, f, heq⟩

end TauCeti.StableGeneralLinearGroup

namespace TauCeti.AlgebraicK1

/-- Algebraic K₁ as a functor from rings to commutative groups. -/
-- Expose the object carrier so cocone legs can be applied directly to K₁ classes.
@[expose]
noncomputable def functor : RingCat.{u} ⥤ CommGrpCat.{u} :=
  StableGeneralLinearGroup.functor ⋙ GrpCat.abelianize

/-- The object of the algebraic K₁ functor at a ring. -/
@[simp]
theorem functor_obj (R : RingCat.{u}) : functor.obj R = CommGrpCat.of (AlgebraicK1 R) :=
  (rfl)

/-- The map of the algebraic K₁ functor is the map induced by entrywise application
of the ring homomorphism. -/
@[simp]
theorem functor_map_hom {R S : RingCat.{u}} (f : R ⟶ S) :
    (functor.map f).hom = map f.hom := by
  apply Group.Abelianization.hom_ext
  exact (MonoidHom.ext (Group.Abelianization.lift_apply_of
    (Group.Abelianization.of.comp (StableGeneralLinearGroup.map f.hom)))).trans
    (map_comp_of f.hom).symm

/-- Algebraic K₁ preserves filtered colimits of rings. -/
instance preservesFilteredColimits_functor : PreservesFilteredColimits functor.{u} := by
  have := GrpCat.abelianizeAdj.leftAdjoint_preservesColimits
  exact Limits.comp_preservesFilteredColimits StableGeneralLinearGroup.functor GrpCat.abelianize

end TauCeti.AlgebraicK1
