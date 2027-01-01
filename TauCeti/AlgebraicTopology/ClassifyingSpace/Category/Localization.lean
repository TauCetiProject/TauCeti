/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ConnectedComponents
public import Mathlib.CategoryTheory.Groupoid.FreeGroupoidOfCategory
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.FundamentalGroupoid
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.Properties
import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.PiZero
import TauCeti.AlgebraicTopology.FundamentalGroupoid.Basic
import TauCeti.CategoryTheory.Endomorphism
import TauCeti.CategoryTheory.Groupoid.FreeGroupoidOfCategory
import TauCeti.CategoryTheory.Groupoid.SingleObj
import TauCeti.CategoryTheory.Localization.Predicate

/-!
# The fundamental groupoid of a classifying space is the localization at all arrows

Let `C` be a category with classifying space `BC`. The functor `T : C ⥤ Π₁(BC)`, which sends an
object to its vertex and an arrow to the class of its edge, is the localization of `C` at all its
arrows (`TauCeti.CategoryTheory.classifyingSpace.isLocalization_toFundamentalGroupoid`). In terms of
Mathlib's model `C[C⁻¹] = CategoryTheory.FreeGroupoid C` of this localization, `T` extends to an
equivalence `C[C⁻¹] ≌ Π₁(BC)`
(`TauCeti.CategoryTheory.classifyingSpace.freeGroupoidEquivalence`), which is natural in `C`. So
`π₁(BC)` at the vertex of an object `X` is the group of automorphisms of `X` in `C[C⁻¹]`
(`TauCeti.CategoryTheory.classifyingSpace.endFreeGroupoidMulEquiv`). This is in general not the
localization of the monoid of endomorphisms of `X` in `C`: a loop at `X` can run through other
objects.

If `C` is a groupoid, then `T` is itself an equivalence
(`TauCeti.CategoryTheory.classifyingSpace.isEquivalence_toFundamentalGroupoid`), and `π₁(BC)` at the
vertex of `X` is the group of automorphisms of `X` in `C`
(`TauCeti.CategoryTheory.classifyingSpace.endMulEquiv`). In particular `π₁(BG) ≃ G` for a group `G`
(`TauCeti.CategoryTheory.classifyingSpace.singleObjMulEquiv`).

## Outline of the proof

Every point of `BC` is joined to a vertex, so the functor `Φ : C[C⁻¹] ⥤ Π₁(BC)` is essentially
surjective. For an object `X` there is a functor from `C[C⁻¹]` to a group which separates the arrows
out of `X`. It factors through `Φ` by
`TauCeti.CategoryTheory.classifyingSpace.toFundamentalGroupoid_comp_groupoidLift`, so `Φ` is
faithful. If `C` is connected, then `Φ` is full because the arrows of `C` generate `π₁(BC)`
(`TauCeti.CategoryTheory.classifyingSpace.subgroup_eq_top_of_map_mem`). In general a path between
two vertices stays in the classifying space of a connected component of `C`.

## References

* D. Quillen, *Higher algebraic K-theory: I*, Lecture Notes in Math. 341 (1973), §1,
  Proposition 1.
* C. A. Weibel, *The K-book*, Grad. Stud. Math. 145 (2013), Chapter IV, Application 3.4.2.
-/

public section

open CategoryTheory

universe w v₁ v₂ v u₁ u₂ u

namespace TauCeti.CategoryTheory.classifyingSpace

variable {C : Type u} [Category.{v} C]

/-! ### The functor from the free groupoid -/

variable (C) in
/-- The functor from the free groupoid `C[C⁻¹]` on a category `C` to the fundamental groupoid of
`BC` which extends `toFundamentalGroupoid C`. It is an equivalence, see `freeGroupoidEquivalence`.

It is `@[expose]`d, like `toFundamentalGroupoid`, so that its value on an object of `C` is the
vertex by `rfl` in the statements below. -/
@[expose]
noncomputable def freeGroupoidFunctor :
    FreeGroupoid C ⥤ _root_.FundamentalGroupoid (classifyingSpace C) :=
  FreeGroupoid.lift (toFundamentalGroupoid C)

variable (C) in
/-- The functor `freeGroupoidFunctor C` extends `toFundamentalGroupoid C`. -/
@[simp]
theorem of_comp_freeGroupoidFunctor :
    FreeGroupoid.of C ⋙ freeGroupoidFunctor C = toFundamentalGroupoid C :=
  FreeGroupoid.lift_spec _

/-- The functor `freeGroupoidFunctor C` sends an object of `C` to its vertex. -/
@[simp]
theorem freeGroupoidFunctor_obj_mk (X : C) :
    (freeGroupoidFunctor C).obj (.mk X) = .mk (vertex X) :=
  (rfl)

/-- The functor `freeGroupoidFunctor C` sends an arrow of `C` to the class of its edge. -/
@[simp]
theorem freeGroupoidFunctor_map_homMk {X Y : C} (f : X ⟶ Y) :
    (freeGroupoidFunctor C).map (FreeGroupoid.homMk f) = (toFundamentalGroupoid C).map f :=
  FreeGroupoid.lift_map_homMk _ f

/-- Every functor from the free groupoid on `C` to a group factors through the fundamental groupoid
of `BC`. -/
theorem freeGroupoidFunctor_comp_groupoidLift {G : Type w} [Group G]
    (F : FreeGroupoid C ⥤ SingleObj G) :
    freeGroupoidFunctor C ⋙ groupoidLift (FreeGroupoid.of C ⋙ F) = F :=
  FreeGroupoid.lift_unique' <| by
    rw [← Functor.assoc, of_comp_freeGroupoidFunctor, toFundamentalGroupoid_comp_groupoidLift]

/-- The functors `freeGroupoidFunctor` are natural in the category. -/
noncomputable def mapCompFreeGroupoidFunctorIso {C : Type u₁} [Category.{v₁} C] {D : Type u₂}
    [Category.{v₂} D] (F : C ⥤ D) :
    FreeGroupoid.map F ⋙ freeGroupoidFunctor D ≅
      freeGroupoidFunctor C ⋙ FundamentalGroupoid.map (mapOfFunctor F) :=
  FreeGroupoid.liftNatIso _ _ <| NatIso.ofComponents
    (toFundamentalGroupoidMapOfFunctorNatIso F).app fun f ↦ by
      have h := (toFundamentalGroupoidMapOfFunctorNatIso F).hom.naturality f
      rw [Functor.comp_map, Functor.comp_map] at h
      -- By definition `(FreeGroupoid.map F).map (homMk f)` is `homMk (F.map f)`. The lemma
      -- `FreeGroupoid.map_map_homMk` cannot rewrite it, as the types of the two arrows differ
      -- syntactically.
      have hF : (freeGroupoidFunctor D).map ((FreeGroupoid.map F).map (FreeGroupoid.homMk f)) =
          (toFundamentalGroupoid D).map (F.map f) := freeGroupoidFunctor_map_homMk (F.map f)
      rw [Functor.comp_map, Functor.comp_map, Functor.comp_map, Functor.comp_map,
        freeGroupoidFunctor_map_homMk, hF]
      exact h

@[simp]
theorem mapCompFreeGroupoidFunctorIso_hom_app {C : Type u₁} [Category.{v₁} C] {D : Type u₂}
    [Category.{v₂} D] (F : C ⥤ D) (X : C) :
    (mapCompFreeGroupoidFunctorIso F).hom.app (.mk X) =
      eqToHom (_root_.FundamentalGroupoid.ext (mapOfFunctor_vertex F X).symm) :=
  (FreeGroupoid.liftNatIso_hom_app ..).trans (toFundamentalGroupoidMapOfFunctorNatIso_hom_app F X)

@[simp]
theorem mapCompFreeGroupoidFunctorIso_inv_app {C : Type u₁} [Category.{v₁} C] {D : Type u₂}
    [Category.{v₂} D] (F : C ⥤ D) (X : C) :
    (mapCompFreeGroupoidFunctorIso F).inv.app (.mk X) =
      eqToHom (_root_.FundamentalGroupoid.ext (mapOfFunctor_vertex F X)) :=
  (FreeGroupoid.liftNatIso_inv_app ..).trans (toFundamentalGroupoidMapOfFunctorNatIso_inv_app F X)

/-! ### It is an equivalence -/

instance essSurj_freeGroupoidFunctor : (freeGroupoidFunctor C).EssSurj where
  mem_essImage p := by
    obtain ⟨X, ⟨γ⟩⟩ := exists_joined_vertex p.as
    let g : (freeGroupoidFunctor C).obj (.mk X) ⟶ p := FundamentalGroupoid.fromPath (.mk γ)
    exact ⟨.mk X, ⟨asIso g⟩⟩

instance faithful_freeGroupoidFunctor : (freeGroupoidFunctor C).Faithful where
  map_injective {X Y} f g h := by
    obtain ⟨F, hF⟩ := Groupoid.exists_functor_singleObj_map_injective X
    refine hF Y ?_
    dsimp only
    rw [← freeGroupoidFunctor_comp_groupoidLift F]
    exact congrArg (groupoidLift _).map h

/-- For a connected category `C`, every path of `BC` between vertices comes from `C[C⁻¹]`, because
the arrows of `C` generate the fundamental group. -/
private theorem exists_freeGroupoidFunctor_map_eq [IsPreconnected C] {X Y : C}
    (p : (freeGroupoidFunctor C).obj (.mk X) ⟶ (freeGroupoidFunctor C).obj (.mk Y)) :
    ∃ f : FreeGroupoid.mk X ⟶ .mk Y, (freeGroupoidFunctor C).map f = p := by
  have γ (Z : C) : FreeGroupoid.mk X ⟶ .mk Z :=
    (FreeGroupoid.nonempty_hom_iff_zigzag.2 (isPreconnected_zigzag X Z)).some
  have hinv {x y : FreeGroupoid C} (g : x ⟶ y) : (freeGroupoidFunctor C).map (Groupoid.inv g) =
      Groupoid.inv ((freeGroupoidFunctor C).map g) := by simp
  have h : ((freeGroupoidFunctor C).mapEnd (.mk X)).range = ⊤ :=
    subgroup_eq_top_of_map_mem (fun Z ↦ (freeGroupoidFunctor C).map (γ Z)) _ fun Z Z' f ↦
      ⟨.of (γ Z ≫ FreeGroupoid.homMk f ≫ Groupoid.inv (γ Z')), End.ext <| by
        rw [Functor.mapEnd_apply_asHom, Functor.map_comp, Functor.map_comp, hinv,
          freeGroupoidFunctor_map_homMk]
        -- By definition `(freeGroupoidFunctor C).obj (.mk Z)` is the vertex of `Z`
        -- (`freeGroupoidFunctor_obj_mk`).
        rfl⟩
  exact (freeGroupoidFunctor C).map_surjective_of_mapEnd_surjective (asIso (γ Y))
    (MonoidHom.range_eq_top.1 h) p

instance full_freeGroupoidFunctor : (freeGroupoidFunctor C).Full where
  map_surjective {X Y} p := by
    obtain ⟨X, rfl⟩ := FreeGroupoid.of_obj_bijective.surjective X
    obtain ⟨Y, rfl⟩ := FreeGroupoid.of_obj_bijective.surjective Y
    obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
    -- Lift the path `p` to the connected component of `X`.
    let j : CategoryTheory.ConnectedComponents C := .mk X
    let X' : j.Component := ⟨X, rfl⟩
    let Y' : j.Component := ⟨Y, (Quotient.sound (joined_vertex_iff.1 ⟨p⟩)).symm⟩
    obtain ⟨q, hq⟩ := exists_path_map_component_ι_eq
      (p.cast (j.ι.classifyingSpaceMap_vertex X') (j.ι.classifyingSpaceMap_vertex Y'))
    obtain ⟨f, hf⟩ := exists_freeGroupoidFunctor_map_eq (X := X') (Y := Y')
      (FundamentalGroupoid.fromPath (.mk q))
    refine ⟨(FreeGroupoid.map j.ι).map f, ?_⟩
    have h := (mapCompFreeGroupoidFunctorIso j.ι).hom.naturality f
    rw [Functor.comp_map, Functor.comp_map, hf] at h
    refine (cancel_mono ((mapCompFreeGroupoidFunctorIso j.ι).hom.app (.mk Y'))).1 (h.trans ?_)
    rw [mapCompFreeGroupoidFunctorIso_hom_app, mapCompFreeGroupoidFunctorIso_hom_app]
    refine (_root_.FundamentalGroupoid.fromPath_naturality_eqToHom (φ := mapOfFunctor j.ι)
      (mapOfFunctor_vertex j.ι X') (mapOfFunctor_vertex j.ι Y') q p
      (Path.ext (funext fun t ↦ (hq t).symm.trans ?_))).symm
    exact (DFunLike.congr_fun (mapOfFunctor_eq_classifyingSpaceMap j.ι) (q t)).symm

instance isEquivalence_freeGroupoidFunctor : (freeGroupoidFunctor C).IsEquivalence where

variable (C) in
/-- **The fundamental groupoid of `BC` is the localization `C[C⁻¹]` of `C` at all arrows.** The
equivalence sends an object of `C` to its vertex and an arrow of `C` to the class of its edge. -/
noncomputable def freeGroupoidEquivalence :
    FreeGroupoid C ≌ _root_.FundamentalGroupoid (classifyingSpace C) :=
  (freeGroupoidFunctor C).asEquivalence

@[simp]
theorem freeGroupoidEquivalence_functor :
    (freeGroupoidEquivalence C).functor = freeGroupoidFunctor C :=
  (rfl)

/-- **The functor from `C` to the fundamental groupoid of `BC` is the localization at all arrows.**
A functor from `C` which inverts all arrows therefore factors through it, uniquely up to
isomorphism. -/
instance isLocalization_toFundamentalGroupoid : (toFundamentalGroupoid C).IsLocalization ⊤ :=
  .of_equivalence_target (FreeGroupoid.of C) ⊤ _ (freeGroupoidEquivalence C)
    (eqToIso (of_comp_freeGroupoidFunctor C))

/-- **A groupoid is equivalent to the fundamental groupoid of its classifying space.** In particular
every path between vertices is homotopic to the edge path of exactly one arrow. -/
instance isEquivalence_toFundamentalGroupoid [IsGroupoid C] :
    (toFundamentalGroupoid C).IsEquivalence :=
  Functor.IsLocalization.isEquivalence_of_le_isomorphisms _ ⊤ fun _ _ f _ ↦
    inferInstanceAs (IsIso f)

/-! ### The fundamental group -/

/-- **The fundamental group of `BC` at the vertex of `X` is the automorphism group of `X` in
`C[C⁻¹]`.** All endomorphisms of `X` in the groupoid `C[C⁻¹]` are automorphisms. -/
noncomputable def endFreeGroupoidMulEquiv (X : C) :
    End (FreeGroupoid.mk X) ≃* FundamentalGroup (classifyingSpace C) (vertex X) :=
  (Functor.FullyFaithful.ofFullyFaithful (freeGroupoidFunctor C)).mulEquivEnd (.mk X)

/-- The isomorphism `endFreeGroupoidMulEquiv X` is `freeGroupoidFunctor C` on endomorphisms. -/
theorem endFreeGroupoidMulEquiv_apply_asHom {X : C} (f : End (FreeGroupoid.mk X)) :
    (endFreeGroupoidMulEquiv X f).asHom = (freeGroupoidFunctor C).map f.asHom :=
  (rfl)

/-- An endomorphism of `X` in `C` corresponds to the class of its edge, which is a loop. -/
@[simp]
theorem endFreeGroupoidMulEquiv_of_homMk {X : C} (f : X ⟶ X) :
    endFreeGroupoidMulEquiv X (.of (FreeGroupoid.homMk f)) =
      FundamentalGroup.fromPath (.mk (edge f)) :=
  End.ext (freeGroupoidFunctor_map_homMk f)

/-- The isomorphisms `endFreeGroupoidMulEquiv` are natural: for a functor `F`, the homomorphism of
fundamental groups induced by `BF` corresponds to the action of `F` on `C[C⁻¹]`. -/
theorem mapOfEq_endFreeGroupoidMulEquiv {C : Type u₁} [Category.{v₁} C] {D : Type u₂}
    [Category.{v₂} D] (F : C ⥤ D) {X : C} (f : End (FreeGroupoid.mk X)) :
    FundamentalGroup.mapOfEq (mapOfFunctor F) (mapOfFunctor_vertex F X)
        (endFreeGroupoidMulEquiv X f) =
      endFreeGroupoidMulEquiv (F.obj X) ((FreeGroupoid.map F).mapEnd _ f) := by
  have h := NatIso.naturality_2 (mapCompFreeGroupoidFunctorIso F) f.asHom
  rw [mapCompFreeGroupoidFunctorIso_hom_app, mapCompFreeGroupoidFunctorIso_inv_app,
    Functor.comp_map, Functor.comp_map] at h
  -- The functor `FundamentalGroupoid.map` acts on arrows by `Path.Homotopic.Quotient.map`, by
  -- definition (`FundamentalGroupoid.map_map`).
  have h' (γ : FundamentalGroup (classifyingSpace C) (vertex X)) :
      (FundamentalGroup.mapOfEq (mapOfFunctor F) (mapOfFunctor_vertex F X) γ).asHom =
        eqToHom (_root_.FundamentalGroupoid.ext (mapOfFunctor_vertex F X).symm) ≫
          (FundamentalGroupoid.map (mapOfFunctor F)).map γ.asHom ≫
            eqToHom (_root_.FundamentalGroupoid.ext (mapOfFunctor_vertex F X)) :=
    (congrArg End.asHom (FundamentalGroup.mapOfEq_apply ..)).trans
      (_root_.FundamentalGroupoid.conj_eqToHom ..).symm
  refine End.ext ?_
  rw [h', endFreeGroupoidMulEquiv_apply_asHom]
  -- The object `(FreeGroupoid.map F).obj (.mk X)` is `.mk (F.obj X)` by definition
  -- (`FreeGroupoid.map_obj_mk`).
  exact h.trans <| (congrArg (freeGroupoidFunctor D).map (Functor.mapEnd_apply_asHom ..)).symm.trans
    (endFreeGroupoidMulEquiv_apply_asHom ..).symm

/-- **The fundamental group of the classifying space of a groupoid** at the vertex of `X` is the
automorphism group of `X`, by sending an arrow to the class of its edge. -/
noncomputable def endMulEquiv [IsGroupoid C] (X : C) :
    End X ≃* FundamentalGroup (classifyingSpace C) (vertex X) :=
  (Functor.FullyFaithful.ofFullyFaithful (toFundamentalGroupoid C)).mulEquivEnd X

@[simp]
theorem endMulEquiv_apply [IsGroupoid C] {X : C} (f : End X) :
    endMulEquiv X f = FundamentalGroup.fromPath (.mk (edge f.asHom)) :=
  (rfl)

/-- The isomorphisms `endMulEquiv` are natural: for a functor `F` between groupoids, the
homomorphism of fundamental groups induced by `BF` corresponds to the action of `F` on
endomorphisms. -/
theorem mapOfEq_endMulEquiv {C : Type u₁} [Category.{v₁} C] [IsGroupoid C] {D : Type u₂}
    [Category.{v₂} D] [IsGroupoid D] (F : C ⥤ D) {X : C} (f : End X) :
    FundamentalGroup.mapOfEq (mapOfFunctor F) (mapOfFunctor_vertex F X) (endMulEquiv X f) =
      endMulEquiv (F.obj X) (F.mapEnd X f) := by
  have h := mapOfEq_endFreeGroupoidMulEquiv F (.of (FreeGroupoid.homMk f.asHom))
  have hF : (FreeGroupoid.map F).mapEnd _ (.of (FreeGroupoid.homMk f.asHom)) =
      .of (FreeGroupoid.homMk (F.map f.asHom)) :=
    End.ext ((Functor.mapEnd_apply_asHom ..).trans (FreeGroupoid.map_map_homMk ..))
  rw [endFreeGroupoidMulEquiv_of_homMk, hF] at h
  rw [endMulEquiv_apply, endMulEquiv_apply, Functor.mapEnd_apply_asHom]
  -- The object `(FreeGroupoid.map F).obj (.mk X)` is `.mk (F.obj X)` by definition
  -- (`FreeGroupoid.map_obj_mk`).
  exact h.trans (endFreeGroupoidMulEquiv_of_homMk (F.map f.asHom))

/-- **The fundamental group of `BG` is `G`**, for a group `G` with classifying space `BG` that of
the category `SingleObj G`, by sending an element to the class of its edge. -/
noncomputable def singleObjMulEquiv (G : Type u) [Group G] :
    G ≃* FundamentalGroup (classifyingSpace (SingleObj G)) (vertex (SingleObj.star G)) :=
  (SingleObj.toEnd G).trans (endMulEquiv (SingleObj.star G))

/-- The value of `singleObjMulEquiv G` at `g` is the class of the edge of `g`. This is not a `simp`
lemma, so that `simp` can use the lemmas about the isomorphism, such as
`mapOfEq_singleObjMulEquiv`. -/
theorem singleObjMulEquiv_apply {G : Type u} [Group G] (g : G) :
    singleObjMulEquiv G g =
      FundamentalGroup.fromPath (.mk (edge (X := SingleObj.star G) (Y := SingleObj.star G) g)) :=
  (rfl)

/-- The isomorphisms `singleObjMulEquiv` are natural in the group. -/
@[simp]
theorem mapOfEq_singleObjMulEquiv {G : Type u₁} [Group G] {H : Type u₂} [Group H] (φ : G →* H)
    (g : G) :
    FundamentalGroup.mapOfEq (y := vertex (SingleObj.star H)) (mapOfFunctor φ.toFunctor)
      (mapOfFunctor_vertex φ.toFunctor (SingleObj.star G)) (singleObjMulEquiv G g) =
        singleObjMulEquiv H (φ g) :=
  -- By definition, `φ.toFunctor` sends the endomorphism given by `g` to that given by `φ g`.
  mapOfEq_endMulEquiv φ.toFunctor (SingleObj.toEnd G g)

end TauCeti.CategoryTheory.classifyingSpace
