/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.Square.Basic
import Mathlib.CategoryTheory.Limits.Shapes.KernelPair
import TauCeti.CategoryTheory.Sites.Descent.DescentData
import TauCeti.CategoryTheory.Sites.Descent.IsStack

/-!
# Descent along a pair of monomorphisms

An isomorphism on the overlap of two subobjects gives descent data. The self-comparisons
are identities, and the comparison in the other direction is the inverse isomorphism.
This is the case of two monomorphisms of `CategoryTheory.Pseudofunctor.DescentData.ofSquare`. It
holds for every pseudofunctor, because the self-overlap of a subobject is covered by the identity.
An isomorphism `D ≅ ofPair H M N e` gives isomorphisms of the two components of `D` with `M` and
`N` that carry the transition of `D` to `e` (`exists_iso_of_iso_ofPair`).
The lemma `comm_of_isPullback_of_pair` shows that component morphisms which commute on the
overlap commute with all transitions.
-/

public section

open CategoryTheory Limits Opposite

universe u v u' v'

namespace CategoryTheory.Pseudofunctor.DescentData

open WalkingPair

variable {C : Type u} [Category.{v} C] {S U V W : C}

variable {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'}}
  {f : U ⟶ S} {g : V ⟶ S} [Mono f] [Mono g]
  {a : W ⟶ U} {b : W ⟶ V} (H : IsPullback a b f g)
  (M : F.obj (.mk (op U))) (N : F.obj (.mk (op V)))

omit [Mono f] [Mono g] in
/-- The covering hypothesis of `ofSquare` holds for the identity projections. -/
private lemma eqOrFactorsThru_mem_bot :
    Sieve.eqOrFactorsThru (𝟙 U) (𝟙 U) (𝟙 U ≫ f) g ∈ (⊥ : GrothendieckTopology C) U := by
  rw [Sieve.eqOrFactorsThru_self]
  exact GrothendieckTopology.top_mem _ _

variable (e : (F.map a.op.toLoc).toFunctor.obj M ≅ (F.map b.op.toLoc).toFunctor.obj N)

/-- An isomorphism of restrictions to the intersection of two subobjects gives descent data. -/
noncomputable def ofPair :
    F.DescentData (pairArrows f g) :=
  ofSquare H (IsKernelPair.id_of_mono f) eqOrFactorsThru_mem_bot M N e

/-- The first object of descent data built from a pair. -/
@[simp]
theorem ofPair_obj_left : (ofPair H M N e).obj left = M :=
  ofSquare_obj_left H (IsKernelPair.id_of_mono f) eqOrFactorsThru_mem_bot M N e

/-- The second object of descent data built from a pair. -/
@[simp]
theorem ofPair_obj_right : (ofPair H M N e).obj right = N :=
  ofSquare_obj_right H (IsKernelPair.id_of_mono f) eqOrFactorsThru_mem_bot M N e

/-- The transition from the left chart to the right chart is the given overlap morphism. -/
@[simp]
theorem ofPair_hom_left_right (q : W ⟶ S) (ha : a ≫ f = q) (hb : b ≫ g = q) :
    (ofPair H M N e).hom q (i₁ := left) (i₂ := right) a b ha hb =
      eqToHom (congrArg (F.map a.op.toLoc).toFunctor.obj (ofPair_obj_left H M N e)) ≫
        e.hom ≫ eqToHom (congrArg (F.map b.op.toLoc).toFunctor.obj
          (ofPair_obj_right H M N e).symm) :=
  ofSquare_hom_left_right H (IsKernelPair.id_of_mono f) eqOrFactorsThru_mem_bot M N e q ha hb

/-- The bundled transition from the left chart to the right chart is the given overlap
isomorphism. -/
@[simp]
theorem ofPair_iso_left_right (q : W ⟶ S) (ha : a ≫ f = q) (hb : b ≫ g = q) :
    (ofPair H M N e).iso q (i₁ := left) (i₂ := right) a b ha hb =
      eqToIso (congrArg (F.map a.op.toLoc).toFunctor.obj (ofPair_obj_left H M N e)) ≪≫
        e ≪≫ eqToIso (congrArg (F.map b.op.toLoc).toFunctor.obj
          (ofPair_obj_right H M N e).symm) := by
  exact Iso.ext (ofPair_hom_left_right H M N e q ha hb)

/-- The transition from the right chart to the left chart is the inverse overlap morphism. -/
@[simp]
theorem ofPair_hom_right_left (q : W ⟶ S) (ha : a ≫ f = q) (hb : b ≫ g = q) :
    (ofPair H M N e).hom q (i₁ := right) (i₂ := left) b a hb ha =
      eqToHom (congrArg (F.map b.op.toLoc).toFunctor.obj (ofPair_obj_right H M N e)) ≫
        e.inv ≫ eqToHom (congrArg (F.map a.op.toLoc).toFunctor.obj
          (ofPair_obj_left H M N e).symm) :=
  ofSquare_hom_right_left H (IsKernelPair.id_of_mono f) eqOrFactorsThru_mem_bot M N e q ha hb

/-- The bundled transition from the right chart to the left chart is the inverse overlap
isomorphism. -/
@[simp]
theorem ofPair_iso_right_left (q : W ⟶ S) (ha : a ≫ f = q) (hb : b ≫ g = q) :
    (ofPair H M N e).iso q (i₁ := right) (i₂ := left) b a hb ha =
      eqToIso (congrArg (F.map b.op.toLoc).toFunctor.obj (ofPair_obj_right H M N e)) ≪≫
        e.symm ≪≫ eqToIso (congrArg (F.map a.op.toLoc).toFunctor.obj
          (ofPair_obj_left H M N e).symm) := by
  exact Iso.ext (ofPair_hom_right_left H M N e q ha hb)

/-- An isomorphism from descent data `D` to the data of a pair identifies the components of `D` with
the two given objects, compatibly with the transition of `D` and the overlap isomorphism `e`. -/
theorem exists_iso_of_iso_ofPair {D : F.DescentData (pairArrows f g)} (φ : D ≅ ofPair H M N e) :
    ∃ (s : D.obj left ≅ M) (t : D.obj right ≅ N),
      (F.map a.op.toLoc).toFunctor.map s.hom ≫ e.hom =
        D.hom (a ≫ f) (i₁ := left) (i₂ := right) a b rfl H.w.symm ≫
          (F.map b.op.toLoc).toFunctor.map t.hom := by
  have hl := ofPair_obj_left H M N e
  have hr := ofPair_obj_right H M N e
  refine ⟨isoApp φ left ≪≫ eqToIso hl, isoApp φ right ≪≫ eqToIso hr, ?_⟩
  have h := (congrArg (_ ≫ ·) (ofPair_hom_left_right H M N e (a ≫ f) rfl H.w.symm)).symm.trans
    (isoApp_hom_comm φ (a ≫ f) (i₁ := left) (i₂ := right) a b rfl H.w.symm)
  -- The object equalities `hl` and `hr` move through the functors as terms: `rw` does not see that
  -- `D.obj left` lies over `U` without unfolding `pairArrows`.
  have hs := ((F.map a.op.toLoc).toFunctor.map_comp (isoApp φ left).hom (eqToHom hl)).trans
    (congrArg (_ ≫ ·) (eqToHom_map _ hl))
  have ht := ((F.map b.op.toLoc).toFunctor.map_comp (isoApp φ right).hom (eqToHom hr)).trans
    (congrArg (_ ≫ ·) (eqToHom_map _ hr))
  refine (congrArg (· ≫ e.hom) hs).trans (Eq.trans ?_ (congrArg (_ ≫ ·) ht).symm)
  refine Eq.trans ?_ ((congrArg (· ≫ eqToHom _) h).trans (Category.assoc _ _ _))
  simp

/-- Local morphisms on two subobjects commute with all descent transitions if they
commute on the chosen intersection. -/
theorem comm_of_isPullback_of_pair
    {D E : F.DescentData (pairArrows f g)}
    (s : ∀ j, D.obj j ⟶ E.obj j)
    (hs : (F.map a.op.toLoc).toFunctor.map (s left) ≫
        E.hom (a ≫ f) (i₁ := left) (i₂ := right) a b rfl H.w.symm =
      D.hom (a ≫ f) (i₁ := left) (i₂ := right) a b rfl H.w.symm ≫
        (F.map b.op.toLoc).toFunctor.map (s right)) :
    ∀ ⦃Y : C⦄ (q : Y ⟶ S) ⦃i j : WalkingPair⦄
      (c : Y ⟶ pairFunction U V i) (d : Y ⟶ pairFunction U V j)
      (hc : c ≫ pairArrows f g i = q) (hd : d ≫ pairArrows f g j = q),
      (F.map c.op.toLoc).toFunctor.map (s i) ≫ E.hom q c d hc hd =
        D.hom q c d hc hd ≫ (F.map d.op.toLoc).toFunctor.map (s j) :=
  comm_of_isPullback_of_square H (IsKernelPair.id_of_mono f) eqOrFactorsThru_mem_bot s hs

end CategoryTheory.Pseudofunctor.DescentData
