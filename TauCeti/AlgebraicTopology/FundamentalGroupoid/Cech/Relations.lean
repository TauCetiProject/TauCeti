/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sigma.Basic
public import TauCeti.AlgebraicTopology.FundamentalGroupoid.Glue

/-!
# Čech relations for the fundamental groupoid

A word is a finite string of composable arrows, each taken from the fundamental groupoid
of one member of a family of subsets. It is a morphism in the free category
`Paths (CechVertex U)`. Its endpoints are points of the ambient space, so adjacent arrows
can have different labels.

Each elementary move preserves evaluation (`CechVertex.Rel.eval_map_eq`).
When the interiors cover, `CechVertex.eval` is full and `CechVertex.eval_map_eq_iff`
characterizes equality of evaluated words. One may insert or remove local identities,
compose or split inside one member, and switch labels on a path class from an overlap.
These moves in arbitrary contexts suffice even when the overlaps are disconnected.

This is the generators and relations form of the groupoid van Kampen theorem
(Brown, *Topology and Groupoids*, §6.7). The proof applies the gluing property
`TauCeti.FundamentalGroupoid.glue` underlying the Čech colimit to Mathlib's quotient
of the free category by these moves.
-/

public section

open CategoryTheory Topology
open _root_.FundamentalGroupoid

namespace TauCeti.FundamentalGroupoid

universe u v

variable {X : Type u} [TopologicalSpace X] {ι : Type v} (U : ι → Set X)

noncomputable section

/-- The inclusions of the local fundamental groupoids, assembled on their disjoint union. -/
abbrev cechInclusions :=
  CategoryTheory.Sigma.desc (fun i ↦ map (ContinuousMap.subtypeVal (U i)))

/-- The ambient points with the quiver of local path classes pushed forward from the
disjoint union. Each arrow retains its index. -/
abbrev CechVertex := Quiver.Push (cechInclusions U).obj

namespace CechVertex

/-- The one-letter word for a local path class. -/
abbrev letter (i : ι) {x y : _root_.FundamentalGroupoid (U i)} (f : x ⟶ y) :
    (Paths.of (CechVertex U)).obj ⟨x.as.val⟩ ⟶ (Paths.of (CechVertex U)).obj ⟨y.as.val⟩ :=
  Quiver.Hom.toPath (V := CechVertex U) <|
    (Quiver.Push.of (cechInclusions U).obj).map ((CategoryTheory.Sigma.incl i).map f)

/-- Elementary Čech relations, before closing under composition and equivalence. -/
inductive Rel : HomRel (Paths (CechVertex U))
  | id (i : ι) (x : _root_.FundamentalGroupoid (U i)) :
      Rel (letter U i (𝟙 x)) (𝟙 _)
  | comp (i : ι) {x y z : _root_.FundamentalGroupoid (U i)} (f : x ⟶ y) (g : y ⟶ z) :
      Rel (letter U i (f ≫ g)) (letter U i f ≫ letter U i g)
  | overlap (i j : ι) {x y : _root_.FundamentalGroupoid ↥(U i ∩ U j)} (f : x ⟶ y) :
      Rel
        (letter U i (x := ⟨⟨x.as.val, x.as.property.1⟩⟩) (y := ⟨⟨y.as.val, y.as.property.1⟩⟩)
          ((map (ContinuousMap.inclusion Set.inter_subset_left)).map f))
        (letter U j (x := ⟨⟨x.as.val, x.as.property.2⟩⟩) (y := ⟨⟨y.as.val, y.as.property.2⟩⟩)
          ((map (ContinuousMap.inclusion Set.inter_subset_right)).map f))

/-- Evaluate a word by including its letters into the ambient fundamental groupoid.
The object map is exposed so that the endpoints of the result compute. -/
@[expose] def eval : Paths (CechVertex U) ⥤ _root_.FundamentalGroupoid X :=
  Paths.lift (Quiver.Push.lift (cechInclusions U).obj (cechInclusions U).toPrefunctor
    id (fun _ ↦ rfl))

@[simp] theorem eval_obj (x : Paths (CechVertex U)) :
    (eval U).obj x = (show _root_.FundamentalGroupoid X from x) :=
  rfl

/-- The evaluation of a single letter is the image under the inclusion functor.
Use `simp only [eval_map_letter, Functor.map_comp]` to keep the inclusion functor visible
when evaluating a composite. -/
@[simp] theorem eval_map_letter (i : ι) {x y : _root_.FundamentalGroupoid (U i)} (f : x ⟶ y) :
    (eval U).map (letter U i f) = (map (ContinuousMap.subtypeVal (U i))).map f := by
  -- The pushed endpoints reduce to the ambient points in the type of letter.
  unfold eval letter
  erw [Paths.lift_toPath]
  -- Push.lift has reflexive endpoint casts, and Sigma.desc computes on the included arrow.
  rfl

open CategoryTheory.Quotient

/-- Every elementary Čech relation preserves evaluation for any family of subsets. -/
theorem Rel.eval_map_eq {U : ι → Set X} {a b : Paths (CechVertex U)} {p q : a ⟶ b}
    (h : Rel U p q) :
    (eval U).map p = (eval U).map q := by
  cases h with
  | id => exact (eval_map_letter U _ _).trans ((CategoryTheory.Functor.map_id _ _).trans
      ((eval U).map_id _).symm)
  | comp =>
    simp only [eval_map_letter, Functor.map_comp]
    rfl
  | overlap i j f =>
    -- Reduce the endpoints of the inclusion maps to the explicit subtypes in Rel.overlap.
    erw [eval_map_letter, eval_map_letter]
    -- Both composites send a representative to the same path with its membership proof erased.
    exact (Path.Homotopic.Quotient.map_comp (p := f) (g := ContinuousMap.subtypeVal (U i))
      (f := ContinuousMap.inclusion Set.inter_subset_left)).symm.trans
        (Path.Homotopic.Quotient.map_comp (p := f) (g := ContinuousMap.subtypeVal (U j))
          (f := ContinuousMap.inclusion Set.inter_subset_right))

private def inclusion (i : ι) :
    _root_.FundamentalGroupoid (U i) ⥤ CategoryTheory.Quotient (Rel U) where
  obj x := (functor (Rel U)).obj ((Paths.of (CechVertex U)).obj ⟨x.as.val⟩)
  map f := (functor (Rel U)).map (letter U i f)
  map_id x :=
    (CategoryTheory.Quotient.sound _ (Rel.id i x)).trans (CategoryTheory.Functor.map_id _ _)
  map_comp f g := (CategoryTheory.Quotient.sound _ (Rel.comp i f g)).trans
    (Functor.map_comp _ _ _)

private theorem compat (i j : ι) :
    map (ContinuousMap.inclusion (Set.inter_subset_left : U i ∩ U j ⊆ U i)) ⋙ inclusion U i =
    map (ContinuousMap.inclusion (Set.inter_subset_right : U i ∩ U j ⊆ U j)) ⋙ inclusion U j := by
  -- Both legs forget the index on objects, so the two letters have identical endpoints.
  refine Functor.hext (fun _ ↦ rfl) fun x y f ↦ ?_
  exact heq_of_eq (CategoryTheory.Quotient.sound _ (Rel.overlap i j f))

variable {U} (hU : ∀ x, ∃ i, U i ∈ 𝓝 x)

/-- Reading global paths back as word classes recovers every word modulo the relations. -/
private theorem eval_comp_glue :
    eval U ⋙ glue hU (inclusion U) (compat U) = functor (Rel U) := by
  refine Paths.ext_functor ?_ ?_
  · funext a
    obtain ⟨i, hi⟩ := hU (show _root_.FundamentalGroupoid X from a).as
    exact glue_obj_mk hU (inclusion U) (compat U) i (mem_of_mem_nhds hi)
  · intro a b e
    cases e with
    | arrow g =>
      cases g with
      | @mk i x y f =>
        -- Unfold Push and Paths to identify the pushed sigma arrow with the local letter.
        erw [Functor.comp_map, eval_map_letter U i f]
        exact Functor.congr_hom (map_subtypeVal_comp_glue hU (inclusion U) (compat U) i) f

private def realization (U : ι → Set X) : CategoryTheory.Quotient (Rel U) ⥤
    _root_.FundamentalGroupoid X :=
  lift (Rel U) (eval U) (fun _ _ _ _ ↦ Rel.eval_map_eq)

private theorem glue_comp_realization :
    glue hU (inclusion U) (compat U) ⋙ realization U = 𝟭 _ := by
  refine functor_ext hU fun i ↦ ?_
  rw [← Functor.assoc, map_subtypeVal_comp_glue, Functor.comp_id]
  refine Functor.hext (fun _ ↦ rfl) fun x y f ↦ ?_
  -- The quotient lift evaluates a representative by the original functor.
  exact heq_of_eq (eval_map_letter U i f)

include hU in
/-- Every global path class is represented by a word of local path classes when the
interiors cover. -/
theorem full_eval : (eval U).Full := by
  have := (glue_comp_realization hU).faithful_of_comp
  exact Functor.Full.of_comp_faithful_iso (eqToIso (eval_comp_glue hU))

include hU in
/-- Two local words evaluate to the same path class precisely when one can pass between
them by finitely many elementary Čech moves in either direction inside longer words. -/
theorem eval_map_eq_iff {a b : Paths (CechVertex U)} (p q : a ⟶ b) :
    (eval U).map p = (eval U).map q ↔
      Relation.EqvGen (@HomRel.CompClosure _ _ (Rel U) a b) p q := by
  rw [← functor_homRel_eq_compClosure_eqvGen, Functor.homRel_iff, ← eval_comp_glue hU,
    Functor.comp_map, Functor.comp_map]
  have := (glue_comp_realization hU).faithful_of_comp
  exact (Functor.map_injective_iff _ _ _).symm

end CechVertex

end

end TauCeti.FundamentalGroupoid
