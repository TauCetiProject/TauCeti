/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Implicit.RepresentedFunctor

/-!
# Represented double isomorphisms from cell equivalences

A family of equivalences on cells with fixed boundaries defines a represented double
isomorphism once its forward maps preserve identities, pasting and the chosen representations.
Preservation of the representations by the inverse follows from the equivalence laws; it
does not need to be checked separately. This applies, in particular, to double isomorphisms
that fix all objects and generating arrows, such as the mates correspondence.

The construction extends `StrictDoubleIso.ofCellEquiv`, retaining its strict inverse laws
and supplying the generator and representation conditions of implicit double functors.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Definitions 3.1–3.3 and Example 3.10.
-/

public section

universe s t u h v

namespace TauCeti

open CategoryTheory StrictDoubleCategory DoubleCategoryStruct

variable {O : Type u} {H : Quiver.{h} O} {V : Quiver.{v} O}
  {D : ImplicitDoubleCategory.{s} O H V} {E : ImplicitDoubleCategory.{t} O H V}
  (φ : ∀ {a b c d : O} {p : @Quiver.Path O H a b} {q : @Quiver.Path O H c d}
    {l : @Quiver.Path O V a c} {r : @Quiver.Path O V b d}, D.Cell p q l r ≃ E.Cell p q l r)
  (map_hId : ∀ {a b : O} (f : @Quiver.Path O V a b), φ (D.hId f) = E.hId f)
  (map_vId : ∀ {a b : O} (f : @Quiver.Path O H a b), φ (D.vId f) = E.vId f)
  (map_hComp : ∀ {a b c d e f : O} {p : @Quiver.Path O H a b}
    {q : @Quiver.Path O H b c} {r : @Quiver.Path O H d e} {t : @Quiver.Path O H e f}
    {l : @Quiver.Path O V a d} {m : @Quiver.Path O V b e} {n : @Quiver.Path O V c f}
    (α : D.Cell p r l m) (β : D.Cell q t m n), φ (D.hComp α β) = E.hComp (φ α) (φ β))
  (map_vComp : ∀ {a b c d e f : O} {p : @Quiver.Path O H a b}
    {q : @Quiver.Path O H c d} {r : @Quiver.Path O H e f}
    {l : @Quiver.Path O V a c} {m : @Quiver.Path O V b d}
    {n : @Quiver.Path O V c e} {t : @Quiver.Path O V d f}
    (α : D.Cell p q l m) (β : D.Cell q r n t), φ (D.vComp α β) = E.vComp (φ α) (φ β))

namespace ImplicitDoubleFunctor

/-- A cell equivalence preserving identities and pastings induces a generator-preserving
double functor. The body is reducible so its identity boundary maps compute in dependent
cell types. -/
@[simps! -isSimp obj hMap vMap hGenerator vGenerator]
abbrev ofCellEquiv : ImplicitDoubleFunctor D E where
  -- The imported strict constructor hides its body; expose only the boundary and cell maps.
  toStrictDoubleFunctor :=
    { (StrictDoubleIso.ofCellEquiv φ map_hId map_vId map_hComp map_vComp).hom with
      obj a := a
      hMap f := f
      vMap f := f
      map α := φ α }
  hGenerator f := f
  vGenerator f := f
  hMap_toPath _ := rfl
  vMap_toPath _ := rfl

/-- Forgetting generators recovers the original boundary-preserving strict double functor. -/
theorem ofCellEquiv_toStrictDoubleFunctor :
    (ofCellEquiv φ map_hId map_vId map_hComp map_vComp).toStrictDoubleFunctor =
      (StrictDoubleIso.ofCellEquiv φ map_hId map_vId map_hComp map_vComp).hom := (rfl)

/-- The induced implicit functor acts on cells by the given equivalence. This is an explicit
rewrite lemma so nested forward and inverse maps retain their dependent boundary types. -/
theorem ofCellEquiv_map {a b c d : O} {p : @Quiver.Path O H a b}
    {q : @Quiver.Path O H c d} {l : @Quiver.Path O V a c} {r : @Quiver.Path O V b d}
    (α : D.Cell p q l r) :
    (ofCellEquiv φ map_hId map_vId map_hComp map_vComp).map α = φ α := (rfl)

attribute [simp] ofCellEquiv_obj ofCellEquiv_hMap ofCellEquiv_vMap
  ofCellEquiv_hGenerator ofCellEquiv_vGenerator

end ImplicitDoubleFunctor

namespace RepresentedImplicitDoubleIso

private def inverseFunctor : ImplicitDoubleFunctor E D where
  toStrictDoubleFunctor :=
    { (StrictDoubleIso.ofCellEquiv φ map_hId map_vId map_hComp map_vComp).inv with
      obj a := a
      hMap f := f
      vMap f := f
      map α := φ.symm α }
  hGenerator f := f
  vGenerator f := f
  hMap_toPath _ := rfl
  vMap_toPath _ := rfl

private theorem inverse_preservesHorizontalRepresentation
    {R : D.HorizontalRepresentation} {S : E.HorizontalRepresentation}
    (hF : ImplicitDoubleFunctor.PreservesHorizontalRepresentation
      (ImplicitDoubleFunctor.ofCellEquiv φ map_hId map_vId map_hComp map_vComp) R S) :
    ImplicitDoubleFunctor.PreservesHorizontalRepresentation
      (inverseFunctor φ map_hId map_vId map_hComp map_vComp) S R where
  map_unit a := (hF.map_unit a).symm
  map_mul f g := (hF.map_mul f g).symm
  map_unitIso_hom a := by
    rw [eq_comm, Cell.cast_eq_iff_heq, heq_comm]
    have h := congrArg (fun α ↦ (inverseFunctor φ map_hId map_vId map_hComp map_vComp).map α)
      (hF.map_unitIso_hom a)
    rw [StrictDoubleFunctor.map_cast] at h
    dsimp only [inverseFunctor, ImplicitDoubleFunctor.ofCellEquiv] at h
    rw [Equiv.symm_apply_apply] at h
    exact ((heq_of_eq h).trans (Cell.cast_heq _ _ _ _ _)).symm
  map_mulIso_hom f g := by
    rw [eq_comm, Cell.cast_eq_iff_heq, heq_comm]
    have h := congrArg (fun α ↦ (inverseFunctor φ map_hId map_vId map_hComp map_vComp).map α)
      (hF.map_mulIso_hom f g)
    rw [StrictDoubleFunctor.map_cast] at h
    dsimp only [inverseFunctor, ImplicitDoubleFunctor.ofCellEquiv] at h
    rw [Equiv.symm_apply_apply] at h
    exact ((heq_of_eq h).trans (Cell.cast_heq _ _ _ _ _)).symm

/-- Construct a represented double isomorphism from equivalences of cells with the same
boundaries. Only the forward preservation laws are needed, including for the chosen
representations. Its body is reducible so the identity boundary maps compute in cell types. -/
@[simps! -isSimp]
abbrev ofCellEquiv {R : D.Representation} {S : E.Representation}
    (horizontal : ImplicitDoubleFunctor.PreservesHorizontalRepresentation
      (ImplicitDoubleFunctor.ofCellEquiv φ map_hId map_vId map_hComp map_vComp)
      R.horizontal S.horizontal)
    (vertical : ImplicitDoubleFunctor.PreservesHorizontalRepresentation
      (ImplicitDoubleFunctor.ofCellEquiv φ map_hId map_vId map_hComp map_vComp).transpose
      R.vertical S.vertical) :
    RepresentedImplicitDoubleIso R S where
  hom :=
    { toImplicitDoubleFunctor :=
        ImplicitDoubleFunctor.ofCellEquiv φ map_hId map_vId map_hComp map_vComp
      horizontal := horizontal
      vertical := vertical }
  inv :=
    -- Keep the inverse boundary maps reducible for cells with arbitrary path boundaries.
    { toImplicitDoubleFunctor :=
        { toStrictDoubleFunctor :=
            { (StrictDoubleIso.ofCellEquiv φ map_hId map_vId map_hComp map_vComp).inv with
              obj a := a
              hMap f := f
              vMap f := f
              map α := φ.symm α }
          hGenerator f := f
          vGenerator f := f
          hMap_toPath _ := rfl
          vMap_toPath _ := rfl }
      horizontal := by
        exact inverse_preservesHorizontalRepresentation φ map_hId map_vId map_hComp map_vComp
          horizontal
      vertical := by
        exact inverse_preservesHorizontalRepresentation
          (D := D.transpose) (E := E.transpose)
          (fun {a b c d} {p q l r} ↦ @φ a c b d l r p q)
          map_vId map_hId (fun α β ↦ map_vComp α β) (fun α β ↦ map_hComp α β) vertical }
  hom_inv_id := RepresentedImplicitDoubleFunctor.ext (ImplicitDoubleFunctor.ext
    (StrictDoubleIso.ofCellEquiv φ map_hId map_vId map_hComp map_vComp).hom_inv_id)
  inv_hom_id := RepresentedImplicitDoubleFunctor.ext (ImplicitDoubleFunctor.ext
    (StrictDoubleIso.ofCellEquiv φ map_hId map_vId map_hComp map_vComp).inv_hom_id)

attribute [simp] ofCellEquiv_hom_obj ofCellEquiv_hom_hMap ofCellEquiv_hom_vMap
  ofCellEquiv_hom_hGenerator ofCellEquiv_hom_vGenerator
  ofCellEquiv_inv_obj ofCellEquiv_inv_hMap ofCellEquiv_inv_vMap
  ofCellEquiv_inv_hGenerator ofCellEquiv_inv_vGenerator

variable {R : D.Representation} {S : E.Representation}
  (horizontal : ImplicitDoubleFunctor.PreservesHorizontalRepresentation
    (ImplicitDoubleFunctor.ofCellEquiv φ map_hId map_vId map_hComp map_vComp)
    R.horizontal S.horizontal)
  (vertical : ImplicitDoubleFunctor.PreservesHorizontalRepresentation
    (ImplicitDoubleFunctor.ofCellEquiv φ map_hId map_vId map_hComp map_vComp).transpose
    R.vertical S.vertical)

/-- Forgetting generators and representations recovers the strict double isomorphism
constructed from the same cell equivalences. -/
@[simp]
theorem ofCellEquiv_toStrictDoubleIso :
    (ofCellEquiv φ map_hId map_vId map_hComp map_vComp horizontal vertical).toStrictDoubleIso =
      StrictDoubleIso.ofCellEquiv φ map_hId map_vId map_hComp map_vComp := by
  apply StrictDoubleIso.ext
  rfl


end RepresentedImplicitDoubleIso

end TauCeti
