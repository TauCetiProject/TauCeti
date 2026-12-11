/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Expansion.Functor
public import TauCeti.CategoryTheory.DoubleCategory.Expansion.Representation
public import TauCeti.CategoryTheory.DoubleCategory.Implicit.RepresentedFunctor.Basic

/-!
# Represented expansion of double functors

Expansion takes a strict double functor to a represented implicit double functor:
the original edge maps preserve the chosen composites and identity generators,
and the original cell map preserves their comparison cells. Thus expansion of
double isomorphisms also preserves the chosen representations in both directions.

The comparisons are identity cells after path evaluation. Their preservation
uses preservation of identity cells and naturality of path evaluation, rather
than additional conditions on the original double functor.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied
  Categorical Structures **34** (2026), article 26, Definition 3.12 and
  Corollary 3.14.
-/

public section

universe s₁ s₂ s₃ u₁ u₂ u₃ h₁ h₂ h₃ v₁ v₂ v₃

namespace TauCeti

open CategoryTheory StrictDoubleCategory DoubleCategoryStruct

variable {O₁ : Type u₁} {H₁ : Category.{h₁} O₁} {V₁ : Category.{v₁} O₁}
  {O₂ : Type u₂} {H₂ : Category.{h₂} O₂} {V₂ : Category.{v₂} O₂}
  {O₃ : Type u₃} {H₃ : Category.{h₃} O₃} {V₃ : Category.{v₃} O₃}
  {D₁ : StrictDoubleCategory.{s₁} O₁ H₁ V₁}
  {D₂ : StrictDoubleCategory.{s₂} O₂ H₂ V₂}
  {D₃ : StrictDoubleCategory.{s₃} O₃ H₃ V₃}

namespace StrictDoubleFunctor

/-- Expanded functors preserve canonical horizontal comparison cells between paths
with equal composites, after identifying the mapped path boundaries. -/
theorem expand_map_expandHorizontalIso_hom_cell (F : StrictDoubleFunctor D₁ D₂)
    {a b : O₁} {p q : Edge (pathCategory O₁ H₁.toQuiver) a b}
    {p' q' : Edge (pathCategory O₂ H₂.toQuiver) (F.obj a) (F.obj b)}
    (hpq : @composePath O₁ H₁ _ _ p = @composePath O₁ H₁ _ _ q)
    (hpq' : @composePath O₂ H₂ _ _ p' = @composePath O₂ H₂ _ _ q')
    (hp : F.expand.hMap p = p') (hq : F.expand.hMap q = q') :
    F.expand.map (D₁.expandHorizontalIso hpq).hom.cell =
      ((D₂.expandHorizontalIso hpq').hom.cell).cast hp.symm hq.symm
        (F.expand.vMap_id a).symm (F.expand.vMap_id b).symm := by
  rw [expand_map, expandHorizontalIso_hom_cell]
  erw [F.map_cast, F.map_vId]
  rw [expandHorizontalIso_hom_cell]
  -- Normalize expanded boundary transports in the original cell family.
  erw [D₂.expand_cast]
  erw [Cell.cast_cast, Cell.cast_cast, Cell.cast_cast]
  apply eq_of_heq
  refine (Cell.cast_heq _ _ _ _ _).trans (HEq.trans ?_ (Cell.cast_heq _ _ _ _ _).symm)
  apply congr_arg_heq (fun f ↦ D₂.vId f)
  exact (F.hMap_composePath p).trans (congrArg (fun r ↦ @composePath O₂ H₂ _ _ r) hp)

/-- Expansion preserves the canonical horizontal representation, including its
nullary and binary comparison cells. -/
theorem expand_preservesHorizontalRepresentation (F : StrictDoubleFunctor D₁ D₂) :
    F.expand.PreservesHorizontalRepresentation
      D₁.expandHorizontalRepresentation D₂.expandHorizontalRepresentation where
  map_unit a := F.hMap_id a
  map_mul f g := F.hMap_comp f g
  map_unitIso_hom a := by
    rw [expandHorizontalRepresentation_unitIso, expandHorizontalRepresentation_unitIso]
    apply F.expand_map_expandHorizontalIso_hom_cell <;> simp [F.hMap_id]
  map_mulIso_hom f g := by
    rw [expandHorizontalRepresentation_mulIso, expandHorizontalRepresentation_mulIso]
    apply F.expand_map_expandHorizontalIso_hom_cell <;> simp [edgeComp, F.hMap_comp]

/-- Expansion preserves the canonical vertical representation, including its
nullary and binary comparison cells. -/
theorem expand_preservesVerticalRepresentation (F : StrictDoubleFunctor D₁ D₂) :
    F.expand.transpose.PreservesHorizontalRepresentation
      D₁.expandRepresentation.vertical D₂.expandRepresentation.vertical := by
  rw [expandRepresentation_vertical, expandRepresentation_vertical]
  -- Transport the preservation property together with its source, target and functor.
  have transport (E₁ : ImplicitDoubleCategory O₁ V₁.toQuiver H₁.toQuiver)
      (E₂ : ImplicitDoubleCategory O₂ V₂.toQuiver H₂.toQuiver)
      (h₁ : D₁.transpose.expand = E₁) (h₂ : D₂.transpose.expand = E₂)
      (G : ImplicitDoubleFunctor E₁ E₂) (hG : F.transpose.expand ≍ G) :
      G.PreservesHorizontalRepresentation
        (h₁ ▸ D₁.transpose.expandHorizontalRepresentation)
        (h₂ ▸ D₂.transpose.expandHorizontalRepresentation) := by
    subst E₁ E₂
    cases hG
    exact F.transpose.expand_preservesHorizontalRepresentation
  exact transport _ _ D₁.expand_transpose D₂.expand_transpose _
    (heq_of_eq (expand_transpose F))

/-- Expansion as a functor preserving both chosen representations. Its underlying
cell map is the ordinary expanded cell map. The body is exposed so that its object
and generator maps compute in extracted square types. -/
@[expose]
def expandRepresented (F : StrictDoubleFunctor D₁ D₂) :
    RepresentedImplicitDoubleFunctor D₁.expandRepresentation D₂.expandRepresentation where
  toImplicitDoubleFunctor := F.expand
  horizontal := by
    simpa only [expandRepresentation_horizontal] using F.expand_preservesHorizontalRepresentation
  vertical := F.expand_preservesVerticalRepresentation

@[simp]
theorem expandRepresented_toImplicitDoubleFunctor (F : StrictDoubleFunctor D₁ D₂) :
    F.expandRepresented.toImplicitDoubleFunctor = F.expand := (rfl)

/-- Represented expansion preserves the object map. -/
@[simp]
theorem expandRepresented_obj (F : StrictDoubleFunctor D₁ D₂) (a : O₁) :
    F.expandRepresented.obj a = F.obj a := rfl

/-- Represented expansion preserves identity functors as an equality of functors. -/
@[simp]
theorem expandRepresented_id :
    (id D₁).expandRepresented = RepresentedImplicitDoubleFunctor.id D₁.expandRepresentation :=
  RepresentedImplicitDoubleFunctor.ext expand_id

/-- Represented expansion preserves composition as an equality of functors. -/
@[simp]
theorem expandRepresented_comp (F : StrictDoubleFunctor D₁ D₂)
    (G : StrictDoubleFunctor D₂ D₃) :
    (F.comp G).expandRepresented = F.expandRepresented.comp G.expandRepresented :=
  RepresentedImplicitDoubleFunctor.ext (expand_comp F G)

end StrictDoubleFunctor

namespace StrictDoubleIso

/-- An expanded double isomorphism preserves the canonical representations in both
directions. Its inverse is the represented expansion of the original inverse. -/
def expandRepresented (e : StrictDoubleIso D₁ D₂) :
    RepresentedImplicitDoubleIso D₁.expandRepresentation D₂.expandRepresentation where
  hom := e.hom.expandRepresented
  inv := e.inv.expandRepresented
  hom_inv_id := by
    rw [← StrictDoubleFunctor.expandRepresented_comp, e.hom_inv_id,
      StrictDoubleFunctor.expandRepresented_id]
  inv_hom_id := by
    rw [← StrictDoubleFunctor.expandRepresented_comp, e.inv_hom_id,
      StrictDoubleFunctor.expandRepresented_id]

@[simp]
theorem expandRepresented_hom (e : StrictDoubleIso D₁ D₂) :
    e.expandRepresented.hom = e.hom.expandRepresented := (rfl)

@[simp]
theorem expandRepresented_inv (e : StrictDoubleIso D₁ D₂) :
    e.expandRepresented.inv = e.inv.expandRepresented := (rfl)

/-- Forgetting representation preservation gives the original expanded isomorphism. -/
@[simp]
theorem expandRepresented_toStrictDoubleIso (e : StrictDoubleIso D₁ D₂) :
    e.expandRepresented.toStrictDoubleIso = e.expand := by
  apply StrictDoubleIso.ext
  simp only [expandRepresented_hom, StrictDoubleIso.expand_hom]
  exact congrArg ImplicitDoubleFunctor.toStrictDoubleFunctor
    (StrictDoubleFunctor.expandRepresented_toImplicitDoubleFunctor e.hom)

@[simp]
theorem expandRepresented_refl :
    (refl D₁).expandRepresented = RepresentedImplicitDoubleIso.refl D₁.expandRepresentation :=
  RepresentedImplicitDoubleIso.ext (by
    simp only [expandRepresented_hom, refl_hom, RepresentedImplicitDoubleIso.refl_hom,
      StrictDoubleFunctor.expandRepresented_id])

@[simp]
theorem expandRepresented_symm (e : StrictDoubleIso D₁ D₂) :
    e.symm.expandRepresented = e.expandRepresented.symm :=
  RepresentedImplicitDoubleIso.ext (by
    simp only [expandRepresented_hom, symm_hom, RepresentedImplicitDoubleIso.symm_hom,
      expandRepresented_inv])

/-- Represented expansion preserves composition of double isomorphisms. -/
@[simp]
theorem expandRepresented_trans (e : StrictDoubleIso D₁ D₂) (e' : StrictDoubleIso D₂ D₃) :
    (e.trans e').expandRepresented = e.expandRepresented.trans e'.expandRepresented :=
  RepresentedImplicitDoubleIso.ext (by
    simp only [expandRepresented_hom, trans_hom, RepresentedImplicitDoubleIso.trans_hom,
      StrictDoubleFunctor.expandRepresented_comp])

end StrictDoubleIso

end TauCeti
