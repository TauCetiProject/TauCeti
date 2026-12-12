/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Representation.Path.Adjunction
public import TauCeti.CategoryTheory.DoubleCategory.Representation.Path.Comparison
public import TauCeti.CategoryTheory.Bicategory.Adj.Functor

/-!
# Equivalence of categories of represented adjunctions

Recursive reduction and singleton inclusion give inverse equivalences between the
hom-categories of specified adjunctions in the path and generator bicategories.
The objects of these categories include both adjoints and the full unit and counit;
their morphisms are conjugate pairs, not just maps between a fixed pair of paths.

Reduction after singleton inclusion recovers each specified generator adjunction
exactly. Local full faithfulness then lifts this comparison to the other round trip,
including its naturality and triangle identity. The inverse functor is singleton
inclusion itself, rather than a choice of representatives of adjunctions.

Only a horizontal representation is required. In particular, this applies to
implicit 2-categories with no vertical generators. Transposition gives the vertical
construction without a strictness assumption on the generator bicategory.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied
  Categorical Structures **34** (2026), article 26; Proposition 2.7 and
  comparisons 2.9–2.10.

The construction uses Mathlib's bicategory of specified adjunctions and conjugate
pairs, due to Joël Riou, and its fully faithful cancellation of natural isomorphisms.
-/

public noncomputable section

universe s u h v

namespace TauCeti.StrictDoubleCategory.HorizontalRepresentation

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Functor

variable {O : Type u} {H : Quiver.{h} O} {V : Category.{v} O}
  {D : StrictDoubleCategory.{s} O (pathCategory O H) V}
  (R : D.HorizontalRepresentation) (a b : O)

/-- Reducing a specified generator adjunction after singleton inclusion recovers
both adjoints and its specified unit and counit. -/
@[simp]
theorem rep_map_singleton_adjunction
    (f : (Adj.mk (⟨a⟩ : R.GeneratorBicategory)) ⟶ Adj.mk ⟨b⟩) :
    R.repPseudofunctor.mapAdj.map (R.singletonPseudofunctor.mapAdj.map f) = f := by
  cases f with | mk adj =>
    apply congrArg Adj.Hom.mk
    have h := congr_arg_heq (fun F : R.GeneratorBicategory ⥤ᵖ R.GeneratorBicategory ↦
      F.mapAdjunction adj) R.singletonPseudofunctor_comp_repPseudofunctor
    rw [Pseudofunctor.comp_mapAdjunction, Pseudofunctor.id_mapAdjunction] at h
    exact eq_of_heq h

private def adjunctionReductionCounitApp
    (f : (Adj.mk (⟨a⟩ : R.GeneratorBicategory)) ⟶ Adj.mk ⟨b⟩) :
    R.repPseudofunctor.mapAdj.map (R.singletonPseudofunctor.mapAdj.map f) ≅ f :=
  Adj.iso₂Mk (Iso.refl _) (Iso.refl _) (by
    have h : (R.repPseudofunctor.mapAdj.map
        (R.singletonPseudofunctor.mapAdj.map f)).adj = f.adj :=
      eq_of_heq (congr_arg_heq (fun t ↦ t.adj) (R.rep_map_singleton_adjunction a b f))
    rw [h]
    exact conjugateEquiv_id f.adj)

/-- The counit of adjunction reduction: singleton inclusion followed by reduction
is naturally isomorphic to the identity by identity maps on both adjoints. -/
def adjunctionReductionCounitIso :
    R.singletonPseudofunctor.mapAdj.mapFunctor (Adj.mk ⟨a⟩) (Adj.mk ⟨b⟩) ⋙
        R.repPseudofunctor.mapAdj.mapFunctor (Adj.mk ⟨a⟩) (Adj.mk ⟨b⟩) ≅
      𝟭 ((Adj.mk (⟨a⟩ : R.GeneratorBicategory)) ⟶ Adj.mk ⟨b⟩) :=
  NatIso.ofComponents (R.adjunctionReductionCounitApp a b) (by
    intro f g α
    apply Adj.hom₂_ext
    -- The pointwise counit is reflexive on left adjoints. Expose only this
    -- projection to avoid unfolding specified units and counits in the hom functors.
    change R.repPseudofunctor.map₂ (R.singletonPseudofunctor.map₂ α.τl) ≫ 𝟙 _ = 𝟙 _ ≫ α.τl
    simp only [Category.comp_id, Category.id_comp]
    exact R.singletonPseudofunctor_comp_repPseudofunctor_map₂ α.τl)

@[simp]
theorem adjunctionReductionCounitIso_hom_app_τl
    (f : (Adj.mk (⟨a⟩ : R.GeneratorBicategory)) ⟶ Adj.mk ⟨b⟩) :
    ((R.adjunctionReductionCounitIso a b).hom.app f).τl = 𝟙 f.l := (rfl)

@[simp]
theorem adjunctionReductionCounitIso_hom_app_τr
    (f : (Adj.mk (⟨a⟩ : R.GeneratorBicategory)) ⟶ Adj.mk ⟨b⟩) :
    ((R.adjunctionReductionCounitIso a b).hom.app f).τr = 𝟙 f.r := (rfl)

@[simp]
theorem adjunctionReductionCounitIso_inv_app_τl
    (f : (Adj.mk (⟨a⟩ : R.GeneratorBicategory)) ⟶ Adj.mk ⟨b⟩) :
    ((R.adjunctionReductionCounitIso a b).inv.app f).τl = 𝟙 f.l := (rfl)

@[simp]
theorem adjunctionReductionCounitIso_inv_app_τr
    (f : (Adj.mk (⟨a⟩ : R.GeneratorBicategory)) ⟶ Adj.mk ⟨b⟩) :
    ((R.adjunctionReductionCounitIso a b).inv.app f).τr = 𝟙 f.r := (rfl)

/-- The unit of adjunction reduction is the unique lift of the inverse counit
through the locally fully faithful reduction functor. -/
def adjunctionReductionUnitIso :
    𝟭 ((Adj.mk (⟨a⟩ : D.HorizontalBicategory)) ⟶ Adj.mk ⟨b⟩) ≅
      R.repPseudofunctor.mapAdj.mapFunctor (Adj.mk ⟨a⟩) (Adj.mk ⟨b⟩) ⋙
        R.singletonPseudofunctor.mapAdj.mapFunctor (Adj.mk ⟨a⟩) (Adj.mk ⟨b⟩) :=
  let F := R.repPseudofunctor.mapAdj.mapFunctor (Adj.mk ⟨a⟩) (Adj.mk ⟨b⟩)
  let G := R.singletonPseudofunctor.mapAdj.mapFunctor (Adj.mk ⟨a⟩) (Adj.mk ⟨b⟩)
  Functor.fullyFaithfulCancelRight F
    (F.leftUnitor ≪≫ isoWhiskerLeft F (R.adjunctionReductionCounitIso a b).symm ≪≫
      (Functor.associator F G F).symm)

/-- Reduction sends the forward unit component to the inverse counit component.
This characterizes the unit without unfolding fully faithful cancellation. -/
@[simp]
theorem map_adjunctionReductionUnitIso_hom
    (f : (Adj.mk (⟨a⟩ : D.HorizontalBicategory)) ⟶ Adj.mk ⟨b⟩) :
    R.repPseudofunctor.mapAdj.map₂ ((R.adjunctionReductionUnitIso a b).hom.app f) =
      (R.adjunctionReductionCounitIso a b).inv.app (R.repPseudofunctor.mapAdj.map f) := by
  dsimp only [adjunctionReductionUnitIso]
  rw [← PrelaxFunctor.mapFunctor_map, Functor.fullyFaithfulCancelRight_hom_app,
    Functor.map_preimage]
  -- Normalize the composite natural isomorphism before simplifying its identity components.
  change 𝟙 _ ≫ (R.adjunctionReductionCounitIso a b).inv.app
    (R.repPseudofunctor.mapAdj.map f) ≫ 𝟙 _ = _
  simp

/-- Reduction sends the inverse unit component to the forward counit component. -/
@[simp]
theorem map_adjunctionReductionUnitIso_inv
    (f : (Adj.mk (⟨a⟩ : D.HorizontalBicategory)) ⟶ Adj.mk ⟨b⟩) :
    R.repPseudofunctor.mapAdj.map₂ ((R.adjunctionReductionUnitIso a b).inv.app f) =
      (R.adjunctionReductionCounitIso a b).hom.app (R.repPseudofunctor.mapAdj.map f) := by
  dsimp only [adjunctionReductionUnitIso]
  rw [← PrelaxFunctor.mapFunctor_map, Functor.fullyFaithfulCancelRight_inv_app,
    Functor.map_preimage]
  -- Normalize the composite natural isomorphism before simplifying its identity components.
  change (𝟙 _ ≫ (R.adjunctionReductionCounitIso a b).hom.app
    (R.repPseudofunctor.mapAdj.map f)) ≫ 𝟙 _ = _
  simp

/-- On left adjoints the unit is the recursive representation comparison. -/
@[simp]
theorem adjunctionReductionUnitIso_hom_app_τl
    (f : (Adj.mk (⟨a⟩ : D.HorizontalBicategory)) ⟶ Adj.mk ⟨b⟩) :
    ((R.adjunctionReductionUnitIso a b).hom.app f).τl = (R.repIso f.l.edge).hom := by
  apply (R.repPseudofunctor.mapFunctor ⟨a⟩ ⟨b⟩).map_injective
  have h := congrArg Adj.Hom₂.τl (R.map_adjunctionReductionUnitIso_hom a b f)
  -- Normalize the mapAdj and induced-hom wrappers to the underlying local functor.
  change (R.repPseudofunctor.mapFunctor ⟨a⟩ ⟨b⟩).map
    ((R.adjunctionReductionUnitIso a b).hom.app f).τl = 𝟙 _ at h
  exact h.trans (congrArg Iso.hom (R.repPseudofunctor_mapIso_repIso f.l)).symm

/-- On right adjoints the unit uses the inverse recursive representation comparison,
with the direction reversed as required for a conjugate pair. -/
@[simp]
theorem adjunctionReductionUnitIso_hom_app_τr
    (f : (Adj.mk (⟨a⟩ : D.HorizontalBicategory)) ⟶ Adj.mk ⟨b⟩) :
    ((R.adjunctionReductionUnitIso a b).hom.app f).τr = (R.repIso f.r.edge).inv := by
  apply (R.repPseudofunctor.mapFunctor ⟨b⟩ ⟨a⟩).map_injective
  have h := congrArg Adj.Hom₂.τr (R.map_adjunctionReductionUnitIso_hom a b f)
  -- Normalize the mapAdj and induced-hom wrappers to the underlying local functor.
  change (R.repPseudofunctor.mapFunctor ⟨b⟩ ⟨a⟩).map
    ((R.adjunctionReductionUnitIso a b).hom.app f).τr = 𝟙 _ at h
  exact h.trans (congrArg Iso.inv (R.repPseudofunctor_mapIso_repIso f.r)).symm

/-- On left adjoints the inverse unit uses the inverse representation comparison. -/
@[simp]
theorem adjunctionReductionUnitIso_inv_app_τl
    (f : (Adj.mk (⟨a⟩ : D.HorizontalBicategory)) ⟶ Adj.mk ⟨b⟩) :
    ((R.adjunctionReductionUnitIso a b).inv.app f).τl = (R.repIso f.l.edge).inv := by
  apply (cancel_mono (R.repIso f.l.edge).hom).1
  have h := congrArg Adj.Hom₂.τl ((R.adjunctionReductionUnitIso a b).inv_hom_id_app f)
  simp only [Adj.comp_τl, Adj.id_τl, adjunctionReductionUnitIso_hom_app_τl] at h
  exact h.trans (R.repIso f.l.edge).inv_hom_id.symm

/-- On right adjoints the inverse unit uses the forward representation comparison. -/
@[simp]
theorem adjunctionReductionUnitIso_inv_app_τr
    (f : (Adj.mk (⟨a⟩ : D.HorizontalBicategory)) ⟶ Adj.mk ⟨b⟩) :
    ((R.adjunctionReductionUnitIso a b).inv.app f).τr = (R.repIso f.r.edge).hom := by
  apply (cancel_epi (R.repIso f.r.edge).inv).1
  have h := congrArg Adj.Hom₂.τr ((R.adjunctionReductionUnitIso a b).inv_hom_id_app f)
  simp only [Adj.comp_τr, Adj.id_τr, adjunctionReductionUnitIso_hom_app_τr] at h
  exact h.trans (R.repIso f.r.edge).inv_hom_id.symm

/-- Specified path adjunctions and specified generator adjunctions have equivalent
categories of conjugate pairs. The forward functor is recursive reduction and the
inverse is singleton inclusion, with the full specified adjunction data retained.
The body is exposed so its two functors compute in the types of the unit and counit. -/
@[expose, simps functor inverse unitIso counitIso]
def adjunctionHomEquivalence :
    ((Adj.mk (⟨a⟩ : D.HorizontalBicategory)) ⟶ Adj.mk ⟨b⟩) ≌
      ((Adj.mk (⟨a⟩ : R.GeneratorBicategory)) ⟶ Adj.mk ⟨b⟩) where
  functor := R.repPseudofunctor.mapAdj.mapFunctor (Adj.mk ⟨a⟩) (Adj.mk ⟨b⟩)
  inverse := R.singletonPseudofunctor.mapAdj.mapFunctor (Adj.mk ⟨a⟩) (Adj.mk ⟨b⟩)
  unitIso := R.adjunctionReductionUnitIso a b
  counitIso := R.adjunctionReductionCounitIso a b
  functor_unitIso_comp f := by
    simp only [PrelaxFunctor.mapFunctor_map]
    rw [R.map_adjunctionReductionUnitIso_hom]
    exact (R.adjunctionReductionCounitIso a b).inv_hom_id_app _

/-- Recursive reduction of specified adjunctions is a local equivalence. -/
instance adjunctionReductionIsEquivalence :
    (R.repPseudofunctor.mapAdj.mapFunctor (Adj.mk ⟨a⟩) (Adj.mk ⟨b⟩)).IsEquivalence :=
  (R.adjunctionHomEquivalence a b).isEquivalence_functor

/-- Singleton inclusion of specified adjunctions is a local equivalence. -/
instance adjunctionSingletonIsEquivalence :
    (R.singletonPseudofunctor.mapAdj.mapFunctor (Adj.mk ⟨a⟩) (Adj.mk ⟨b⟩)).IsEquivalence :=
  (R.adjunctionHomEquivalence a b).isEquivalence_inverse

end TauCeti.StrictDoubleCategory.HorizontalRepresentation
