/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Examples.Span.Composition
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.TightTrans.Pseudo
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Tight transformations between span double functors

A natural transformation induces a tight transformation between the associated oplax span
double functors, and between their pseudo span double functors when they preserve pullbacks.
Its component at a span is the component of the original natural transformation at the apex.
This gives the hom-category action needed to transport units and counits of ordinary adjunctions
to span double categories.

`fullyFaithfulMapFunctor` proves the existing oplax action fully faithful.
`mapPseudoFunctor` packages its restriction to the full subcategory of pullback-preserving functors
as a fully faithful action on pseudo span double functors. In either case, naturality against the
identity-apex cell from a unit span to an arbitrary span forces every loose component to be its
tight component at the apex.

`mapNatTrans_whiskerLeft`, `mapNatTrans_whiskerRight`, `mapPseudoNatTrans_whiskerLeft`, and
`mapPseudoNatTrans_whiskerRight` record compatibility with left and right whiskering up to the
strict composition equalities.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of
  Categories **20** (2008), no. 18, 650–738, Examples 6.4 and 6.20.
-/

public section

universe u₁ v₁ u₂ v₂ u₃ v₃

namespace TauCeti.SpanDbl

open CategoryTheory CategoryTheory.Limits CategoryTheory.Span
open PseudoDoubleCategoryStruct

variable {C : Type u₁} [Category.{v₁} C] [HasPullbacks C]
  {D : Type u₂} [Category.{v₂} D] [HasPullbacks D]

/-- Recover a natural transformation from the tight components of a transformation between
oplax span double functors, without requiring either functor to preserve pullbacks. -/
def natTransOfMapOplax {F G : C ⥤ D} (τ : mapOplax F ⟶ mapOplax G) : F ⟶ G where
  app a := (τ.app ⟨a⟩).hom
  naturality {a b} f :=
    congrArg InducedCategory.Hom.hom (τ.naturality
      (InducedCategory.homMk (X := (⟨a⟩ : SpanDbl C)) (Y := ⟨b⟩) f))

@[simp]
theorem natTransOfMapOplax_app {F G : C ⥤ D} (τ : mapOplax F ⟶ mapOplax G) (a : C) :
    (natTransOfMapOplax τ).app a = (τ.app ⟨a⟩).hom := (rfl)

/-- The apex component of an oplax span transformation is determined by its tight component
at that apex. -/
@[simp]
theorem appLoose_hom_eq_app_apex {F G : C ⥤ D}
    (τ : mapOplax F ⟶ mapOplax G) {a b : SpanDbl C} (m : Loose a b) :
    FramedHom.hom (τ.appLoose m) = (τ.app ⟨m.apex⟩).hom := by
  -- State the apex equations explicitly so rewriting need not unfold the cell composites.
  have hu : FramedHom.hom (τ.appLoose (looseId (⟨m.apex⟩ : SpanDbl C))) ≫
        FramedHom.hom ((mapOplax G).mapUnit (⟨m.apex⟩ : SpanDbl C)) =
      FramedHom.hom ((mapOplax F).mapUnit (⟨m.apex⟩ : SpanDbl C)) ≫
        (τ.app ⟨m.apex⟩).hom :=
    congrArg FramedHom.hom (τ.mapUnit_compat (⟨m.apex⟩ : SpanDbl C))
  rw [mapOplax_mapUnit_hom, mapOplax_mapUnit_hom] at hu
  have hu' : FramedHom.hom (τ.appLoose (looseId (⟨m.apex⟩ : SpanDbl C))) =
      (τ.app ⟨m.apex⟩).hom := by
    -- Explicit identity laws avoid matching through the opaque mapped apex types.
    calc
      _ = _ ≫ 𝟙 _ := (Category.comp_id _).symm
      _ = 𝟙 _ ≫ _ := hu
      _ = _ := Category.id_comp _
  let η : Cell (looseId (⟨m.apex⟩ : SpanDbl C)) m
      (InducedCategory.homMk m.l) (InducedCategory.homMk m.r) :=
    ⟨𝟙 m.apex, rfl, rfl⟩
  have h : F.map (FramedHom.hom η) ≫ FramedHom.hom (τ.appLoose m) =
      FramedHom.hom (τ.appLoose (looseId (⟨m.apex⟩ : SpanDbl C))) ≫
        G.map (FramedHom.hom η) := congrArg FramedHom.hom (τ.naturality_cell η)
  -- The apex map of η is an identity; applying either functor leaves it an identity.
  calc
    _ = 𝟙 _ ≫ _ := (Category.id_comp _).symm
    _ = F.map (𝟙 m.apex) ≫ _ :=
      congrArg (· ≫ FramedHom.hom (τ.appLoose m)) (F.map_id m.apex).symm
    _ = _ ≫ G.map (𝟙 m.apex) := h
    _ = (τ.app ⟨m.apex⟩).hom ≫ 𝟙 _ := congrArg₂ (· ≫ ·) hu' (G.map_id m.apex)
    _ = _ := Category.comp_id _

@[simp]
theorem natTransOfMapOplax_mapNatTrans {F G : C ⥤ D} (α : F ⟶ G) :
    natTransOfMapOplax (mapNatTrans α) = α := by
  ext a
  simp only [natTransOfMapOplax_app, mapNatTrans_app_hom]

@[simp]
theorem mapNatTrans_natTransOfMapOplax {F G : C ⥤ D} (τ : mapOplax F ⟶ mapOplax G) :
    mapNatTrans (natTransOfMapOplax τ) = τ := by
  refine OplaxTightTrans.ext (fun a ↦ ?_) (fun m ↦ ?_)
  · apply InducedCategory.hom_ext
    exact mapNatTrans_app_hom (natTransOfMapOplax τ) a
  · apply cell_ext
    simp only [cell_cast_hom, appLoose_hom_eq_app_apex, mapNatTrans_app_hom,
      natTransOfMapOplax_app]

/-- Tight transformations between induced oplax span double functors correspond exactly to
natural transformations between the original functors. -/
def fullyFaithfulMapFunctor : (mapFunctor (C := C) (D := D)).FullyFaithful where
  preimage := natTransOfMapOplax
  map_preimage := mapNatTrans_natTransOfMapOplax
  preimage_map := natTransOfMapOplax_mapNatTrans

@[simp]
theorem fullyFaithfulMapFunctor_preimage {F G : C ⥤ D}
    (τ : mapFunctor.obj F ⟶ mapFunctor.obj G) :
    fullyFaithfulMapFunctor.preimage τ = natTransOfMapOplax τ := (rfl)

instance : (mapFunctor (C := C) (D := D)).Full := fullyFaithfulMapFunctor.full

instance : (mapFunctor (C := C) (D := D)).Faithful := fullyFaithfulMapFunctor.faithful

/-- A natural transformation between pullback-preserving functors induces a tight
transformation between the associated pseudo span double functors. -/
noncomputable def mapPseudoNatTrans {F G : C ⥤ D}
    [PreservesLimitsOfShape WalkingCospan F] [PreservesLimitsOfShape WalkingCospan G]
    (α : F ⟶ G) : mapPseudo F ⟶ mapPseudo G :=
  PseudoDoubleFunctor.tightTransOfOplax
    (eqToHom (mapPseudo_toOplax F) ≫ mapNatTrans α ≫ eqToHom (mapPseudo_toOplax G).symm)

@[simp]
theorem mapPseudoNatTrans_toPrelaxTightTrans {F G : C ⥤ D}
    [PreservesLimitsOfShape WalkingCospan F] [PreservesLimitsOfShape WalkingCospan G]
    (α : F ⟶ G) :
    (mapPseudoNatTrans α).toPrelaxTightTrans = (mapNatTrans α).toPrelaxTightTrans := by
  simp only [mapPseudoNatTrans, PseudoDoubleFunctor.tightTransOfOplax_toPrelaxTightTrans,
    OplaxTightTrans.comp_toPrelaxTightTrans, OplaxTightTrans.eqToHom_toPrelaxTightTrans]
  exact PrelaxTightTrans.eqToHom_comp_comp_eqToHom _ _ (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)

/-- Viewing `mapPseudoNatTrans α` as an oplax tight transformation agrees heterogeneously with
`mapNatTrans α`. -/
theorem tightTransToOplax_mapPseudoNatTrans_heq {F G : C ⥤ D}
    [PreservesLimitsOfShape WalkingCospan F] [PreservesLimitsOfShape WalkingCospan G]
    (α : F ⟶ G) :
    HEq (PseudoDoubleFunctor.tightTransToOplax (mapPseudoNatTrans α)) (mapNatTrans α) := by
  rw [mapPseudoNatTrans, PseudoDoubleFunctor.tightTransToOplax_tightTransOfOplax]
  exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

@[simp]
theorem mapPseudoNatTrans_id (F : C ⥤ D) [PreservesLimitsOfShape WalkingCospan F] :
    mapPseudoNatTrans (𝟙 F) = 𝟙 (mapPseudo F) := by
  apply LaxTightTrans.ext_toPrelax
  simp only [mapPseudoNatTrans_toPrelaxTightTrans, mapNatTrans_id,
    OplaxTightTrans.id_toPrelaxTightTrans, PseudoDoubleFunctor.id_toPrelaxTightTrans]
  -- ofOplax retains the underlying prelax functor, so these are its identical identity maps.
  rfl

@[simp]
theorem mapPseudoNatTrans_comp {F G H : C ⥤ D}
    [PreservesLimitsOfShape WalkingCospan F] [PreservesLimitsOfShape WalkingCospan G]
    [PreservesLimitsOfShape WalkingCospan H] (α : F ⟶ G) (β : G ⟶ H) :
    mapPseudoNatTrans (α ≫ β) = mapPseudoNatTrans α ≫ mapPseudoNatTrans β := by
  apply LaxTightTrans.ext_toPrelax
  simp only [PseudoDoubleFunctor.comp_toPrelaxTightTrans,
    mapPseudoNatTrans_toPrelaxTightTrans, mapNatTrans_comp,
    OplaxTightTrans.comp_toPrelaxTightTrans]
  -- Both composites use the same prelax components; ofOplax changes only comparison cells.
  rfl

/-- The apex component of a pseudo span transformation is determined by its tight component
at that apex. -/
@[simp]
theorem appLoose_hom_eq_app_apex_pseudo {F G : C ⥤ D}
    [PreservesLimitsOfShape WalkingCospan F] [PreservesLimitsOfShape WalkingCospan G]
    (τ : mapPseudo F ⟶ mapPseudo G) {a b : SpanDbl C} (m : Loose a b) :
    FramedHom.hom (τ.appLoose m) = (τ.app ⟨m.apex⟩).hom := by
  let σ : mapOplax F ⟶ mapOplax G :=
    eqToHom (mapPseudo_toOplax F).symm ≫ PseudoDoubleFunctor.tightTransToOplax τ ≫
      eqToHom (mapPseudo_toOplax G)
  have hσ : σ.toPrelaxTightTrans = τ.toPrelaxTightTrans := by
    simp only [σ, OplaxTightTrans.comp_toPrelaxTightTrans,
      OplaxTightTrans.eqToHom_toPrelaxTightTrans,
      PseudoDoubleFunctor.tightTransToOplax_toPrelaxTightTrans]
    exact PrelaxTightTrans.eqToHom_comp_comp_eqToHom _ _ (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)
  have h := appLoose_hom_eq_app_apex σ m
  -- Both conversion functors retain the prelax components; hσ removes the endpoint casts.
  change FramedHom.hom (σ.toPrelaxTightTrans.appLoose m) =
    (σ.toPrelaxTightTrans.app ⟨m.apex⟩).hom at h
  rw [hσ] at h
  exact h

/-- The hom-category action of spans on pullback-preserving functors and natural
transformations. -/
-- Exposed so its object map computes in the dependent morphism formula.
@[expose]
noncomputable def mapPseudoFunctor :
    ObjectProperty.FullSubcategory (fun F : C ⥤ D ↦ PreservesLimitsOfShape WalkingCospan F) ⥤
      PseudoDoubleFunctor (SpanDbl C) (SpanDbl D) where
  obj F := letI := F.property; mapPseudo F.obj
  map {F G} α := letI := F.property; letI := G.property; mapPseudoNatTrans α.hom
  map_id F := by
    let := F.property
    exact mapPseudoNatTrans_id F.obj
  map_comp {F G H} α β := by
    let := F.property
    let := G.property
    let := H.property
    exact mapPseudoNatTrans_comp α.hom β.hom

@[simp]
theorem mapPseudoFunctor_obj
    (F : ObjectProperty.FullSubcategory
      (fun F : C ⥤ D ↦ PreservesLimitsOfShape WalkingCospan F)) :
    mapPseudoFunctor.obj F = @mapPseudo C _ _ D _ _ F.obj F.property := (rfl)

@[simp]
theorem mapPseudoFunctor_map
    {F G : ObjectProperty.FullSubcategory
      (fun F : C ⥤ D ↦ PreservesLimitsOfShape WalkingCospan F)}
    (α : F ⟶ G) :
    mapPseudoFunctor.map α = @mapPseudoNatTrans C _ _ D _ _ F.obj G.obj F.property G.property
      α.hom := (rfl)

/-- Tight transformations between induced pseudo span double functors correspond exactly to
natural transformations between the original pullback-preserving functors. -/
noncomputable def fullyFaithfulMapPseudoFunctor :
    (mapPseudoFunctor (C := C) (D := D)).FullyFaithful := by
  let e : mapPseudoFunctor ⋙ PseudoDoubleFunctor.toOplaxFunctor (SpanDbl C) (SpanDbl D) ≅
      ObjectProperty.ι _ ⋙ mapFunctor :=
    NatIso.ofComponents (fun F ↦ by
      let := F.property
      exact eqToIso (mapPseudo_toOplax F.obj)) (by
        intro F G α
        let := F.property
        let := G.property
        -- Expose the composite functors' object maps so the endpoint casts have explicit types.
        change PseudoDoubleFunctor.tightTransToOplax (mapPseudoNatTrans α.hom) ≫
            eqToHom (mapPseudo_toOplax G.obj) =
          eqToHom (mapPseudo_toOplax F.obj) ≫ mapNatTrans α.hom
        simp [mapPseudoNatTrans, Category.assoc])
  exact Functor.FullyFaithful.ofCompFaithful
    (((ObjectProperty.fullyFaithfulι _).comp fullyFaithfulMapFunctor).ofIso e.symm)

@[simp]
theorem fullyFaithfulMapPseudoFunctor_preimage_hom_app
    {F G : ObjectProperty.FullSubcategory
      (fun F : C ⥤ D ↦ PreservesLimitsOfShape WalkingCospan F)}
    (τ : mapPseudoFunctor.obj F ⟶ mapPseudoFunctor.obj G) (a : C) :
    (fullyFaithfulMapPseudoFunctor.preimage τ).hom.app a = (τ.app ⟨a⟩).hom := by
  have h := congrArg (fun t : mapPseudoFunctor.obj F ⟶ mapPseudoFunctor.obj G ↦
    (t.app ⟨a⟩).hom) (fullyFaithfulMapPseudoFunctor.map_preimage τ)
  simp only [mapPseudoFunctor_map, mapPseudoNatTrans_toPrelaxTightTrans,
    mapNatTrans_app_hom] at h
  exact h

instance : (mapPseudoFunctor (C := C) (D := D)).Full :=
  fullyFaithfulMapPseudoFunctor.full

instance : (mapPseudoFunctor (C := C) (D := D)).Faithful :=
  fullyFaithfulMapPseudoFunctor.faithful

/-- The tight component of an equality tight transformation between prelax span double functors
has the induced equality morphism as its underlying arrow. -/
theorem prelax_eqToHom_app_hom {F G : PrelaxDoubleFunctor (SpanDbl C) (SpanDbl D)}
    (h : F = G) (a : SpanDbl C) :
    ((eqToHom h).app a).hom = eqToHom (congrArg (fun K ↦ (K.obj a).of) h) := by
  subst h; rfl

/-- The loose component of an equality tight transformation between prelax span double functors
has the induced equality morphism on span apices as its underlying arrow. -/
theorem prelax_eqToHom_appLoose_hom {F G : PrelaxDoubleFunctor (SpanDbl C) (SpanDbl D)}
    (h : F = G) {a b : SpanDbl C} (m : Loose a b) :
    FramedHom.hom ((eqToHom h).appLoose m) =
      eqToHom (congrArg (fun K ↦ (K.mapLoose m).apex) h) := by
  subst h; rfl

section Whiskering

variable {E : Type u₃} [Category.{v₃} E] [HasPullbacks E]

/-- Left whiskering of natural transformations corresponds to left whiskering of oplax span tight
transformations up to the strict composition equality `mapOplax_comp`. -/
@[simp]
theorem mapNatTrans_whiskerLeft (F : C ⥤ D) {G H : D ⥤ E} (α : G ⟶ H) :
    mapNatTrans (Functor.whiskerLeft F α) =
      eqToHom (mapOplax_comp F G) ≫
        OplaxTightTrans.whiskerLeft (mapOplax F) (mapNatTrans α) ≫
        eqToHom (mapOplax_comp F H).symm := by
  apply OplaxTightTrans.ext_toPrelax
  simp only [OplaxTightTrans.comp_toPrelaxTightTrans,
    OplaxTightTrans.eqToHom_toPrelaxTightTrans,
    OplaxTightTrans.whiskerLeft_toPrelaxTightTrans]
  have happ (a : SpanDbl C) :
      (PrelaxTightTrans.whiskerLeft (mapOplax F).toPrelaxDoubleFunctor
          (mapNatTrans α).toPrelaxTightTrans).app a =
        (mapNatTrans (Functor.whiskerLeft F α)).toPrelaxTightTrans.app a := by
    apply InducedCategory.hom_ext
    dsimp only [mapOplax, mapPrelax, PrelaxTightTrans.whiskerLeft, PrelaxDoubleFunctor.comp]
    simp only [mapNatTrans_app_hom, Functor.whiskerLeft_app]
  refine (PrelaxTightTrans.eqToHom_comp_comp_eqToHom
    (congrArg OplaxDoubleFunctor.toPrelaxDoubleFunctor (mapOplax_comp F G))
    (congrArg OplaxDoubleFunctor.toPrelaxDoubleFunctor (mapOplax_comp F H).symm)
    (fun a ↦ heq_of_eq (happ a)) ?_).symm
  intro a b m
  refine cell_heq_of_hom_eq rfl rfl (happ a) (happ b) (heq_of_eq ?_)
  dsimp only [mapOplax, mapPrelax, PrelaxTightTrans.whiskerLeft, PrelaxDoubleFunctor.comp]
  simp only [mapNatTrans_appLoose_hom, Functor.whiskerLeft_app]
  rfl

/-- Right whiskering of natural transformations corresponds to right whiskering of oplax span tight
transformations up to the strict composition equality `mapOplax_comp`. -/
@[simp]
theorem mapNatTrans_whiskerRight {F G : C ⥤ D} (α : F ⟶ G) (H : D ⥤ E) :
    mapNatTrans (Functor.whiskerRight α H) =
      eqToHom (mapOplax_comp F H) ≫
        OplaxTightTrans.whiskerRight (mapNatTrans α) (mapOplax H) ≫
        eqToHom (mapOplax_comp G H).symm := by
  apply OplaxTightTrans.ext_toPrelax
  simp only [OplaxTightTrans.comp_toPrelaxTightTrans,
    OplaxTightTrans.eqToHom_toPrelaxTightTrans,
    OplaxTightTrans.whiskerRight_toPrelaxTightTrans]
  have happ (a : SpanDbl C) :
      (PrelaxTightTrans.whiskerRight (mapNatTrans α).toPrelaxTightTrans
          (mapOplax H).toPrelaxDoubleFunctor).app a =
        (mapNatTrans (Functor.whiskerRight α H)).toPrelaxTightTrans.app a := by
    apply InducedCategory.hom_ext
    dsimp only [mapOplax, mapPrelax, PrelaxTightTrans.whiskerRight, PrelaxDoubleFunctor.comp]
    simp only [mapNatTrans_app_hom, Functor.whiskerRight_app]
    rfl
  refine (PrelaxTightTrans.eqToHom_comp_comp_eqToHom
    (congrArg OplaxDoubleFunctor.toPrelaxDoubleFunctor (mapOplax_comp F H))
    (congrArg OplaxDoubleFunctor.toPrelaxDoubleFunctor (mapOplax_comp G H).symm)
    (fun a ↦ heq_of_eq (happ a)) ?_).symm
  intro a b m
  refine cell_heq_of_hom_eq rfl rfl (happ a) (happ b) (heq_of_eq ?_)
  dsimp only [mapOplax, mapPrelax, PrelaxTightTrans.whiskerRight, PrelaxDoubleFunctor.comp]
  simp only [FramedHom.map_hom, mapNatTrans_appLoose_hom, Functor.whiskerRight_app]
  rfl

/-- Left whiskering of natural transformations between pullback-preserving functors corresponds
to left whiskering of pseudo span tight transformations. -/
@[simp]
theorem mapPseudoNatTrans_whiskerLeft (F : C ⥤ D) {G H : D ⥤ E} (α : G ⟶ H)
    [PreservesLimitsOfShape WalkingCospan F] [PreservesLimitsOfShape WalkingCospan G]
    [PreservesLimitsOfShape WalkingCospan H] :
    mapPseudoNatTrans (Functor.whiskerLeft F α) =
      eqToHom (mapPseudo_comp F G) ≫
        PseudoDoubleFunctor.whiskerLeft (mapPseudo F) (mapPseudoNatTrans α) ≫
        eqToHom (mapPseudo_comp F H).symm := by
  apply LaxTightTrans.ext_toPrelax
  have h := congrArg OplaxTightTrans.toPrelaxTightTrans (mapNatTrans_whiskerLeft F α)
  simp only [OplaxTightTrans.comp_toPrelaxTightTrans, OplaxTightTrans.eqToHom_toPrelaxTightTrans,
    OplaxTightTrans.whiskerLeft_toPrelaxTightTrans] at h
  simp only [PseudoDoubleFunctor.comp_toPrelaxTightTrans,
    PseudoDoubleFunctor.eqToHom_toPrelaxTightTrans,
    PseudoDoubleFunctor.whiskerLeft_toPrelaxTightTrans,
    mapPseudoNatTrans_toPrelaxTightTrans]
  refine h.trans (eq_of_heq ?_)
  exact ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).trans
    ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).symm

/-- Right whiskering of natural transformations between pullback-preserving functors corresponds
to right whiskering of pseudo span tight transformations. -/
@[simp]
theorem mapPseudoNatTrans_whiskerRight {F G : C ⥤ D} (α : F ⟶ G) (H : D ⥤ E)
    [PreservesLimitsOfShape WalkingCospan F] [PreservesLimitsOfShape WalkingCospan G]
    [PreservesLimitsOfShape WalkingCospan H] :
    mapPseudoNatTrans (Functor.whiskerRight α H) =
      eqToHom (mapPseudo_comp F H) ≫
        PseudoDoubleFunctor.whiskerRight (mapPseudoNatTrans α) (mapPseudo H) ≫
        eqToHom (mapPseudo_comp G H).symm := by
  apply LaxTightTrans.ext_toPrelax
  have h := congrArg OplaxTightTrans.toPrelaxTightTrans (mapNatTrans_whiskerRight α H)
  simp only [OplaxTightTrans.comp_toPrelaxTightTrans, OplaxTightTrans.eqToHom_toPrelaxTightTrans,
    OplaxTightTrans.whiskerRight_toPrelaxTightTrans] at h
  simp only [PseudoDoubleFunctor.comp_toPrelaxTightTrans,
    PseudoDoubleFunctor.eqToHom_toPrelaxTightTrans,
    PseudoDoubleFunctor.whiskerRight_toPrelaxTightTrans,
    mapPseudoNatTrans_toPrelaxTightTrans]
  refine h.trans (eq_of_heq ?_)
  exact ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).trans
    ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).symm

end Whiskering

end TauCeti.SpanDbl
