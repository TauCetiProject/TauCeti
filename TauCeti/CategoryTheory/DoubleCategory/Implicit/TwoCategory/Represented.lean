/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Implicit.TwoCategory
public import TauCeti.CategoryTheory.DoubleCategory.Implicit.RepresentedFunctor.Bicategory
public import TauCeti.CategoryTheory.DoubleCategory.Representation.Adjunction

/-!
# Represented implicit 2-functors and isomorphisms

An implicit 2-category has empty vertical generating quiver, so a one-directional
representation consists purely of a horizontal representation: chosen identity and binary
composite generators together with invertible horizontal globular comparison cells. No
vertical representation or vertical identity generator is assumed.

An `ImplicitTwoFunctor` preserves chosen representations when it preserves the chosen
identity and binary composite generators together with their nullary and binary comparison
isomorphisms in the horizontal path 2-categories. This condition is equivalent to the
underlying empty-vertical double functor satisfying `PreservesHorizontalRepresentation`.
Consequently, a represented implicit 2-functor preserves recursive path representations,
induces a strict 2-functor on the represented generator bicategories, and intertwines
the singleton-to-generator adjunction transfer.

`RepresentedImplicitTwoIso` packages two-sided strict inverses of represented implicit
2-functors; strictness of the generator bicategories transfers across it.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Definitions 2.1, 2.3, 3.1–3.3 and Proposition 2.7.
-/

public section

universe s₁ s₂ s₃ s₄ u₁ u₂ u₃ u₄ h₁ h₂ h₃ h₄

namespace TauCeti

open CategoryTheory StrictDoubleCategory DoubleCategoryStruct
open scoped Bicategory

variable {O₁ : Type u₁} {H₁ : Quiver.{h₁} O₁}
  {O₂ : Type u₂} {H₂ : Quiver.{h₂} O₂}
  {O₃ : Type u₃} {H₃ : Quiver.{h₃} O₃}
  {D₁ : ImplicitTwoCategory.{s₁} O₁ H₁}
  {D₂ : ImplicitTwoCategory.{s₂} O₂ H₂}
  {D₃ : ImplicitTwoCategory.{s₃} O₃ H₃}

namespace ImplicitTwoFunctor

/-- Preservation of one-directional horizontal representations by an implicit 2-functor,
expressed directly in the horizontal path 2-categories without assuming vertical
representations. -/
structure PreservesRepresentation (F : ImplicitTwoFunctor D₁ D₂)
    (R₁ : D₁.HorizontalRepresentation) (R₂ : D₂.HorizontalRepresentation) : Prop where
  /-- Preserve the chosen identity generator. -/
  map_unit (a : O₁) : F.generator (R₁.unit a) = R₂.unit (F.obj ⟨a⟩).obj
  /-- Preserve the chosen binary composite of generators. -/
  map_mul {a b c : O₁} (f : @Quiver.Hom O₁ H₁ a b) (g : @Quiver.Hom O₁ H₁ b c) :
    F.generator (R₁.mul f g) = R₂.mul (F.generator f) (F.generator g)
  /-- Preserve the nullary comparison isomorphism. -/
  map_unitIso_hom (a : O₁) :
    F.map₂ (R₁.unitIso a).hom =
      eqToHom (F.map_id ⟨a⟩) ≫
        (R₂.unitIso (F.obj ⟨a⟩).obj).hom ≫
          eqToHom (HorizontalGlobular.ext
            ((F.map_singleton (R₁.unit a)).trans
              (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (map_unit a))).symm)
  /-- Preserve the binary comparison isomorphism. -/
  map_mulIso_hom {a b c : O₁} (f : @Quiver.Hom O₁ H₁ a b) (g : @Quiver.Hom O₁ H₁ b c) :
    F.map₂ (R₁.mulIso f g).hom =
      eqToHom ((F.map_comp
          (⟨@Quiver.Hom.toPath O₁ H₁ a b f⟩ : (⟨a⟩ : D₁.HorizontalBicategory) ⟶ ⟨b⟩)
          (⟨@Quiver.Hom.toPath O₁ H₁ b c g⟩ : (⟨b⟩ : D₁.HorizontalBicategory) ⟶ ⟨c⟩)).trans
        (congrArg₂ (· ≫ ·) (HorizontalGlobular.ext (F.map_singleton f))
          (HorizontalGlobular.ext (F.map_singleton g)))) ≫
        (R₂.mulIso (F.generator f) (F.generator g)).hom ≫
          eqToHom (HorizontalGlobular.ext
            ((F.map_singleton (R₁.mul f g)).trans
              (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (map_mul f g))).symm)

namespace PreservesRepresentation

variable {F : ImplicitTwoFunctor D₁ D₂}
  {R₁ : D₁.HorizontalRepresentation} {R₂ : D₂.HorizontalRepresentation}

/-- Bridge one-directional 2-functor representation preservation to horizontal
representation preservation of the associated empty-vertical double functor. -/
theorem toDoubleFunctor (hF : F.PreservesRepresentation R₁ R₂) :
    F.toDoubleFunctor.PreservesHorizontalRepresentation R₁ R₂ where
  map_unit := hF.map_unit
  map_mul := hF.map_mul
  map_unitIso_hom a := by
    have h : (F.map₂ (R₁.unitIso a).hom).cell =
        (R₂.unitIso (F.obj ⟨a⟩).obj).hom.cell.cast
          (congrArg HorizontalGlobular.edge (F.map_id ⟨a⟩)).symm
          ((F.map_singleton (R₁.unit a)).trans
            (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (hF.map_unit a))).symm rfl rfl :=
      (congrArg HorizontalGlobular.Hom.cell (hF.map_unitIso_hom a)).trans
        (HorizontalGlobular.eqToHom_comp_eqToHom_cell _ _ _)
    dsimp only [toDoubleFunctor_obj]
    rw [eq_comm, Cell.cast_eq_iff_heq] at h ⊢
    exact h.trans (heq_of_eq (toDoubleFunctor_map F _).symm)
  map_mulIso_hom f g := by
    have h := (congrArg HorizontalGlobular.Hom.cell (hF.map_mulIso_hom f g)).trans
      (HorizontalGlobular.eqToHom_comp_eqToHom_cell _ _ _)
    have h' : (F.map₂ (R₁.mulIso f g).hom).cell ≍
        (R₂.mulIso (F.generator f) (F.generator g)).hom.cell :=
      (heq_of_eq h).trans (Cell.cast_heq ..)
    rw [eq_comm, Cell.cast_eq_iff_heq]
    exact h'.symm.trans (heq_of_eq (toDoubleFunctor_map F _).symm)

/-- Recover one-directional 2-functor representation preservation from horizontal
representation preservation of the associated empty-vertical double functor. -/
theorem ofDoubleFunctor (hF : F.toDoubleFunctor.PreservesHorizontalRepresentation R₁ R₂) :
    F.PreservesRepresentation R₁ R₂ where
  map_unit := hF.map_unit
  map_mul := hF.map_mul
  map_unitIso_hom a := by
    apply HorizontalGlobular.hom_ext
    refine .trans ?_ (HorizontalGlobular.eqToHom_comp_eqToHom_cell _ _ _).symm
    rw [eq_comm, Cell.cast_eq_iff_heq]
    have h := hF.map_unitIso_hom a
    dsimp only [toDoubleFunctor_obj] at h
    rw [eq_comm, Cell.cast_eq_iff_heq] at h
    exact h.trans (heq_of_eq (toDoubleFunctor_map F _))
  map_mulIso_hom f g := by
    apply HorizontalGlobular.hom_ext
    refine .trans ?_ (HorizontalGlobular.eqToHom_comp_eqToHom_cell _ _ _).symm
    rw [eq_comm, Cell.cast_eq_iff_heq]
    have h := hF.map_mulIso_hom f g
    rw [eq_comm, Cell.cast_eq_iff_heq] at h
    exact h.trans (heq_of_eq (toDoubleFunctor_map F _))

/-- Preservation of one-directional representations is equivalent to horizontal
representation preservation of the associated double functor. -/
theorem _root_.TauCeti.ImplicitTwoFunctor.preservesRepresentation_iff_toDoubleFunctor
    (F : ImplicitTwoFunctor D₁ D₂)
    (R₁ : D₁.HorizontalRepresentation) (R₂ : D₂.HorizontalRepresentation) :
    F.PreservesRepresentation R₁ R₂ ↔
      F.toDoubleFunctor.PreservesHorizontalRepresentation R₁ R₂ :=
  ⟨toDoubleFunctor, ofDoubleFunctor⟩

/-- For an implicit double functor between empty-vertical presentations, forgetting the
double structure preserves representations iff the original double functor does. -/
theorem _root_.TauCeti.ImplicitTwoFunctor.ofDoubleFunctor_preservesRepresentation_iff
    (F : ImplicitDoubleFunctor D₁ D₂)
    (R₁ : D₁.HorizontalRepresentation) (R₂ : D₂.HorizontalRepresentation) :
    (ImplicitTwoFunctor.ofDoubleFunctor F).PreservesRepresentation R₁ R₂ ↔
      F.PreservesHorizontalRepresentation R₁ R₂ := by
  rw [preservesRepresentation_iff_toDoubleFunctor,
    ImplicitTwoFunctor.ofDoubleFunctor_toDoubleFunctor]

variable (hF : F.PreservesRepresentation R₁ R₂)

include hF in
/-- The generator representing a mapped path is the image of its representing generator. -/
theorem map_rep {a b : O₁} (p : @Quiver.Path O₁ H₁ a b) :
    F.generator (R₁.rep p) = R₂.rep (F.map ⟨p⟩).edge :=
  hF.toDoubleFunctor.map_rep p

include hF in
/-- Preservation of the forward comparison cell of an arbitrary path. -/
theorem map_repIso_hom {a b : O₁} (p : @Quiver.Path O₁ H₁ a b) :
    F.map₂ (R₁.repIso p).hom =
      (R₂.repIso (F.map ⟨p⟩).edge).hom ≫
        eqToHom (HorizontalGlobular.ext
          ((F.map_singleton (R₁.rep p)).trans
            (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (hF.map_rep p))).symm) := by
  apply HorizontalGlobular.hom_ext
  apply eq_of_heq
  have h := hF.toDoubleFunctor.map_repIso_hom p
  rw [eq_comm, Cell.cast_eq_iff_heq] at h
  have hc : ((R₂.repIso (F.map ⟨p⟩).edge).hom ≫ eqToHom (HorizontalGlobular.ext
      ((F.map_singleton (R₁.rep p)).trans
        (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (hF.map_rep p))).symm)).cell ≍
      (R₂.repIso (F.map ⟨p⟩).edge).hom.cell :=
    (heq_of_eq (HorizontalGlobular.comp_eqToHom_cell _ _)).trans (Cell.cast_heq ..)
  exact (heq_of_eq (toDoubleFunctor_map F _).symm).trans (h.symm.trans hc.symm)

include hF in
/-- Preserving chosen comparisons implies preserving the recursively constructed comparison
of every path. -/
theorem map_repIso {a b : O₁} (p : @Quiver.Path O₁ H₁ a b) :
    (F.mapFunctor ⟨a⟩ ⟨b⟩).mapIso (R₁.repIso p) =
      R₂.repIso (F.map ⟨p⟩).edge ≪≫
        eqToIso (HorizontalGlobular.ext
          ((F.map_singleton (R₁.rep p)).trans
            (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (hF.map_rep p))).symm) :=
  Iso.ext (hF.map_repIso_hom p)

include hF in
/-- Preservation of the inverse comparison cell of an arbitrary path. -/
theorem map_repIso_inv {a b : O₁} (p : @Quiver.Path O₁ H₁ a b) :
    F.map₂ (R₁.repIso p).inv =
      eqToHom (HorizontalGlobular.ext
          ((F.map_singleton (R₁.rep p)).trans
            (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (hF.map_rep p)))) ≫
        (R₂.repIso (F.map ⟨p⟩).edge).inv :=
  congrArg Iso.inv (hF.map_repIso p)

include hF in
/-- Preservation of the inverse nullary comparison isomorphism. -/
theorem map_unitIso_inv (a : O₁) :
    F.map₂ (R₁.unitIso a).inv =
      eqToHom (HorizontalGlobular.ext
          ((F.map_singleton (R₁.unit a)).trans
            (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (hF.map_unit a)))) ≫
        (R₂.unitIso (F.obj ⟨a⟩).obj).inv ≫ eqToHom (F.map_id ⟨a⟩).symm :=
  F.toStrictPseudofunctor.toPrelaxFunctor.map₂_inv_eq_of_hom (R₁.unitIso a)
    (R₂.unitIso (F.obj ⟨a⟩).obj) _ _ (hF.map_unitIso_hom a)

include hF in
/-- Preservation of the inverse binary comparison isomorphism. -/
theorem map_mulIso_inv {a b c : O₁} (f : @Quiver.Hom O₁ H₁ a b) (g : @Quiver.Hom O₁ H₁ b c) :
    F.map₂ (R₁.mulIso f g).inv =
      eqToHom (HorizontalGlobular.ext
          ((F.map_singleton (R₁.mul f g)).trans
            (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (hF.map_mul f g)))) ≫
        (R₂.mulIso (F.generator f) (F.generator g)).inv ≫
          eqToHom ((F.map_comp
              (⟨@Quiver.Hom.toPath O₁ H₁ a b f⟩ : (⟨a⟩ : D₁.HorizontalBicategory) ⟶ ⟨b⟩)
              (⟨@Quiver.Hom.toPath O₁ H₁ b c g⟩ : (⟨b⟩ : D₁.HorizontalBicategory) ⟶ ⟨c⟩)).trans
            (congrArg₂ (· ≫ ·) (HorizontalGlobular.ext (F.map_singleton f))
              (HorizontalGlobular.ext (F.map_singleton g)))).symm :=
  F.toStrictPseudofunctor.toPrelaxFunctor.map₂_inv_eq_of_hom (R₁.mulIso f g)
    (R₂.mulIso (F.generator f) (F.generator g)) _ _ (hF.map_mulIso_hom f g)

/-- The identity implicit 2-functor preserves every representation. -/
protected theorem id (R : D₁.HorizontalRepresentation) :
    (ImplicitTwoFunctor.id D₁).PreservesRepresentation R R :=
  ofDoubleFunctor (by
    rw [ImplicitTwoFunctor.id_toDoubleFunctor]
    exact ImplicitDoubleFunctor.PreservesHorizontalRepresentation.id R)

include hF in
/-- Preservation of representations is closed under composition of implicit 2-functors. -/
protected theorem comp {G : ImplicitTwoFunctor D₂ D₃} {R₃ : D₃.HorizontalRepresentation}
    (hG : G.PreservesRepresentation R₂ R₃) :
    (F.comp G).PreservesRepresentation R₁ R₃ :=
  ofDoubleFunctor (by
    rw [ImplicitTwoFunctor.comp_toDoubleFunctor]
    exact hF.toDoubleFunctor.comp hG.toDoubleFunctor)

/-- A representation-preserving implicit 2-functor induces a strict 2-functor on the
bicategories of generating arrows. -/
abbrev generatorPseudofunctor :
    StrictPseudofunctor R₁.GeneratorBicategory R₂.GeneratorBicategory :=
  hF.toDoubleFunctor.generatorPseudofunctor

theorem generatorPseudofunctor_obj (a : R₁.GeneratorBicategory) :
    (hF.generatorPseudofunctor.obj a).obj = (F.obj ⟨a.obj⟩).obj := (rfl)

theorem generatorPseudofunctor_map {a b : R₁.GeneratorBicategory} (f : a ⟶ b) :
    hF.generatorPseudofunctor.map f = F.generator f := (rfl)

theorem generatorPseudofunctor_map₂ {a b : R₁.GeneratorBicategory} {f g : a ⟶ b} (α : f ⟶ g) :
    (hF.generatorPseudofunctor.map₂ α).hom =
      eqToHom (HorizontalGlobular.ext (F.map_singleton f)).symm ≫
        F.map₂ α.hom ≫
          eqToHom (HorizontalGlobular.ext (F.map_singleton g)) := by
  apply HorizontalGlobular.hom_ext
  exact (ImplicitDoubleFunctor.PreservesHorizontalRepresentation.generatorPseudofunctor_map₂_cell
    hF.toDoubleFunctor α).trans (HorizontalGlobular.eqToHom_comp_eqToHom_cell _ _ _).symm

@[simp]
theorem id_generatorPseudofunctor (R : D₁.HorizontalRepresentation) :
    (PreservesRepresentation.id R).generatorPseudofunctor =
      StrictPseudofunctor.id R.GeneratorBicategory := by
  apply StrictPseudofunctor.hext
  · intro a; rfl
  · intro a b f; rfl
  · intro a b f g α; rfl

theorem comp_generatorPseudofunctor {G : ImplicitTwoFunctor D₂ D₃}
    {R₃ : D₃.HorizontalRepresentation} (hG : G.PreservesRepresentation R₂ R₃) :
    (hF.comp hG).generatorPseudofunctor =
      hF.generatorPseudofunctor.comp hG.generatorPseudofunctor := by
  apply StrictPseudofunctor.hext
  · intro a; rfl
  · intro a b f; rfl
  · intro a b f g α
    dsimp only [generatorPseudofunctor]
    have hcomp := (hF.toDoubleFunctor.comp_generatorPseudofunctor hG.toDoubleFunctor)
    have h₂ := congr_arg_heq (fun K : StrictPseudofunctor R₁.GeneratorBicategory
        R₃.GeneratorBicategory ↦ K.map₂ α) hcomp
    refine HEq.trans ?_ h₂
    -- Both sides apply `(F.comp G).toDoubleFunctor`, which differs from `F.toDoubleFunctor.comp`
    -- only by `ImplicitTwoFunctor.comp_toDoubleFunctor`.
    exact congr_arg_heq
      (fun H : ImplicitDoubleFunctor D₁ D₃ ↦
        (H.horizontalGeneratorFunctor a.obj b.obj).map α)
      (ImplicitTwoFunctor.comp_toDoubleFunctor F G)

include hF in
private theorem mapAdjunction_unit_heq
    {a b : R₁.GeneratorBicategory} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) :
    (F.toStrictPseudofunctor.mapAdjunction (R₁.singletonAdjunctionEquiv.symm adj)).unit ≍
      (R₂.singletonAdjunctionEquiv.symm (hF.generatorPseudofunctor.mapAdjunction adj)).unit := by
  rw [StrictPseudofunctor.mapAdjunction_unit', R₁.singletonAdjunctionEquiv_symm_unit adj,
    R₂.singletonAdjunctionEquiv_symm_unit (hF.generatorPseudofunctor.mapAdjunction adj)]
  refine (eqToHom_comp_heq_iff ..).mpr ((comp_eqToHom_heq_iff ..).mpr ?_)
  have hmap : F.map₂ (a := ⟨a.obj⟩) (b := ⟨a.obj⟩)
      ((R₁.unitIso a.obj).hom ≫ adj.unit.hom ≫ (R₁.mulIso f g).inv) =
      F.map₂ (a := ⟨a.obj⟩) (b := ⟨a.obj⟩) (R₁.unitIso a.obj).hom ≫
        F.map₂ (a := ⟨a.obj⟩) (b := ⟨a.obj⟩) adj.unit.hom ≫
          F.map₂ (a := ⟨a.obj⟩) (b := ⟨a.obj⟩) (R₁.mulIso f g).inv :=
    (F.map₂_comp _ _).trans (congrArg _ (F.map₂_comp _ _))
  refine (heq_of_eq hmap).trans ?_
  rw [StrictPseudofunctor.mapAdjunction_unit', InducedCategory.comp_hom,
    InducedCategory.comp_hom,
    ← BicategoryInductionData.inclusion_map₂ R₂.inductionData (eqToHom _),
    PrelaxFunctor.map₂_eqToHom,
    ← BicategoryInductionData.inclusion_map₂ R₂.inductionData (eqToHom _),
    PrelaxFunctor.map₂_eqToHom]
  have h1 : F.map₂ (a := ⟨a.obj⟩) (b := ⟨a.obj⟩) (R₁.unitIso a.obj).hom ≍
      (R₂.unitIso (hF.generatorPseudofunctor.obj a).obj).hom :=
    (conj_eqToHom_iff_heq' ..).mp (hF.map_unitIso_hom a.obj)
  have h2 : F.map₂ (a := ⟨a.obj⟩) (b := ⟨a.obj⟩) adj.unit.hom ≍
      (hF.generatorPseudofunctor.map₂ adj.unit).hom :=
    ((conj_eqToHom_iff_heq' ..).mp (hF.generatorPseudofunctor_map₂ adj.unit)).symm
  have h3 : F.map₂ (a := ⟨a.obj⟩) (b := ⟨a.obj⟩) (R₁.mulIso f g).inv ≍
      (R₂.mulIso (hF.generatorPseudofunctor.map f)
        (hF.generatorPseudofunctor.map g)).inv :=
    (conj_eqToHom_iff_heq' ..).mp (hF.map_mulIso_inv f g)
  have hunit : (F.map ⟨@Quiver.Hom.toPath O₁ H₁ _ _ (R₁.unit a.obj)⟩ :
        (F.obj ⟨a.obj⟩) ⟶ F.obj ⟨a.obj⟩) =
      ⟨@Quiver.Hom.toPath O₂ H₂ _ _ (R₂.unit (F.obj ⟨a.obj⟩).obj)⟩ :=
    HorizontalGlobular.ext ((F.map_singleton (R₁.unit a.obj)).trans
      (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (hF.map_unit a.obj)))
  have hmul : (F.map ⟨@Quiver.Hom.toPath O₁ H₁ _ _ (R₁.mul f g)⟩ :
        (F.obj ⟨a.obj⟩) ⟶ F.obj ⟨a.obj⟩) =
      ⟨@Quiver.Hom.toPath O₂ H₂ _ _ (R₂.mul (F.generator f) (F.generator g))⟩ :=
    HorizontalGlobular.ext ((F.map_singleton (R₁.mul f g)).trans
      (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (hF.map_mul f g)))
  have hcomp : F.map (R₁.singletonPseudofunctor.map f ≫ R₁.singletonPseudofunctor.map g) =
      R₂.singletonPseudofunctor.map (hF.generatorPseudofunctor.map f) ≫
        R₂.singletonPseudofunctor.map (hF.generatorPseudofunctor.map g) :=
    (F.map_comp _ _).trans (congrArg₂ (· ≫ ·) (HorizontalGlobular.ext (F.map_singleton f))
      (HorizontalGlobular.ext (F.map_singleton g)))
  refine heq_comp (F.map_id ⟨a.obj⟩) hunit hcomp h1
    (heq_comp hunit hmul hcomp ?_ h3)
  exact (heq_eqToHom_comp_iff ..).mpr ((heq_comp_eqToHom_iff ..).mpr h2)

include hF in
private theorem mapAdjunction_counit_heq
    {a b : R₁.GeneratorBicategory} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) :
    (F.toStrictPseudofunctor.mapAdjunction (R₁.singletonAdjunctionEquiv.symm adj)).counit ≍
      (R₂.singletonAdjunctionEquiv.symm (hF.generatorPseudofunctor.mapAdjunction adj)).counit := by
  rw [StrictPseudofunctor.mapAdjunction_counit', R₁.singletonAdjunctionEquiv_symm_counit adj,
    R₂.singletonAdjunctionEquiv_symm_counit (hF.generatorPseudofunctor.mapAdjunction adj)]
  refine (eqToHom_comp_heq_iff ..).mpr ((comp_eqToHom_heq_iff ..).mpr ?_)
  have hmap : F.map₂ (a := ⟨b.obj⟩) (b := ⟨b.obj⟩)
      ((R₁.mulIso g f).hom ≫ adj.counit.hom ≫ (R₁.unitIso b.obj).inv) =
      F.map₂ (a := ⟨b.obj⟩) (b := ⟨b.obj⟩) (R₁.mulIso g f).hom ≫
        F.map₂ (a := ⟨b.obj⟩) (b := ⟨b.obj⟩) adj.counit.hom ≫
          F.map₂ (a := ⟨b.obj⟩) (b := ⟨b.obj⟩) (R₁.unitIso b.obj).inv :=
    (F.map₂_comp _ _).trans (congrArg _ (F.map₂_comp _ _))
  refine (heq_of_eq hmap).trans ?_
  rw [StrictPseudofunctor.mapAdjunction_counit', InducedCategory.comp_hom,
    InducedCategory.comp_hom,
    ← BicategoryInductionData.inclusion_map₂ R₂.inductionData (eqToHom _),
    PrelaxFunctor.map₂_eqToHom,
    ← BicategoryInductionData.inclusion_map₂ R₂.inductionData (eqToHom _),
    PrelaxFunctor.map₂_eqToHom]
  have h1 : F.map₂ (a := ⟨b.obj⟩) (b := ⟨b.obj⟩) (R₁.mulIso g f).hom ≍
      (R₂.mulIso (hF.generatorPseudofunctor.map g)
        (hF.generatorPseudofunctor.map f)).hom :=
    (conj_eqToHom_iff_heq' ..).mp (hF.map_mulIso_hom g f)
  have h2 : F.map₂ (a := ⟨b.obj⟩) (b := ⟨b.obj⟩) adj.counit.hom ≍
      (hF.generatorPseudofunctor.map₂ adj.counit).hom :=
    ((conj_eqToHom_iff_heq' ..).mp (hF.generatorPseudofunctor_map₂ adj.counit)).symm
  have h3 : F.map₂ (a := ⟨b.obj⟩) (b := ⟨b.obj⟩) (R₁.unitIso b.obj).inv ≍
      (R₂.unitIso (hF.generatorPseudofunctor.obj b).obj).inv :=
    (conj_eqToHom_iff_heq' ..).mp (hF.map_unitIso_inv b.obj)
  have hcomp : F.map (R₁.singletonPseudofunctor.map g ≫ R₁.singletonPseudofunctor.map f) =
      R₂.singletonPseudofunctor.map (hF.generatorPseudofunctor.map g) ≫
        R₂.singletonPseudofunctor.map (hF.generatorPseudofunctor.map f) :=
    (F.map_comp _ _).trans (congrArg₂ (· ≫ ·) (HorizontalGlobular.ext (F.map_singleton g))
      (HorizontalGlobular.ext (F.map_singleton f)))
  have hmul : (F.map ⟨@Quiver.Hom.toPath O₁ H₁ _ _ (R₁.mul g f)⟩ :
        (F.obj ⟨b.obj⟩) ⟶ F.obj ⟨b.obj⟩) =
      ⟨@Quiver.Hom.toPath O₂ H₂ _ _ (R₂.mul (F.generator g) (F.generator f))⟩ :=
    HorizontalGlobular.ext ((F.map_singleton (R₁.mul g f)).trans
      (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (hF.map_mul g f)))
  have hunit : (F.map ⟨@Quiver.Hom.toPath O₁ H₁ _ _ (R₁.unit b.obj)⟩ :
        (F.obj ⟨b.obj⟩) ⟶ F.obj ⟨b.obj⟩) =
      ⟨@Quiver.Hom.toPath O₂ H₂ _ _ (R₂.unit (F.obj ⟨b.obj⟩).obj)⟩ :=
    HorizontalGlobular.ext ((F.map_singleton (R₁.unit b.obj)).trans
      (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (hF.map_unit b.obj)))
  refine heq_comp hcomp hmul (F.map_id ⟨b.obj⟩) h1
    (heq_comp hmul hunit (F.map_id ⟨b.obj⟩) ?_ h3)
  exact (heq_eqToHom_comp_iff ..).mpr ((heq_comp_eqToHom_iff ..).mpr h2)

include hF in
/-- Mapping a transferred singleton-path adjunction along a representation-preserving
implicit 2-functor agrees with transferring the mapped generator adjunction, including
its unit and counit. -/
theorem mapAdjunction_singletonAdjunctionEquiv_symm_heq
    {a b : R₁.GeneratorBicategory} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) :
    HEq (F.toStrictPseudofunctor.mapAdjunction (R₁.singletonAdjunctionEquiv.symm adj))
      (R₂.singletonAdjunctionEquiv.symm (hF.generatorPseudofunctor.mapAdjunction adj)) :=
  Bicategory.Adjunction.hext (HorizontalGlobular.ext (F.map_singleton f))
    (HorizontalGlobular.ext (F.map_singleton g))
    (hF.mapAdjunction_unit_heq adj) (hF.mapAdjunction_counit_heq adj)

end PreservesRepresentation

end ImplicitTwoFunctor

/-- A generator-preserving strict 2-functor between implicit 2-categories that preserves
chosen one-directional horizontal representations. -/
structure RepresentedImplicitTwoFunctor
    {O₁ : Type u₁} {H₁ : Quiver.{h₁} O₁} {O₂ : Type u₂} {H₂ : Quiver.{h₂} O₂}
    {D₁ : ImplicitTwoCategory.{s₁} O₁ H₁} {D₂ : ImplicitTwoCategory.{s₂} O₂ H₂}
    (R₁ : D₁.HorizontalRepresentation) (R₂ : D₂.HorizontalRepresentation) extends
    ImplicitTwoFunctor D₁ D₂ where
  /-- Preservation of the chosen horizontal representations. -/
  preserves : toImplicitTwoFunctor.PreservesRepresentation R₁ R₂

namespace RepresentedImplicitTwoFunctor

variable {R₁ : D₁.HorizontalRepresentation} {R₂ : D₂.HorizontalRepresentation}
  {R₃ : D₃.HorizontalRepresentation}

/-- Equality of the underlying implicit 2-functors determines equality of represented
implicit 2-functors; representation preservation is a property. -/
@[ext]
theorem ext {F G : RepresentedImplicitTwoFunctor R₁ R₂}
    (h : F.toImplicitTwoFunctor = G.toImplicitTwoFunctor) : F = G := by
  rcases F with ⟨F, hF⟩
  rcases G with ⟨G, hG⟩
  cases h
  rfl

variable (R₁) in
/-- The identity represented implicit 2-functor. Its body is exposed so object and path
images compute in dependent cell types. -/
@[expose]
def id : RepresentedImplicitTwoFunctor R₁ R₁ where
  toImplicitTwoFunctor := ImplicitTwoFunctor.id D₁
  preserves := ImplicitTwoFunctor.PreservesRepresentation.id R₁

@[simp]
theorem id_toImplicitTwoFunctor :
    (id R₁).toImplicitTwoFunctor = ImplicitTwoFunctor.id D₁ := (rfl)

/-- Compose represented implicit 2-functors in diagrammatic order. The body is exposed so
object and path images compute in dependent cell types. -/
@[expose]
def comp (F : RepresentedImplicitTwoFunctor R₁ R₂)
    (G : RepresentedImplicitTwoFunctor R₂ R₃) : RepresentedImplicitTwoFunctor R₁ R₃ where
  toImplicitTwoFunctor := F.toImplicitTwoFunctor.comp G.toImplicitTwoFunctor
  preserves := F.preserves.comp G.preserves

@[simp]
theorem comp_toImplicitTwoFunctor (F : RepresentedImplicitTwoFunctor R₁ R₂)
    (G : RepresentedImplicitTwoFunctor R₂ R₃) :
    (F.comp G).toImplicitTwoFunctor = F.toImplicitTwoFunctor.comp G.toImplicitTwoFunctor :=
  (rfl)

@[simp]
theorem id_comp (F : RepresentedImplicitTwoFunctor R₁ R₂) : (id R₁).comp F = F :=
  ext (ImplicitTwoFunctor.id_comp _)

@[simp]
theorem comp_id (F : RepresentedImplicitTwoFunctor R₁ R₂) : F.comp (id R₂) = F :=
  ext (ImplicitTwoFunctor.comp_id _)

/-- Composition of represented implicit 2-functors is associative. -/
theorem comp_assoc {O₄ : Type u₄} {H₄ : Quiver.{h₄} O₄}
    {D₄ : ImplicitTwoCategory.{s₄} O₄ H₄} {R₄ : D₄.HorizontalRepresentation}
    (F : RepresentedImplicitTwoFunctor R₁ R₂) (G : RepresentedImplicitTwoFunctor R₂ R₃)
    (K : RepresentedImplicitTwoFunctor R₃ R₄) :
    (F.comp G).comp K = F.comp (G.comp K) :=
  ext (ImplicitTwoFunctor.comp_assoc _ _ _)

/-- The chosen identity generator is preserved. -/
@[simp]
theorem map_unit (F : RepresentedImplicitTwoFunctor R₁ R₂) (a : O₁) :
    F.generator (R₁.unit a) = R₂.unit (F.obj ⟨a⟩).obj :=
  F.preserves.map_unit a

/-- The chosen binary composite of generators is preserved. -/
@[simp]
theorem map_mul (F : RepresentedImplicitTwoFunctor R₁ R₂)
    {a b c : O₁} (f : @Quiver.Hom O₁ H₁ a b) (g : @Quiver.Hom O₁ H₁ b c) :
    F.generator (R₁.mul f g) = R₂.mul (F.generator f) (F.generator g) :=
  F.preserves.map_mul f g

/-- The generator representing an arbitrary path is preserved. -/
@[simp]
theorem map_rep (F : RepresentedImplicitTwoFunctor R₁ R₂) {a b : O₁}
    (p : @Quiver.Path O₁ H₁ a b) :
    F.generator (R₁.rep p) = R₂.rep (F.map ⟨p⟩).edge :=
  F.preserves.map_rep p

/-- The recursive comparison isomorphism of an arbitrary path is preserved. -/
theorem map_repIso (F : RepresentedImplicitTwoFunctor R₁ R₂) {a b : O₁}
    (p : @Quiver.Path O₁ H₁ a b) :
    (F.mapFunctor ⟨a⟩ ⟨b⟩).mapIso (R₁.repIso p) =
      R₂.repIso (F.map ⟨p⟩).edge ≪≫
        eqToIso (HorizontalGlobular.ext
          ((F.map_singleton (R₁.rep p)).trans
            (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (F.map_rep p))).symm) :=
  F.preserves.map_repIso p

/-- The forward comparison cell of an arbitrary path is preserved. -/
theorem map_repIso_hom (F : RepresentedImplicitTwoFunctor R₁ R₂) {a b : O₁}
    (p : @Quiver.Path O₁ H₁ a b) :
    F.map₂ (R₁.repIso p).hom =
      (R₂.repIso (F.map ⟨p⟩).edge).hom ≫
        eqToHom (HorizontalGlobular.ext
          ((F.map_singleton (R₁.rep p)).trans
            (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (F.map_rep p))).symm) :=
  F.preserves.map_repIso_hom p

/-- The inverse comparison cell of an arbitrary path is preserved. -/
theorem map_repIso_inv (F : RepresentedImplicitTwoFunctor R₁ R₂) {a b : O₁}
    (p : @Quiver.Path O₁ H₁ a b) :
    F.map₂ (R₁.repIso p).inv =
      eqToHom (HorizontalGlobular.ext
          ((F.map_singleton (R₁.rep p)).trans
            (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (F.map_rep p)))) ≫
        (R₂.repIso (F.map ⟨p⟩).edge).inv :=
  F.preserves.map_repIso_inv p

/-- The strict 2-functor induced on the bicategories of horizontal generators. -/
abbrev generatorPseudofunctor (F : RepresentedImplicitTwoFunctor R₁ R₂) :
    StrictPseudofunctor R₁.GeneratorBicategory R₂.GeneratorBicategory :=
  F.preserves.generatorPseudofunctor

@[simp]
theorem id_generatorPseudofunctor :
    (id R₁).generatorPseudofunctor = StrictPseudofunctor.id R₁.GeneratorBicategory :=
  ImplicitTwoFunctor.PreservesRepresentation.id_generatorPseudofunctor R₁

@[simp]
theorem comp_generatorPseudofunctor (F : RepresentedImplicitTwoFunctor R₁ R₂)
    (G : RepresentedImplicitTwoFunctor R₂ R₃) :
    (F.comp G).generatorPseudofunctor =
      F.generatorPseudofunctor.comp G.generatorPseudofunctor :=
  F.preserves.comp_generatorPseudofunctor G.preserves

/-- Transferring an adjunction from generators to singleton paths commutes with applying a
represented implicit 2-functor. -/
theorem mapAdjunction_singletonAdjunctionEquiv_symm_heq
    (F : RepresentedImplicitTwoFunctor R₁ R₂)
    {a b : R₁.GeneratorBicategory} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) :
    HEq (F.toStrictPseudofunctor.mapAdjunction (R₁.singletonAdjunctionEquiv.symm adj))
      (R₂.singletonAdjunctionEquiv.symm (F.generatorPseudofunctor.mapAdjunction adj)) :=
  F.preserves.mapAdjunction_singletonAdjunctionEquiv_symm_heq adj

end RepresentedImplicitTwoFunctor

/-- An isomorphism of one-directionally represented implicit 2-categories, with strict
two-sided inverse laws on the represented implicit 2-functors. -/
structure RepresentedImplicitTwoIso
    {O₁ : Type u₁} {H₁ : Quiver.{h₁} O₁} {O₂ : Type u₂} {H₂ : Quiver.{h₂} O₂}
    {D₁ : ImplicitTwoCategory.{s₁} O₁ H₁} {D₂ : ImplicitTwoCategory.{s₂} O₂ H₂}
    (R₁ : D₁.HorizontalRepresentation) (R₂ : D₂.HorizontalRepresentation) where
  /-- The forward represented implicit 2-functor. -/
  hom : RepresentedImplicitTwoFunctor R₁ R₂
  /-- The inverse represented implicit 2-functor. -/
  inv : RepresentedImplicitTwoFunctor R₂ R₁
  /-- The forward functor followed by its inverse is the identity. -/
  hom_inv_id : hom.comp inv = RepresentedImplicitTwoFunctor.id R₁
  /-- The inverse followed by the forward functor is the identity. -/
  inv_hom_id : inv.comp hom = RepresentedImplicitTwoFunctor.id R₂

namespace RepresentedImplicitTwoIso

attribute [simp] hom_inv_id inv_hom_id

variable {R₁ : D₁.HorizontalRepresentation} {R₂ : D₂.HorizontalRepresentation}
  {R₃ : D₃.HorizontalRepresentation}

/-- Forget the representation and generator conditions, retaining a strict double isomorphism
of the empty-vertical presentations. -/
abbrev toStrictDoubleIso (e : RepresentedImplicitTwoIso R₁ R₂) : StrictDoubleIso D₁ D₂ where
  hom := e.hom.toDoubleFunctor.toStrictDoubleFunctor
  inv := e.inv.toDoubleFunctor.toStrictDoubleFunctor
  hom_inv_id := by
    rw [← ImplicitDoubleFunctor.comp_toStrictDoubleFunctor,
      ← ImplicitTwoFunctor.comp_toDoubleFunctor]
    have h := congrArg
      (fun F : RepresentedImplicitTwoFunctor R₁ R₁ ↦ F.toDoubleFunctor.toStrictDoubleFunctor)
      e.hom_inv_id
    rw [RepresentedImplicitTwoFunctor.comp_toImplicitTwoFunctor,
      RepresentedImplicitTwoFunctor.id_toImplicitTwoFunctor,
      ImplicitTwoFunctor.id_toDoubleFunctor] at h
    exact h
  inv_hom_id := by
    rw [← ImplicitDoubleFunctor.comp_toStrictDoubleFunctor,
      ← ImplicitTwoFunctor.comp_toDoubleFunctor]
    have h := congrArg
      (fun F : RepresentedImplicitTwoFunctor R₂ R₂ ↦ F.toDoubleFunctor.toStrictDoubleFunctor)
      e.inv_hom_id
    rw [RepresentedImplicitTwoFunctor.comp_toImplicitTwoFunctor,
      RepresentedImplicitTwoFunctor.id_toImplicitTwoFunctor,
      ImplicitTwoFunctor.id_toDoubleFunctor] at h
    exact h

@[simp]
theorem toStrictDoubleIso_hom (e : RepresentedImplicitTwoIso R₁ R₂) :
    e.toStrictDoubleIso.hom = e.hom.toDoubleFunctor.toStrictDoubleFunctor := (rfl)

@[simp]
theorem toStrictDoubleIso_inv (e : RepresentedImplicitTwoIso R₁ R₂) :
    e.toStrictDoubleIso.inv = e.inv.toDoubleFunctor.toStrictDoubleFunctor := (rfl)

/-- A represented implicit 2-isomorphism is determined by its forward functor. -/
@[ext]
theorem ext {e e' : RepresentedImplicitTwoIso R₁ R₂} (h : e.hom = e'.hom) : e = e' := by
  have hi : e.inv = e'.inv := by
    apply RepresentedImplicitTwoFunctor.ext
    apply ImplicitTwoFunctor.doubleFunctorEquiv.injective
    rw [ImplicitTwoFunctor.doubleFunctorEquiv_apply, ImplicitTwoFunctor.doubleFunctorEquiv_apply]
    apply ImplicitDoubleFunctor.ext
    have he : e.toStrictDoubleIso = e'.toStrictDoubleIso := by
      apply StrictDoubleIso.ext
      simpa only [toStrictDoubleIso_hom] using
        congrArg
          (fun F : RepresentedImplicitTwoFunctor R₁ R₂ ↦ F.toDoubleFunctor.toStrictDoubleFunctor)
          h
    exact congrArg StrictDoubleIso.inv he
  cases e
  cases e'
  cases h
  cases hi
  rfl

variable (R₁) in
/-- The identity represented implicit 2-isomorphism. -/
def refl : RepresentedImplicitTwoIso R₁ R₁ where
  hom := RepresentedImplicitTwoFunctor.id R₁
  inv := RepresentedImplicitTwoFunctor.id R₁
  hom_inv_id := RepresentedImplicitTwoFunctor.id_comp _
  inv_hom_id := RepresentedImplicitTwoFunctor.id_comp _

/-- Reverse a represented implicit 2-isomorphism. -/
def symm (e : RepresentedImplicitTwoIso R₁ R₂) : RepresentedImplicitTwoIso R₂ R₁ where
  hom := e.inv
  inv := e.hom
  hom_inv_id := e.inv_hom_id
  inv_hom_id := e.hom_inv_id

/-- Compose represented implicit 2-isomorphisms in diagrammatic order. -/
def trans (e : RepresentedImplicitTwoIso R₁ R₂) (e' : RepresentedImplicitTwoIso R₂ R₃) :
    RepresentedImplicitTwoIso R₁ R₃ where
  hom := e.hom.comp e'.hom
  inv := e'.inv.comp e.inv
  hom_inv_id := by
    rw [RepresentedImplicitTwoFunctor.comp_assoc,
      ← RepresentedImplicitTwoFunctor.comp_assoc e'.hom, e'.hom_inv_id,
      RepresentedImplicitTwoFunctor.id_comp, e.hom_inv_id]
  inv_hom_id := by
    rw [RepresentedImplicitTwoFunctor.comp_assoc,
      ← RepresentedImplicitTwoFunctor.comp_assoc e.inv, e.inv_hom_id,
      RepresentedImplicitTwoFunctor.id_comp, e'.inv_hom_id]

@[simp]
theorem refl_hom : (refl R₁).hom = RepresentedImplicitTwoFunctor.id R₁ := (rfl)

@[simp]
theorem refl_inv : (refl R₁).inv = RepresentedImplicitTwoFunctor.id R₁ := (rfl)

@[simp]
theorem symm_hom (e : RepresentedImplicitTwoIso R₁ R₂) : e.symm.hom = e.inv := (rfl)

@[simp]
theorem symm_inv (e : RepresentedImplicitTwoIso R₁ R₂) : e.symm.inv = e.hom := (rfl)

@[simp]
theorem trans_hom (e : RepresentedImplicitTwoIso R₁ R₂)
    (e' : RepresentedImplicitTwoIso R₂ R₃) : (e.trans e').hom = e.hom.comp e'.hom := (rfl)

@[simp]
theorem trans_inv (e : RepresentedImplicitTwoIso R₁ R₂)
    (e' : RepresentedImplicitTwoIso R₂ R₃) : (e.trans e').inv = e'.inv.comp e.inv := (rfl)

@[simp]
theorem symm_symm (e : RepresentedImplicitTwoIso R₁ R₂) : e.symm.symm = e := (rfl)

@[simp]
theorem refl_trans (e : RepresentedImplicitTwoIso R₁ R₂) : (refl R₁).trans e = e :=
  ext (RepresentedImplicitTwoFunctor.id_comp _)

@[simp]
theorem trans_refl (e : RepresentedImplicitTwoIso R₁ R₂) : e.trans (refl R₂) = e :=
  ext (RepresentedImplicitTwoFunctor.comp_id _)

@[simp]
theorem self_trans_symm (e : RepresentedImplicitTwoIso R₁ R₂) : e.trans e.symm = refl R₁ :=
  ext e.hom_inv_id

@[simp]
theorem symm_trans_self (e : RepresentedImplicitTwoIso R₁ R₂) : e.symm.trans e = refl R₂ :=
  ext e.inv_hom_id

/-- Composition of represented implicit 2-isomorphisms is associative. -/
theorem trans_assoc {O₄ : Type u₄} {H₄ : Quiver.{h₄} O₄}
    {D₄ : ImplicitTwoCategory.{s₄} O₄ H₄} {R₄ : D₄.HorizontalRepresentation}
    (e : RepresentedImplicitTwoIso R₁ R₂) (e' : RepresentedImplicitTwoIso R₂ R₃)
    (e'' : RepresentedImplicitTwoIso R₃ R₄) :
    (e.trans e').trans e'' = e.trans (e'.trans e'') :=
  ext (RepresentedImplicitTwoFunctor.comp_assoc _ _ _)

/-- A represented implicit 2-isomorphism induces strictly inverse strict 2-functors on the
underlying path bicategories. -/
@[simp]
theorem toStrictPseudofunctor_hom_inv_id (e : RepresentedImplicitTwoIso R₁ R₂) :
    e.hom.toStrictPseudofunctor.comp e.inv.toStrictPseudofunctor =
      StrictPseudofunctor.id D₁.HorizontalBicategory := by
  rw [← ImplicitTwoFunctor.comp_toStrictPseudofunctor]
  have h := congrArg (fun F : RepresentedImplicitTwoFunctor R₁ R₁ ↦ F.toStrictPseudofunctor)
    e.hom_inv_id
  rw [RepresentedImplicitTwoFunctor.comp_toImplicitTwoFunctor,
    RepresentedImplicitTwoFunctor.id_toImplicitTwoFunctor,
    ImplicitTwoFunctor.id_toStrictPseudofunctor] at h
  exact h

/-- The reverse strict inverse law on the underlying path bicategories. -/
@[simp]
theorem toStrictPseudofunctor_inv_hom_id (e : RepresentedImplicitTwoIso R₁ R₂) :
    e.inv.toStrictPseudofunctor.comp e.hom.toStrictPseudofunctor =
      StrictPseudofunctor.id D₂.HorizontalBicategory := by
  rw [← ImplicitTwoFunctor.comp_toStrictPseudofunctor]
  have h := congrArg (fun F : RepresentedImplicitTwoFunctor R₂ R₂ ↦ F.toStrictPseudofunctor)
    e.inv_hom_id
  rw [RepresentedImplicitTwoFunctor.comp_toImplicitTwoFunctor,
    RepresentedImplicitTwoFunctor.id_toImplicitTwoFunctor,
    ImplicitTwoFunctor.id_toStrictPseudofunctor] at h
  exact h

/-- A represented implicit 2-isomorphism induces strictly inverse strict 2-functors on
the represented generator bicategories. -/
@[simp]
theorem generatorPseudofunctor_hom_inv_id (e : RepresentedImplicitTwoIso R₁ R₂) :
    e.hom.generatorPseudofunctor.comp e.inv.generatorPseudofunctor =
      StrictPseudofunctor.id R₁.GeneratorBicategory := by
  rw [← RepresentedImplicitTwoFunctor.comp_generatorPseudofunctor, e.hom_inv_id,
    RepresentedImplicitTwoFunctor.id_generatorPseudofunctor]

/-- The reverse strict inverse law on the represented generator bicategories. -/
@[simp]
theorem generatorPseudofunctor_inv_hom_id (e : RepresentedImplicitTwoIso R₁ R₂) :
    e.inv.generatorPseudofunctor.comp e.hom.generatorPseudofunctor =
      StrictPseudofunctor.id R₂.GeneratorBicategory := by
  rw [← RepresentedImplicitTwoFunctor.comp_generatorPseudofunctor, e.inv_hom_id,
    RepresentedImplicitTwoFunctor.id_generatorPseudofunctor]

/-- A represented implicit 2-isomorphism preserves and reflects strictness of the
represented generator bicategories. -/
theorem strict_iff (e : RepresentedImplicitTwoIso R₁ R₂) :
    Bicategory.Strict R₁.GeneratorBicategory ↔ Bicategory.Strict R₂.GeneratorBicategory := by
  constructor <;> intro h
  · exact e.inv.generatorPseudofunctor.strict_of_comp_eq_id
      e.hom.generatorPseudofunctor e.generatorPseudofunctor_inv_hom_id
  · exact e.hom.generatorPseudofunctor.strict_of_comp_eq_id
      e.inv.generatorPseudofunctor e.generatorPseudofunctor_hom_inv_id

end RepresentedImplicitTwoIso

end TauCeti
