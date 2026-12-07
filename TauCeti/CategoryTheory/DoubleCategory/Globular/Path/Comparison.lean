/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Globular.Path
public import TauCeti.CategoryTheory.Bicategory.Functor.StrictPseudofunctor

/-!
# Strict 2-isomorphisms for globular path presentations

For an arbitrary bicategory `B`, the strict path `2`-category `TauCeti.Bicategory.Paths B`
and the horizontal globular bicategory of `Paths.implicitDoubleCategory B` are strictly
`2`-isomorphic via `Paths.pathEvaluation` and `Paths.pathInclusion`. Likewise, `B` and the
represented generator bicategory `(Paths.horizontalRepresentation B).GeneratorBicategory` are
strictly `2`-isomorphic via `Paths.generatorEvaluation` and `Paths.generatorInclusion`,
so strictness transfers between `B` and the generator bicategory.

Composing the singleton inclusion `(Paths.horizontalRepresentation B).singletonPseudofunctor`
with `Paths.pathEvaluation` recovers `Paths.singleton B`.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Proposition 2.5 and comparisons 2.7, 2.9–2.10.
-/

public section

universe w v u

namespace TauCeti.Bicategory.Paths

open CategoryTheory StrictDoubleCategory Quiver
open scoped Bicategory

variable (B : Type u) [Bicategory.{w, v} B]

/-- Every `2`-cell in `Paths B` comes from a unique horizontal globular cell in
`implicitDoubleCategory B`. -/
def fullyFaithfulPathEvaluation
    (a b : (implicitDoubleCategory B).HorizontalBicategory) :
    ((pathEvaluation B).mapFunctor a b).FullyFaithful where
  preimage α := ⟨(pathCellEquiv _ _).symm α⟩
  map_preimage α := (pathCellEquiv _ _).apply_symm_apply α
  preimage_map α := HorizontalGlobular.hom_ext ((pathCellEquiv _ _).symm_apply_apply α.cell)

instance (a b : (implicitDoubleCategory B).HorizontalBicategory) :
    ((pathEvaluation B).mapFunctor a b).Full :=
  (fullyFaithfulPathEvaluation B a b).full

instance (a b : (implicitDoubleCategory B).HorizontalBicategory) :
    ((pathEvaluation B).mapFunctor a b).Faithful :=
  (fullyFaithfulPathEvaluation B a b).faithful

/-- Insert `Paths B` into the horizontal globular bicategory of `implicitDoubleCategory B`
by viewing each `2`-cell in `B` as a globular cell. Its body is exposed so object and path
maps compute in dependent `2`-cell types. -/
@[expose]
def pathInclusion : StrictPseudofunctor
    (Paths B) (implicitDoubleCategory B).HorizontalBicategory :=
  StrictPseudofunctor.ofComp
    { obj := fun a ↦ ⟨a.as⟩
      map := fun p ↦ ⟨p⟩
      map₂ := fun {a b} {p q} α ↦
        (fullyFaithfulPathEvaluation B ⟨a.as⟩ ⟨b.as⟩).preimage (X := ⟨p⟩) (Y := ⟨q⟩) α
      map₂_id := fun {a b} p ↦
        (fullyFaithfulPathEvaluation B ⟨a.as⟩ ⟨b.as⟩).preimage_id (X := ⟨p⟩)
      map₂_comp := fun {a b} {p q r} α β ↦
        (fullyFaithfulPathEvaluation B ⟨a.as⟩ ⟨b.as⟩).preimage_comp
          (X := ⟨p⟩) (Y := ⟨q⟩) (Z := ⟨r⟩) α β }
    (pathEvaluation B) (StrictPseudofunctor.id (Paths B))
    (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (PrelaxFunctor.hext (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) fun {a b p q} α ↦
      heq_of_eq ((fullyFaithfulPathEvaluation B ⟨a.as⟩ ⟨b.as⟩).map_preimage
        (X := ⟨p⟩) (Y := ⟨q⟩) α))

variable {B}

@[simp]
theorem pathInclusion_obj (a : Paths B) : ((pathInclusion B).obj a).obj = a.as := (rfl)

@[simp]
theorem pathInclusion_map {a b : Paths B} (p : a ⟶ b) :
    ((pathInclusion B).map p).edge = p := (rfl)

/-- Evaluating the inserted globular cell recovers the original `2`-cell in `Paths B`. -/
@[simp]
theorem pathInclusion_map₂ {a b : Paths B} {p q : a ⟶ b} (α : p ⟶ q) :
    pathCellEquiv p q ((pathInclusion B).map₂ α).cell = α :=
  (pathCellEquiv p q).apply_symm_apply α

/-- Removing the inserted globular wrapper recovers the original `2`-cell. -/
-- The evaluation formula is the simp normal form; use cancellation explicitly.
theorem pathEvaluation_pathInclusion_map₂ {a b : Paths B} {p q : a ⟶ b} (α : p ⟶ q) :
    (pathEvaluation B).map₂ ((pathInclusion B).map₂ α) = α :=
  pathInclusion_map₂ α

/-- Reinserting the globular wrapper recovers an evaluated globular cell. -/
-- The evaluation formula is the simp normal form; use cancellation explicitly.
theorem pathInclusion_pathEvaluation_map₂
    {a b : (implicitDoubleCategory B).HorizontalBicategory} {p q : a ⟶ b} (α : p ⟶ q) :
    (pathInclusion B).map₂ ((pathEvaluation B).map₂ α) = α :=
  HorizontalGlobular.hom_ext ((pathCellEquiv _ _).symm_apply_apply α.cell)

variable (B)

/-- Evaluation after insertion is the identity strict `2`-functor on `Paths B`. -/
@[simp]
theorem pathInclusion_comp_pathEvaluation :
    (pathInclusion B).comp (pathEvaluation B) = StrictPseudofunctor.id (Paths B) := by
  apply StrictPseudofunctor.hext
  · intro a; rfl
  · intro a b p; rfl
  · intro a b p q α
    rw [StrictPseudofunctor.comp_map₂, StrictPseudofunctor.id_map₂]
    exact heq_of_eq (pathEvaluation_pathInclusion_map₂ α)

/-- Insertion after evaluation recovers the full horizontal globular path `2`-category. -/
@[simp]
theorem pathEvaluation_comp_pathInclusion :
    (pathEvaluation B).comp (pathInclusion B) =
      StrictPseudofunctor.id (implicitDoubleCategory B).HorizontalBicategory := by
  apply StrictPseudofunctor.hext
  · intro a; rfl
  · intro a b p; rfl
  · intro a b p q α
    rw [StrictPseudofunctor.comp_map₂, StrictPseudofunctor.id_map₂]
    exact heq_of_eq (pathInclusion_pathEvaluation_map₂ α)

/-- Insert each `1`-morphism and `2`-cell of `B` as a singleton horizontal globular cell.
Its body is exposed so object and arrow maps compute in dependent `2`-cell types. -/
@[expose]
def generatorInclusion : StrictPseudofunctor B
    (horizontalRepresentation B).GeneratorBicategory :=
  StrictPseudofunctor.ofComp
    { obj := fun a ↦ ⟨a⟩
      map := fun f ↦ f
      map₂ := fun {a b} {f g} α ↦
        (fullyFaithfulGeneratorEvaluation B ⟨a⟩ ⟨b⟩).preimage (X := f) (Y := g) α
      map₂_id := fun f ↦ (fullyFaithfulGeneratorEvaluation B _ _).preimage_id (X := f)
      map₂_comp := fun {_ _} {f g h} α β ↦
        (fullyFaithfulGeneratorEvaluation B _ _).preimage_comp (X := f) (Y := g) (Z := h) α β }
    (generatorEvaluation B) (StrictPseudofunctor.id B)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (PrelaxFunctor.hext (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) fun {_ _ f g} α ↦
      heq_of_eq ((fullyFaithfulGeneratorEvaluation B _ _).map_preimage
        (X := f) (Y := g) α))

variable {B}

@[simp]
theorem generatorInclusion_obj (a : B) : ((generatorInclusion B).obj a).obj = a := (rfl)

@[simp]
theorem generatorInclusion_map {a b : B} (f : a ⟶ b) :
    (generatorInclusion B).map f = f := (rfl)

/-- Removing the inserted singleton boundaries recovers the original `2`-cell. -/
-- The evaluation formula is the simp normal form; use cancellation explicitly.
theorem generatorEvaluation_generatorInclusion_map₂ {a b : B} {f g : a ⟶ b} (α : f ⟶ g) :
    (generatorEvaluation B).map₂ ((generatorInclusion B).map₂ α) = α :=
  (fullyFaithfulGeneratorEvaluation B _ _).map_preimage (X := f) (Y := g) α

/-- Reinserting the singleton boundaries of an evaluated globular square recovers it. -/
-- The evaluation formula is the simp normal form; use cancellation explicitly.
theorem generatorInclusion_generatorEvaluation_map₂
    {a b : (horizontalRepresentation B).GeneratorBicategory} {f g : a ⟶ b} (α : f ⟶ g) :
    (generatorInclusion B).map₂ ((generatorEvaluation B).map₂ α) = α :=
  (fullyFaithfulGeneratorEvaluation B a b).preimage_map α

variable (B)

/-- Evaluation after singleton insertion is the identity strict `2`-functor on `B`. -/
@[simp]
theorem generatorInclusion_comp_generatorEvaluation :
    (generatorInclusion B).comp (generatorEvaluation B) = StrictPseudofunctor.id B := by
  apply StrictPseudofunctor.hext
  · intro a; rfl
  · intro a b f; rfl
  · intro a b f g α
    rw [StrictPseudofunctor.comp_map₂, StrictPseudofunctor.id_map₂]
    exact heq_of_eq (generatorEvaluation_generatorInclusion_map₂ α)

/-- Singleton insertion after evaluation recovers the full generator bicategory. -/
@[simp]
theorem generatorEvaluation_comp_generatorInclusion :
    (generatorEvaluation B).comp (generatorInclusion B) =
      StrictPseudofunctor.id (horizontalRepresentation B).GeneratorBicategory := by
  apply StrictPseudofunctor.hext
  · intro a; rfl
  · intro a b f; rfl
  · intro a b f g α
    rw [StrictPseudofunctor.comp_map₂, StrictPseudofunctor.id_map₂]
    exact heq_of_eq (generatorInclusion_generatorEvaluation_map₂ α)

variable {B}

/-- Horizontal singleton evaluation sends the generator left unitor to the ambient left unitor. -/
theorem horizontalEvaluation_map_leftUnitor_hom {a b : B} (f : a ⟶ b) :
    (horizontalEvaluation B a b).map
        (@CategoryTheory.Bicategory.leftUnitor (horizontalRepresentation B).GeneratorBicategory
          _ ⟨a⟩ ⟨b⟩ f).hom.hom = (λ_ f).hom := by
  have h := (generatorEvaluation B).map₂_left_unitor (a := ⟨a⟩) (b := ⟨b⟩) f
  simp only [generatorEvaluation_map₂, StrictlyUnitaryPseudofunctor.mapId_eq_eqToIso,
    StrictPseudofunctor.mapComp_eq_eqToIso, eqToIso.hom,
    CategoryTheory.Bicategory.eqToHom_whiskerRight, ← Category.assoc, eqToHom_trans] at h
  rw [← Category.comp_id (λ_ ((generatorEvaluation B).map f)).hom,
    ← eqToHom_refl ((generatorEvaluation B).map f) rfl] at h
  exact eq_of_heq ((CategoryTheory.conj_eqToHom_iff_heq' _ _ _ _).mp h)

/-- Horizontal singleton evaluation sends the generator right unitor to the ambient right unitor. -/
theorem horizontalEvaluation_map_rightUnitor_hom {a b : B} (f : a ⟶ b) :
    (horizontalEvaluation B a b).map
        (@CategoryTheory.Bicategory.rightUnitor (horizontalRepresentation B).GeneratorBicategory
          _ ⟨a⟩ ⟨b⟩ f).hom.hom = (ρ_ f).hom := by
  have h := (generatorEvaluation B).map₂_right_unitor (a := ⟨a⟩) (b := ⟨b⟩) f
  simp only [generatorEvaluation_map₂, StrictlyUnitaryPseudofunctor.mapId_eq_eqToIso,
    StrictPseudofunctor.mapComp_eq_eqToIso, eqToIso.hom,
    CategoryTheory.Bicategory.whiskerLeft_eqToHom, ← Category.assoc, eqToHom_trans] at h
  rw [← Category.comp_id (ρ_ ((generatorEvaluation B).map f)).hom,
    ← eqToHom_refl ((generatorEvaluation B).map f) rfl] at h
  exact eq_of_heq ((CategoryTheory.conj_eqToHom_iff_heq' _ _ _ _).mp h)

/-- Horizontal singleton evaluation sends the generator associator to the ambient associator. -/
theorem horizontalEvaluation_map_associator_hom {a b c d : B}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (horizontalEvaluation B a d).map
        (@CategoryTheory.Bicategory.associator (horizontalRepresentation B).GeneratorBicategory
          _ ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ f g h).hom.hom = (α_ f g h).hom := by
  have ha := (generatorEvaluation B).map₂_associator (a := ⟨a⟩) (b := ⟨b⟩) (c := ⟨c⟩) (d := ⟨d⟩)
    f g h
  simp only [generatorEvaluation_map₂, StrictPseudofunctor.mapComp_eq_eqToIso, eqToIso.hom,
    eqToIso.inv, CategoryTheory.Bicategory.eqToHom_whiskerRight,
    CategoryTheory.Bicategory.whiskerLeft_eqToHom, ← Category.assoc, eqToHom_trans] at ha
  rw [Category.assoc] at ha
  exact eq_of_heq ((CategoryTheory.conj_eqToHom_iff_heq' _ _ _ _).mp ha)

variable (B)

/-- Strictness of `B` transfers to the represented generator bicategory. -/
instance [Bicategory.Strict B] :
    Bicategory.Strict (horizontalRepresentation B).GeneratorBicategory :=
  (generatorEvaluation B).strict_of_comp_eq_id (generatorInclusion B)
    (generatorEvaluation_comp_generatorInclusion B)

/-- The represented generator bicategory admits a strict `2`-category structure if and only if
`B` does. -/
theorem strict_generatorBicategory_iff :
    Nonempty (Bicategory.Strict (horizontalRepresentation B).GeneratorBicategory) ↔
      Nonempty (Bicategory.Strict B) :=
  ⟨fun ⟨_⟩ ↦ ⟨(generatorInclusion B).strict_of_comp_eq_id (generatorEvaluation B)
    (generatorInclusion_comp_generatorEvaluation B)⟩,
    fun ⟨_⟩ ↦ ⟨inferInstance⟩⟩

private theorem pseudofunctor_eq
    {C₁ : Type*} [Bicategory C₁] {C₂ : Type*} [Bicategory C₂] {F G : C₁ ⥤ᵖ C₂}
    (hP : F.toPrelaxFunctor = G.toPrelaxFunctor)
    (hId : ∀ a, HEq (F.mapId a).hom (G.mapId a).hom)
    (hComp : ∀ {a b c : C₁} (f : a ⟶ b) (g : b ⟶ c),
      HEq (F.mapComp f g).hom (G.mapComp f g).hom) :
    F = G := by
  rcases F with ⟨P₁, i₁, c₁, _, _, _, _, _⟩
  rcases G with ⟨P₂, i₂, c₂, _, _, _, _, _⟩
  cases hP
  have hi : i₁ = i₂ := funext fun a ↦ Iso.ext (eq_of_heq (hId a))
  have hc : @c₁ = @c₂ := by
    funext a b c f g
    exact Iso.ext (eq_of_heq (hComp f g))
  cases hi
  cases hc
  rfl

private theorem pseudofunctor_comp_assoc
    {C₁ : Type*} [Bicategory C₁] {C₂ : Type*} [Bicategory C₂]
    {C₃ : Type*} [Bicategory C₃] {C₄ : Type*} [Bicategory C₄]
    (F : C₁ ⥤ᵖ C₂) (G : C₂ ⥤ᵖ C₃) (H : C₃ ⥤ᵖ C₄) :
    (F.comp G).comp H = F.comp (G.comp H) :=
  pseudofunctor_eq (PrelaxFunctor.hext (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) fun _ ↦ HEq.rfl)
    (fun a ↦ heq_of_eq
      ((congrArg (· ≫ (H.mapId (G.obj (F.obj a))).hom)
        (H.map₂_comp (G.map₂ (F.mapId a).hom) (G.mapId (F.obj a)).hom)).trans
        (Category.assoc _ _ _)))
    (fun f g ↦ heq_of_eq
      ((congrArg (· ≫ (H.mapComp (G.map (F.map f)) (G.map (F.map g))).hom)
        (H.map₂_comp (G.map₂ (F.mapComp f g).hom) (G.mapComp (F.map f) (F.map g)).hom)).trans
        (Category.assoc _ _ _)))

/-- Composing singleton inclusion with `pathEvaluation` recovers `Paths.singleton B`,
including its identity and composition constraints. -/
theorem singletonPseudofunctor_comp_pathEvaluation :
    (horizontalRepresentation B).singletonPseudofunctor.comp (pathEvaluation B).toPseudofunctor =
      (generatorEvaluation B).toPseudofunctor.comp (singleton B) := by
  refine pseudofunctor_eq (PrelaxFunctor.hext (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) fun _ ↦ HEq.rfl)
    (fun a ↦ heq_of_eq (by
      have hl : (pathEvaluation B).map₂
          ((horizontalRepresentation B).singletonPseudofunctor.mapId a).hom =
          (𝟙 (𝟙 a.obj) :
            (singleton B).map (𝟙 a.obj) ⟶ 𝟙 ((singleton B).obj a.obj)) := by
        rw [BicategoryInductionData.inclusion_mapId, HorizontalRepresentation.inductionData_mapUnit,
          Iso.symm_hom]
        exact horizontalRepresentation_unitIso_inv a.obj
      have hr : ((pathEvaluation B).mapId
          ((horizontalRepresentation B).singletonPseudofunctor.obj a)).hom =
          (𝟙 (𝟙 a.obj) :
            (𝟙 ((singleton B).obj a.obj) : (⟨a.obj⟩ : Paths B) ⟶ ⟨a.obj⟩) ⟶
              𝟙 ((singleton B).obj a.obj)) := by
        rw [StrictlyUnitaryPseudofunctor.mapId_eq_eqToIso, eqToIso.hom]
        exact eqToHom_refl _ rfl
      have hgen : ((generatorEvaluation B).mapId a).hom = 𝟙 (𝟙 a.obj) := by
        rw [generatorEvaluation_mapId, Iso.refl_hom]
      exact (congrArg₂ (· ≫ ·) hl hr).trans
        (congrArg (fun k : (𝟙 a.obj ⟶ 𝟙 a.obj) ↦
          (singleton B).map₂ k ≫ ((singleton B).mapId a.obj).hom) hgen).symm))
    (fun {a b c} f g ↦ heq_of_eq (by
      have hl : (pathEvaluation B).map₂
          ((horizontalRepresentation B).singletonPseudofunctor.mapComp f g).hom =
          (𝟙 (f ≫ g : a.obj ⟶ c.obj) :
            (singleton B).map (f ≫ g : a.obj ⟶ c.obj) ⟶
              (singleton B).map (f : a.obj ⟶ b.obj) ≫ (singleton B).map (g : b.obj ⟶ c.obj)) := by
        rw [BicategoryInductionData.inclusion_mapComp,
          HorizontalRepresentation.inductionData_mapMul, Iso.symm_hom]
        exact @horizontalRepresentation_mulIso_inv B _ a.obj b.obj c.obj f g
      have hr : ((pathEvaluation B).mapComp
          ((horizontalRepresentation B).singletonPseudofunctor.map f)
          ((horizontalRepresentation B).singletonPseudofunctor.map g)).hom =
          (𝟙 (f ≫ g : a.obj ⟶ c.obj) :
            ((singleton B).map (f : a.obj ⟶ b.obj) ≫ (singleton B).map (g : b.obj ⟶ c.obj) :
              (⟨a.obj⟩ : Paths B) ⟶ ⟨c.obj⟩) ⟶
              (singleton B).map (f : a.obj ⟶ b.obj) ≫
                (singleton B).map (g : b.obj ⟶ c.obj)) := by
        rw [StrictPseudofunctor.mapComp_eq_eqToIso, eqToIso.hom]
        exact eqToHom_refl _ rfl
      have hgen : ((generatorEvaluation B).mapComp f g).hom = 𝟙 (f ≫ g : a.obj ⟶ c.obj) := by
        rw [generatorEvaluation_mapComp, Iso.refl_hom]
      exact (congrArg₂ (· ≫ ·) hl hr).trans
        (congrArg (fun k : ((f ≫ g : a.obj ⟶ c.obj) ⟶ (f ≫ g : a.obj ⟶ c.obj)) ↦
          (singleton B).map₂ k ≫ ((singleton B).mapComp f g).hom) hgen).symm))

/-- Precomposing with `generatorInclusion` identifies `singletonPseudofunctor` followed by
`pathEvaluation` with `Paths.singleton B`. -/
theorem generatorInclusion_comp_singletonPseudofunctor_comp_pathEvaluation :
    ((generatorInclusion B).toPseudofunctor.comp
        (horizontalRepresentation B).singletonPseudofunctor).comp
      (pathEvaluation B).toPseudofunctor = singleton B := by
  rw [pseudofunctor_comp_assoc, singletonPseudofunctor_comp_pathEvaluation,
    ← pseudofunctor_comp_assoc]
  refine pseudofunctor_eq
    (PrelaxFunctor.hext (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) fun {_ _ f g} α ↦
      heq_of_eq (by
        dsimp only [Pseudofunctor.comp, PrelaxFunctor.comp]
        exact generatorEvaluation_generatorInclusion_map₂ α))
    (fun a ↦ heq_of_eq (by
      have h₀ : (generatorEvaluation B).map₂ ((generatorInclusion B).mapId a).hom ≫
          ((generatorEvaluation B).mapId ((generatorInclusion B).obj a)).hom = 𝟙 (𝟙 a) := by
        rw [StrictlyUnitaryPseudofunctor.mapId_eq_eqToIso, eqToIso.hom, PrelaxFunctor.map₂_eqToHom,
          generatorEvaluation_mapId, Iso.refl_hom]
        exact (congrArg (· ≫ 𝟙 _) (eqToHom_refl (𝟙 a) rfl)).trans (Category.id_comp _)
      exact (congrArg (fun k : (𝟙 a ⟶ 𝟙 a) ↦
          (singleton B).map₂ k ≫ ((singleton B).mapId a).hom) h₀).trans
        (Category.id_comp _)))
    (fun f g ↦ heq_of_eq (by
      have h₀ : (generatorEvaluation B).map₂ ((generatorInclusion B).mapComp f g).hom ≫
          ((generatorEvaluation B).mapComp ((generatorInclusion B).map f)
            ((generatorInclusion B).map g)).hom = 𝟙 (f ≫ g) := by
        rw [StrictPseudofunctor.mapComp_eq_eqToIso, eqToIso.hom, PrelaxFunctor.map₂_eqToHom,
          generatorEvaluation_mapComp, Iso.refl_hom]
        exact (congrArg (· ≫ 𝟙 _) (eqToHom_refl (f ≫ g) rfl)).trans (Category.id_comp _)
      exact (congrArg (fun k : (f ≫ g ⟶ f ≫ g) ↦
          (singleton B).map₂ k ≫ ((singleton B).mapComp f g).hom) h₀).trans
        (Category.id_comp _)))

end TauCeti.Bicategory.Paths
