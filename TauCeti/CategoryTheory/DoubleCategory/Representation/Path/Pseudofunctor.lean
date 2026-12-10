/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Representation.Concatenation

/-!
# Recursive representation as a pseudofunctor

Recursive reduction of horizontal paths to chosen generators assembles into a
pseudofunctor from the strict globular path bicategory to the represented generator
bicategory. Its action on each hom-category is `repFunctor`, and its composition
comparison is `repCompIso`. The unit and associativity laws follow from the
concatenation comparisons, without assuming strictness of the generator bicategory.

Only a horizontal representation is needed; transposition gives the vertical
construction, and an empty vertical generating quiver is allowed.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied
  Categorical Structures **34** (2026), article 26; Definitions 2.1 and 2.3,
  Proposition 2.7, and Remark 3.5.
-/

public section

universe s u h v

namespace TauCeti.StrictDoubleCategory.HorizontalRepresentation

open CategoryTheory CategoryTheory.Bicategory

variable {O : Type u} {H : Quiver.{h} O} {V : Category.{v} O}
  {D : StrictDoubleCategory.{s} O (pathCategory O H) V}
  (R : D.HorizontalRepresentation)

private abbrev repPrelax : PrelaxFunctor D.HorizontalBicategory R.GeneratorBicategory where
  obj a := ⟨a.obj⟩
  map p := R.rep p.edge
  map₂ {a b _ _} α := (R.repFunctor a.obj b.obj).map α
  map₂_id p := (R.repFunctor _ _).map_id p
  map₂_comp α β := (R.repFunctor _ _).map_comp α β

private theorem rep_mapComp_naturality_left {a b c : D.HorizontalBicategory}
    {p p' : a ⟶ b} (α : p ⟶ p') (q : b ⟶ c) :
    R.repPrelax.map₂ (α ▷ q) ≫ (R.repCompIso p' q).hom =
      (R.repCompIso p q).hom ≫ R.repPrelax.map₂ α ▷ R.repPrelax.map q := by
  have h := (R.repCompComparison a.obj b.obj c.obj).hom.naturality (Prod.mkHom α (𝟙 q))
  -- The hom-categories of the generator bicategory are the induced generator categories.
  erw [R.generatorBicategory_whiskerRight]
  simp only [Functor.comp_map, Functor.prod_map, repCompComparison_hom_app] at h
  erw [(R.repFunctor _ _).map_id] at h
  exact h

private theorem rep_mapComp_naturality_right {a b c : D.HorizontalBicategory}
    (p : a ⟶ b) {q q' : b ⟶ c} (β : q ⟶ q') :
    R.repPrelax.map₂ (p ◁ β) ≫ (R.repCompIso p q').hom =
      (R.repCompIso p q).hom ≫ R.repPrelax.map p ◁ R.repPrelax.map₂ β := by
  have h := (R.repCompComparison a.obj b.obj c.obj).hom.naturality (Prod.mkHom (𝟙 p) β)
  -- Identify the induced generator hom-category before using the composition bifunctor.
  erw [R.generatorBicategory_whiskerLeft]
  simp only [Functor.comp_map, Functor.prod_map, repCompComparison_hom_app] at h
  erw [(R.repFunctor _ _).map_id] at h
  exact h

private theorem rep_map₂_associator {a b c d : D.HorizontalBicategory}
    (p : a ⟶ b) (q : b ⟶ c) (r : c ⟶ d) :
    R.repPrelax.map₂ (α_ p q r).hom ≫ (R.repCompIso p (q ≫ r)).hom ≫
        @Bicategory.whiskerLeft R.GeneratorBicategory _
        ⟨a.obj⟩ ⟨b.obj⟩ ⟨d.obj⟩ (R.rep p.edge) _ _ (R.repCompIso q r).hom =
      (R.repCompIso (p ≫ q) r).hom ≫ @Bicategory.whiskerRight R.GeneratorBicategory _
        ⟨a.obj⟩ ⟨c.obj⟩ ⟨d.obj⟩ _ _ (R.repCompIso p q).hom (R.rep r.edge) ≫
        (α_ (R.repPrelax.map p) (R.repPrelax.map q) (R.repPrelax.map r)).hom := by
  have h := congrArg Iso.hom (R.repCompIso_assoc p.edge q.edge r.edge)
  -- The source is strict, so its associator maps to the equality of representatives.
  rw [Strict.associator_eqToIso, eqToIso.hom]
  dsimp only [repPrelax]
  erw [eqToHom_map (R.repFunctor a.obj d.obj)]
  exact h.symm

private theorem rep_map₂_leftUnitor {a b : D.HorizontalBicategory} (p : a ⟶ b) :
    R.repPrelax.map₂ (λ_ p).hom =
      (R.repCompIso (𝟙 a) p).hom ≫
        (Iso.refl (𝟙 (⟨a.obj⟩ : R.GeneratorBicategory))).hom ▷ R.repPrelax.map p ≫
        (λ_ (R.repPrelax.map p)).hom := by
  rw [Strict.leftUnitor_eqToIso, eqToIso.hom]
  -- Unfold the prelax action only to apply functoriality of equality transport.
  dsimp only [repPrelax]
  erw [eqToHom_map (R.repFunctor a.obj b.obj), R.repCompIso_nil_left]
  -- Normalize the mapped equality's endpoints across the induced hom-category wrapper.
  change @eqToHom ((⟨a.obj⟩ : R.GeneratorBicategory) ⟶ ⟨b.obj⟩) _ _ _
      (congrArg R.rep (Quiver.Path.nil_comp p.edge)) =
    (@eqToIso ((⟨a.obj⟩ : R.GeneratorBicategory) ⟶ ⟨b.obj⟩) _ _ _
      (congrArg R.rep (Quiver.Path.nil_comp p.edge)) ≪≫
        (@Bicategory.leftUnitor R.GeneratorBicategory _
          ⟨a.obj⟩ ⟨b.obj⟩ (R.rep p.edge)).symm).hom ≫
        (Iso.refl (𝟙 (⟨a.obj⟩ : R.GeneratorBicategory))).hom ▷ R.repPrelax.map p ≫
          (@Bicategory.leftUnitor R.GeneratorBicategory _ ⟨a.obj⟩ ⟨b.obj⟩ (R.rep p.edge)).hom
  simp only [Iso.refl_hom, Iso.trans_hom, Iso.symm_hom, eqToIso.hom,
    id_whiskerRight, Category.id_comp,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem rep_map₂_rightUnitor {a b : D.HorizontalBicategory} (p : a ⟶ b) :
    R.repPrelax.map₂ (ρ_ p).hom =
      (R.repCompIso p (𝟙 b)).hom ≫
        R.repPrelax.map p ◁ (Iso.refl (𝟙 (⟨b.obj⟩ : R.GeneratorBicategory))).hom ≫
        (ρ_ (R.repPrelax.map p)).hom := by
  rw [Strict.rightUnitor_eqToIso, eqToIso.hom]
  -- Unfold the prelax action only to apply functoriality of equality transport.
  dsimp only [repPrelax]
  erw [eqToHom_map (R.repFunctor a.obj b.obj), R.repCompIso_nil_right]
  -- The source right-unit equality is reflexive; normalize its mapped endpoints.
  change 𝟙 (R.repPrelax.map p) =
    (ρ_ (R.repPrelax.map p)).inv ≫
      R.repPrelax.map p ◁ (Iso.refl (𝟙 (⟨b.obj⟩ : R.GeneratorBicategory))).hom ≫
        (ρ_ (R.repPrelax.map p)).hom
  simp only [Iso.refl_hom, whiskerLeft_id, Category.id_comp, Iso.inv_hom_id]

/-- Coherent recursive path reduction to represented generators. Its composition
comparison retains the associators and unitors of the generator bicategory.
The body is exposed so that its object and arrow maps compute in cell types. -/
@[expose]
def repPseudofunctor : Pseudofunctor D.HorizontalBicategory R.GeneratorBicategory :=
  Pseudofunctor.mkOfOplax
    { obj a := ⟨a.obj⟩
      map p := R.rep p.edge
      map₂ {a b _ _} α := (R.repFunctor a.obj b.obj).map α
      map₂_id p := (R.repFunctor _ _).map_id p
      map₂_comp α β := (R.repFunctor _ _).map_comp α β
      mapId a := 𝟙 (𝟙 (⟨a.obj⟩ : R.GeneratorBicategory))
      mapComp p q := (R.repCompIso p q).hom
      mapComp_naturality_left := by exact R.rep_mapComp_naturality_left
      mapComp_naturality_right := by exact R.rep_mapComp_naturality_right
      map₂_associator := by exact R.rep_map₂_associator
      map₂_leftUnitor := by exact R.rep_map₂_leftUnitor
      map₂_rightUnitor := by exact R.rep_map₂_rightUnitor }
    { mapIdIso a := Iso.refl (𝟙 (⟨a.obj⟩ : R.GeneratorBicategory))
      mapCompIso p q := R.repCompIso p q }

@[simp]
theorem repPseudofunctor_obj (a : D.HorizontalBicategory) :
    R.repPseudofunctor.obj a = ⟨a.obj⟩ := (rfl)

@[simp]
theorem repPseudofunctor_map {a b : D.HorizontalBicategory} (p : a ⟶ b) :
    R.repPseudofunctor.map p = R.rep p.edge := (rfl)

/-- On hom-categories recursive reduction is the original conjugation functor. -/
@[simp]
theorem repPseudofunctor_mapFunctor (a b : D.HorizontalBicategory) :
    R.repPseudofunctor.mapFunctor a b = R.repFunctor a.obj b.obj := (rfl)

/-- The reduced 2-cell is conjugation by the two recursive path comparisons. -/
@[simp]
theorem repPseudofunctor_map₂_hom {a b : D.HorizontalBicategory} {p q : a ⟶ b}
    (α : p ⟶ q) :
    (R.repPseudofunctor.map₂ α).hom =
      (R.repIso p.edge).inv ≫ α ≫ (R.repIso q.edge).hom := (rfl)

instance (a b : D.HorizontalBicategory) : (R.repPseudofunctor.mapFunctor a b).Full := by
  rw [R.repPseudofunctor_mapFunctor, ← R.homEquivalence_inverse]
  exact (R.homEquivalence a.obj b.obj).fullyFaithfulInverse.full

instance (a b : D.HorizontalBicategory) : (R.repPseudofunctor.mapFunctor a b).Faithful := by
  rw [R.repPseudofunctor_mapFunctor, ← R.homEquivalence_inverse]
  exact (R.homEquivalence a.obj b.obj).fullyFaithfulInverse.faithful

@[simp]
theorem repPseudofunctor_mapId (a : D.HorizontalBicategory) :
    R.repPseudofunctor.mapId a = Iso.refl (𝟙 (⟨a.obj⟩ : R.GeneratorBicategory)) := (rfl)

@[simp]
theorem repPseudofunctor_mapComp {a b c : D.HorizontalBicategory} (p : a ⟶ b) (q : b ⟶ c) :
    R.repPseudofunctor.mapComp p q = R.repCompIso p q := (rfl)

end TauCeti.StrictDoubleCategory.HorizontalRepresentation
