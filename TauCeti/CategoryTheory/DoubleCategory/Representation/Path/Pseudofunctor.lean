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

private abbrev repHom {a b : D.HorizontalBicategory} (p : a ⟶ b) :
    (⟨a.obj⟩ : R.GeneratorBicategory) ⟶ ⟨b.obj⟩ :=
  R.rep p.edge

private abbrev repMap₂ {a b : D.HorizontalBicategory} {p q : a ⟶ b} (α : p ⟶ q) :
    R.repHom p ⟶ R.repHom q :=
  (R.repFunctor a.obj b.obj).map α

private abbrev repCompHom {a b c : D.HorizontalBicategory} (p : a ⟶ b) (q : b ⟶ c) :
    R.repHom (p ≫ q) ⟶ R.repHom p ≫ R.repHom q :=
  (R.repCompIso p q).hom

private theorem rep_mapComp_naturality_left {a b c : D.HorizontalBicategory}
    {p p' : a ⟶ b} (α : p ⟶ p') (q : b ⟶ c) :
    R.repMap₂ (α ▷ q) ≫ R.repCompHom p' q =
      R.repCompHom p q ≫ R.repMap₂ α ▷ R.repHom q := by
  have h := (R.repCompComparison a.obj b.obj c.obj).hom.naturality
    (Prod.mkHom (α : (p : D.HorizontalGlobular a.obj b.obj) ⟶ p')
      (𝟙 (q : D.HorizontalGlobular b.obj c.obj)))
  rw [R.generatorBicategory_whiskerRight]
  simp only [Functor.comp_map, Functor.prod_map, repCompComparison_hom_app] at h
  rw [(R.repFunctor b.obj c.obj).map_id] at h
  exact h

private theorem rep_mapComp_naturality_right {a b c : D.HorizontalBicategory}
    (p : a ⟶ b) {q q' : b ⟶ c} (β : q ⟶ q') :
    R.repMap₂ (p ◁ β) ≫ R.repCompHom p q' =
      R.repCompHom p q ≫ R.repHom p ◁ R.repMap₂ β := by
  have h := (R.repCompComparison a.obj b.obj c.obj).hom.naturality
    (Prod.mkHom (𝟙 (p : D.HorizontalGlobular a.obj b.obj))
      (β : (q : D.HorizontalGlobular b.obj c.obj) ⟶ q'))
  rw [R.generatorBicategory_whiskerLeft]
  simp only [Functor.comp_map, Functor.prod_map, repCompComparison_hom_app] at h
  rw [(R.repFunctor a.obj b.obj).map_id] at h
  exact h

private theorem rep_map₂_associator {a b c d : D.HorizontalBicategory}
    (p : a ⟶ b) (q : b ⟶ c) (r : c ⟶ d) :
    R.repMap₂ (α_ p q r).hom ≫ R.repCompHom p (q ≫ r) ≫
        R.repHom p ◁ R.repCompHom q r =
      R.repCompHom (p ≫ q) r ≫ R.repCompHom p q ▷ R.repHom r ≫
        (α_ (R.repHom p) (R.repHom q) (R.repHom r)).hom := by
  have h := congrArg Iso.hom (R.repCompIso_assoc p.edge q.edge r.edge)
  -- The source is strict, so its associator maps to the equality of representatives.
  dsimp only [repMap₂]
  rw [Strict.associator_eqToIso, eqToIso.hom, eqToHom_map (R.repFunctor a.obj d.obj)]
  exact h.symm

private theorem rep_map₂_leftUnitor {a b : D.HorizontalBicategory} (p : a ⟶ b) :
    let e : R.repHom (𝟙 a ≫ p) ⟶ 𝟙 (⟨a.obj⟩ : R.GeneratorBicategory) ≫ R.repHom p :=
      (R.repCompIso (𝟙 a) p).hom
    R.repMap₂ (λ_ p).hom =
      e ≫ 𝟙 (𝟙 (⟨a.obj⟩ : R.GeneratorBicategory)) ▷ R.repHom p ≫ (λ_ (R.repHom p)).hom := by
  intro e
  have he : e = R.repMap₂ (eqToHom (Strict.id_comp p)) ≫ (λ_ (R.repHom p)).inv := by
    dsimp only [repMap₂]
    rw [eqToHom_map (R.repFunctor a.obj b.obj)]
    exact congrArg Iso.hom (R.repCompIso_nil_left p.edge)
  rw [Strict.leftUnitor_eqToIso, eqToIso.hom, he]
  simp only [id_whiskerRight, Category.id_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem rep_map₂_rightUnitor {a b : D.HorizontalBicategory} (p : a ⟶ b) :
    let e : R.repHom (p ≫ 𝟙 b) ⟶ R.repHom p ≫ 𝟙 (⟨b.obj⟩ : R.GeneratorBicategory) :=
      (R.repCompIso p (𝟙 b)).hom
    R.repMap₂ (ρ_ p).hom =
      e ≫ R.repHom p ◁ 𝟙 (𝟙 (⟨b.obj⟩ : R.GeneratorBicategory)) ≫ (ρ_ (R.repHom p)).hom := by
  intro e
  have he : e = (ρ_ (R.repHom p)).inv := congrArg Iso.hom (R.repCompIso_nil_right p.edge)
  dsimp only [repMap₂]
  rw [Strict.rightUnitor_eqToIso, eqToIso.hom, eqToHom_map (R.repFunctor a.obj b.obj), he]
  simp only [whiskerLeft_id, Category.id_comp]
  exact (eqToHom_refl (R.repHom p) rfl).trans (ρ_ (R.repHom p)).inv_hom_id.symm

/-- Coherent recursive path reduction to represented generators. Its composition
comparison retains the associators and unitors of the generator bicategory.
The body is exposed so that its object and arrow maps compute in cell types. -/
@[expose]
def repPseudofunctor : Pseudofunctor D.HorizontalBicategory R.GeneratorBicategory :=
  Pseudofunctor.mkOfOplax
    { toPrelaxFunctor :=
        PrelaxFunctor.mkOfHomFunctors (fun a ↦ ⟨a.obj⟩) (fun a b ↦ R.repFunctor a.obj b.obj)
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

/-- Recursive reduction sends the entire path representation comparison to the
identity isomorphism of the represented generator. -/
@[simp]
theorem repPseudofunctor_mapIso_repIso {x y : D.HorizontalBicategory}
    (p : x ⟶ y) :
    (R.repPseudofunctor.mapFunctor x y).mapIso (R.repIso p.edge) =
      Iso.refl (R.repPseudofunctor.map p) := by
  apply Iso.ext
  apply InducedCategory.hom_ext
  -- Project the local functor and induced-hom wrappers to the conjugation formula.
  change (R.repPseudofunctor.map₂ (R.repIso p.edge).hom).hom = 𝟙 _
  rw [R.repPseudofunctor_map₂_hom]
  -- The target of the comparison is a singleton path, whose comparison is reflexive.
  simp only [Quiver.Hom.toPath, repIso_cons_nil, Iso.refl_hom]
  -- Compute composition in the path hom-category after removing the singleton wrapper.
  change (R.repIso p.edge).inv ≫ ((R.repIso p.edge).hom ≫ 𝟙 _) = 𝟙 _
  rw [Category.comp_id, Iso.inv_hom_id]

instance (a b : D.HorizontalBicategory) : (R.repPseudofunctor.mapFunctor a b).Full :=
  inferInstanceAs (R.repFunctor a.obj b.obj).Full

instance (a b : D.HorizontalBicategory) : (R.repPseudofunctor.mapFunctor a b).Faithful :=
  inferInstanceAs (R.repFunctor a.obj b.obj).Faithful

/-- The identity constraint of recursive path reduction is the reflexive isomorphism. -/
@[simp]
theorem repPseudofunctor_mapId (a : D.HorizontalBicategory) :
    R.repPseudofunctor.mapId a = Iso.refl (𝟙 (⟨a.obj⟩ : R.GeneratorBicategory)) := (rfl)

/-- The composition constraint of recursive path reduction compares the representative of a
concatenation with the composite of the representatives via `repCompIso`. -/
@[simp]
theorem repPseudofunctor_mapComp {a b c : D.HorizontalBicategory} (p : a ⟶ b) (q : b ⟶ c) :
    R.repPseudofunctor.mapComp p q = R.repCompIso p q := (rfl)

end TauCeti.StrictDoubleCategory.HorizontalRepresentation
