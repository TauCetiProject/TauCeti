/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Path.Adjunction.Basic
public import TauCeti.CategoryTheory.Bicategory.Adjunction.Basic
import TauCeti.CategoryTheory.Bicategory.Path.Adjunction.Evaluation

/-!
# Composition of adjunctions between singleton paths

Transferring adjunctions to singleton paths commutes with composition after inserting the
canonical evaluation comparisons. These comparisons identify the full specified adjunctions:
both their units and their counits, as well as their left and right adjoints.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; arXiv:2506.23651, Proposition 2.7 and
  comparisons 2.9–2.10.
-/

public section

open CategoryTheory CategoryTheory.Bicategory Quiver
open TauCeti.Bicategory

universe w v u

namespace CategoryTheory.Bicategory.Adjunction

variable {B : Type u} [Bicategory.{w, v} B] {a b c : B}
  {f₁ : a ⟶ b} {g₁ : b ⟶ a} {f₂ : b ⟶ c} {g₂ : c ⟶ b}

private lemma evaluation_mapAdjunction_toPaths {x y : B} {f : x ⟶ y} {g : y ⟶ x} (adj : f ⊣ g) :
    (Paths.evaluation B).mapAdjunction adj.toPaths = adj := by
  have h := Paths.mapAdjunction_liftAdjunction (a := ⟨x⟩) (b := ⟨y⟩) f.toPath g.toPath adj
  rw [Paths.liftAdjunction_toPath] at h
  exact h

/-- The unit of the composite of two singleton-path adjunctions evaluates to the original
composite unit, after the concatenation comparison. -/
lemma toPaths_comp_unit (adj₁ : f₁ ⊣ g₁) (adj₂ : f₂ ⊣ g₂) :
    (adj₁.toPaths.comp adj₂.toPaths).unit =
      (adj₁.comp adj₂).unit ≫
        (Path.evalComp (f₁.toPath.comp f₂.toPath) (g₂.toPath.comp g₁.toPath)).inv := by
  have h := (Paths.evaluation B).mapAdjunction_comp_unit adj₁.toPaths adj₂.toPaths
  rw [evaluation_mapAdjunction_toPaths, evaluation_mapAdjunction_toPaths] at h
  simp only [Pseudofunctor.mapAdjunction_unit, Paths.evaluation_mapId, Paths.evaluation_mapComp,
    Iso.refl_inv] at h
  rw [Path.evalComp_toPath_toPath, Path.evalComp_toPath_toPath] at h
  dsimp only [Paths.evaluation, CategoryStruct.id, CategoryStruct.comp, Quiver.Hom.toPath,
    Path.comp, Path.eval] at h
  simp only [Iso.refl_hom, id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id] at h
  exact (Iso.eq_comp_inv _).2 h

/-- The counit of the composite of two singleton-path adjunctions evaluates to the original
composite counit, after the inverse concatenation comparison. -/
lemma toPaths_comp_counit (adj₁ : f₁ ⊣ g₁) (adj₂ : f₂ ⊣ g₂) :
    (adj₁.toPaths.comp adj₂.toPaths).counit =
      (Path.evalComp (g₂.toPath.comp g₁.toPath) (f₁.toPath.comp f₂.toPath)).hom ≫
        (adj₁.comp adj₂).counit := by
  have h := (Paths.evaluation B).mapAdjunction_comp_counit adj₁.toPaths adj₂.toPaths
  rw [evaluation_mapAdjunction_toPaths, evaluation_mapAdjunction_toPaths] at h
  simp only [Pseudofunctor.mapAdjunction_counit, Paths.evaluation_mapId, Paths.evaluation_mapComp,
    Iso.refl_hom] at h
  rw [Path.evalComp_toPath_toPath, Path.evalComp_toPath_toPath] at h
  dsimp only [Paths.evaluation, CategoryStruct.id, CategoryStruct.comp, Quiver.Hom.toPath,
    Path.comp, Path.eval] at h
  simp only [Iso.refl_inv, id_whiskerRight, whiskerLeft_id, Category.id_comp] at h
  have h' : ((g₂.toPath.comp g₁.toPath).evalComp (f₁.toPath.comp f₂.toPath)).inv ≫
      ((adj₁.toPaths.comp adj₂.toPaths).counit : ((g₂ ≫ g₁) ≫ f₁) ≫ f₂ ⟶ 𝟙 c) =
      (adj₁.comp adj₂).counit := by
    rw [← Category.comp_id ((adj₁.toPaths.comp adj₂.toPaths).counit :
      ((g₂ ≫ g₁) ≫ f₁) ≫ f₂ ⟶ 𝟙 c)]
    exact h
  exact (Iso.inv_comp_eq _).1 h'

/-- The composite unit between singleton paths evaluates to the two original units,
with the right unitor and inverse associator accounting for their parenthesization. -/
lemma compUnit_toPaths (adj₁ : f₁ ⊣ g₁) (adj₂ : f₂ ⊣ g₂) :
    (Adjunction.compUnit adj₁.toPaths adj₂.toPaths : 𝟙 a ⟶ ((f₁ ≫ f₂) ≫ g₂) ≫ g₁) =
      (adj₁.unit : 𝟙 a ⟶ f₁ ≫ g₁) ≫ (ρ_ f₁).inv ▷ g₁ ≫ (f₁ ◁ adj₂.unit) ▷ g₁ ≫
        (α_ f₁ f₂ g₂).inv ▷ g₁ := by
  rw [← comp_unit, toPaths_comp_unit, comp_unit, compUnit_eq]
  simp only [Path.comp_toPath_eq_cons, Path.evalComp_cons_toPath_cons]
  dsimp only [Quiver.Hom.toPath, Path.comp, Path.eval]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rfl

/-- The composite counit between singleton paths evaluates to the two original counits,
with the associator and right unitor accounting for their parenthesization. -/
lemma compCounit_toPaths (adj₁ : f₁ ⊣ g₁) (adj₂ : f₂ ⊣ g₂) :
    Adjunction.compCounit adj₁.toPaths adj₂.toPaths =
      (α_ g₂ g₁ f₁).hom ▷ f₂ ≫ (g₂ ◁ adj₁.counit) ▷ f₂ ≫
        (ρ_ g₂).hom ▷ f₂ ≫ adj₂.counit := by
  rw [← comp_counit, toPaths_comp_counit, comp_counit, compCounit_eq]
  simp only [Path.comp_toPath_eq_cons, Path.evalComp_cons_toPath_cons]
  dsimp only [Quiver.Hom.toPath, Path.comp, Path.eval]
  simp only [Iso.hom_inv_id_assoc]
  rfl

end CategoryTheory.Bicategory.Adjunction

namespace TauCeti.Bicategory.Paths

variable {B : Type u} [Bicategory.{w, v} B]

/-- The unit of the identity adjunction on the empty path is the identity 2-cell in `B`.
The evaluation comparison with two empty paths supplies the original identity unit. -/
@[simp]
lemma idAdjunction_unit (a : B) :
    (Adjunction.id (⟨a⟩ : Paths B)).unit = (𝟙 (𝟙 a) : 𝟙 a ⟶ 𝟙 a) := by
  dsimp only [Adjunction.id]
  rw [Strict.rightUnitor_eqToIso (B := Paths B)]
  rfl

/-- The counit of the identity adjunction on the empty path is the identity 2-cell in `B`.
The inverse evaluation comparison supplies the original identity counit. -/
@[simp]
lemma idAdjunction_counit (a : B) :
    (Adjunction.id (⟨a⟩ : Paths B)).counit = (𝟙 (𝟙 a) : 𝟙 a ⟶ 𝟙 a) := by
  dsimp only [Adjunction.id]
  rw [Strict.rightUnitor_eqToIso (B := Paths B)]
  rfl

end TauCeti.Bicategory.Paths
