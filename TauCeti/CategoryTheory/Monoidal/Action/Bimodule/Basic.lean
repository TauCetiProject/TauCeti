/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Bimodule actions

Let monoidal categories `C` and `D` act on a category `M`, `C` on the left and `D` on the right,
through Mathlib's native `MonoidalLeftAction C M` and `MonoidalRightAction D M`. A
`TauCeti.BimoduleAction C D M` is the middle associativity constraint of a `(C, D)`-bimodule
category: a natural isomorphism `χ c m d : (c ⊙ₗ m) ⊙ᵣ d ≅ c ⊙ₗ (m ⊙ᵣ d)` satisfying the two
mixed pentagons and the two mixed unit triangles.

* `TauCeti.BimoduleAction.naturalityLeft`, `naturalityRight` and their inverse forms give the
  naturality of `χ` in each variable; `pentagonLeft_inv` and `pentagonRight_inv` restate the
  mixed pentagons for the inverse comparisons.
* `TauCeti.regularBimoduleAction`: a monoidal category is a bimodule category over itself, with
  the associator as middle associativity constraint (`TauCeti.regularBimoduleAction_χ`).

## References

* P. Etingof, S. Gelaki, D. Nikshych and V. Ostrik, *Tensor Categories*, AMS Mathematical Surveys
  and Monographs 205 (2015), Definition 7.1.7.
* C. L. Douglas, C. Schommer-Pries and N. Snyder, *The balanced tensor product of module
  categories*, arXiv:1406.4204v3, Definition 2.1, for the two unit triangles.

AI assistance: aided by Muse Spark and Codex; Claude also assisted.
-/

public section

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace TauCeti

open CategoryTheory MonoidalCategory
open scoped MonoidalLeftAction MonoidalRightAction

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]
  (D : Type u₂) [Category.{v₂} D] [MonoidalCategory D]
  (M : Type u₃) [Category.{v₃} M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M]

/-- The middle associativity constraint of a `(C, D)`-bimodule category: the native left action
of `C` and right action of `D` on `M` commute through a natural isomorphism satisfying the two
mixed pentagons and the two mixed unit triangles. -/
class BimoduleAction where
  /-- Moving the right action through the left action. -/
  χ (c : C) (m : M) (d : D) : (c ⊙ₗ m) ⊙ᵣ d ≅ c ⊙ₗ (m ⊙ᵣ d)
  /-- Joint naturality in the two actors and the module object. -/
  naturality {c c' : C} {m m' : M} {d d' : D}
      (f : c ⟶ c') (h : m ⟶ m') (g : d ⟶ d') :
    ((f ⊙ₗₘ h) ⊙ᵣₘ g) ≫ (χ c' m' d').hom =
      (χ c m d).hom ≫ (f ⊙ₗₘ (h ⊙ᵣₘ g))
  /-- Compatibility with the left action associator. -/
  pentagonLeft (c c' : C) (m : M) (d : D) :
    (χ (c ⊗ c') m d).hom ≫ (αₗ c c' (m ⊙ᵣ d)).hom =
      (αₗ c c' m).hom ⊵ᵣ d ≫ (χ c (c' ⊙ₗ m) d).hom ≫
        c ⊴ₗ (χ c' m d).hom
  /-- Compatibility with the right action associator. -/
  pentagonRight (c : C) (m : M) (d d' : D) :
    (χ c m (d ⊗ d')).hom ≫ c ⊴ₗ (αᵣ m d d').hom =
      (αᵣ (c ⊙ₗ m) d d').hom ≫ (χ c m d).hom ⊵ᵣ d' ≫
        (χ c (m ⊙ᵣ d) d').hom
  /-- Compatibility with the right action unit. -/
  unitRight (c : C) (m : M) :
    (χ c m (𝟙_ D)).hom ≫ c ⊴ₗ (ρᵣ m).hom = (ρᵣ (c ⊙ₗ m)).hom
  /-- Compatibility with the left action unit. -/
  unitLeft (m : M) (d : D) :
    (χ (𝟙_ C) m d).hom ≫ (λₗ (m ⊙ᵣ d)).hom = (λₗ m).hom ⊵ᵣ d

attribute [reassoc] BimoduleAction.naturality BimoduleAction.pentagonLeft
  BimoduleAction.pentagonRight BimoduleAction.unitRight BimoduleAction.unitLeft

variable {C D M}

/-- A monoidal category is a bimodule category over itself, with the associator as middle
associativity constraint. -/
instance regularBimoduleAction : BimoduleAction C C C where
  χ c m d := α_ c m d
  naturality f h g := by simp
  pentagonLeft c c' m d := by
    simp only [selfLeftAction_actionAssocIso, selfRightAction_actionHomLeft,
      selfLeftAction_actionHomRight]
    monoidal
  pentagonRight c m d d' := by
    simp only [selfRightAction_actionAssocIso_hom, selfRightAction_actionHomLeft,
      selfLeftAction_actionHomRight]
    monoidal
  unitRight c m := by
    simp only [selfRightAction_actionUnitIso, selfLeftAction_actionHomRight]
    monoidal
  unitLeft m d := by
    simp only [selfLeftAction_actionUnitIso, selfRightAction_actionHomLeft]
    monoidal

/-- The middle associativity constraint of the regular bimodule is the associator. -/
@[simp]
theorem regularBimoduleAction_χ (c m d : C) : BimoduleAction.χ c m d = α_ c m d := (rfl)

variable [BimoduleAction C D M]

namespace BimoduleAction

/-- Naturality of the mixed comparison in the right actor. -/
@[reassoc]
theorem naturalityRight (c : C) (m : M) {d d' : D} (g : d ⟶ d') :
    (c ⊙ₗ m) ⊴ᵣ g ≫ (χ c m d').hom = (χ c m d).hom ≫ c ⊴ₗ (m ⊴ᵣ g) := by
  simpa using naturality (𝟙 c) (𝟙 m) g

/-- Naturality of the inverse mixed comparison in the right actor. -/
@[reassoc]
theorem naturalityRight_inv (c : C) (m : M) {d d' : D} (g : d ⟶ d') :
    c ⊴ₗ (m ⊴ᵣ g) ≫ (χ c m d').inv = (χ c m d).inv ≫ (c ⊙ₗ m) ⊴ᵣ g := by
  rw [Iso.comp_inv_eq, Category.assoc, naturalityRight, Iso.inv_hom_id_assoc]

/-- Naturality of the mixed comparison in the left actor. -/
@[reassoc]
theorem naturalityLeft {c c' : C} (f : c ⟶ c') (m : M) (d : D) :
    (f ⊵ₗ m) ⊵ᵣ d ≫ (χ c' m d).hom = (χ c m d).hom ≫ f ⊵ₗ (m ⊙ᵣ d) := by
  simpa using naturality f (𝟙 m) (𝟙 d)

/-- Naturality of the inverse mixed comparison in the left actor. -/
@[reassoc]
theorem naturalityLeft_inv {c c' : C} (f : c ⟶ c') (m : M) (d : D) :
    f ⊵ₗ (m ⊙ᵣ d) ≫ (χ c' m d).inv = (χ c m d).inv ≫ (f ⊵ₗ m) ⊵ᵣ d := by
  rw [Iso.comp_inv_eq, Category.assoc, naturalityLeft, Iso.inv_hom_id_assoc]

/-- Naturality of the mixed comparison in the module object. -/
@[reassoc]
theorem naturalityModule (c : C) {m m' : M} (h : m ⟶ m') (d : D) :
    (c ⊴ₗ h) ⊵ᵣ d ≫ (χ c m' d).hom = (χ c m d).hom ≫ c ⊴ₗ (h ⊵ᵣ d) := by
  simpa using naturality (𝟙 c) h (𝟙 d)

/-- Naturality of the inverse mixed comparison in the module object. -/
@[reassoc]
theorem naturalityModule_inv (c : C) {m m' : M} (h : m ⟶ m') (d : D) :
    c ⊴ₗ (h ⊵ᵣ d) ≫ (χ c m' d).inv = (χ c m d).inv ≫ (c ⊴ₗ h) ⊵ᵣ d := by
  rw [Iso.comp_inv_eq, Category.assoc, naturalityModule, Iso.inv_hom_id_assoc]

/-- The right mixed pentagon with the mixed comparisons inverted. -/
@[reassoc]
theorem pentagonRight_inv (c : C) (m : M) (d e : D) :
    (χ c m (d ⊗ e)).inv ≫ (αᵣ (c ⊙ₗ m) d e).hom =
      c ⊴ₗ (αᵣ m d e).hom ≫ (χ c (m ⊙ᵣ d) e).inv ≫ (χ c m d).inv ⊵ᵣ e := by
  rw [← cancel_epi (χ c m (d ⊗ e)).hom]
  simp only [Iso.hom_inv_id_assoc]
  rw [pentagonRight_assoc]
  simp only [Iso.hom_inv_id_assoc, MonoidalRightAction.hom_inv_actionHomLeft,
    Category.comp_id]

/-- The left mixed pentagon with the mixed comparisons inverted. -/
@[reassoc]
theorem pentagonLeft_inv (c c' : C) (m : M) (d : D) :
    (αₗ c c' (m ⊙ᵣ d)).hom ≫ c ⊴ₗ (χ c' m d).inv ≫ (χ c (c' ⊙ₗ m) d).inv =
      (χ (c ⊗ c') m d).inv ≫ (αₗ c c' m).hom ⊵ᵣ d := by
  rw [← cancel_epi (χ (c ⊗ c') m d).hom]
  simp only [Iso.hom_inv_id_assoc]
  rw [pentagonLeft_assoc]
  simp only [MonoidalLeftAction.actionHomRight_hom_inv_assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- The right unit triangle for the inverse mixed comparison. -/
@[reassoc]
theorem inv_comp_unitRight (c : C) (m : M) :
    (χ c m (𝟙_ D)).inv ≫ (ρᵣ (c ⊙ₗ m)).hom = c ⊴ₗ (ρᵣ m).hom := by
  rw [Iso.inv_comp_eq, unitRight]

/-- The left unit triangle for the inverse mixed comparison. -/
@[reassoc]
theorem inv_comp_unitLeft (m : M) (d : D) :
    (χ (𝟙_ C) m d).inv ≫ (λₗ m).hom ⊵ᵣ d = (λₗ (m ⊙ᵣ d)).hom := by
  rw [Iso.inv_comp_eq, unitLeft]

end BimoduleAction

end TauCeti
