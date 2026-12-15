/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Composition

/-!
# The enriched graph correspondence over a simplicial set

For a map `p : X ⟶ B`, the isomorphism `SSet.ihomOver.fstIso` identifies maps over `B` from
`X` to `B ⊗ Z` with maps from `X` to `Z`. Its inverse sends a map to its graph over `p`.
This file proves naturality in both variables for families with arbitrary simplicial
parameters.

The graph of the identity is the universal map from `X` over `B` to a constant family.
The graph correspondence supplies the slice side of a colimit comparison for left
fibrations. Identifying this with cocones requires a separate argument. Constant families
preserve enriched identities and composition.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory

universe u

namespace SSet.ihomOver

variable {B X Y Z P : SSet.{u}} {p : X ⟶ B} {q : Y ⟶ B}

/-- Enriched naturality of the graph correspondence in the source over the base. -/
lemma compHom_fstIso_hom (f : P ⟶ ihomOver q p) (g : P ⟶ ihomOver (fst B Z) q) :
    compHom f g ≫ (fstIso p Z).hom =
      lift (f ≫ (ihomOver q p).ι) (g ≫ (fstIso q Z).hom) ≫ MonoidalClosed.comp X Y Z := by
  apply uncurry_injective
  rw [uncurry_comp_fstIso_hom, homEquiv_compHom_coe, uncurry_lift_comp,
    uncurry_comp_fstIso_hom, homEquiv_apply_coe f, Category.assoc]

/-- The action of the constant family functor on simplicial mapping objects. -/
noncomputable def constMap (B Y Z : SSet.{u}) :
    (ihom Y).obj Z ⟶ ihomOver (fst B Z) (fst B Y) :=
  (MonoidalClosed.pre (snd B Y)).app Z ≫ (fstIso (fst B Y) Z).inv

/-- The second component of a constant family of maps is independent of the base point. -/
@[reassoc (attr := simp)]
lemma constMap_fstIso_hom (B Y Z : SSet.{u}) :
    constMap B Y Z ≫ (fstIso (fst B Y) Z).hom = (MonoidalClosed.pre (snd B Y)).app Z := by
  simp only [constMap, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- A family of constant-family maps preserves the base coordinate and acts on the second
coordinate by the original family. -/
lemma homEquiv_comp_constMap_coe (B : SSet.{u}) (g : P ⟶ (ihom Y).obj Z) :
    (homEquiv (g ≫ constMap B Y Z)).val =
      lift (fst (B ⊗ Y) P ≫ fst B Y) (snd B Y ▷ P ≫ uncurry g) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [(homEquiv _).property, lift_fst]
  · rw [← uncurry_comp_fstIso_hom, Category.assoc, constMap_fstIso_hom,
      uncurry_pre_app, lift_snd]

/-- The map corresponding to the constant family evaluates the second coordinate. -/
@[simp]
lemma homEquiv_constMap_coe (B Y Z : SSet.{u}) :
    (homEquiv (constMap B Y Z)).val =
      lift (fst (B ⊗ Y) ((ihom Y).obj Z) ≫ fst B Y)
        (snd B Y ▷ (ihom Y).obj Z ≫ (ihom.ev Y).app Z) := by
  simpa only [Category.id_comp, uncurry_id_eq_ev] using
    homEquiv_comp_constMap_coe B (𝟙 ((ihom Y).obj Z))

/-- Enriched naturality of the graph correspondence in the target. -/
lemma compHom_constMap_fstIso_hom (f : P ⟶ ihomOver (fst B Y) p) (g : P ⟶ (ihom Y).obj Z) :
    compHom f (g ≫ constMap B Y Z) ≫ (fstIso p Z).hom =
      lift (f ≫ (fstIso p Y).hom) g ≫ MonoidalClosed.comp X Y Z := by
  apply uncurry_injective
  rw [compHom_fstIso_hom, Category.assoc, constMap_fstIso_hom, uncurry_lift_comp,
    uncurry_pre_app, lift_whiskerRight_assoc, uncurry_lift_comp,
    uncurry_comp_fstIso_hom, homEquiv_apply_coe]

/-- The constant family functor preserves enriched identities. -/
@[reassoc (attr := simp)]
lemma id_constMap (B Y : SSet.{u}) :
    MonoidalClosed.id Y ≫ constMap B Y Y = id (fst B Y) := by
  rw [← cancel_mono (fstIso (fst B Y) Y).hom, Category.assoc, constMap_fstIso_hom]
  apply uncurry_injective
  rw [uncurry_pre_app, uncurry_comp_fstIso_hom, homEquiv_apply_coe]
  simp [rightUnitor_hom]

/-- The constant family functor preserves enriched composition. -/
@[reassoc]
lemma comp_constMap (B X Y Z : SSet.{u}) :
    MonoidalClosed.comp X Y Z ≫ constMap B X Z =
      (constMap B X Y ⊗ₘ constMap B Y Z) ≫ comp (fst B X) (fst B Y) (fst B Z) := by
  rw [← cancel_mono (fstIso (fst B X) Z).hom, Category.assoc, constMap_fstIso_hom,
    ← lift_fst_comp_snd_comp, lift_comp, compHom_constMap_fstIso_hom,
    Category.assoc, constMap_fstIso_hom]
  apply uncurry_injective
  rw [uncurry_pre_app, uncurry_lift_comp, uncurry_pre_app]
  rw [uncurry_comp_eq_lift, comp_lift_assoc, whiskerRight_snd]

/-- Every parametrized map to a constant family factors through the graph of the identity.
The unique factor is obtained by projecting onto the second component. -/
lemma compHom_id_fstIso_inv_constMap_iff (f : P ⟶ (ihom X).obj Z)
    (g : P ⟶ ihomOver (fst B Z) p) :
    compHom (toUnit P ≫ MonoidalClosed.id X ≫ (fstIso p X).inv) (f ≫ constMap B X Z) = g ↔
      f = g ≫ (fstIso p Z).hom := by
  rw [← cancel_mono (fstIso p Z).hom, compHom_constMap_fstIso_hom,
    Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [lift_toUnit_id_comp]

end SSet.ihomOver
