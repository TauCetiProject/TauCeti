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
parameters. Equivalently, the total space and the constant family form an enriched adjunction.

The graph of the identity is the universal map from `X` over `B` to a constant family.
For a left fibration this supplies the total-space side of the colimit comparison
with cocones on the associated diagram of spaces.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory

universe u

namespace SSet.ihomOver

variable {B X Y Z P : SSet.{u}} {p : X ⟶ B} {q : Y ⟶ B}

/-- The comparison forgets the first component of a family of maps into a product. -/
lemma uncurry_comp_fstIso_hom (f : P ⟶ ihomOver (fst B Y) p) :
    uncurry (f ≫ (fstIso p Y).hom) = (homEquiv f).val ≫ snd B Y := by
  rw [fstIso_hom, ← Category.assoc, uncurry_natural_right, homEquiv_apply_coe]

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
@[reassoc]
lemma constMap_fstIso_hom (B Y Z : SSet.{u}) :
    constMap B Y Z ≫ (fstIso (fst B Y) Z).hom = (MonoidalClosed.pre (snd B Y)).app Z := by
  simp only [constMap, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Enriched naturality of the graph correspondence in the target. -/
lemma compHom_constMap_fstIso_hom (f : P ⟶ ihomOver (fst B Y) p) (g : P ⟶ (ihom Y).obj Z) :
    compHom f (g ≫ constMap B Y Z) ≫ (fstIso p Z).hom =
      lift (f ≫ (fstIso p Y).hom) g ≫ MonoidalClosed.comp X Y Z := by
  apply uncurry_injective
  rw [compHom_fstIso_hom, Category.assoc, constMap_fstIso_hom, uncurry_lift_comp,
    uncurry_pre_app, lift_whiskerRight_assoc, uncurry_lift_comp,
    uncurry_comp_fstIso_hom, homEquiv_apply_coe]

/-- The constant family functor preserves enriched identities. -/
@[reassoc]
lemma id_constMap (B Y : SSet.{u}) :
    MonoidalClosed.id Y ≫ constMap B Y Y = id (fst B Y) := by
  rw [← cancel_mono (fstIso (fst B Y) Y).hom, Category.assoc, constMap_fstIso_hom]
  apply uncurry_injective
  rw [uncurry_pre_app, MonoidalClosed.id_eq, uncurry_curry, rightUnitor_hom,
    whiskerRight_fst, uncurry_comp_fstIso_hom, homEquiv_apply_coe,
    id_ι, MonoidalClosed.id_eq, uncurry_curry, rightUnitor_hom]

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
  have h := uncurry_lift_comp (fst ((ihom X).obj Y) ((ihom Y).obj Z)) (snd _ _)
  rw [lift_fst_snd, Category.id_comp] at h
  rw [h, comp_lift_assoc, whiskerRight_snd]

/-- The graph of the identity is the map over the base with components `p` and `𝟙 X`. -/
lemma homEquiv_id_fstIso_inv_coe (p : X ⟶ B) :
    (homEquiv (MonoidalClosed.id X ≫ (fstIso p X).inv)).val =
      fst X _ ≫ lift p (𝟙 X) := by
  rw [homEquiv_comp_coe, homEquiv_fstIso_inv_coe, comp_lift,
    whiskerLeft_fst_assoc, ← uncurry_eq, MonoidalClosed.id_eq, uncurry_curry,
    rightUnitor_hom, comp_lift, Category.comp_id]

/-- Every parametrized map to a constant family factors through the graph of the identity.
The unique factor is obtained by projecting onto the second component. -/
lemma compHom_id_fstIso_inv_constMap_iff (f : P ⟶ (ihom X).obj Z)
    (g : P ⟶ ihomOver (fst B Z) p) :
    compHom (toUnit P ≫ MonoidalClosed.id X ≫ (fstIso p X).inv) (f ≫ constMap B X Z) = g ↔
      f = g ≫ (fstIso p Z).hom := by
  rw [← cancel_mono (fstIso p Z).hom, compHom_constMap_fstIso_hom,
    Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have h : lift (toUnit P ≫ MonoidalClosed.id X) f ≫ MonoidalClosed.comp X X Z = f := by
    apply uncurry_injective
    rw [uncurry_lift_comp, uncurry_natural_left, MonoidalClosed.id_eq, uncurry_curry,
      rightUnitor_hom, whiskerLeft_fst, lift_fst_snd, Category.id_comp]
  rw [h]

end SSet.ihomOver
