/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.MorphismProperty.Retract
public import Mathlib.CategoryTheory.ObjectProperty.Retract

/-!
# Adjunctions between monoidal categories whose unit splits at the tensor unit

Let `F : C ⥤ D` be left adjoint to a lax monoidal functor `G : D ⥤ C` between monoidal categories.
There is a natural comparison morphism `X ⊗ G (𝟙_ D) ⟶ G (F X)`. The projection formula says that
it is an isomorphism. Let this be so, and let `r : G (𝟙_ D) ⟶ 𝟙_ C` be a retraction of the lax unit
`𝟙_ C ⟶ G (𝟙_ D)`. Then each object `X` is a natural retract of `G (F X)`. Thus `F` is faithful and
reflects isomorphisms, and the objects `G (F X)` generate `C` under retracts.

The model is the restriction `F` of representations to a subgroup of finite index, with the
induction `G`. If the index is invertible, then the average over the cosets is the retraction `r`.
Fargues and Scholze use this for the identity component `G°` of a group `G` with `|π₀ G|` prime
to `ℓ`.

## Main definitions

* `CategoryTheory.Adjunction.tensorUnitComparison`: the morphism `X ⊗ G (𝟙_ D) ⟶ G (F X)`.
* `CategoryTheory.Adjunction.unitRetraction`: the natural retraction `G (F X) ⟶ X`.

## Main results

* `CategoryTheory.Adjunction.unit_comp_unitRetraction`: it is a retraction of the unit.
* `CategoryTheory.Adjunction.faithful_of_unit_retraction` and
  `CategoryTheory.Adjunction.reflectsIsomorphisms_of_unit_retraction`: the functor `F` is faithful
  and reflects isomorphisms.
* `CategoryTheory.Adjunction.prop_of_prop_obj_obj`: a property of objects that is stable under
  retracts holds for `X` if it holds for `G (F X)`.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Definition VIII.5.4 and Proposition VIII.5.17](https://arxiv.org/abs/2102.13459)
-/

public section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

namespace CategoryTheory.Adjunction

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {F : C ⥤ D} {G : D ⥤ C} [G.LaxMonoidal] (adj : F ⊣ G)

/-- The comparison morphism `X ⊗ G (𝟙_ D) ⟶ G (F X)` of the projection formula. It is the unit of
the adjunction on `X`, followed by the lax structure of `G`. -/
def tensorUnitComparison (X : C) : X ⊗ G.obj (𝟙_ D) ⟶ G.obj (F.obj X) :=
  adj.unit.app X ▷ G.obj (𝟙_ D) ≫ μ G (F.obj X) (𝟙_ D) ≫ G.map (ρ_ (F.obj X)).hom

/-- The definition of the comparison morphism. -/
theorem tensorUnitComparison_def (X : C) : adj.tensorUnitComparison X =
    adj.unit.app X ▷ G.obj (𝟙_ D) ≫ μ G (F.obj X) (𝟙_ D) ≫ G.map (ρ_ (F.obj X)).hom :=
  (rfl)

/-- The comparison morphism is natural. -/
@[reassoc]
theorem tensorUnitComparison_naturality {X Y : C} (f : X ⟶ Y) :
    f ▷ G.obj (𝟙_ D) ≫ adj.tensorUnitComparison Y =
      adj.tensorUnitComparison X ≫ G.map (F.map f) := by
  have h : f ▷ G.obj (𝟙_ D) ≫ adj.unit.app Y ▷ G.obj (𝟙_ D) =
      adj.unit.app X ▷ G.obj (𝟙_ D) ≫ G.map (F.map f) ▷ G.obj (𝟙_ D) := by
    rw [← comp_whiskerRight, ← comp_whiskerRight]
    exact congrArg (· ▷ _) (adj.unit_naturality f).symm
  rw [tensorUnitComparison_def, tensorUnitComparison_def, reassoc_of% h, μ_natural_left_assoc,
    Category.assoc, Category.assoc, ← G.map_comp, ← G.map_comp, rightUnitor_naturality]

/-- On the lax unit of `G`, the comparison morphism is the unit of the adjunction. -/
@[reassoc (attr := simp)]
theorem whiskerLeft_ε_comp_tensorUnitComparison (X : C) :
    X ◁ ε G ≫ adj.tensorUnitComparison X = (ρ_ X).hom ≫ adj.unit.app X := by
  rw [tensorUnitComparison_def, whisker_exchange_assoc, ← rightUnitor_naturality]
  exact congrArg (adj.unit.app X ▷ 𝟙_ C ≫ ·)
    (Functor.LaxMonoidal.right_unitality G (F.obj X)).symm

variable [∀ X, IsIso (adj.tensorUnitComparison X)] (r : G.obj (𝟙_ D) ⟶ 𝟙_ C)

/-- The natural morphism `G (F X) ⟶ X` that a morphism `r : G (𝟙_ D) ⟶ 𝟙_ C` gives through the
projection formula. If `r` is a retraction of the lax unit, then this is a retraction of the unit of
the adjunction. -/
noncomputable def unitRetraction : F ⋙ G ⟶ 𝟭 C where
  app X := inv (adj.tensorUnitComparison X) ≫ X ◁ r ≫ (ρ_ X).hom
  naturality X Y f := by
    rw [Functor.comp_map, Functor.id_map, ← cancel_epi (adj.tensorUnitComparison X),
      ← tensorUnitComparison_naturality_assoc, IsIso.hom_inv_id_assoc, Category.assoc,
      Category.assoc, IsIso.hom_inv_id_assoc, ← whisker_exchange_assoc]
    exact congrArg (X ◁ r ≫ ·) (rightUnitor_naturality f)

/-- The retraction, composed with the comparison morphism, is the action of `r` on the second
factor. -/
@[reassoc (attr := simp)]
theorem tensorUnitComparison_comp_unitRetraction_app (X : C) :
    adj.tensorUnitComparison X ≫ (adj.unitRetraction r).app X = X ◁ r ≫ (ρ_ X).hom :=
  IsIso.hom_inv_id_assoc _ _

variable {r} (hr : ε G ≫ r = 𝟙 (𝟙_ C))

include adj hr

/-- **The unit of the adjunction splits naturally**, if it splits at the tensor unit. -/
theorem unit_comp_unitRetraction : adj.unit ≫ adj.unitRetraction r = 𝟙 (𝟭 C) := by
  ext X
  rw [NatTrans.comp_app, ← cancel_epi (ρ_ X).hom, ← whiskerLeft_ε_comp_tensorUnitComparison_assoc,
    tensorUnitComparison_comp_unitRetraction_app, ← whiskerLeft_comp_assoc, hr, whiskerLeft_id,
    Category.id_comp, NatTrans.id_app]
  exact (Category.comp_id _).symm

/-- The unit of the adjunction splits at each object. -/
@[reassoc]
theorem unit_app_comp_unitRetraction_app (X : C) :
    adj.unit.app X ≫ (adj.unitRetraction r).app X = 𝟙 X :=
  congr_app (adj.unit_comp_unitRetraction hr) X

/-- **The left adjoint is faithful**, if the unit of the adjunction splits at the tensor unit. -/
theorem faithful_of_unit_retraction : F.Faithful where
  map_injective {X Y f g} h := by
    rw [← Category.comp_id f, ← Category.comp_id g, ← adj.unit_app_comp_unitRetraction_app hr,
      ← adj.unit_naturality_assoc, ← adj.unit_naturality_assoc, h]

/-- **The left adjoint reflects isomorphisms**, if the unit of the adjunction splits at the tensor
unit. A morphism `f` is a retract of `G (F f)`. -/
theorem reflectsIsomorphisms_of_unit_retraction : F.ReflectsIsomorphisms where
  reflects {X Y} f _ := by
    let h : RetractArrow f (G.map (F.map f)) :=
      { i := Arrow.homMk (adj.unit.app X) (adj.unit.app Y) (adj.unit_naturality f)
        r := Arrow.homMk ((adj.unitRetraction r).app X) ((adj.unitRetraction r).app Y)
          ((adj.unitRetraction r).naturality f).symm
        retract := by
          ext
          · exact adj.unit_app_comp_unitRetraction_app hr X
          · exact adj.unit_app_comp_unitRetraction_app hr Y }
    exact (MorphismProperty.isomorphisms C).of_retract h (inferInstanceAs (IsIso _))

/-- **The objects in the image of the right adjoint generate under retracts**, if the unit of the
adjunction splits at the tensor unit: a property that is stable under retracts holds for `X` if it
holds for `G (F X)`. -/
theorem prop_of_prop_obj_obj (P : ObjectProperty C) [P.IsStableUnderRetracts] {X : C}
    (hX : P (G.obj (F.obj X))) : P X :=
  P.prop_of_retract ⟨adj.unit.app X, (adj.unitRetraction r).app X,
    adj.unit_app_comp_unitRetraction_app hr X⟩ hX

end CategoryTheory.Adjunction
