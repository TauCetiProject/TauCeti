/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.MorphismProperty.Retract
public import Mathlib.CategoryTheory.ObjectProperty.Retract
public import TauCeti.CategoryTheory.Monoidal.Functor.RightMod
import Mathlib.CategoryTheory.Adjunction.FullyFaithful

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
* `CategoryTheory.Adjunction.unitRetractionApp`: the retraction `G (F X) ⟶ X` at one object `X`.
* `CategoryTheory.Adjunction.unitRetraction`: the natural retraction `G (F X) ⟶ X`.

## Main results

* `CategoryTheory.Adjunction.unit_comp_unitRetraction`: it is a retraction of the unit.
* `CategoryTheory.Adjunction.faithful_of_unit_comp_eq_id` and
  `CategoryTheory.Adjunction.reflectsIsomorphisms_of_unit_comp_eq_id`: the consequences of a natural
  retraction of the unit, for an arbitrary adjunction.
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

section Split

variable {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
  {s : F ⋙ G ⟶ 𝟭 C} (hs : adj.unit ≫ s = 𝟙 (𝟭 C))

include adj hs

/-- A left adjoint is faithful if the unit of the adjunction has a natural retraction. -/
theorem faithful_of_unit_comp_eq_id : F.Faithful :=
  have (X : C) : Mono (adj.unit.app X) := mono_of_mono_fac (congr_app hs X)
  adj.faithful_L_of_mono_unit_app

/-- A left adjoint reflects isomorphisms if the unit of the adjunction has a natural retraction. A
morphism `f` is then a retract of `G (F f)`. -/
theorem reflectsIsomorphisms_of_unit_comp_eq_id : F.ReflectsIsomorphisms where
  reflects {_ _} f _ :=
    (MorphismProperty.isomorphisms C).of_retract
      (((evaluation C C).map f).retractArrowApp (Retract.mk adj.unit s hs))
      (inferInstanceAs (IsIso (G.map (F.map f))))

end Split

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {F : C ⥤ D} {G : D ⥤ C} [G.LaxMonoidal] (adj : F ⊣ G)

/-- The comparison morphism `X ⊗ G (𝟙_ D) ⟶ G (F X)` of the projection formula. It is the unit of
the adjunction on `X`, followed by the right action of `G (𝟙_ D)` on `G (F X)`. -/
def tensorUnitComparison (X : C) : X ⊗ G.obj (𝟙_ D) ⟶ G.obj (F.obj X) :=
  adj.unit.app X ▷ G.obj (𝟙_ D) ≫ G.rightUnitAction (F.obj X)

/-- The definition of the comparison morphism. -/
theorem tensorUnitComparison_def (X : C) : adj.tensorUnitComparison X =
    adj.unit.app X ▷ G.obj (𝟙_ D) ≫ G.rightUnitAction (F.obj X) :=
  (rfl)

/-- The comparison morphism is natural. -/
@[reassoc]
theorem tensorUnitComparison_naturality {X Y : C} (f : X ⟶ Y) :
    f ▷ G.obj (𝟙_ D) ≫ adj.tensorUnitComparison Y =
      adj.tensorUnitComparison X ≫ G.map (F.map f) := by
  have h : f ▷ G.obj (𝟙_ D) ≫ adj.unit.app Y ▷ G.obj (𝟙_ D) =
      adj.unit.app X ▷ G.obj (𝟙_ D) ≫ G.map (F.map f) ▷ G.obj (𝟙_ D) :=
    (Functor.whiskerRight adj.unit (tensorRight (G.obj (𝟙_ D)))).naturality f
  rw [tensorUnitComparison_def, tensorUnitComparison_def, reassoc_of% h, Category.assoc,
    G.rightUnitAction_naturality (F.map f)]

/-- On the lax unit of `G`, the comparison morphism is the unit of the adjunction. -/
@[reassoc (attr := simp)]
theorem whiskerLeft_ε_comp_tensorUnitComparison (X : C) :
    X ◁ ε G ≫ adj.tensorUnitComparison X = (ρ_ X).hom ≫ adj.unit.app X := by
  have h : X ◁ ε G ≫ adj.unit.app X ▷ G.obj (𝟙_ D) =
      adj.unit.app X ▷ 𝟙_ C ≫ G.obj (F.obj X) ◁ ε G := whisker_exchange _ _
  rw [tensorUnitComparison_def, reassoc_of% h, G.rightUnitAction_unit]
  exact rightUnitor_naturality (adj.unit.app X)

section Object

variable (r : G.obj (𝟙_ D) ⟶ 𝟙_ C) (X : C) [IsIso (adj.tensorUnitComparison X)]

/-- The morphism `G (F X) ⟶ X` that a morphism `r : G (𝟙_ D) ⟶ 𝟙_ C` gives, if the projection
formula is true for the object `X`. -/
noncomputable def unitRetractionApp : G.obj (F.obj X) ⟶ X :=
  inv (adj.tensorUnitComparison X) ≫ X ◁ r ≫ (ρ_ X).hom

/-- The definition of the retraction at `X`. -/
theorem unitRetractionApp_def : adj.unitRetractionApp r X =
    inv (adj.tensorUnitComparison X) ≫ X ◁ r ≫ (ρ_ X).hom :=
  (rfl)

/-- The retraction at `X`, composed with the comparison morphism, is the action of `r` on the second
factor. -/
@[reassoc (attr := simp)]
theorem tensorUnitComparison_comp_unitRetractionApp :
    adj.tensorUnitComparison X ≫ adj.unitRetractionApp r X = X ◁ r ≫ (ρ_ X).hom :=
  IsIso.hom_inv_id_assoc _ _

variable {r}

/-- **The unit of the adjunction splits at `X`**, if it splits at the tensor unit and the projection
formula is true for `X`. -/
@[reassoc (attr := simp)]
theorem unit_app_comp_unitRetractionApp (hr : ε G ≫ r = 𝟙 (𝟙_ C)) :
    adj.unit.app X ≫ adj.unitRetractionApp r X = 𝟙 X := by
  rw [← cancel_epi (ρ_ X).hom, ← whiskerLeft_ε_comp_tensorUnitComparison_assoc,
    tensorUnitComparison_comp_unitRetractionApp, ← whiskerLeft_comp_assoc, hr]
  simp

end Object

variable [∀ X, IsIso (adj.tensorUnitComparison X)] (r : G.obj (𝟙_ D) ⟶ 𝟙_ C)

/-- The natural morphism `G (F X) ⟶ X` that a morphism `r : G (𝟙_ D) ⟶ 𝟙_ C` gives through the
projection formula. If `r` is a retraction of the lax unit, then this is a retraction of the unit of
the adjunction. -/
noncomputable def unitRetraction : F ⋙ G ⟶ 𝟭 C :=
  let e : tensorRight (G.obj (𝟙_ D)) ≅ F ⋙ G :=
    NatIso.ofComponents (fun X ↦ asIso (adj.tensorUnitComparison X))
      adj.tensorUnitComparison_naturality
  e.inv ≫ (curriedTensor C).flip.map r ≫ (rightUnitorNatIso C).hom

/-- The components of the natural retraction. -/
@[simp]
theorem unitRetraction_app (X : C) :
    (adj.unitRetraction r).app X = adj.unitRetractionApp r X :=
  (rfl)

variable {r}

/-- **The unit of the adjunction splits naturally**, if it splits at the tensor unit. -/
@[simp]
theorem unit_comp_unitRetraction (hr : ε G ≫ r = 𝟙 (𝟙_ C)) :
    adj.unit ≫ adj.unitRetraction r = 𝟙 (𝟭 C) := by
  ext X
  simp [hr]

variable (hr : ε G ≫ r = 𝟙 (𝟙_ C))

include adj hr

/-- **The left adjoint is faithful**, if the unit of the adjunction splits at the tensor unit. -/
theorem faithful_of_unit_retraction : F.Faithful :=
  adj.faithful_of_unit_comp_eq_id (adj.unit_comp_unitRetraction hr)

/-- **The left adjoint reflects isomorphisms**, if the unit of the adjunction splits at the tensor
unit. -/
theorem reflectsIsomorphisms_of_unit_retraction : F.ReflectsIsomorphisms :=
  adj.reflectsIsomorphisms_of_unit_comp_eq_id (adj.unit_comp_unitRetraction hr)

omit [∀ X, IsIso (adj.tensorUnitComparison X)] in
/-- **The objects in the image of the right adjoint generate under retracts**, if the unit of the
adjunction splits at the tensor unit: a property that is stable under retracts holds for `X` if it
holds for `G (F X)` and the projection formula is true for `X`. -/
theorem prop_of_prop_obj_obj (P : ObjectProperty C) [P.IsStableUnderRetracts] {X : C}
    [IsIso (adj.tensorUnitComparison X)] (hX : P (G.obj (F.obj X))) : P X :=
  P.prop_of_retract ⟨adj.unit.app X, adj.unitRetractionApp r X,
    adj.unit_app_comp_unitRetractionApp X hr⟩ hX

end CategoryTheory.Adjunction
