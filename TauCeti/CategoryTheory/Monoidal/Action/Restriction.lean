/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Action.End
public import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
import TauCeti.CategoryTheory.Monoidal.Action.Basic

/-!
# Restriction of an action along a monoidal functor

Let a monoidal category `C` act on the left on a category `D`, and let `G : B ⥤ C` be a monoidal
functor. Then `B` acts on `D` by `b ⊙ₗ X = G b ⊙ₗ X`. The associator and the unitor are those of the
action of `C`, composed with the comparisons of `G`. For a homomorphism `φ` of monoids and
`G = Discrete.monoidalFunctor φ` this is the restriction of a categorical action along `φ`.

A functor that is linear for `C` is linear for `B`, with the same lineators.

## Main definitions

* `CategoryTheory.Functor.restrictMonoidalLeftAction`: the restricted action, with formulas for its
  action on objects and morphisms, associator and unitor. Restriction is compatible with composition
  (`CategoryTheory.Functor.restrictMonoidalLeftAction_comp`).
* `CategoryTheory.Functor.restrictLeftLinear`: a left-linear functor for `C` as a left-linear
  functor for `B`, with the versions `restrictLaxLeftLinear` and `restrictOplaxLeftLinear`.
-/

public section

namespace CategoryTheory.Functor

open MonoidalCategory MonoidalLeftAction LaxLeftLinear OplaxLeftLinear

variable {B C : Type*} [Category* B] [MonoidalCategory B] [Category* C] [MonoidalCategory C]
  (G : B ⥤ C) [G.Monoidal]

section Action

variable (D : Type*) [Category* D] [MonoidalLeftAction C D]

attribute [local instance] endofunctorMonoidalCategory in
/-- The left action of `C` on `D`, restricted to `B` along a monoidal functor `G : B ⥤ C`. This is
not an instance, because `G` cannot be found from `B` and `D`. -/
-- The abbreviation lets the action of b reduce to the action of G.obj b.
abbrev restrictMonoidalLeftAction : MonoidalLeftAction B D :=
  actionOfMonoidalFunctorToEndofunctorMop (G ⋙ curriedActionMop C D)

/-- An object `b` acts as `G b`. -/
theorem restrictMonoidalLeftAction_actionLeft (b : B) :
    letI := G.restrictMonoidalLeftAction D
    actionLeft D b = actionLeft D (G.obj b) :=
  rfl

/-- The action of `b` on an object `X` is the action of `G.obj b` on `X`. -/
-- The generic simp rule for actions through endofunctors already rewrites this side.
theorem restrictMonoidalLeftAction_actionObj (b : B) (X : D) :
    letI := G.restrictMonoidalLeftAction D
    b ⊙ₗ X = G.obj b ⊙ₗ X :=
  rfl

variable {D}

/-- The action of `b` on a morphism `f` is the action of `G.obj b` on `f`. -/
-- The generic simp rule for actions through endofunctors already rewrites this side.
theorem restrictMonoidalLeftAction_actionHomRight (b : B) {X Y : D} (f : X ⟶ Y) :
    letI := G.restrictMonoidalLeftAction D
    b ⊴ₗ f = G.obj b ⊴ₗ f :=
  rfl

/-- A morphism `f` acts as `G f`. -/
theorem restrictMonoidalLeftAction_actionHomLeft {b b' : B} (f : b ⟶ b') (X : D) :
    letI := G.restrictMonoidalLeftAction D
    f ⊵ₗ X = G.map f ⊵ₗ X :=
  rfl

/-- The associator of the restricted action is that of the action of `C`, after the comparison
`G (b ⊗ b') ⟶ G b ⊗ G b'`. -/
theorem restrictMonoidalLeftAction_actionAssocIso_hom (b b' : B) (X : D) :
    letI := G.restrictMonoidalLeftAction D
    (αₗ b b' X).hom = OplaxMonoidal.δ G b b' ⊵ₗ X ≫ (αₗ (G.obj b) (G.obj b') X).hom := by
  simp only [actionOfMonoidalFunctorToEndofunctorMop_actionAssocIso_hom, OplaxMonoidal.comp_δ]
  -- The component of the unmopped composite is the composite of the components.
  rfl

/-- The inverse of the associator of the restricted action is that of the action of `C`, followed by
the comparison `G b ⊗ G b' ⟶ G (b ⊗ b')`. -/
theorem restrictMonoidalLeftAction_actionAssocIso_inv (b b' : B) (X : D) :
    letI := G.restrictMonoidalLeftAction D
    (αₗ b b' X).inv = (αₗ (G.obj b) (G.obj b') X).inv ≫ LaxMonoidal.μ G b b' ⊵ₗ X := by
  simp only [actionOfMonoidalFunctorToEndofunctorMop_actionAssocIso_inv, LaxMonoidal.comp_μ]
  -- The component of the unmopped composite is the composite of the components.
  rfl

/-- The unitor of the restricted action is that of the action of `C`, after the comparison
`G (𝟙_ B) ⟶ 𝟙_ C`. -/
theorem restrictMonoidalLeftAction_actionUnitIso_hom (X : D) :
    letI := G.restrictMonoidalLeftAction D
    (λₗ[B] X).hom = OplaxMonoidal.η G ⊵ₗ X ≫ (λₗ[C] X).hom := by
  simp only [actionOfMonoidalFunctorToEndofunctorMop_actionUnitIso_hom, OplaxMonoidal.comp_η]
  -- The component of the unmopped composite is the composite of the components.
  rfl

/-- The inverse of the unitor of the restricted action is that of the action of `C`, followed by the
comparison `𝟙_ C ⟶ G (𝟙_ B)`. -/
theorem restrictMonoidalLeftAction_actionUnitIso_inv (X : D) :
    letI := G.restrictMonoidalLeftAction D
    (λₗ[B] X).inv = (λₗ[C] X).inv ≫ LaxMonoidal.ε G ⊵ₗ X := by
  simp only [actionOfMonoidalFunctorToEndofunctorMop_actionUnitIso_inv, LaxMonoidal.comp_ε]
  -- The component of the unmopped composite is the composite of the components.
  rfl

/-- Restricting an action of `C` along `G ⋙ K` is restricting it along `K` and then along `G`. -/
theorem restrictMonoidalLeftAction_comp {C' : Type*} [Category* C'] [MonoidalCategory C']
    (K : C ⥤ C') [K.Monoidal] (E : Type*) [Category* E] [MonoidalLeftAction C' E] :
    (G ⋙ K).restrictMonoidalLeftAction E =
      letI := K.restrictMonoidalLeftAction E
      G.restrictMonoidalLeftAction E := by
  let := K.restrictMonoidalLeftAction E
  -- The actions on objects and on morphisms are the same by definition.
  refine MonoidalLeftAction.ext_toMonoidalLeftActionStruct (fun b b' X ↦ ?_) (fun X ↦ ?_) rfl
  · refine ((G ⋙ K).restrictMonoidalLeftAction_actionAssocIso_hom b b' X).trans
      (.trans ?_ (G.restrictMonoidalLeftAction_actionAssocIso_hom b b' X).symm)
    rw [restrictMonoidalLeftAction_actionAssocIso_hom, OplaxMonoidal.comp_δ, comp_actionHomLeft,
      Category.assoc]
    -- A morphism `f` acts through `K` as `K.map f`, by `restrictMonoidalLeftAction_actionHomLeft`.
    rfl
  · refine ((G ⋙ K).restrictMonoidalLeftAction_actionUnitIso_hom X).trans
      (.trans ?_ (G.restrictMonoidalLeftAction_actionUnitIso_hom X).symm)
    rw [restrictMonoidalLeftAction_actionUnitIso_hom, OplaxMonoidal.comp_η, comp_actionHomLeft,
      Category.assoc]
    -- A morphism `f` acts through `K` as `K.map f`, by `restrictMonoidalLeftAction_actionHomLeft`.
    rfl

end Action

variable {D E : Type*} [Category* D] [Category* E] [MonoidalLeftAction C D]
  [MonoidalLeftAction C E] (F : D ⥤ E)

/-- A lax left-linear functor for the action of `C` is lax left-linear for the restricted actions of
`B`, with the same lineators. -/
@[instance_reducible]
def restrictLaxLeftLinear [F.LaxLeftLinear C] :
    letI := G.restrictMonoidalLeftAction D
    letI := G.restrictMonoidalLeftAction E
    F.LaxLeftLinear B :=
  letI := G.restrictMonoidalLeftAction D
  letI := G.restrictMonoidalLeftAction E
  { μₗ b X := μₗ F (G.obj b) X
    μₗ_naturality_left f X := μₗ_naturality_left F (G.map f) X
    μₗ_naturality_right b _ _ f := by
      simpa only [restrictMonoidalLeftAction_actionHomRight,
        restrictMonoidalLeftAction_actionObj] using! μₗ_naturality_right F (G.obj b) f
    μₗ_associativity b b' X := by
      have h : μₗ F (G.obj (b ⊗ b')) X ≫
          F.map (OplaxMonoidal.δ G b b' ⊵ₗ X ≫ (αₗ (G.obj b) (G.obj b') X).hom) =
            (OplaxMonoidal.δ G b b' ⊵ₗ F.obj X ≫ (αₗ (G.obj b) (G.obj b') (F.obj X)).hom) ≫
              G.obj b ⊴ₗ μₗ F (G.obj b') X ≫ μₗ F (G.obj b) (G.obj b' ⊙ₗ X) := by
        rw [F.map_comp, ← μₗ_naturality_left_assoc, μₗ_associativity, Category.assoc]
      rw [restrictMonoidalLeftAction_actionAssocIso_hom,
        restrictMonoidalLeftAction_actionAssocIso_hom]
      simpa only [restrictMonoidalLeftAction_actionHomRight,
        restrictMonoidalLeftAction_actionObj] using! h
    μₗ_unitality X := by
      have h : OplaxMonoidal.η G ⊵ₗ F.obj X ≫ (λₗ (F.obj X)).hom =
          μₗ F (G.obj (𝟙_ B)) X ≫ F.map (OplaxMonoidal.η G ⊵ₗ X ≫ (λₗ X).hom) := by
        rw [F.map_comp, ← μₗ_naturality_left_assoc, ← μₗ_unitality]
      rw [restrictMonoidalLeftAction_actionUnitIso_hom,
        restrictMonoidalLeftAction_actionUnitIso_hom]
      exact h }

/-- An oplax left-linear functor for the action of `C` is oplax left-linear for the restricted
actions of `B`, with the same lineators. -/
@[instance_reducible]
def restrictOplaxLeftLinear [F.OplaxLeftLinear C] :
    letI := G.restrictMonoidalLeftAction D
    letI := G.restrictMonoidalLeftAction E
    F.OplaxLeftLinear B :=
  letI := G.restrictMonoidalLeftAction D
  letI := G.restrictMonoidalLeftAction E
  { δₗ b X := δₗ F (G.obj b) X
    δₗ_naturality_left f X := δₗ_naturality_left F (G.map f) X
    δₗ_naturality_right b _ _ f := by
      simpa only [restrictMonoidalLeftAction_actionHomRight,
        restrictMonoidalLeftAction_actionObj] using! δₗ_naturality_right F (G.obj b) f
    δₗ_associativity b b' X := by
      have h : δₗ F (G.obj (b ⊗ b')) X ≫
          OplaxMonoidal.δ G b b' ⊵ₗ F.obj X ≫ (αₗ (G.obj b) (G.obj b') (F.obj X)).hom =
            F.map (OplaxMonoidal.δ G b b' ⊵ₗ X ≫ (αₗ (G.obj b) (G.obj b') X).hom) ≫
              δₗ F (G.obj b) (G.obj b' ⊙ₗ X) ≫ G.obj b ⊴ₗ δₗ F (G.obj b') X := by
        rw [F.map_comp, ← δₗ_naturality_left_assoc, δₗ_associativity, Category.assoc]
      rw [restrictMonoidalLeftAction_actionAssocIso_hom,
        restrictMonoidalLeftAction_actionAssocIso_hom]
      simpa only [restrictMonoidalLeftAction_actionHomRight,
        restrictMonoidalLeftAction_actionObj] using! h
    δₗ_unitality_inv X := by
      have h : (λₗ (F.obj X)).inv ≫ LaxMonoidal.ε G ⊵ₗ F.obj X =
          F.map ((λₗ X).inv ≫ LaxMonoidal.ε G ⊵ₗ X) ≫ δₗ F (G.obj (𝟙_ B)) X := by
        rw [F.map_comp, Category.assoc, δₗ_naturality_left, δₗ_unitality_inv, Category.assoc]
      rw [restrictMonoidalLeftAction_actionUnitIso_inv,
        restrictMonoidalLeftAction_actionUnitIso_inv]
      exact h }

/-- A left-linear functor for the action of `C` is left-linear for the restricted actions of `B`,
with the same lineators. -/
@[instance_reducible]
def restrictLeftLinear [F.LeftLinear C] :
    letI := G.restrictMonoidalLeftAction D
    letI := G.restrictMonoidalLeftAction E
    F.LeftLinear B :=
  letI := G.restrictMonoidalLeftAction D
  letI := G.restrictMonoidalLeftAction E
  { G.restrictLaxLeftLinear F, G.restrictOplaxLeftLinear F with
    μₗ_comp_δₗ b X := LeftLinear.μₗ_comp_δₗ F (G.obj b) X
    δₗ_comp_μₗ b X := LeftLinear.δₗ_comp_μₗ F (G.obj b) X }

/-- The μₗ lineator at `b` is the original lineator at `G.obj b`. -/
@[simp]
theorem restrictLaxLeftLinear_μₗ [F.LaxLeftLinear C] (b : B) (X : D) :
    letI := G.restrictMonoidalLeftAction D
    letI := G.restrictMonoidalLeftAction E
    letI := G.restrictLaxLeftLinear F
    μₗ F b X = μₗ F (G.obj b) X := by
  rfl

/-- The δₗ lineator at `b` is the original lineator at `G.obj b`. -/
@[simp]
theorem restrictOplaxLeftLinear_δₗ [F.OplaxLeftLinear C] (b : B) (X : D) :
    letI := G.restrictMonoidalLeftAction D
    letI := G.restrictMonoidalLeftAction E
    letI := G.restrictOplaxLeftLinear F
    δₗ F b X = δₗ F (G.obj b) X := by
  rfl

/-- The μₗ lineator at `b` is the original lineator at `G.obj b`. -/
theorem restrictLeftLinear_μₗ [F.LeftLinear C] (b : B) (X : D) :
    letI := G.restrictMonoidalLeftAction D
    letI := G.restrictMonoidalLeftAction E
    letI := G.restrictLeftLinear F
    μₗ F b X = μₗ F (G.obj b) X := by
  rfl

/-- The δₗ lineator at `b` is the original lineator at `G.obj b`. -/
theorem restrictLeftLinear_δₗ [F.LeftLinear C] (b : B) (X : D) :
    letI := G.restrictMonoidalLeftAction D
    letI := G.restrictMonoidalLeftAction E
    letI := G.restrictLeftLinear F
    δₗ F b X = δₗ F (G.obj b) X := by
  rfl

end CategoryTheory.Functor
