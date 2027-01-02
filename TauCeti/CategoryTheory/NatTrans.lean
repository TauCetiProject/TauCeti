/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.NatIso

/-!
# Natural transformations: object presentations and identity comparisons

Given a family of functors that covers the objects of a category up to isomorphism,
natural transformations specified on the family extend to a single transformation
if their components are natural for morphisms between objects from different stages.
When each such morphism lifts to a common stage, ordinary naturality there verifies
this condition. In particular, this extends compatible component maps in stage recovery.

The file also shows that natural transformations which agree on an object agree on every isomorphic
object (`CategoryTheory.NatTrans.app_eq_of_iso`).

For a natural isomorphism `e : 𝟭 C ≅ F`, the components of `e` and its inverse at `F.obj X`
are the images under `F` of their components at `X`; see `CategoryTheory.Iso.hom_app_obj_of_id`
and `CategoryTheory.Iso.inv_app_obj_of_id`.
-/

public noncomputable section

namespace CategoryTheory.NatTrans

/-- Two natural transformations that agree on an object agree on every isomorphic object. -/
lemma app_eq_of_iso {C D : Type*} [Category* C] [Category* D] {F G : C ⥤ D} (τ τ' : F ⟶ G)
    {X Y : C} (e : X ≅ Y) (h : τ.app X = τ'.app X) : τ.app Y = τ'.app Y := by
  rw [← cancel_epi (F.map e.hom), τ.naturality, τ'.naturality, h]

end CategoryTheory.NatTrans

namespace TauCeti

open CategoryTheory

variable {I C A : Type*} [Category* C] [Category* A]
variable {D : I → Type*} [∀ i, Category (D i)]

section CommonPresentations

variable [Category* I]
variable (u : ∀ i, D i ⥤ C)
variable (T : ∀ ⦃i j : I⦄, (i ⟶ j) → D i ⥤ D j)
variable (e : ∀ ⦃i j : I⦄ (a : i ⟶ j), T a ⋙ u j ≅ u i)

/-- Compatible components on stage presentations satisfy mixed naturality if each arrow
between presented objects can be expressed at a common later stage. -/
lemma stageNaturalOfCommonPresentations {P Q : C ⥤ A}
    (σ : ∀ i, u i ⋙ P ⟶ u i ⋙ Q)
    (compat : ∀ ⦃i j : I⦄ (a : i ⟶ j) (V : D i),
      (σ i).app V = P.map ((e a).inv.app V) ≫ (σ j).app ((T a).obj V) ≫
        Q.map ((e a).hom.app V))
    (hMor : ∀ ⦃i j : I⦄ (V : D i) (W : D j) (f : (u i).obj V ⟶ (u j).obj W),
      ∃ (k : I) (a : i ⟶ k) (b : j ⟶ k) (g : (T a).obj V ⟶ (T b).obj W),
        (u k).map g ≫ (e b).hom.app W = (e a).hom.app V ≫ f)
    {i j : I} (V : D i) (W : D j) (f : (u i).obj V ⟶ (u j).obj W) :
    P.map f ≫ (σ j).app W = (σ i).app V ≫ Q.map f := by
  obtain ⟨k, a, b, g, hg⟩ := hMor V W f
  have hf : f = (e a).inv.app V ≫ (u k).map g ≫ (e b).hom.app W := by
    rw [hg, ← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
  have hn := (σ k).naturality g
  simp only [Functor.comp_map] at hn
  have hb : P.map ((e b).hom.app W) ≫ P.map ((e b).inv.app W) = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.hom_inv_id_app, Functor.map_id]
  have ha : Q.map ((e a).hom.app V) ≫ Q.map ((e a).inv.app V) = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.hom_inv_id_app, Functor.map_id]
  rw [hf, compat b W, compat a V]
  simp only [Functor.map_comp, Category.assoc]
  rw [← Category.assoc (P.map ((e b).hom.app W)), hb,
    ← Category.assoc (Q.map ((e a).hom.app V)), ha]
  simp only [Category.id_comp]
  exact congrArg (fun l ↦ P.map ((e a).inv.app V) ≫ l) <|
    (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ Q.map ((e b).hom.app W)) hn).trans (Category.assoc _ _ _)

end CommonPresentations

/-- Extend transformations on an essentially covering family of functors. The mixed
naturality equations for all arrows between presented objects ensure that the extension
has the prescribed components, recorded by its subtype. -/
def extendOfObjectPresentations {P Q : C ⥤ A} (u : ∀ i, D i ⥤ C)
    (σ : ∀ i, u i ⋙ P ⟶ u i ⋙ Q)
    (hObj : ∀ X : C, ∃ i, ∃ V : D i, Nonempty ((u i).obj V ≅ X))
    (mixed : ∀ ⦃i j : I⦄ (V : D i) (W : D j)
      (f : (u i).obj V ⟶ (u j).obj W),
      P.map f ≫ (σ j).app W = (σ i).app V ≫ Q.map f) :
    {μ : P ⟶ Q // ∀ (i : I) (V : D i), μ.app ((u i).obj V) = (σ i).app V} := by
  classical
  choose stage U hU using hObj
  let iso (X : C) := (hU X).some
  let desc : P ⟶ Q :=
    { app X := P.map (iso X).inv ≫ (σ (stage X)).app (U X) ≫ Q.map (iso X).hom
      naturality X Y f := by
        apply (cancel_epi (P.map (iso X).hom)).mp
        apply (cancel_mono (Q.map (iso Y).inv)).mp
        have hx : P.map (iso X).hom ≫ P.map (iso X).inv = 𝟙 _ := by
          rw [← Functor.map_comp, Iso.hom_inv_id, Functor.map_id]
        have hy : Q.map (iso Y).hom ≫ Q.map (iso Y).inv = 𝟙 _ := by
          rw [← Functor.map_comp, Iso.hom_inv_id, Functor.map_id]
        have h := mixed (U X) (U Y) ((iso X).hom ≫ f ≫ (iso Y).inv)
        simp only [Category.assoc, hy]
        conv_rhs => rw [← Category.assoc, hx]
        have hleft : (σ (stage Y)).app (U Y) ≫ 𝟙 (Q.obj ((u (stage Y)).obj (U Y))) =
            (σ (stage Y)).app (U Y) := Category.comp_id _
        rw [hleft]
        have hright := Category.id_comp ((σ (stage X)).app (U X) ≫
          Q.map (iso X).hom ≫ Q.map f ≫ Q.map (iso Y).inv)
        simp only [Functor.map_comp, Category.assoc] at h
        exact h.trans hright.symm }
  refine ⟨desc, fun i V ↦ ?_⟩
  -- Unfold the component of the locally constructed transformation; it has no named equation.
  change P.map (iso ((u i).obj V)).inv ≫ _ ≫ Q.map (iso ((u i).obj V)).hom = _
  rw [← Category.assoc, mixed V _]
  simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id, Functor.map_id]
  exact Category.comp_id _

end TauCeti

namespace CategoryTheory.Iso

/-- A natural isomorphism from the identity commutes with its endofunctor on components. -/
theorem hom_app_obj_of_id
    {C : Type*} [Category* C] {F : C ⥤ C} (e : 𝟭 C ≅ F) (X : C) :
    e.hom.app (F.obj X) = F.map (e.hom.app X) := by
  exact (cancel_epi (e.hom.app X)).1 (e.hom.naturality (e.hom.app X))

/-- The inverse component of an identity comparison also commutes with its endofunctor. -/
theorem inv_app_obj_of_id
    {C : Type*} [Category* C] {F : C ⥤ C} (e : 𝟭 C ≅ F) (X : C) :
    e.inv.app (F.obj X) = F.map (e.inv.app X) := by
  apply (cancel_epi (e.hom.app (F.obj X))).1
  rw [Iso.hom_inv_id_app, Iso.hom_app_obj_of_id, ← F.map_comp,
    Iso.hom_inv_id_app, F.map_id]
  -- Only the identity functor's object aliases remain in the two identity morphisms.
  rfl

end CategoryTheory.Iso
