/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.Representation.Monoidal
import TauCeti.CategoryTheory.Monoidal.Functor.LiftFaithful

/-!
# Tensor products of associated objects

Let `F` be a monoidal pseudofunctor to `Cat`, `G` a presheaf of groups on `Over S` and `γ` a
`1`-cocycle of `G` on a family of morphisms `f i : X i ⟶ S` along which `F` satisfies effective
descent. The functor `γ.associated` sends a representation `V` of `G` to the object over `S`
obtained by twisting the pullbacks of `V` by `γ` and descending. It is strong monoidal: the object
associated with `V ⊗ W` is the tensor product of those associated with `V` and `W`, and the object
associated with the unit is the unit.

On `X i` the associated object of `V` is identified with the pullback of `V`
(`OneCocycle.associatedCompMapIso`). There the comparison is the tensor product of the
identifications for `V` and `W`. The cocycle acts on `V ⊗ W` by the tensor product of its actions,
so these isomorphisms descend. Associativity and the unit laws are checked after pullback to the
family.

## Main results

* `CategoryTheory.PresheafOfGroups.OneCocycle.monoidalAssociated`: the associated object functor is
  strong monoidal.
* `CategoryTheory.PresheafOfGroups.OneCocycle.isMonoidal_associatedCompMapIso_hom`: the
  identifications on each `X i` are compatible with tensor products.
* `CategoryTheory.PresheafOfGroups.OneCocycle.ε_comp_map_ε_comp_associatedCompMapIso_hom_app` and
  `CategoryTheory.PresheafOfGroups.OneCocycle.μ_comp_map_μ_comp_associatedCompMapIso_hom_app`: on
  each `X i` the comparison morphisms are those of the pullback functor. By
  `OneCocycle.associated_hom_ext` this determines them.
-/

public noncomputable section

universe t v v' u u'

open CategoryTheory Bicategory Opposite MonoidalCategory Pseudofunctor
open Representation Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open Pseudofunctor.LocallyDiscreteOpToCat

namespace CategoryTheory.PresheafOfGroups.OneCocycle

variable {C : Type u} [Category.{v} C] {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}} {S : C}
  {G : (Over S)ᵒᵖ ⥤ GrpCat.{v'}} {ι : Type t} {X : ι → C} {f : ∀ i, X i ⟶ S}

variable (γ : OneCocycle G fun i ↦ Over.mk (f i)) [(F.toDescentData f).IsEquivalence]
  [∀ X, MonoidalCategory (F.obj X)]
  [∀ {X Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y), (F.map f).toFunctor.Monoidal] [F.IsMonoidal]

/-- The object associated with the unit representation is the unit. -/
private def associatedUnitIso :
    𝟙_ (F.obj (.mk (op S))) ≅ γ.associated.obj (𝟙_ (F.Representation G)) :=
  -- The object underlying the unit representation is the unit by definition.
  γ.isoAssociated (𝟙_ (F.Representation G)) (fun _ ↦ Iso.refl _) fun _ _ _ _ _ _ _ _ ↦ by simp

/-- The object associated with `V ⊗ W` is the tensor product of those associated with `V` and
`W`. -/
private def associatedTensorIso (V W : F.Representation G) :
    γ.associated.obj V ⊗ γ.associated.obj W ≅ γ.associated.obj (V ⊗ W) :=
  -- The type ascription names the pullback of `(V ⊗ W).obj` as the value at `V ⊗ W` of the pullback
  -- after `forget F G`, which it is by definition.
  γ.isoAssociated (V ⊗ W)
    (fun i ↦ ((μIso (F.map (f i).op.toLoc).toFunctor _ _).symm ≪≫
      ((γ.associatedCompMapIso i).app V ⊗ᵢ (γ.associatedCompMapIso i).app W) ≪≫
        μIso (Representation.forget F G ⋙ (F.map (f i).op.toLoc).toFunctor) V W :
          _ ≅ (Representation.forget F G ⋙ (F.map (f i).op.toLoc).toFunctor).obj (V ⊗ W)))
    fun _ q _ _ f₁ f₂ hf₁ hf₂ ↦ by
      simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, μIso_inv, μIso_hom, Iso.app_hom,
        forget_comp_μ]
      -- Only the types differ. They name `V.obj` as `(forget F G).obj V`, equal by definition.
      exact pullHom_δ_comp_tensorHom_comp_μ_comp_action_hom q q f₁ f₂ hf₁ hf₂ hf₁ hf₂ _
        (γ.pullHom_associatedCompMapIso_hom_app_comp_action_hom V q f₁ f₂ hf₁ hf₂)
        (γ.pullHom_associatedCompMapIso_hom_app_comp_action_hom W q f₁ f₂ hf₁ hf₂)

private lemma ε_comp_map_associatedUnitIso_hom_comp (i : ι) :
    ε (F.map (f i).op.toLoc).toFunctor ≫
      (F.map (f i).op.toLoc).toFunctor.map γ.associatedUnitIso.hom ≫
        (γ.associatedCompMapIso i).hom.app (𝟙_ _) =
      ε (Representation.forget F G ⋙ (F.map (f i).op.toLoc).toFunctor) := by
  rw [forget_comp_ε, associatedUnitIso]
  -- The object underlying the unit representation is the unit by definition.
  exact (congrArg (_ ≫ ·) (γ.map_isoAssociated_hom_comp (𝟙_ _) _ _ i)).trans
    ((congrArg (_ ≫ ·) (Iso.refl_hom _)).trans (Category.comp_id _))

private lemma μ_comp_map_associatedTensorIso_hom_comp (V W : F.Representation G) (i : ι) :
    μ (F.map (f i).op.toLoc).toFunctor _ _ ≫
      (F.map (f i).op.toLoc).toFunctor.map (γ.associatedTensorIso V W).hom ≫
        (γ.associatedCompMapIso i).hom.app (V ⊗ W) =
      ((γ.associatedCompMapIso i).hom.app V ⊗ₘ (γ.associatedCompMapIso i).hom.app W) ≫
        μ (Representation.forget F G ⋙ (F.map (f i).op.toLoc).toFunctor) V W := by
  rw [associatedTensorIso]
  -- As above, only the types differ, by the two names of the object underlying `V ⊗ W`.
  refine (congrArg (_ ≫ ·) (γ.map_isoAssociated_hom_comp (V ⊗ W) _ _ i)).trans ?_
  simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, μIso_inv, μIso_hom, Iso.app_hom, μ_δ_assoc]

/-- **The object associated with a tensor product.** The functor `γ.associated` is strong monoidal:
the object associated with `V ⊗ W` is the tensor product of the objects associated with `V` and
`W`, and the object associated with the unit is the unit. -/
-- Use `ε_comp_map_ε_comp_associatedCompMapIso_hom_app` and its analogue for `μ`, which determine
-- the comparison morphisms.
@[no_expose]
instance monoidalAssociated : (γ.associated (F := F)).Monoidal :=
  (Functor.CoreMonoidal.ofJointlyFaithful ((F.faithful_toDescentData_iff f).1 inferInstance)
    γ.associatedCompMapIso γ.associatedUnitIso γ.associatedTensorIso
    γ.ε_comp_map_associatedUnitIso_hom_comp fun i V W ↦
      γ.μ_comp_map_associatedTensorIso_hom_comp V W i).toMonoidal

/-- The identification on `X i` of the object associated with `V` with the pullback of `V` is
compatible with tensor products. -/
instance isMonoidal_associatedCompMapIso_hom (i : ι) :
    NatTrans.IsMonoidal (γ.associatedCompMapIso (F := F) i).hom :=
  -- `monoidalAssociated` is given by `ofJointlyFaithful` by definition.
  Functor.CoreMonoidal.isMonoidal_ofJointlyFaithful _ _ _ _ _ _ i

/-- On `X i` the unit comparison of `γ.associated` is that of the pullback functor. For all `i`
together this determines it, by `associated_hom_ext`. -/
@[reassoc (attr := simp)]
lemma ε_comp_map_ε_comp_associatedCompMapIso_hom_app (i : ι) :
    ε (F.map (f i).op.toLoc).toFunctor ≫ (F.map (f i).op.toLoc).toFunctor.map (ε γ.associated) ≫
        (γ.associatedCompMapIso i).hom.app (𝟙_ (F.Representation G)) =
      ε (F.map (f i).op.toLoc).toFunctor := by
  have h := NatTrans.IsMonoidal.unit (τ := (γ.associatedCompMapIso (F := F) i).hom)
  rwa [Functor.LaxMonoidal.comp_ε, Category.assoc, forget_comp_ε] at h

/-- On `X i` the tensor comparison of `γ.associated` is that of the pullback functor. For all `i`
together this determines it, by `associated_hom_ext`. -/
@[reassoc (attr := simp)]
lemma μ_comp_map_μ_comp_associatedCompMapIso_hom_app (V W : F.Representation G) (i : ι) :
    μ (F.map (f i).op.toLoc).toFunctor (γ.associated.obj V) (γ.associated.obj W) ≫
      (F.map (f i).op.toLoc).toFunctor.map (μ γ.associated V W) ≫
        (γ.associatedCompMapIso i).hom.app (V ⊗ W) =
      ((γ.associatedCompMapIso i).hom.app V ⊗ₘ (γ.associatedCompMapIso i).hom.app W) ≫
        μ (F.map (f i).op.toLoc).toFunctor V.obj W.obj := by
  have h := NatTrans.IsMonoidal.tensor (τ := (γ.associatedCompMapIso (F := F) i).hom) V W
  rwa [Functor.LaxMonoidal.comp_μ, Category.assoc, forget_comp_μ] at h

end CategoryTheory.PresheafOfGroups.OneCocycle
