/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.CategoryTheory.Center.Basic
public import Mathlib.CategoryTheory.Functor.Category

/-!
# Excursion operators in the center of a category

Let `C` be a category, `W` a monoid and `I` an index type. A `FusedTensorAction C W I R₁ Rᵢ`
consists of a functor `T₁ : R₁ ⥤ (C ⥤ C)` for one factor, a functor `T : Rᵢ ⥤ (C ⥤ C)` for
`I` factors, a restriction functor `res : Rᵢ ⥤ R₁` to the diagonal, an action of `I → W` on `T`,
an identification `T₁ one ≅ 𝟭 C` of the unit and a natural isomorphism `res ⋙ T₁ ≅ T`, the
fusion. The identification of the unit and the fusion are inputs; they are not constructed here.

For an object `V` of `Rᵢ`, maps `x : one ⟶ res V` and `ξ : res V ⟶ one` and a tuple `γ : I → W`
the excursion operator is the composite
`𝟭 C ≅ T₁ one ⟶ T₁ (res V) ≅ T V ⟶ T V ≅ T₁ (res V) ⟶ T₁ one ≅ 𝟭 C`,
where the middle map is the action of `γ`. It is an element of `CatCenter C`.

## Main results

* `TauCeti.FusedTensorAction`: the data above.
* `TauCeti.FusedTensorAction.excursionOperator`: the operator, an element of `CatCenter C`.
* `TauCeti.FusedTensorAction.excursionOperator_app`: its component at an object.
* `TauCeti.FusedTensorAction.excursionOperator_one`: the operator at the trivial tuple.
* `TauCeti.FusedTensorAction.excursionOperator_eq_of_map`: the operator is unchanged by a map
  `V ⟶ V'` that carries `x` to `x'` and pulls `ξ'` back to `ξ`, when the tuples agree.
-/

public section

universe v u u₁ v₁ u₂ v₂ w

namespace TauCeti

open CategoryTheory

/-- A functor `T₁` for one factor and a functor `T` for `I` factors with values in `C ⥤ C`,
with an action of `I → W` on `T`, an identification of `T₁` at the unit with the identity
functor, and a fusion isomorphism `res ⋙ T₁ ≅ T`. The identification of the unit and the fusion
are inputs. -/
structure FusedTensorAction (C : Type u) [Category.{v} C] (W : Type w) [Monoid W]
    (I : Type*) (R₁ : Type u₁) [Category.{v₁} R₁] (Rᵢ : Type u₂) [Category.{v₂} Rᵢ] where
  /-- The unit object. -/
  one : R₁
  /-- The restriction to the diagonal. -/
  res : Rᵢ ⥤ R₁
  /-- The functor for one factor. -/
  T₁ : R₁ ⥤ (C ⥤ C)
  /-- The functor for `I` factors. -/
  T : Rᵢ ⥤ (C ⥤ C)
  /-- The action of tuples on `T`. -/
  act : (I → W) →* End T
  /-- The identification of `T₁` at the unit with the identity functor. -/
  unitIso : T₁.obj one ≅ 𝟭 C
  /-- The fusion isomorphism. -/
  fusion : res ⋙ T₁ ≅ T

namespace FusedTensorAction

variable {C : Type u} [Category.{v} C] {W : Type w} [Monoid W] {I : Type*}
  {R₁ : Type u₁} [Category.{v₁} R₁] {Rᵢ : Type u₂} [Category.{v₂} Rᵢ]
  (S : FusedTensorAction C W I R₁ Rᵢ)

/-- The excursion operator of `V`, `x`, `ξ` and `γ`: the composite of `x`, the action of `γ`
and `ξ` through the fusion, as an element of the center of `C`. -/
def excursionOperator (V : Rᵢ) (x : S.one ⟶ S.res.obj V) (ξ : S.res.obj V ⟶ S.one) (γ : I → W) :
    CatCenter C :=
  .of (S.unitIso.inv ≫ S.T₁.map x ≫ S.fusion.hom.app V ≫ (S.act γ).asHom.app V ≫
    S.fusion.inv.app V ≫ S.T₁.map ξ ≫ S.unitIso.hom)

/-- The component of the excursion operator at `X` is the composite of the components of its
factors at `X`. -/
lemma excursionOperator_app (V : Rᵢ) (x : S.one ⟶ S.res.obj V) (ξ : S.res.obj V ⟶ S.one)
    (γ : I → W) (X : C) :
    (S.excursionOperator V x ξ γ).app X =
      S.unitIso.inv.app X ≫ (S.T₁.map x).app X ≫ (S.fusion.hom.app V).app X ≫
        ((S.act γ).asHom.app V).app X ≫ (S.fusion.inv.app V).app X ≫ (S.T₁.map ξ).app X ≫
          S.unitIso.hom.app X := by
  simp [excursionOperator, CatCenter.app]

/-- At the trivial tuple the excursion operator comes from `x ≫ ξ`. -/
lemma excursionOperator_one (V : Rᵢ) (x : S.one ⟶ S.res.obj V) (ξ : S.res.obj V ⟶ S.one) :
    S.excursionOperator V x ξ 1 = .of (S.unitIso.inv ≫ S.T₁.map (x ≫ ξ) ≫ S.unitIso.hom) := by
  simp [excursionOperator]

/-- The excursion operator is unchanged along a map `g : V ⟶ V'` that carries `x` to `x'` and
satisfies `ξ = g ≫ ξ'`, when the tuples agree. -/
lemma excursionOperator_eq_of_map {V V' : Rᵢ} (g : V ⟶ V') (x : S.one ⟶ S.res.obj V)
    (ξ : S.res.obj V ⟶ S.one) (x' : S.one ⟶ S.res.obj V') (ξ' : S.res.obj V' ⟶ S.one)
    (γ : I → W) (hx : x ≫ S.res.map g = x') (hξ : S.res.map g ≫ ξ' = ξ) :
    S.excursionOperator V x ξ γ = S.excursionOperator V' x' ξ' γ := by
  have hf : S.fusion.hom.app V ≫ S.T.map g = S.T₁.map (S.res.map g) ≫ S.fusion.hom.app V' :=
    (S.fusion.hom.naturality g).symm
  have hfi : S.fusion.inv.app V ≫ S.T₁.map (S.res.map g) = S.T.map g ≫ S.fusion.inv.app V' := by
    simp
  have hact := ((S.act γ).asHom.naturality g).symm
  simp only [excursionOperator, ← hx, ← hξ, Functor.map_comp, Category.assoc]
  congr 1
  rw [reassoc_of% hfi, reassoc_of% hact, reassoc_of% hf]

end FusedTensorAction

end TauCeti
