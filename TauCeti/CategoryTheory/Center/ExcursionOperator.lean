/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Center.Basic
public import Mathlib.CategoryTheory.Functor.Category

/-!
# Excursion operators in the center of a category

V. Lafforgue's excursion operators act on a space of automorphic forms: one creates a
representation of a power of the dual group from the trivial one, acts by a tuple of Galois
elements, and annihilates the representation again. Fargues and Scholze define the same operators
in the center of a category `C` with a Hecke action. Their values on all tuples are the excursion
data from which a Langlands parameter is reconstructed. This file constructs the operator from the
part of the Hecke action that its definition uses.

A `HeckeFusionDatum C M R₁ Rᵢ` consists of functors `T₁ : R₁ ⥤ (C ⥤ C)` and `T : Rᵢ ⥤ (C ⥤ C)`, a
functor `res : Rᵢ ⥤ R₁`, an action of a monoid `M` on `T`, an object `one` of `R₁` with an
isomorphism `T₁ one ≅ 𝟭 C`, and an isomorphism `res ⋙ T₁ ≅ T`. In the application, `R₁` and `Rᵢ`
are the representations of the dual group `Ĝ` and of its power `Ĝ ^ I`, `res` is the restriction
along the diagonal, `one` is the trivial representation, and `M` is the monoid of tuples `I → W`
of elements of the Weil group. The structure does not contain these conditions: `R₁` and `Rᵢ` are
arbitrary categories, and no monoidal structure is used.

For an object `V` of `Rᵢ`, maps `x : one ⟶ res V` and `ξ : res V ⟶ one` and an element `γ : M`
the excursion operator is the composite
`𝟭 C ≅ T₁ one ⟶ T₁ (res V) ≅ T V ⟶ T V ≅ T₁ (res V) ⟶ T₁ one ≅ 𝟭 C`,
where the middle map is the action of `γ`. It is an element of `CatCenter C`.

## Main results

* `TauCeti.HeckeFusionDatum`: the data above.
* `TauCeti.HeckeFusionDatum.excursionOperator`: the operator, an element of `CatCenter C`.
* `TauCeti.HeckeFusionDatum.excursionOperator_app`: its component at an object.
* `TauCeti.HeckeFusionDatum.excursionOperator_one`: the operator at `γ = 1`.
* `TauCeti.HeckeFusionDatum.excursionOperator_eq_of_map`: the operator is unchanged by a map
  `V ⟶ V'` that carries `x` to `x'` and pulls `ξ'` back to `ξ`.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), 719–891.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), Definition VIII.4.2.
-/

public section

universe v u u₁ v₁ u₂ v₂ w

namespace TauCeti

open CategoryTheory

/-- The unit and the fusion of a Hecke action on `C`: functors `T₁` and `T` with values in `C ⥤ C`,
an action of a monoid `M` on `T`, an object `one` that `T₁` sends to the identity functor, and an
isomorphism `res ⋙ T₁ ≅ T`. The isomorphisms are part of the data. The structure does not ask for
compatibility with tensor products. -/
structure HeckeFusionDatum (C : Type u) [Category.{v} C] (M : Type w) [Monoid M]
    (R₁ : Type u₁) [Category.{v₁} R₁] (Rᵢ : Type u₂) [Category.{v₂} Rᵢ] where
  /-- An object of `R₁`. In the application it is the trivial representation of `Ĝ`. -/
  one : R₁
  /-- A functor from `Rᵢ` to `R₁`. In the application it is the restriction of representations
  along the diagonal `Ĝ → Ĝ ^ I`. -/
  res : Rᵢ ⥤ R₁
  /-- The action of the objects of `R₁` on `C`. -/
  T₁ : R₁ ⥤ (C ⥤ C)
  /-- The action of the objects of `Rᵢ` on `C`. -/
  T : Rᵢ ⥤ (C ⥤ C)
  /-- The action of `M` on `T`. -/
  act : M →* End T
  /-- The object `one` acts as the identity functor. -/
  unitIso : T₁.obj one ≅ 𝟭 C
  /-- The fusion isomorphism: `V` acts in the same way as `res V`. -/
  fusion : res ⋙ T₁ ≅ T

namespace HeckeFusionDatum

variable {C : Type u} [Category.{v} C] {M : Type w} [Monoid M]
  {R₁ : Type u₁} [Category.{v₁} R₁] {Rᵢ : Type u₂} [Category.{v₂} Rᵢ]
  (S : HeckeFusionDatum C M R₁ Rᵢ)

/-- The **excursion operator** of `V`, `x`, `ξ` and `γ`: the composite of `x`, the action of `γ`
and `ξ` through the fusion, as an element of the center of `C`. This is the operator of
Fargues–Scholze, *Geometrization of the local Langlands correspondence*, Definition VIII.4.2. -/
def excursionOperator (V : Rᵢ) (x : S.one ⟶ S.res.obj V) (ξ : S.res.obj V ⟶ S.one) (γ : M) :
    CatCenter C :=
  .of (S.unitIso.inv ≫ S.T₁.map x ≫ S.fusion.hom.app V ≫ (S.act γ).asHom.app V ≫
    S.fusion.inv.app V ≫ S.T₁.map ξ ≫ S.unitIso.hom)

/-- The component of the excursion operator at `X` is the composite of the components of its
factors at `X`. -/
@[simp]
lemma excursionOperator_app (V : Rᵢ) (x : S.one ⟶ S.res.obj V) (ξ : S.res.obj V ⟶ S.one)
    (γ : M) (X : C) :
    (S.excursionOperator V x ξ γ).app X =
      S.unitIso.inv.app X ≫ (S.T₁.map x).app X ≫ (S.fusion.hom.app V).app X ≫
        ((S.act γ).asHom.app V).app X ≫ (S.fusion.inv.app V).app X ≫ (S.T₁.map ξ).app X ≫
          S.unitIso.hom.app X := by
  simp [excursionOperator, CatCenter.app]

/-- At `γ = 1` the excursion operator comes from `x ≫ ξ`. -/
@[simp]
lemma excursionOperator_one (V : Rᵢ) (x : S.one ⟶ S.res.obj V) (ξ : S.res.obj V ⟶ S.one) :
    S.excursionOperator V x ξ 1 = .of (S.unitIso.inv ≫ S.T₁.map (x ≫ ξ) ≫ S.unitIso.hom) := by
  simp [excursionOperator]

/-- The excursion operator is unchanged along a map `g : V ⟶ V'` that carries `x` to `x'` and
satisfies `ξ = res g ≫ ξ'`. -/
lemma excursionOperator_eq_of_map {V V' : Rᵢ} (g : V ⟶ V') (x : S.one ⟶ S.res.obj V)
    (ξ : S.res.obj V ⟶ S.one) (x' : S.one ⟶ S.res.obj V') (ξ' : S.res.obj V' ⟶ S.one)
    (γ : M) (hx : x ≫ S.res.map g = x') (hξ : S.res.map g ≫ ξ' = ξ) :
    S.excursionOperator V x ξ γ = S.excursionOperator V' x' ξ' γ := by
  have hf : S.fusion.hom.app V ≫ S.T.map g = S.T₁.map (S.res.map g) ≫ S.fusion.hom.app V' :=
    (S.fusion.hom.naturality g).symm
  have hfi : S.fusion.inv.app V ≫ S.T₁.map (S.res.map g) = S.T.map g ≫ S.fusion.inv.app V' := by
    simp
  have hact := ((S.act γ).asHom.naturality g).symm
  simp only [excursionOperator, ← hx, ← hξ, Functor.map_comp, Category.assoc]
  congr 1
  rw [reassoc_of% hfi, reassoc_of% hact, reassoc_of% hf]

end HeckeFusionDatum

end TauCeti
