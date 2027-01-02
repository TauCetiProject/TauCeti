/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.Iwahori.HeckeChain
public import TauCeti.AlgebraicGeometry.VectorBundle.Iwahori.Pullback
public import TauCeti.CategoryTheory.Monoidal.Action.FunctorCategory

/-!
# Line bundles act on chains of modifications of Iwahori bundles

Line bundles on a scheme `X` act on Iwahori bundles along closed subschemes `Dᵢ` of `X` by
tensoring every member, `(L ⊙ₗ E)(d) = L ⊗ E(d)`
(`TauCeti/AlgebraicGeometry/VectorBundle/Iwahori/Twist.lean`). This file shows that pullback of
Iwahori bundles is compatible with this action, and extends the action to chains
`E₀ ⤳ E₁ ⤳ ⋯ ⤳ E_m` of elementary modifications of Iwahori bundles, which are tensored bundle by
bundle.

## Main declarations

* `IwahoriBundle.pullbackLeftLinear`: for `g : X' ⟶ X` and `q : X ⟶ Y`, pullback along `g` is
  left-linear for the action of line bundles on `Y`, by isomorphisms
  `g^*(q^*L ⊙ₗ E) ≅ (g ≫ q)^*L ⊙ₗ g^*E`;
* the instance of `ObjectProperty.IsStableUnderLeftAction` for `IsIwahoriHeckeChain`: tensoring with
  a line bundle preserves chains of elementary modifications of Iwahori bundles, with their legs and
  signs. Hence line bundles act on `IwahoriHeckeChain`;
* `IwahoriHeckeChain.bundleFunctorLeftLinear`: the functors `C ↦ E_j` are left-linear.

## References

* Z. Yun and W. Zhang, *Shtukas and the Taylor expansion of L-functions (II)*, Section 3.1.
-/

public section

open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open Functor.LaxLeftLinear Functor.OplaxLeftLinear

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry
open FiniteLocallyFreeSheaf (FixedRank)

universe w w' u

noncomputable section

variable {S X : Scheme.{u}} {σ : Type w} {I : Type w'} {m n : ℕ} {D : σ → X.IdealSheafData}

namespace IwahoriBundle

section Pullback

variable {X' B B' Y : Scheme.{u}} {σ' : Type w'} {D' : σ' → X'.IdealSheafData} {g : X' ⟶ X}
  {π : X ⟶ B} {π' : X' ⟶ B'} {b : B' ⟶ B} (H : IsPullback g π' π b) (e : σ' → σ)
  [∀ i, Flat ((D (e i)).subschemeι ≫ π)] (hD : ∀ i, (D (e i)).comap g = D' i)
  {q : X ⟶ Y} {p : X' ⟶ Y} (w : g ≫ q = p)

/-- Pullback of Iwahori bundles along `g : X' ⟶ X` is left-linear for the action of line bundles on
`Y` through their pullbacks along `q : X ⟶ Y` and `g ≫ q`. -/
@[instance_reducible]
def pullbackLeftLinear :
    letI := (InvertibleSheaf.pullback q).restrictMonoidalLeftAction (IwahoriBundle D n)
    letI := (InvertibleSheaf.pullback p).restrictMonoidalLeftAction (IwahoriBundle D' n)
    (IwahoriBundle.pullback n H e hD).LeftLinear (InvertibleSheaf Y) :=
  letI := (InvertibleSheaf.pullback q).restrictMonoidalLeftAction X.Modules
  letI := (InvertibleSheaf.pullback p).restrictMonoidalLeftAction X'.Modules
  letI := InvertibleSheaf.pullbackModulesLeftLinear w
  haveI : ObjectProperty.IsStableUnderLeftAction (InvertibleSheaf Y) (IsIwahoriChain D n) :=
    ⟨fun L _ hF ↦ hF.comp_tensorLeft ((InvertibleSheaf.pullback q).obj L)⟩
  haveI : ObjectProperty.IsStableUnderLeftAction (InvertibleSheaf Y) (IsIwahoriChain D' n) :=
    ⟨fun L _ hF ↦ hF.comp_tensorLeft ((InvertibleSheaf.pullback p).obj L)⟩
  -- The pullback is a composite of left-linear functors, lifted to Iwahori bundles. The actions of
  -- line bundles on `Y` on Iwahori bundles are here the pointwise actions defined by the actions
  -- on modules. They agree by definition with those in the statement, for which the action of line
  -- bundles on `X` or `X'` is restricted after it is extended to functors.
  inferInstanceAs ((ObjectProperty.lift (IsIwahoriChain D' n)
    (ObjectProperty.ι (IsIwahoriChain D n) ⋙ (Functor.whiskeringLeft _ _ _).obj
        (Finsupp.mapDomain_mono (f := e) (α := ℤ)).functor ⋙
      (Functor.whiskeringRight _ _ _).obj (Scheme.Modules.pullback g))
    fun E ↦ E.property.comp_pullback H hD).LeftLinear (InvertibleSheaf Y))

/-! The next two lemmas are not `simp` lemmas, because `pullbackLeftLinear` and the actions in their
statements are not global instances. -/

/-- At every member, the lineator `δₗ` of `pullbackLeftLinear` is the comparison
`InvertibleSheaf.pullbackTensorModulesIsoOfEq`. -/
theorem pullbackLeftLinear_δₗ_hom_app (L : InvertibleSheaf Y) (E : IwahoriBundle D n)
    (d : σ' →₀ ℤ) :
    letI := (InvertibleSheaf.pullback q).restrictMonoidalLeftAction (IwahoriBundle D n)
    letI := (InvertibleSheaf.pullback p).restrictMonoidalLeftAction (IwahoriBundle D' n)
    letI := pullbackLeftLinear (n := n) H e hD w
    (δₗ (IwahoriBundle.pullback n H e hD) L E).hom.app d =
      (InvertibleSheaf.pullbackTensorModulesIsoOfEq w L (E.obj.obj (d.mapDomain e))).hom := by
  have h : (Scheme.Modules.pullback g).map (𝟙 _) ≫ (Scheme.Modules.pullback g).map (𝟙 _) ≫
      (InvertibleSheaf.pullbackTensorModulesIsoOfEq w L (E.obj.obj (d.mapDomain e))).hom =
        (InvertibleSheaf.pullbackTensorModulesIsoOfEq w L (E.obj.obj (d.mapDomain e))).hom := by
    simp
  -- By definition the lineator is the composite of those of the inclusion of Iwahori bundles and of
  -- the reindexing, which are identities, and that of the pullback of modules.
  exact (congrArg (_ ≫ _ ≫ ·) (InvertibleSheaf.pullbackModulesLeftLinear_δₗ w L _)).trans h

/-- At every member, the lineator `μₗ` of `pullbackLeftLinear` is the inverse of the comparison
`InvertibleSheaf.pullbackTensorModulesIsoOfEq`. -/
theorem pullbackLeftLinear_μₗ_hom_app (L : InvertibleSheaf Y) (E : IwahoriBundle D n)
    (d : σ' →₀ ℤ) :
    letI := (InvertibleSheaf.pullback q).restrictMonoidalLeftAction (IwahoriBundle D n)
    letI := (InvertibleSheaf.pullback p).restrictMonoidalLeftAction (IwahoriBundle D' n)
    letI := pullbackLeftLinear (n := n) H e hD w
    (μₗ (IwahoriBundle.pullback n H e hD) L E).hom.app d =
      (InvertibleSheaf.pullbackTensorModulesIsoOfEq w L (E.obj.obj (d.mapDomain e))).inv := by
  have h : ((InvertibleSheaf.pullbackTensorModulesIsoOfEq w L (E.obj.obj (d.mapDomain e))).inv ≫
      (Scheme.Modules.pullback g).map (𝟙 _)) ≫ (Scheme.Modules.pullback g).map (𝟙 _) =
        (InvertibleSheaf.pullbackTensorModulesIsoOfEq w L (E.obj.obj (d.mapDomain e))).inv := by
    simp
  -- As for `pullbackLeftLinear_δₗ_hom_app`.
  exact congr(($(InvertibleSheaf.pullbackModulesLeftLinear_μₗ w L _) ≫ _) ≫ _).trans h

end Pullback

end IwahoriBundle

variable {U : Fin m → X.Opens} {c : I → Fin m} {γ : I → (S ⟶ X)} {μ : I → ℤˣ}

/-- Tensoring with a line bundle takes chains of elementary modifications of Iwahori bundles to
such chains. -/
instance : ObjectProperty.IsStableUnderLeftAction (D := (σ →₀ ℤ) ⥤ ModificationChain n U)
    (InvertibleSheaf X) (IsIwahoriHeckeChain D n U c γ μ) where
  prop_actionObj L C hC :=
    { -- The `j`-th bundles of `L ⊙ₗ C` are the tensor products of `L` with those of `C`, by
      -- definition.
      isIwahoriChain j := by exact (hC.isIwahoriChain j).comp_tensorLeft L
      -- The chain `(L ⊙ₗ C)(d)` is `L ⊙ₗ C(d)`, by definition of the pointwise action.
      isElementaryOfSign d := ObjectProperty.prop_actionObj _ L (hC.isElementaryOfSign d) }

namespace IwahoriHeckeChain

variable (C : IwahoriHeckeChain D n U c γ μ)

/-! The following lemmas compute the structure isomorphisms of the action on chains on the
underlying modules. They are needed to check that a functor on chains which is not built from
left-linear functors, such as pullback along a base change, is left-linear. The structure
isomorphisms of the pointwise action and of its restriction to a full subcategory are those of the
action on `ModificationChain n U` at every `d`, by definition. The lemmas are not `simp` lemmas,
because `simp` proves them from the general lemmas on these actions. -/

/-- The associativity isomorphism of the action is the associator on every member of every
bundle. -/
theorem actionAssocIso_hom_hom_app_app_hom (L M : InvertibleSheaf X) (d : σ →₀ ℤ)
    (j : Fin (m + 1)) : (((αₗ L M C).hom.hom.app d).app j).hom =
      (α_ L.obj M.obj ((C.obj.obj d).bundle j).obj.obj).hom :=
  congr(($(ModificationChain.actionAssocIso_hom_app L M (C.obj.obj d) j)).hom)

/-- The inverse of the associativity isomorphism of the action is the inverse associator on every
member of every bundle. -/
theorem actionAssocIso_inv_hom_app_app_hom (L M : InvertibleSheaf X) (d : σ →₀ ℤ)
    (j : Fin (m + 1)) : (((αₗ L M C).inv.hom.app d).app j).hom =
      (α_ L.obj M.obj ((C.obj.obj d).bundle j).obj.obj).inv :=
  congr(($(ModificationChain.actionAssocIso_inv_app L M (C.obj.obj d) j)).hom)

/-- The unit isomorphism of the action is the left unitor on every member of every bundle. -/
theorem actionUnitIso_hom_hom_app_app_hom (d : σ →₀ ℤ) (j : Fin (m + 1)) :
    (((λₗ[InvertibleSheaf X] C).hom.hom.app d).app j).hom =
      (λ_ ((C.obj.obj d).bundle j).obj.obj).hom :=
  congr(($(ModificationChain.actionUnitIso_hom_app (C.obj.obj d) j)).hom)

/-- The inverse of the unit isomorphism of the action is the inverse left unitor on every member of
every bundle. -/
theorem actionUnitIso_inv_hom_app_app_hom (d : σ →₀ ℤ) (j : Fin (m + 1)) :
    (((λₗ[InvertibleSheaf X] C).inv.hom.app d).app j).hom =
      (λ_ ((C.obj.obj d).bundle j).obj.obj).inv :=
  congr(($(ModificationChain.actionUnitIso_inv_app (C.obj.obj d) j)).hom)

/-- The `j`-th Iwahori bundle of `L ⊙ₗ C` is `L ⊙ₗ E_j`: the functor `bundleFunctor` is
left-linear. -/
-- The functor is composition with `C ↦ E_j`, from chains of vector bundles to modules, lifted to
-- Iwahori bundles, by definition.
@[no_expose]
instance bundleFunctorLeftLinear (j : Fin (m + 1)) :
    (bundleFunctor D n U c γ μ j).LeftLinear (InvertibleSheaf X) :=
  inferInstanceAs ((ObjectProperty.lift (IsIwahoriChain D n)
    (ObjectProperty.ι (IsIwahoriHeckeChain D n U c γ μ) ⋙ (Functor.whiskeringRight _ _ _).obj
      (ModificationChain.bundleFunctor n U j ⋙ FixedRank.toFiniteLocallyFree X n ⋙
        ObjectProperty.ι _))
    fun C ↦ C.property.isIwahoriChain j).LeftLinear (InvertibleSheaf X))

private theorem bundleFunctorToModules_μₗ (j : Fin (m + 1)) (L : InvertibleSheaf X)
    (C : ModificationChain n U) :
    μₗ (ModificationChain.bundleFunctor n U j ⋙ FixedRank.toFiniteLocallyFree X n ⋙
      (Scheme.Modules.isFiniteLocallyFree X).ι) L C = 𝟙 _ := by
  simp only [Functor.LaxLeftLinear.comp_μₗ, ModificationChain.bundleFunctor_μₗ,
    CategoryTheory.Functor.map_id, ObjectProperty.ι_μₗ]
  -- The identities are those of `L ⊗ E_j`, written in different ways that agree by definition.
  exact (Category.comp_id _).trans (Category.comp_id _)

private theorem bundleFunctorToModules_δₗ (j : Fin (m + 1)) (L : InvertibleSheaf X)
    (C : ModificationChain n U) :
    δₗ (ModificationChain.bundleFunctor n U j ⋙ FixedRank.toFiniteLocallyFree X n ⋙
      (Scheme.Modules.isFiniteLocallyFree X).ι) L C = 𝟙 _ := by
  simp only [Functor.OplaxLeftLinear.comp_δₗ, ModificationChain.bundleFunctor_δₗ,
    CategoryTheory.Functor.map_id, ObjectProperty.ι_δₗ]
  -- As for `bundleFunctorToModules_μₗ`.
  exact (Category.id_comp _).trans (Category.id_comp _)

/-- The lineator `L ⊙ₗ E_j ⟶ (L ⊙ₗ C)_j` is the identity on every member. -/
@[simp]
theorem bundleFunctor_μₗ_hom_app (j : Fin (m + 1)) (L : InvertibleSheaf X) (d : σ →₀ ℤ) :
    (μₗ (bundleFunctor D n U c γ μ j) L C).hom.app d =
      𝟙 (L.obj ⊗ ((C.obj.obj d).bundle j).obj.obj) :=
  -- By definition the left-hand side is the lineator of `C ↦ E_j`, composed with the image of the
  -- lineator of the inclusion of the full subcategory, which is an identity.
  congr($(bundleFunctorToModules_μₗ j L (C.obj.obj d)) ≫ _).trans
    ((Category.id_comp _).trans (CategoryTheory.Functor.map_id
      (ModificationChain.bundleFunctor n U j ⋙ FixedRank.toFiniteLocallyFree X n ⋙
        ObjectProperty.ι _) (L ⊙ₗ C.obj.obj d)))

/-- The lineator `(L ⊙ₗ C)_j ⟶ L ⊙ₗ E_j` is the identity on every member. -/
@[simp]
theorem bundleFunctor_δₗ_hom_app (j : Fin (m + 1)) (L : InvertibleSheaf X) (d : σ →₀ ℤ) :
    (δₗ (bundleFunctor D n U c γ μ j) L C).hom.app d =
      𝟙 (L.obj ⊗ ((C.obj.obj d).bundle j).obj.obj) :=
  -- As for `bundleFunctor_μₗ_hom_app`.
  congr(_ ≫ $(bundleFunctorToModules_δₗ j L (C.obj.obj d))).trans
    ((Category.comp_id _).trans (CategoryTheory.Functor.map_id
      (ModificationChain.bundleFunctor n U j ⋙ FixedRank.toFiniteLocallyFree X n ⋙
        ObjectProperty.ι _) (L ⊙ₗ C.obj.obj d)))

end IwahoriHeckeChain

end

end TauCeti.AlgebraicGeometry
