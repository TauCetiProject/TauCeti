/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.Iwahori.HeckeChain
public import TauCeti.AlgebraicGeometry.VectorBundle.Iwahori.Pullback
public import TauCeti.CategoryTheory.Monoidal.Action.FunctorCategory
import TauCeti.CategoryTheory.Category.Basic

/-!
# Line bundles act on chains of modifications of Iwahori bundles

Line bundles on a scheme `X` act on Iwahori bundles along closed subschemes `Dᵢ` of `X` by
tensoring every member, `(L ⊙ₗ E)(d) = L ⊗ E(d)`
(`TauCeti/AlgebraicGeometry/VectorBundle/Iwahori/Twist.lean`). This file shows that pullback of
Iwahori bundles is compatible with this action, and extends the action to chains
`E₀ ⤳ E₁ ⤳ ⋯ ⤳ E_m` of elementary modifications of Iwahori bundles, which are tensored bundle by
bundle.

## Main declarations

* `IwahoriBundle.pullbackActionIso`: for `g : X' ⟶ X` and `q : X ⟶ Y`, the isomorphism
  `g^*(q^*L ⊙ₗ E) ≅ (g ≫ q)^*L ⊙ₗ g^*E`, for a line bundle `L` on `Y`;
* `IwahoriBundle.pullbackLeftLinear`: with these isomorphisms, pullback along `g` is left-linear
  for the action of line bundles on `Y`;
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

open Functor.OplaxMonoidal (δ η)

variable {X' B B' Y : Scheme.{u}} {σ' : Type w'} {D' : σ' → X'.IdealSheafData} {g : X' ⟶ X}
  {π : X ⟶ B} {π' : X' ⟶ B'} {b : B' ⟶ B} (H : IsPullback g π' π b) (e : σ' → σ)
  [∀ i, Flat ((D (e i)).subschemeι ≫ π)] (hD : ∀ i, (D (e i)).comap g = D' i)
  {q : X ⟶ Y} {p : X' ⟶ Y} (w : g ≫ q = p)

/-- Pullback along `g : X' ⟶ X` takes tensoring with the pullback of a line bundle `L` on `Y` to `X`
to tensoring with its pullback to `X'`, for a morphism `q : X ⟶ Y`. At every member this is
`InvertibleSheaf.pullbackTensorModulesIsoOfEq`. -/
def pullbackActionIso (L : InvertibleSheaf Y) (E : IwahoriBundle D n) :
    (IwahoriBundle.pullback n H e hD).obj ((InvertibleSheaf.pullback q).obj L ⊙ₗ E) ≅
      (InvertibleSheaf.pullback p).obj L ⊙ₗ (IwahoriBundle.pullback n H e hD).obj E :=
  ObjectProperty.isoMk _ (NatIso.ofComponents
    (fun d ↦ InvertibleSheaf.pullbackTensorModulesIsoOfEq w L (E.obj.obj (d.mapDomain e)))
    -- The maps of the two chains are tensor products with those of `E`, by definition.
    fun _ ↦ InvertibleSheaf.pullbackTensorModulesIsoOfEq_hom_naturality_right w L _)

/-- The members of `pullbackActionIso`. -/
@[simp]
theorem pullbackActionIso_hom_hom_app (L : InvertibleSheaf Y) (E : IwahoriBundle D n)
    (d : σ' →₀ ℤ) : (pullbackActionIso H e hD w L E).hom.hom.app d =
      (InvertibleSheaf.pullbackTensorModulesIsoOfEq w L (E.obj.obj (d.mapDomain e))).hom :=
  (rfl)

/-- The members of the inverse of `pullbackActionIso`. -/
@[simp]
theorem pullbackActionIso_inv_hom_app (L : InvertibleSheaf Y) (E : IwahoriBundle D n)
    (d : σ' →₀ ℤ) : (pullbackActionIso H e hD w L E).inv.hom.app d =
      (InvertibleSheaf.pullbackTensorModulesIsoOfEq w L (E.obj.obj (d.mapDomain e))).inv :=
  (rfl)

/-- The oplax part of `pullbackLeftLinear`. -/
@[instance_reducible]
private def pullbackOplaxLeftLinear :
    letI := (InvertibleSheaf.pullback q).restrictMonoidalLeftAction (IwahoriBundle D n)
    letI := (InvertibleSheaf.pullback p).restrictMonoidalLeftAction (IwahoriBundle D' n)
    (IwahoriBundle.pullback n H e hD).OplaxLeftLinear (InvertibleSheaf Y) :=
  letI := (InvertibleSheaf.pullback q).restrictMonoidalLeftAction (IwahoriBundle D n)
  letI := (InvertibleSheaf.pullback p).restrictMonoidalLeftAction (IwahoriBundle D' n)
  -- The members of the two sides of each axiom are those of the corresponding lemma on
  -- `InvertibleSheaf.pullbackTensorModulesIsoOfEq`, by definition.
  { δₗ L E := (pullbackActionIso H e hD w L E).hom
    δₗ_naturality_left u E := by
      ext d : 3
      exact InvertibleSheaf.pullbackTensorModulesIsoOfEq_hom_naturality_left w u _
    δₗ_naturality_right L _ _ φ := by
      ext d : 3
      exact InvertibleSheaf.pullbackTensorModulesIsoOfEq_hom_naturality_right w L _
    δₗ_associativity L M E := by
      rw [Functor.restrictMonoidalLeftAction_actionAssocIso_hom,
        Functor.restrictMonoidalLeftAction_actionAssocIso_hom]
      ext d : 3
      exact InvertibleSheaf.pullbackTensorModulesIsoOfEq_tensor w L M _
    δₗ_unitality_inv E := by
      have h : (pullbackActionIso H e hD w (𝟙_ _) E).hom ≫
          (λₗ[InvertibleSheaf Y] ((IwahoriBundle.pullback n H e hD).obj E)).hom =
            (IwahoriBundle.pullback n H e hD).map (λₗ[InvertibleSheaf Y] E).hom := by
        rw [Functor.restrictMonoidalLeftAction_actionUnitIso_hom,
          Functor.restrictMonoidalLeftAction_actionUnitIso_hom]
        ext d : 3
        exact InvertibleSheaf.pullbackTensorModulesIsoOfEq_unit w _
      exact (Iso.eq_inv_comp ((IwahoriBundle.pullback n H e hD).mapIso (λₗ E))).mpr
        ((Iso.comp_inv_eq _).mpr h.symm) }

private theorem isIso_pullbackOplaxLeftLinear_δₗ (L : InvertibleSheaf Y) (E : IwahoriBundle D n) :
    letI := (InvertibleSheaf.pullback q).restrictMonoidalLeftAction (IwahoriBundle D n)
    letI := (InvertibleSheaf.pullback p).restrictMonoidalLeftAction (IwahoriBundle D' n)
    letI := pullbackOplaxLeftLinear (n := n) H e hD w
    IsIso (δₗ (IwahoriBundle.pullback n H e hD) L E) :=
  (pullbackActionIso H e hD w L E).isIso_hom

/-- Pullback of Iwahori bundles along `g : X' ⟶ X` is left-linear for the action of line bundles on
`Y` through their pullbacks along `q : X ⟶ Y` and `g ≫ q`. -/
@[instance_reducible]
def pullbackLeftLinear :
    letI := (InvertibleSheaf.pullback q).restrictMonoidalLeftAction (IwahoriBundle D n)
    letI := (InvertibleSheaf.pullback p).restrictMonoidalLeftAction (IwahoriBundle D' n)
    (IwahoriBundle.pullback n H e hD).LeftLinear (InvertibleSheaf Y) :=
  letI := (InvertibleSheaf.pullback q).restrictMonoidalLeftAction (IwahoriBundle D n)
  letI := (InvertibleSheaf.pullback p).restrictMonoidalLeftAction (IwahoriBundle D' n)
  letI := pullbackOplaxLeftLinear (n := n) H e hD w
  haveI := isIso_pullbackOplaxLeftLinear_δₗ (n := n) H e hD w
  .ofOplaxLeftLinear _

/-- The lineators `δₗ` of `pullbackLeftLinear` are the comparisons `pullbackActionIso`. -/
theorem pullbackLeftLinear_δₗ (L : InvertibleSheaf Y) (E : IwahoriBundle D n) :
    letI := (InvertibleSheaf.pullback q).restrictMonoidalLeftAction (IwahoriBundle D n)
    letI := (InvertibleSheaf.pullback p).restrictMonoidalLeftAction (IwahoriBundle D' n)
    letI := pullbackLeftLinear (n := n) H e hD w
    δₗ (IwahoriBundle.pullback n H e hD) L E = (pullbackActionIso H e hD w L E).hom :=
  letI := (InvertibleSheaf.pullback q).restrictMonoidalLeftAction (IwahoriBundle D n)
  letI := (InvertibleSheaf.pullback p).restrictMonoidalLeftAction (IwahoriBundle D' n)
  letI := pullbackOplaxLeftLinear (n := n) H e hD w
  haveI := isIso_pullbackOplaxLeftLinear_δₗ (n := n) H e hD w
  congr(($(Functor.LeftLinear.ofOplaxLeftLinear_toOplaxLeftLinear (C := InvertibleSheaf Y)
    (IwahoriBundle.pullback n H e hD))).δₗ L E)

/-- The lineators `μₗ` of `pullbackLeftLinear` are the inverses of the comparisons
`pullbackActionIso`. -/
theorem pullbackLeftLinear_μₗ (L : InvertibleSheaf Y) (E : IwahoriBundle D n) :
    letI := (InvertibleSheaf.pullback q).restrictMonoidalLeftAction (IwahoriBundle D n)
    letI := (InvertibleSheaf.pullback p).restrictMonoidalLeftAction (IwahoriBundle D' n)
    letI := pullbackLeftLinear (n := n) H e hD w
    μₗ (IwahoriBundle.pullback n H e hD) L E = (pullbackActionIso H e hD w L E).inv :=
  letI := (InvertibleSheaf.pullback q).restrictMonoidalLeftAction (IwahoriBundle D n)
  letI := (InvertibleSheaf.pullback p).restrictMonoidalLeftAction (IwahoriBundle D' n)
  letI := pullbackOplaxLeftLinear (n := n) H e hD w
  haveI := isIso_pullbackOplaxLeftLinear_δₗ (n := n) H e hD w
  (Functor.LeftLinear.ofOplaxLeftLinear_μₗ (IwahoriBundle.pullback n H e hD) L E).trans
    (IsIso.Iso.inv_hom (pullbackActionIso H e hD w L E))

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
      isElementaryOfSign d := ObjectProperty.prop_actionObj _ L (hC.isElementaryOfSign d) }

namespace IwahoriHeckeChain

variable (C : IwahoriHeckeChain D n U c γ μ)

/-! The modules underlying the structure isomorphisms of the action on chains. -/

private theorem actionAssocIso_hom_hom_app_app_hom (L M : InvertibleSheaf X) (d : σ →₀ ℤ)
    (j : Fin (m + 1)) : (((αₗ L M C).hom.hom.app d).app j).hom =
      (α_ L.obj M.obj ((C.obj.obj d).bundle j).obj.obj).hom :=
  congr(($(ModificationChain.actionAssocIso_hom_app L M (C.obj.obj d) j)).hom)

private theorem actionUnitIso_hom_hom_app_app_hom (d : σ →₀ ℤ) (j : Fin (m + 1)) :
    (((λₗ[InvertibleSheaf X] C).hom.hom.app d).app j).hom =
      (λ_ ((C.obj.obj d).bundle j).obj.obj).hom :=
  congr(($(ModificationChain.actionUnitIso_hom_app (C.obj.obj d) j)).hom)

private theorem actionUnitIso_inv_hom_app_app_hom (d : σ →₀ ℤ) (j : Fin (m + 1)) :
    (((λₗ[InvertibleSheaf X] C).inv.hom.app d).app j).hom =
      (λ_ ((C.obj.obj d).bundle j).obj.obj).inv :=
  congr(($(ModificationChain.actionUnitIso_inv_app (C.obj.obj d) j)).hom)

/-- The `j`-th Iwahori bundle of `L ⊙ₗ C` is `L ⊙ₗ E_j`: the functor `bundleFunctor` is left-linear,
with identities at every member as lineators. -/
-- The members of the `j`-th bundle of `L ⊙ₗ C` are the tensor products of `L` with those of the
-- `j`-th bundle of `C`, by definition. So in the proofs naturality is `φ ≫ 𝟙 = 𝟙 ≫ φ`, and the
-- coherence axioms compare a morphism with itself.
@[no_expose]
instance bundleFunctorLeftLinear (j : Fin (m + 1)) :
    (bundleFunctor D n U c γ μ j).LeftLinear (InvertibleSheaf X) where
  μₗ L C := ObjectProperty.homMk
    { app d := 𝟙 (L.obj ⊗ ((C.obj.obj d).bundle j).obj.obj)
      naturality _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm }
  δₗ L C := ObjectProperty.homMk
    { app d := 𝟙 (L.obj ⊗ ((C.obj.obj d).bundle j).obj.obj)
      naturality _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm }
  μₗ_comp_δₗ _ _ := by ext d : 3; exact Category.id_comp _
  δₗ_comp_μₗ _ _ := by ext d : 3; exact Category.id_comp _
  μₗ_naturality_left _ _ := by
    ext d : 3; exact (Category.comp_id _).trans (Category.id_comp _).symm
  μₗ_naturality_right _ _ _ _ := by
    ext d : 3; exact (Category.comp_id _).trans (Category.id_comp _).symm
  μₗ_associativity L M C := by
    ext d : 3
    exact Category.comp_eq_comp_comp_of_eq_id rfl (whiskerLeft_id _ _) rfl
      (actionAssocIso_hom_hom_app_app_hom C L M d j).symm
  μₗ_unitality C := by
    ext d : 3
    exact (actionUnitIso_hom_hom_app_app_hom C d j).symm.trans (Category.id_comp _).symm
  δₗ_naturality_left _ _ := by
    ext d : 3; exact (Category.comp_id _).trans (Category.id_comp _).symm
  δₗ_naturality_right _ _ _ _ := by
    ext d : 3; exact (Category.comp_id _).trans (Category.id_comp _).symm
  δₗ_associativity L M C := by
    ext d : 3
    exact Category.comp_eq_comp_comp_of_eq_id rfl rfl (whiskerLeft_id _ _)
      (actionAssocIso_hom_hom_app_app_hom C L M d j)
  δₗ_unitality_inv C := by
    ext d : 3
    exact (actionUnitIso_inv_hom_app_app_hom C d j).symm.trans (Category.comp_id _).symm

/-- The lineator `L ⊙ₗ E_j ⟶ (L ⊙ₗ C)_j` is the identity on every member. -/
@[simp]
theorem bundleFunctor_μₗ_hom_app (j : Fin (m + 1)) (L : InvertibleSheaf X) (d : σ →₀ ℤ) :
    (μₗ (bundleFunctor D n U c γ μ j) L C).hom.app d =
      𝟙 (L.obj ⊗ ((C.obj.obj d).bundle j).obj.obj) :=
  (rfl)

/-- The lineator `(L ⊙ₗ C)_j ⟶ L ⊙ₗ E_j` is the identity on every member. -/
@[simp]
theorem bundleFunctor_δₗ_hom_app (j : Fin (m + 1)) (L : InvertibleSheaf X) (d : σ →₀ ℤ) :
    (δₗ (bundleFunctor D n U c γ μ j) L C).hom.app d =
      𝟙 (L.obj ⊗ ((C.obj.obj d).bundle j).obj.obj) :=
  (rfl)

end IwahoriHeckeChain

end

end TauCeti.AlgebraicGeometry
