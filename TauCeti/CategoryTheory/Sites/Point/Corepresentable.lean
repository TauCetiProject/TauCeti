/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.FinallySmall
public import TauCeti.CategoryTheory.Sites.Point.Comap
public import TauCeti.CategoryTheory.Sites.Point.InitialElement

/-!
# The point of a site at an object with only trivial covering sieves

Let `(C, J)` be a site and `Z : C` an object whose only covering sieve is the maximal sieve, such
as the spectrum of a separably closed field for the étale topology, or of an algebraically closed
field for the fppf topology. Then the corepresentable functor `Hom(Z, -)` is the fibre functor of a
point of the site (`CategoryTheory.GrothendieckTopology.Point.ofEqTop`): a covering sieve of `X`
pulls back along any `x : Z ⟶ X` to a covering sieve of `Z`, which is maximal, so `x` lies in it.
The identity of `Z` is an initial element of the fibre functor, so the fibre of a presheaf `P` at
this point is `P(Z)`, the germ of a section over `X` at `x : Z ⟶ X` being its restriction along
`x` (`CategoryTheory.GrothendieckTopology.Point.ofEqTopPresheafFiberIso`).

Mathlib's `CategoryTheory.GrothendieckTopology.IsLocalSite.point` is the case where `Z` is a
terminal object.

## Main declarations

* `CategoryTheory.GrothendieckTopology.Point.ofEqTop`: the point corepresented by `Z`.
* `CategoryTheory.GrothendieckTopology.Point.ofEqTopPresheafFiberIso`: its presheaf fibre functor
  is evaluation at `Z`.
* `CategoryTheory.GrothendieckTopology.Point.sheafPullbackCompEvaluationIso`: for a continuous
  functor `F : C' ⥤ C` and a point `Ψ` of `C'` with fibre functor `Hom(Z, F(-))`, the sections at
  `Z` of the inverse image along `F` of a sheaf are its stalk at `Ψ`
  (`CategoryTheory.GrothendieckTopology.Point.unit_map_sheafPullbackCompEvaluationIso_hom`
  describes this on germs).
-/

public section

universe w u

open CategoryTheory Limits Opposite

namespace CategoryTheory.GrothendieckTopology.Point

variable {C : Type u} [Category.{w} C] (J : GrothendieckTopology C) (Z : C)
  (hZ : ∀ S ∈ J Z, S = ⊤)

/-- **The point at an object with only trivial covering sieves.** If the only covering sieve of
`Z` is the maximal sieve, the corepresentable functor `Hom(Z, -)` is the fibre functor of a point
of the site: a covering sieve of `X` contains every morphism `Z ⟶ X`, since its pullback along
that morphism is a covering sieve of `Z`. -/
@[expose, simps]
def ofEqTop : Point.{w} J where
  fiber := coyoneda.obj (op Z)
  isCofiltered := IsCofiltered.of_isInitial _ (Functor.Elements.isInitialCoyonedaObj Z)
  initiallySmall := have := (Functor.Elements.isInitialCoyonedaObj Z).hasInitial; inferInstance
  jointly_surjective {_} R hR x :=
    ⟨Z, x, (R.mem_iff_pullback_eq_top x).mpr (hZ _ (J.pullback_stable x hR)), 𝟙 Z,
      Category.id_comp x⟩

variable (A : Type*) [Category* A] [HasColimitsOfSize.{w, w} A]

/-- **The fibre at `Point.ofEqTop J Z hZ` is evaluation at `Z`.** The germ at the identity of `Z`
identifies `P(Z)` with the fibre of `P`, naturally in the presheaf `P`. -/
noncomputable def ofEqTopPresheafFiberIso :
    (evaluation Cᵒᵖ A).obj (op Z) ≅ (ofEqTop J Z hZ).presheafFiber :=
  (ofEqTop J Z hZ).presheafFiberIsoOfIsInitial A (𝟙 Z) (Functor.Elements.isInitialCoyonedaObj Z)

/-- The comparison `ofEqTopPresheafFiberIso` takes the germ at the identity of `Z`. -/
@[simp]
theorem ofEqTopPresheafFiberIso_hom_app (P : Cᵒᵖ ⥤ A) :
    (ofEqTopPresheafFiberIso J Z hZ A).hom.app P =
      (ofEqTop J Z hZ).toPresheafFiber Z (𝟙 Z) P :=
  (ofEqTop J Z hZ).presheafFiberIsoOfIsInitial_hom_app A _ _ P

/-- Under `ofEqTopPresheafFiberIso`, the germ of a section over `X` at `x : Z ⟶ X` is its
restriction along `x`. -/
@[reassoc (attr := simp)]
theorem toPresheafFiber_ofEqTopPresheafFiberIso_inv_app (P : Cᵒᵖ ⥤ A) {X : C} (x : Z ⟶ X) :
    (ofEqTop J Z hZ).toPresheafFiber X x P ≫ (ofEqTopPresheafFiberIso J Z hZ A).inv.app P =
      P.map x.op := by
  -- The arrow from `𝟙 Z` to `x` in the category of elements of `Hom(Z, -)` is `x` itself, by
  -- uniqueness of arrows out of the initial element.
  have h : ((Functor.Elements.isInitialCoyonedaObj Z).to
      ((ofEqTop J Z hZ).fiber.elementsMk X x)).hom = x :=
    congrArg Functor.Elements.Hom.hom ((Functor.Elements.isInitialCoyonedaObj Z).hom_ext _
      (Functor.Elements.homMk (y := (ofEqTop J Z hZ).fiber.elementsMk X x) x
        (Category.id_comp x)))
  exact ((ofEqTop J Z hZ).toPresheafFiber_presheafFiberIsoOfIsInitial_inv_app A (𝟙 Z) _ P x).trans
    (congrArg (fun f ↦ P.map f.op) h)

/-! ### Inverse images evaluated at `Z` -/

section Pullback

variable {C' : Type*} [Category* C'] {J' : GrothendieckTopology C'} (F : C' ⥤ C)
  [F.IsContinuous J' J] {Ψ : Point.{w} J'} (e : F ⋙ (ofEqTop J Z hZ).fiber ≅ Ψ.fiber)
  [HasProducts.{w} A] [(F.sheafPushforwardContinuous A J' J).IsRightAdjoint]

/-- **Sections at `Z` of an inverse image.** Let `F : (C', J') ⥤ (C, J)` be a continuous functor
whose restriction of sheaves has a left adjoint, the inverse image along `F`, and let `Ψ` be a
point of `(C', J')` whose fibre functor is `Hom(Z, F(-))`. Then the sections at `Z` of the inverse
image of a sheaf `G` are the stalk of `G` at `Ψ`, naturally in `G`: the stalk of the inverse
image at `Point.ofEqTop J Z hZ` is the stalk of `G` at `Ψ`. -/
noncomputable def sheafPullbackCompEvaluationIso :
    F.sheafPullback A J' J ⋙ sheafToPresheaf J A ⋙ (evaluation Cᵒᵖ A).obj (op Z) ≅
      Ψ.sheafFiber :=
  Functor.isoWhiskerLeft (F.sheafPullback A J' J ⋙ sheafToPresheaf J A)
      (ofEqTopPresheafFiberIso J Z hZ A) ≪≫
    (ofEqTop J Z hZ).sheafPullbackCompSheafFiberIso F e A

/-- `sheafPullbackCompEvaluationIso` sends the restriction along `x : Z ⟶ F(X)` of the section of
the inverse image defined by a section `s` of `G` over `X` to the germ of `s` at the element of
the fibre `Ψ.fiber.obj X` corresponding to `x`. -/
@[reassoc]
theorem unit_map_sheafPullbackCompEvaluationIso_hom (G : Sheaf J' A) (X : C')
    (x : Z ⟶ F.obj X) :
    ((F.sheafAdjunctionContinuous A J' J).unit.app G).hom.app (op X) ≫
        ((F.sheafPullback A J' J).obj G).obj.map x.op ≫
          (sheafPullbackCompEvaluationIso J Z hZ A F e).hom.app G =
      Ψ.toPresheafFiber X (e.hom.app X x) G.obj := by
  -- The restriction along `x` followed by the germ at `𝟙 Z` is the germ at `x`
  -- (`toPresheafFiber_ofEqTopPresheafFiberIso_inv_app`), and the germ at `x` of the section
  -- defined by `s` is sent to the germ of `s` at `e.hom.app X x`.
  have h₁ : ((F.sheafPullback A J' J).obj G).obj.map x.op ≫
      (ofEqTop J Z hZ).toPresheafFiber Z (𝟙 Z) ((F.sheafPullback A J' J).obj G).obj =
        (ofEqTop J Z hZ).toPresheafFiber (F.obj X) x ((F.sheafPullback A J' J).obj G).obj :=
    (_ ≫= (ofEqTopPresheafFiberIso_hom_app J Z hZ A _).symm).trans
      ((Iso.comp_inv_eq ((ofEqTopPresheafFiberIso J Z hZ A).app _)).1
        (toPresheafFiber_ofEqTopPresheafFiberIso_inv_app J Z hZ A _ x)).symm
  have h₂ :=
    (ofEqTop J Z hZ).unit_toPresheafFiber_sheafPullbackCompSheafFiberIso_hom_app F e A G X x
  -- `sheafPullbackCompEvaluationIso` composes isomorphisms between functors that agree only up
  -- to unfolding `Functor.comp`, so `simp` and `rw` cannot split its component; its component
  -- at `G` is by definition that of `ofEqTopPresheafFiberIso` followed by that of
  -- `sheafPullbackCompSheafFiberIso`.
  have h₃ : (sheafPullbackCompEvaluationIso J Z hZ A F e).hom.app G =
      (ofEqTop J Z hZ).toPresheafFiber Z (𝟙 Z) ((F.sheafPullback A J' J).obj G).obj ≫
        ((ofEqTop J Z hZ).sheafPullbackCompSheafFiberIso F e A).hom.app G :=
    congrArg (· ≫ _) (ofEqTopPresheafFiberIso_hom_app J Z hZ A _)
  rw [h₃]
  exact (((F.sheafAdjunctionContinuous A J' J).unit.app G).hom.app (op X) ≫=
    ((Category.assoc _ _ _).symm.trans (h₁ =≫ _))).trans h₂

end Pullback

end CategoryTheory.GrothendieckTopology.Point
