/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Parametrized
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Weighted.HasWeightedLimit

/-!
# The weighted limit functor is a right adjoint

For a weight `W : J ⥤ Type w`, Mathlib's weighted limit functor `W.weightedLimObj : (J ⥤ C) ⥤ C`
is right adjoint to the functor sending an object `M` to the diagram `j ↦ ∐ fun _ : W.obj j ↦ M` of
copowers of `M` by the values of the weight. The adjunction is natural in the weight.

## Main definitions

* `CategoryTheory.Functor.copowerDiagram`: the functor `C ⥤ J ⥤ C` sending `M` to the diagram of
  copowers of `M` by the values of `W`. For the weight `coyoneda.obj (op j)` its values are those of
  Mathlib's `CategoryTheory.evaluationLeftAdjoint C j`.
* `CategoryTheory.Functor.weightedLimObjAdjunction`: `W.copowerDiagram C` is left adjoint to
  `W.weightedLimObj`.
* `CategoryTheory.Limits.copowerDiagramFunctor`: the copower diagrams, as a functor of the weight.
* `CategoryTheory.Limits.weightedLimAdjunction₂`: the adjunctions, as one adjunction with the weight
  as a parameter between `CategoryTheory.Limits.copowerDiagramFunctor` and Mathlib's
  `CategoryTheory.Limits.weightedLim`.

## References

* E. Riehl, [*Inductive presentations of generalized Reedy
  categories*](https://emilyriehl.github.io/files/generalized-reedy.pdf), Definitions 2.6 and 2.7,
  Remarks 2.12 and 2.13.
-/

public noncomputable section

namespace CategoryTheory

open Limits Opposite

universe w

variable {J : Type*} [Category* J] {C : Type*} [Category* C]

namespace Functor

section

variable (W : J ⥤ Type w) [∀ j, HasCoproductsOfShape (W.obj j) C]

variable (C) in
/-- For a weight `W`, the functor sending an object `M` to the diagram `j ↦ ∐ fun _ : W.obj j ↦ M`
of copowers of `M` by the values of the weight. -/
@[expose, implicit_reducible, simps]
def copowerDiagram : C ⥤ J ⥤ C where
  obj M :=
    { obj j := ∐ fun _ : W.obj j ↦ M
      map g := Sigma.map' (W.map g) fun _ ↦ 𝟙 M }
  map f := { app j := Limits.Sigma.map fun _ : W.obj j ↦ f }

/-- Maps from the diagram of copowers of `M` to `F` correspond to maps from `M` to the weighted
limit of `F`. -/
private def weightedLimObjHomEquiv (M : C) (F : J ⥤ C) [HasWeightedLimit W F] :
    ((W.copowerDiagram C).obj M ⟶ F) ≃ (M ⟶ W.weightedLimObjObj F) where
  toFun f := (W.isLimitWeightedLimCone F).lift
    (fun j x ↦ Sigma.ι (fun _ : W.obj j ↦ M) x ≫ f.app j)
    fun i j x g ↦ by simp [← f.naturality g]
  invFun g :=
    { app j := Sigma.desc fun x : W.obj j ↦ g ≫ W.weightedLimObjObjπ F x }
  left_inv f := by cat_disch
  right_inv g := by cat_disch

variable [W.HasWeightedLimObj C]

/-- The weighted limit functor `W.weightedLimObj` is right adjoint to the functor sending `M` to the
diagram of copowers of `M` by the values of `W`. -/
def weightedLimObjAdjunction : W.copowerDiagram C ⊣ W.weightedLimObj :=
  Adjunction.mkOfHomEquiv
    { homEquiv M F := W.weightedLimObjHomEquiv M F
      homEquiv_naturality_left_symm f g := by
        ext j : 2
        refine Sigma.hom_ext _ _ fun x ↦ ?_
        simp [weightedLimObjHomEquiv]
      homEquiv_naturality_right f g := by
        apply weightedLimObjObj.hom_ext
        intro j x
        simp [weightedLimObjHomEquiv] }

/-- The adjunct of a map out of the diagram of copowers has as its projection at `x : W.obj j` the
restriction of that map to the summand at `x`. -/
@[reassoc (attr := simp)]
theorem weightedLimObjAdjunction_homEquiv_π {M : C} {F : J ⥤ C}
    (f : (W.copowerDiagram C).obj M ⟶ F) {j : J} (x : W.obj j) :
    dsimp% W.weightedLimObjAdjunction.homEquiv M F f ≫ W.weightedLimObjObjπ F x =
      Sigma.ι (fun _ : W.obj j ↦ M) x ≫ f.app j := by
  simp [weightedLimObjAdjunction, weightedLimObjHomEquiv]

/-- The adjunct of a map into the weighted limit restricts to the summand at `x : W.obj j` as the
projection of that map at `x`. -/
@[reassoc (attr := simp)]
theorem ι_weightedLimObjAdjunction_homEquiv_symm_app {M : C} {F : J ⥤ C}
    (g : M ⟶ W.weightedLimObjObj F) {j : J} (x : W.obj j) :
    dsimp% Sigma.ι (fun _ : W.obj j ↦ M) x ≫
      ((W.weightedLimObjAdjunction.homEquiv M F).symm g).app j =
      g ≫ W.weightedLimObjObjπ F x := by
  simp [weightedLimObjAdjunction, weightedLimObjHomEquiv]

/-- The projections of the unit are the inclusions into the copowers. -/
@[reassoc (attr := simp)]
theorem weightedLimObjAdjunction_unit_app_π (M : C) {j : J} (x : W.obj j) :
    W.weightedLimObjAdjunction.unit.app M ≫
      W.weightedLimObjObjπ ((W.copowerDiagram C).obj M) x = Sigma.ι (fun _ ↦ M) x := by
  simp [weightedLimObjAdjunction, weightedLimObjHomEquiv]

/-- On each summand the counit is the corresponding weighted limit projection. -/
@[reassoc (attr := simp)]
theorem ι_weightedLimObjAdjunction_counit_app_app (F : J ⥤ C) {j : J} (x : W.obj j) :
    Sigma.ι (fun _ ↦ W.weightedLimObjObj F) x ≫
      (W.weightedLimObjAdjunction.counit.app F).app j = W.weightedLimObjObjπ F x := by
  simp [weightedLimObjAdjunction, weightedLimObjHomEquiv]

/-- The weighted limit functor is a right adjoint. -/
instance : (W.weightedLimObj (C := C)).IsRightAdjoint :=
  W.weightedLimObjAdjunction.isRightAdjoint

/-- The functor to diagrams of copowers is a left adjoint, so it preserves colimits. -/
instance : (W.copowerDiagram C).IsLeftAdjoint :=
  W.weightedLimObjAdjunction.isLeftAdjoint

end

end Functor

namespace Limits

variable [HasCoproducts.{w} C]

/-- With all small coproducts, the diagram is obtained by restricting Mathlib's copowers
along the weight. -/
theorem _root_.CategoryTheory.Functor.copowerDiagram_eq_sigmaConst_comp (W : J ⥤ Type w) :
    W.copowerDiagram C = sigmaConst ⋙ (Functor.whiskeringLeft J (Type w) C).obj W := by
  rfl

variable (J C) in
/-- The diagrams of copowers by the values of a weight, as a functor of the weight. -/
@[expose, implicit_reducible, simps]
def copowerDiagramFunctor : (J ⥤ Type w) ⥤ C ⥤ J ⥤ C where
  obj W := W.copowerDiagram C
  map α := { app M := { app j := Sigma.map' (α.app j) fun _ ↦ 𝟙 M } }

variable [∀ W : J ⥤ Type w, W.HasWeightedLimObj C]

variable (J C) in
/-- The weighted limit bifunctor is right adjoint, with the weight as a parameter, to the bifunctor
sending a weight `W` and an object `M` to the diagram of copowers of `M` by the values of `W`. -/
def weightedLimAdjunction₂ : copowerDiagramFunctor.{w} J C ⊣₂ weightedLim :=
  .mk' (fun W ↦ W.weightedLimObjAdjunction) fun {W V} α M F g ↦ by
    apply Functor.weightedLimObjObj.hom_ext
    intro j x
    refine (W.weightedLimObjAdjunction_homEquiv_π _ x).trans ?_
    simp [V.weightedLimObjAdjunction_homEquiv_π g]

/-- At each weight, `weightedLimAdjunction₂` is the adjunction `weightedLimObjAdjunction`. -/
@[simp]
theorem weightedLimAdjunction₂_adj (W : J ⥤ Type w) :
    (weightedLimAdjunction₂ J C).adj W = W.weightedLimObjAdjunction := (rfl)

end Limits

end CategoryTheory
