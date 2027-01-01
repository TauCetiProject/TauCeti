/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality.Modules
public import TauCeti.CategoryTheory.Monoidal.Action.MonoidalFunctor

/-!
# Line bundles act on modules by tensoring

Tensoring with line bundles is an action of the monoidal category `InvertibleSheaf X` on the
category of modules on a scheme `X`, in the sense of
`CategoryTheory.MonoidalCategory.MonoidalLeftAction`: `L ⊙ₗ M` is `L ⊗ M`. Pullback of modules
commutes with this action. The action on vector bundles is derived from it in
`TauCeti/AlgebraicGeometry/VectorBundle/LineBundleAction.lean`.

## Main declarations

* `InvertibleSheaf.modulesAction`: the action on `X.Modules`.
* `InvertibleSheaf.pullbackTensorModulesIsoOfEq`: for a morphism `g : P ⟶ Q` over `X`, the
  isomorphism `g^*(L_Q ⊗ M) ≅ L_P ⊗ g^* M` for a line bundle `L` on `X` and an `𝒪_Q`-module `M`.
* `InvertibleSheaf.pullbackModulesLeftLinear`: with these isomorphisms, pullback of modules along
  `g` is left-linear for the action of line bundles on `X`.
-/

public section

open CategoryTheory MonoidalCategory MonoidalLeftAction
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

namespace InvertibleSheaf

variable {X : Scheme.{u}}

/-- Line bundles act on modules by tensoring: `L ⊙ₗ M = L ⊗ M`. -/
-- This is `(SheafOfModules.isInvertible X).restrictMonoidalLeftAction X.Modules`, with the
-- structure isomorphisms given directly by those of the tensor product. For the restricted action
-- the general `simp` lemmas would rewrite `L ⊙ₗ M` and these isomorphisms in terms of endofunctors
-- of `X.Modules`, instead of tensor products.
instance modulesAction : MonoidalLeftAction (InvertibleSheaf X) X.Modules where
  actionObj L M := L.obj ⊗ M
  actionHomLeft u M := u.hom ▷ M
  actionHomRight L _ _ φ := L.obj ◁ φ
  actionHom u φ := u.hom ⊗ₘ φ
  actionAssocIso L L' M := α_ L.obj L'.obj M
  actionUnitIso M := λ_ M
  actionHom_def _ _ := tensorHom_def _ _

/-- A line bundle `L` acts on a module `M` by `L ⊗ M`. -/
@[simp]
theorem actionObj_modules (L : InvertibleSheaf X) (M : X.Modules) : L ⊙ₗ M = L.obj ⊗ M :=
  (rfl)

/-- A morphism of line bundles acts on a module by tensoring on the left. -/
@[simp]
theorem actionHomLeft_modules {L L' : InvertibleSheaf X} (u : L ⟶ L') (M : X.Modules) :
    u ⊵ₗ M = u.hom ▷ M :=
  (rfl)

/-- A line bundle acts on a morphism of modules by tensoring. -/
@[simp]
theorem actionHomRight_modules (L : InvertibleSheaf X) {M N : X.Modules} (φ : M ⟶ N) :
    L ⊴ₗ φ = L.obj ◁ φ :=
  (rfl)

/-- The action of a morphism of line bundles on a morphism of modules is their tensor product. -/
@[simp]
theorem actionHom_modules {L L' : InvertibleSheaf X} (u : L ⟶ L') {M N : X.Modules} (φ : M ⟶ N) :
    u ⊙ₗₘ φ = u.hom ⊗ₘ φ :=
  (rfl)

/-- The associativity isomorphism of the action on modules is the associator of the tensor
product. -/
@[simp]
theorem actionAssocIso_modules (L L' : InvertibleSheaf X) (M : X.Modules) :
    αₗ L L' M = α_ L.obj L'.obj M :=
  (rfl)

/-- The unit isomorphism of the action on modules is the left unitor of the tensor product. -/
@[simp]
theorem actionUnitIso_modules (M : X.Modules) : λₗ[InvertibleSheaf X] M = λ_ M :=
  (rfl)

/-! For a line bundle `L` on `X` and schemes `p : P ⟶ X` and `q : Q ⟶ X`, let `L_P` and `L_Q` be the
pullbacks `p^* L` and `q^* L`. -/

variable {P Q : Scheme.{u}} {p : P ⟶ X} {q : Q ⟶ X} {g : P ⟶ Q} (w : g ≫ q = p)

/-- For a morphism `g : P ⟶ Q` over `X`, pullback along `g` takes tensoring an `𝒪_Q`-module `M` with
`L_Q` to tensoring `g^* M` with `L_P`. -/
def pullbackTensorModulesIsoOfEq (L : InvertibleSheaf X) (M : Q.Modules) :
    (Scheme.Modules.pullback g).obj (((pullback q).obj L).obj ⊗ M) ≅
      ((pullback p).obj L).obj ⊗ (Scheme.Modules.pullback g).obj M :=
  Functor.tensorObjIso (Scheme.Modules.pullback g) (𝟭 _) ((pullbackToModulesCompIsoOfEq w).app L)
    (Iso.refl _)

/-! The next two lemmas are not `simp` lemmas: the `simp` lemmas on the Frobenius twist of Iwahori
bundles express its lineators by `pullbackTensorModulesIsoOfEq`, which is their normal form. -/

/-- The isomorphism `pullbackTensorModulesIsoOfEq` is the tensor comparison of `g^*`, followed by
the comparison `g^* L_Q ≅ L_P`. -/
theorem pullbackTensorModulesIsoOfEq_hom (L : InvertibleSheaf X) (M : Q.Modules) :
    (pullbackTensorModulesIsoOfEq w L M).hom =
      δ (Scheme.Modules.pullback g) ((pullback q).obj L).obj M ≫
        (pullbackToModulesCompIsoOfEq w).hom.app L ▷ (Scheme.Modules.pullback g).obj M := by
  rw [pullbackTensorModulesIsoOfEq, Functor.tensorObjIso_hom, Functor.tensorObjHom_id_right,
    Iso.app_hom, Iso.refl_hom, tensorHom_id]

/-- The inverse of `pullbackTensorModulesIsoOfEq` is the comparison `L_P ≅ g^* L_Q`, followed by the
tensor comparison of `g^*`. -/
theorem pullbackTensorModulesIsoOfEq_inv (L : InvertibleSheaf X) (M : Q.Modules) :
    (pullbackTensorModulesIsoOfEq w L M).inv =
      (pullbackToModulesCompIsoOfEq w).inv.app L ▷ (Scheme.Modules.pullback g).obj M ≫
        μ (Scheme.Modules.pullback g) ((pullback q).obj L).obj M := by
  rw [pullbackTensorModulesIsoOfEq, Functor.tensorObjIso_inv, Functor.tensorObjHom_id_left,
    Iso.app_inv, Iso.refl_inv, tensorHom_id]

/-- The action of line bundles on modules is the one by tensoring with the underlying modules. -/
private theorem modulesAction_eq_restrictMonoidalLeftAction (Q : Scheme.{u}) :
    modulesAction (X := Q) = (toFiniteLocallyFree Q ⋙
      (Scheme.Modules.isFiniteLocallyFree Q).ι).restrictMonoidalLeftAction Q.Modules := by
  let G := toFiniteLocallyFree Q ⋙ (Scheme.Modules.isFiniteLocallyFree Q).ι
  have hδ (L L' : InvertibleSheaf Q) : δ G L L' = 𝟙 _ := by
    rw [comp_δ, toFiniteLocallyFree_δ, ObjectProperty.ι_δ]
    exact Category.comp_id _
  have hη : η G = 𝟙 _ := by
    rw [comp_η, toFiniteLocallyFree_η, ObjectProperty.ι_η]
    exact Category.comp_id _
  apply MonoidalLeftAction.ext_toMonoidalLeftActionStruct
  -- The actions on objects and on morphisms are the same by definition.
  refine congrArg₂ (fun α l ↦ MonoidalLeftActionStruct.mk _ _ _ _ α l) ?_ ?_
  · funext L L' M
    ext1
    refine .trans ?_ (Functor.restrictMonoidalLeftAction_actionAssocIso_hom G L L' M).symm
    rw [hδ, id_actionHomLeft]
    -- The associator of the tensor product acting on itself is `α_`, by definition.
    exact (Category.id_comp _).symm
  · funext M
    ext1
    refine .trans ?_ (Functor.restrictMonoidalLeftAction_actionUnitIso_hom G M).symm
    rw [hη, id_actionHomLeft]
    -- As above, for the unitor `λ_`.
    exact (Category.id_comp _).symm

/-- The action of line bundles on `X` through their pullbacks to `Q` is the one by tensoring with
the modules underlying these pullbacks. -/
private theorem restrictMonoidalLeftAction_modules (q : Q ⟶ X) :
    (pullback q).restrictMonoidalLeftAction Q.Modules =
      (pullbackToFiniteLocallyFree q ⋙
        (Scheme.Modules.isFiniteLocallyFree Q).ι).restrictMonoidalLeftAction Q.Modules := by
  rw [modulesAction_eq_restrictMonoidalLeftAction, Functor.restrictMonoidalLeftAction_comp,
    Functor.restrictMonoidalLeftAction_comp, Functor.restrictMonoidalLeftAction_comp]

/-- For a morphism `g : P ⟶ Q` over `X`, pullback of modules along `g` is left-linear for the
actions of line bundles on `X` through their pullbacks to `Q` and to `P`. -/
@[instance_reducible]
def pullbackModulesLeftLinear :
    letI := (pullback q).restrictMonoidalLeftAction Q.Modules
    letI := (pullback p).restrictMonoidalLeftAction P.Modules
    (Scheme.Modules.pullback g).LeftLinear (InvertibleSheaf X) :=
  letI := (pullback q).restrictMonoidalLeftAction Q.Modules
  letI := (pullback p).restrictMonoidalLeftAction P.Modules
  Functor.leftLinearOfCompIso _ (pullbackToModulesCompIsoOfEq w)
    (restrictMonoidalLeftAction_modules q) (restrictMonoidalLeftAction_modules p)

/-! The next two lemmas are not `simp` lemmas, because `pullbackModulesLeftLinear` and the actions
in their statements are not global instances. -/

/-- The lineators `δₗ` of `pullbackModulesLeftLinear` are the comparisons
`pullbackTensorModulesIsoOfEq`. -/
theorem pullbackModulesLeftLinear_δₗ (L : InvertibleSheaf X) (M : Q.Modules) :
    letI := (pullback q).restrictMonoidalLeftAction Q.Modules
    letI := (pullback p).restrictMonoidalLeftAction P.Modules
    letI := pullbackModulesLeftLinear w
    Functor.OplaxLeftLinear.δₗ (Scheme.Modules.pullback g) L M =
      (pullbackTensorModulesIsoOfEq w L M).hom :=
  letI := (pullback q).restrictMonoidalLeftAction Q.Modules
  letI := (pullback p).restrictMonoidalLeftAction P.Modules
  -- The `eqToHom` in the general lemma are identities, by definition.
  (Functor.leftLinearOfCompIso_δₗ _ _ (restrictMonoidalLeftAction_modules q)
    (restrictMonoidalLeftAction_modules p) L M).trans
      ((Category.id_comp _).trans (Category.comp_id _))

/-- The lineators `μₗ` of `pullbackModulesLeftLinear` are the inverses of the comparisons
`pullbackTensorModulesIsoOfEq`. -/
theorem pullbackModulesLeftLinear_μₗ (L : InvertibleSheaf X) (M : Q.Modules) :
    letI := (pullback q).restrictMonoidalLeftAction Q.Modules
    letI := (pullback p).restrictMonoidalLeftAction P.Modules
    letI := pullbackModulesLeftLinear w
    Functor.LaxLeftLinear.μₗ (Scheme.Modules.pullback g) L M =
      (pullbackTensorModulesIsoOfEq w L M).inv :=
  letI := (pullback q).restrictMonoidalLeftAction Q.Modules
  letI := (pullback p).restrictMonoidalLeftAction P.Modules
  -- The `eqToHom` in the general lemma are identities, by definition.
  (Functor.leftLinearOfCompIso_μₗ _ _ (restrictMonoidalLeftAction_modules q)
    (restrictMonoidalLeftAction_modules p) L M).trans
      ((Category.id_comp _).trans (Category.comp_id _))

end InvertibleSheaf

end

end TauCeti.AlgebraicGeometry
