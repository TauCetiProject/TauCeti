/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import Mathlib.CategoryTheory.Monoidal.Opposite
public import TauCeti.CategoryTheory.Monoidal.Action.ModuleFunctor.Basic

/-!
# The reversed dual action by precomposition

The monoidal opposite `(ModuleFunctor R C M M)ᴹᵒᵖ` of the category of scalar-linear module
endofunctors of `M` acts on `ModuleFunctor R C M N` by precomposition: `mop F` sends `H` to
`comp F H`. The monoidal opposite appears because the tensor product of module endofunctors is
`F ⊗ G = comp G F`. This exhibits `Fun_C(M, N)` as a module category over the reversed dual
category of `M`.

Postcomposition by a module functor `K` is a strong equivariant functor for this action, and an
equivariant transformation `κ : K ⟶ K'` induces an equivariant transformation of the
postcomposition functors. The identity and composition comparisons of postcomposition, which
live in `ModuleFunctor/Basic.lean`, are equivariant as well.

## Main declarations

* `TauCeti.ModuleFunctor.dualPrecompositionAction`: the action of `(ModuleFunctor R C M M)ᴹᵒᵖ`
  on `ModuleFunctor R C M N` by precomposition;
* `TauCeti.ModuleFunctor.postcomposeLeftLinear`: the strong left-linear structure of
  `ModuleFunctor.postcompose K` for this action, with lineators the associativity isomorphisms
  `postcompose_μₗ` and `postcompose_δₗ`;
* `TauCeti.ModuleFunctor.isLeftLinear_postcomposeMap`,
  `TauCeti.ModuleFunctor.isLeftLinear_postcomposeId_hom`,
  `TauCeti.ModuleFunctor.isLeftLinear_postcomposeComp_hom` and their inverse forms: the
  transformation induced by `κ` and the comparisons `ModuleFunctor.postcomposeId` and
  `ModuleFunctor.postcomposeComp` are equivariant.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], Definition 7.2.2
  and (7.8), Definition 7.12.2, Example 7.12.3 and Remark 7.12.5. These are the source of the
  module-functor and dual-category conventions used here, including the order of the tensor
  product of module endofunctors.
-/

open CategoryTheory MonoidalCategory MonoidalCategory.MonoidalLeftAction MonoidalOpposite
open scoped MonoidalLeftAction

namespace TauCeti.ModuleFunctor

public section

noncomputable section

variable {R C M N P : Type*} [Semiring R] [Category* C] [MonoidalCategory C]
  [Category* M] [Preadditive M] [Linear R M] [MonoidalLeftAction C M]
  [Category* N] [Preadditive N] [Linear R N] [MonoidalLeftAction C N]
  [Category* P] [Preadditive P] [Linear R P] [MonoidalLeftAction C P]

local notation "D" => ModuleFunctor R C M M
local notation "HOM" => ModuleFunctor R C M N

/-- The left action of `(ModuleFunctor R C M M)ᴹᵒᵖ` on `ModuleFunctor R C M N` in which `mop F`
sends `H` to `comp F H`; the monoidal opposite appears because `F ⊗ G` is `comp G F`. -/
@[expose, instance_reducible] def dualPrecompositionAction : MonoidalLeftAction Dᴹᵒᵖ HOM where
  actionObj F H := comp F.unmop H
  actionHomLeft τ H := compWhiskerRight H τ.unmop
  actionHomRight F {_ _} σ := compWhiskerLeft F.unmop σ
  actionAssocIso F G H := compAssoc F.unmop G.unmop H
  actionUnitIso H := idComp H
  actionHom_def _ _ := rfl
  actionHomRight_id F H := compWhiskerLeft_id F.unmop
  id_actionHomLeft F H := compWhiskerRight_id H
  actionHom_comp τ υ σ ζ := by
    simp only [unmop_comp, compWhiskerRight_comp, compWhiskerLeft_comp, Category.assoc,
      compWhiskerLeft_comp_compWhiskerRight_assoc]
  actionAssocIso_hom_naturality {F₁ F₂ G₁ G₂ H₁ H₂} τ υ σ := by
    -- The three naturality squares of `compAssoc` and the interchange law, with the monoidal
    -- opposite swapping the order of the two acting factors.
    have h : compWhiskerRight H₁ (υ.unmop ⊗ₘ τ.unmop) ≫
          compWhiskerLeft (comp F₂.unmop G₂.unmop) σ ≫ (compAssoc F₂.unmop G₂.unmop H₂).hom =
        (compAssoc F₁.unmop G₁.unmop H₁).hom ≫
          compWhiskerRight (comp G₁.unmop H₁) τ.unmop ≫
            compWhiskerLeft F₂.unmop
              (compWhiskerRight H₁ υ.unmop ≫ compWhiskerLeft G₂.unmop σ) := by
      simp only [tensorHom_def, whiskerLeft_eq_compWhiskerRight,
        whiskerRight_eq_compWhiskerLeft, compWhiskerRight_comp, compWhiskerLeft_comp,
        Category.assoc, compAssoc_hom_naturality_right, compAssoc_hom_naturality_left_assoc,
        compAssoc_hom_naturality_middle_assoc, compWhiskerLeft_comp_compWhiskerRight]
    rw [unmop_tensorHom, Category.assoc]
    exact h
  actionUnitIso_hom_naturality σ := (idComp_hom_naturality _ σ).symm
  whiskerLeft_actionHomLeft F {_ _} τ H := by
    rw [unmop_whiskerLeft, whiskerRight_eq_compWhiskerLeft, ← Category.assoc,
      Iso.eq_comp_inv]
    exact compAssoc_hom_naturality_middle F.unmop _ H τ.unmop
  whiskerRight_actionHomLeft {_ _} G τ H := by
    rw [unmop_whiskerRight, whiskerLeft_eq_compWhiskerRight, ← Category.assoc,
      Iso.eq_comp_inv]
    exact compAssoc_hom_naturality_left _ G.unmop H τ.unmop
  associator_actionHom F G H K := by
    rw [unmop_hom_associator, associator_eq_compAssoc_symm, Iso.symm_inv]
    exact compAssoc_pentagon F.unmop G.unmop H.unmop K
  leftUnitor_actionHom F H := by
    rw [unmop_hom_leftUnitor, rightUnitor_eq_idComp]
    exact (idComp_triangle F.unmop H).symm
  rightUnitor_actionHom F H := by
    rw [unmop_hom_rightUnitor, leftUnitor_eq_compId]
    exact (compAssoc_triangle F.unmop H).symm

attribute [local instance] dualPrecompositionAction

section Components

/-- `mop F` acts on `H` as the composite `comp F H`, which applies `F` first. -/
@[simp] theorem dualPrecompositionAction_actionObj (F : Dᴹᵒᵖ) (H : HOM) :
    F ⊙ₗ H = comp F.unmop H := (rfl)

/-- An equivariant transformation of module endofunctors acts on `H` by right whiskering. -/
@[simp] theorem dualPrecompositionAction_actionHomLeft {F G : Dᴹᵒᵖ} (τ : F ⟶ G) (H : HOM) :
    τ ⊵ₗ H = compWhiskerRight H τ.unmop := (rfl)

/-- `mop F` acts on an equivariant transformation by left whiskering. -/
@[simp] theorem dualPrecompositionAction_actionHomRight (F : Dᴹᵒᵖ) {H H' : HOM} (σ : H ⟶ H') :
    F ⊴ₗ σ = compWhiskerLeft F.unmop σ := (rfl)

/-- The bifunctorial action of `τ` and `σ` applies `τ` before `σ`. -/
@[simp] theorem dualPrecompositionAction_actionHom_val_app {F G : Dᴹᵒᵖ} {H H' : HOM}
    (τ : F ⟶ G) (σ : H ⟶ H') (m : M) :
    (τ ⊙ₗₘ σ).val.app m =
      H.toFunctor.map (τ.unmop.val.app m) ≫ σ.val.app (G.unmop.toFunctor.obj m) := by
  rw [MonoidalLeftAction.actionHom_def]
  simp

/-- The bifunctorial action of `τ` and `σ`, with `σ` applied before `τ`. -/
theorem dualPrecompositionAction_actionHom_val_app_eq_app_comp_map {F G : Dᴹᵒᵖ} {H H' : HOM}
    (τ : F ⟶ G) (σ : H ⟶ H') (m : M) :
    (τ ⊙ₗₘ σ).val.app m =
      σ.val.app (F.unmop.toFunctor.obj m) ≫ H'.toFunctor.map (τ.unmop.val.app m) := by
  rw [dualPrecompositionAction_actionHom_val_app]
  exact NatTrans.naturality σ.val (τ.unmop.val.app m)

/-- The associativity isomorphism of the action is the associativity of composition. -/
@[simp] theorem dualPrecompositionAction_actionAssocIso (F G : Dᴹᵒᵖ) (H : HOM) :
    αₗ F G H = compAssoc F.unmop G.unmop H := (rfl)

/-- The unit isomorphism of the action removes the identity module functor. -/
@[simp] theorem dualPrecompositionAction_actionUnitIso (H : HOM) :
    λₗ[Dᴹᵒᵖ] H = idComp H := (rfl)

end Components

section Postcomposition

variable {Q : Type*} [Category* Q] [Preadditive Q] [Linear R Q] [MonoidalLeftAction C Q]

/-- The oplax left-linear structure of postcomposition by `K`, whose lineators are the
associativity isomorphisms of module-functor composition. -/
@[instance_reducible] private def postcomposeOplaxLeftLinear (K : ModuleFunctor R C N P) :
    (postcompose (M := M) K).OplaxLeftLinear Dᴹᵒᵖ where
  δₗ F H := (compAssoc F.unmop H K).hom
  δₗ_naturality_left τ H := compAssoc_hom_naturality_left _ H K τ.unmop
  δₗ_naturality_right F {_ _} σ := compAssoc_hom_naturality_middle F.unmop _ K σ
  δₗ_associativity F G H := (compAssoc_pentagon F.unmop G.unmop H K).symm
  δₗ_unitality_inv H := idComp_triangle_inv H K

/-- Postcomposition by `K` is left linear for the precomposition action: its oplax lineators,
the associativity isomorphisms, are isomorphisms. -/
@[instance_reducible] def postcomposeLeftLinear (K : ModuleFunctor R C N P) :
    (postcompose (M := M) K).LeftLinear Dᴹᵒᵖ :=
  letI := postcomposeOplaxLeftLinear (M := M) K
  letI (F : Dᴹᵒᵖ) (H : ModuleFunctor R C M N) :
      IsIso (Functor.OplaxLeftLinear.δₗ (postcompose K) F H) :=
    (compAssoc F.unmop H K).isIso_hom
  Functor.LeftLinear.ofOplaxLeftLinear (postcompose K)

/-- The lax lineator of postcomposition by `K` is the inverse associativity isomorphism. -/
@[simp] theorem postcompose_μₗ (K : ModuleFunctor R C N P) (F : Dᴹᵒᵖ)
    (H : ModuleFunctor R C M N) :
    letI := postcomposeLeftLinear (M := M) K
    Functor.LaxLeftLinear.μₗ (postcompose K) F H = (compAssoc F.unmop H K).inv := by
  let _ := postcomposeOplaxLeftLinear (M := M) K
  let _ (F : Dᴹᵒᵖ) (H : ModuleFunctor R C M N) :
      IsIso (Functor.OplaxLeftLinear.δₗ (postcompose K) F H) :=
    (compAssoc F.unmop H K).isIso_hom
  exact (Functor.LeftLinear.ofOplaxLeftLinear_μₗ (postcompose K) F H).trans
    (IsIso.inv_eq_of_hom_inv_id (compAssoc F.unmop H K).hom_inv_id)

/-- The oplax lineator of postcomposition by `K` is the associativity isomorphism. -/
@[simp] theorem postcompose_δₗ (K : ModuleFunctor R C N P) (F : Dᴹᵒᵖ)
    (H : ModuleFunctor R C M N) :
    letI := postcomposeLeftLinear (M := M) K
    Functor.OplaxLeftLinear.δₗ (postcompose K) F H = (compAssoc F.unmop H K).hom := by
  let _ := postcomposeLeftLinear (M := M) K
  rw [← cancel_epi (Functor.LaxLeftLinear.μₗ (postcompose K) F H),
    Functor.LeftLinear.μₗ_comp_δₗ, postcompose_μₗ, Iso.inv_hom_id]

/-- The transformation of postcomposition functors induced by `κ` is equivariant for the
precomposition action. -/
theorem isLeftLinear_postcomposeMap {K K' : ModuleFunctor R C N P} (κ : K ⟶ K') :
    letI := postcomposeLeftLinear (M := M) K
    letI := postcomposeLeftLinear (M := M) K'
    NatTrans.IsLeftLinear (postcomposeMap (M := M) κ) Dᴹᵒᵖ := by
  let _ := postcomposeLeftLinear (M := M) K
  let _ := postcomposeLeftLinear (M := M) K'
  refine NatTrans.IsLeftLinear.of_app_comp_δₗ _ fun F H ↦ ?_
  simp only [postcompose_δₗ, postcomposeMap_app, dualPrecompositionAction_actionHomRight]
  exact compAssoc_hom_naturality_right F.unmop H K κ

/-- The comparison of postcomposition by the identity module functor with the identity functor
is equivariant for the precomposition action. -/
theorem isLeftLinear_postcomposeId_hom :
    letI := postcomposeLeftLinear (M := M) (id : ModuleFunctor R C N N)
    NatTrans.IsLeftLinear (postcomposeId (R := R) (C := C) (M := M) (N := N)).hom Dᴹᵒᵖ := by
  let _ := postcomposeLeftLinear (M := M) (id : ModuleFunctor R C N N)
  refine NatTrans.IsLeftLinear.of_app_comp_δₗ _ fun F H ↦ ?_
  simp only [postcompose_δₗ, postcomposeId_hom_app, dualPrecompositionAction_actionHomRight,
    Functor.OplaxLeftLinear.id_δₗ, Category.comp_id]
  exact (compId_triangle F.unmop H).symm

/-- The comparison of iterated postcomposition with postcomposition by the composite is
equivariant for the precomposition action. -/
theorem isLeftLinear_postcomposeComp_hom (K : ModuleFunctor R C N P)
    (L : ModuleFunctor R C P Q) :
    letI := postcomposeLeftLinear (M := M) K
    letI := postcomposeLeftLinear (M := M) L
    letI := postcomposeLeftLinear (M := M) (comp K L)
    NatTrans.IsLeftLinear (postcomposeComp (M := M) K L).hom Dᴹᵒᵖ := by
  let _ := postcomposeLeftLinear (M := M) K
  let _ := postcomposeLeftLinear (M := M) L
  let _ := postcomposeLeftLinear (M := M) (comp K L)
  refine NatTrans.IsLeftLinear.of_app_comp_δₗ _ fun F H ↦ ?_
  simp only [Functor.OplaxLeftLinear.comp_δₗ, postcompose_δₗ, postcomposeComp_hom_app,
    dualPrecompositionAction_actionHomRight, Category.assoc]
  exact (compAssoc_pentagon F.unmop H K L).symm

/-- The inverse comparison of postcomposition by the identity module functor is equivariant. -/
theorem isLeftLinear_postcomposeId_inv :
    letI := postcomposeLeftLinear (M := M) (id : ModuleFunctor R C N N)
    NatTrans.IsLeftLinear (postcomposeId (R := R) (C := C) (M := M) (N := N)).inv Dᴹᵒᵖ := by
  let _ := postcomposeLeftLinear (M := M) (id : ModuleFunctor R C N N)
  let _ := isLeftLinear_postcomposeId_hom (R := R) (C := C) (M := M) (N := N)
  infer_instance

/-- The inverse comparison of iterated postcomposition is equivariant. -/
theorem isLeftLinear_postcomposeComp_inv (K : ModuleFunctor R C N P)
    (L : ModuleFunctor R C P Q) :
    letI := postcomposeLeftLinear (M := M) K
    letI := postcomposeLeftLinear (M := M) L
    letI := postcomposeLeftLinear (M := M) (comp K L)
    NatTrans.IsLeftLinear (postcomposeComp (M := M) K L).inv Dᴹᵒᵖ := by
  let _ := postcomposeLeftLinear (M := M) K
  let _ := postcomposeLeftLinear (M := M) L
  let _ := postcomposeLeftLinear (M := M) (comp K L)
  let _ := isLeftLinear_postcomposeComp_hom (M := M) K L
  infer_instance

end Postcomposition

end
end
end TauCeti.ModuleFunctor
