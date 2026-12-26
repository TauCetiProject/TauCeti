/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Closed.Functor
public import TauCeti.AlgebraicTopology.SimplicialSet.Op
public import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible

/-!
# The opposite of a function complex

The covariant involution `SSet.opFunctor` preserves binary products and is an equivalence of
categories, so it preserves internal homs: the opposite of `Fun(S, C)` is `Fun(Sᵒᵖ, Cᵒᵖ)`
(`SSet.ihomOpIso`). The isomorphism is natural in `C` and in `S`, and it is compatible with
evaluation at the vertices of `S` (`SSet.ihomOpIso_hom_comp_evalAt`). On vertices it sends a map
`f : S ⟶ C` to its opposite `fᵒᵖ : Sᵒᵖ ⟶ Cᵒᵖ` (`SSet.ihomOpIso_hom_app_ihomObj₀Equiv_symm`). It
transports statements about functor quasicategories to their duals, for instance from limits to
colimits.
-/

public section

universe u

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial

namespace SSet

/-- The involution `SSet.opFunctor` preserves internal homs. -/
instance : MonoidalClosedFunctor opFunctor.{u} :=
  cartesianClosedFunctorOfLeftAdjointPreservesBinaryProducts _ opEquivalence.toAdjunction

variable (S C : SSet.{u})

/-- The opposite of the function complex `Fun(S, C)` is the function complex `Fun(Sᵒᵖ, Cᵒᵖ)`. -/
noncomputable def ihomOpIso : ((ihom S).obj C).op ≅ (ihom S.op).obj C.op :=
  asIso ((expComparison opFunctor S).app C)

/-- The isomorphism `Fun(S, C)ᵒᵖ ≅ Fun(Sᵒᵖ, Cᵒᵖ)` is the exponential comparison of
`SSet.opFunctor`. -/
lemma ihomOpIso_hom : (ihomOpIso S C).hom = (expComparison opFunctor S).app C :=
  (rfl)

/-- The isomorphism `Fun(S, C)ᵒᵖ ≅ Fun(Sᵒᵖ, Cᵒᵖ)` is natural in `C`. -/
@[reassoc]
lemma opFunctor_map_ihom_map_comp_ihomOpIso_hom {C D : SSet.{u}} (g : C ⟶ D) :
    opFunctor.map ((ihom S).map g) ≫ (ihomOpIso S D).hom =
      (ihomOpIso S C).hom ≫ (ihom S.op).map (opFunctor.map g) :=
  (expComparison opFunctor S).naturality g

variable {S}

/-- The isomorphism `Fun(S, C)ᵒᵖ ≅ Fun(Sᵒᵖ, Cᵒᵖ)` is natural in `S`. -/
@[reassoc]
lemma opFunctor_map_pre_app_comp_ihomOpIso_hom {S' : SSet.{u}} (f : S' ⟶ S) :
    opFunctor.map ((pre f).app C) ≫ (ihomOpIso S' C).hom =
      (ihomOpIso S C).hom ≫ (pre (opFunctor.map f)).app C.op :=
  (NatTrans.congr_app (expComparison_whiskerLeft opFunctor f) C).symm

/-- The isomorphism `Fun(S, C)ᵒᵖ ≅ Fun(Sᵒᵖ, Cᵒᵖ)` commutes with evaluation at a vertex of `S`. -/
@[reassoc (attr := simp)]
lemma ihomOpIso_hom_comp_evalAt (s : S _⦋0⦌) :
    (ihomOpIso S C).hom ≫ evalAt (S.opObjEquiv.symm s) C.op = opFunctor.map (evalAt s C) := by
  have h : lift (const (S.opObjEquiv.symm s)) (𝟙 ((ihom S).obj C).op) =
      opFunctor.map (lift (const s) (𝟙 _)) ≫ prodComparison opFunctor S ((ihom S).obj C) := by
    ext : 1
    · simp [← Functor.map_comp, opFunctor_map_const]
    · simp [← Functor.map_comp]
  have h' : (ihomOpIso S C).hom ≫ lift (const (S.opObjEquiv.symm s)) (𝟙 _) =
      lift (const (S.opObjEquiv.symm s)) (𝟙 ((ihom S).obj C).op) ≫ S.op ◁ (ihomOpIso S C).hom := by
    ext : 1 <;> simp
  -- By `expComparison_ev`, whiskering `ihomOpIso` and evaluating is the inverse of the product
  -- comparison followed by the opposite of the evaluation; `h` cancels the product comparison.
  rw [evalAt_eq, evalAt_eq, reassoc_of% h', ihomOpIso_hom, expComparison_ev, h]
  simp

variable {C}

/-- The isomorphism `Fun(S, C)ᵒᵖ ≅ Fun(Sᵒᵖ, Cᵒᵖ)` sends the vertex given by a map `f : S ⟶ C` to
the vertex given by the opposite map `fᵒᵖ : Sᵒᵖ ⟶ Cᵒᵖ`. -/
@[simp]
lemma ihomOpIso_hom_app_ihomObj₀Equiv_symm (f : S ⟶ C) :
    (ihomOpIso S C).hom.app _ (opObjEquiv.symm ((ihomObj₀Equiv S C).symm f)) =
      (ihomObj₀Equiv S.op C.op).symm (opFunctor.map f) := by
  have h : lift (𝟙 S.op) (const (opObjEquiv.symm ((ihomObj₀Equiv S C).symm f))) =
      opFunctor.map (lift (𝟙 S) (const ((ihomObj₀Equiv S C).symm f))) ≫
        prodComparison opFunctor S ((ihom S).obj C) := by
    ext : 1 <;> simp [← Functor.map_comp]
  -- The uncurried form of `ihomOpIso` is the inverse of the product comparison followed by the
  -- opposite of the evaluation; `h` cancels the product comparison.
  rw [Equiv.eq_symm_apply, ihomObj₀Equiv_app, ihomOpIso_hom, uncurry_expComparison, h,
    Category.assoc, IsIso.hom_inv_id_assoc, ← Functor.map_comp, ← ihomObj₀Equiv_apply,
    Equiv.apply_symm_apply]

end SSet
