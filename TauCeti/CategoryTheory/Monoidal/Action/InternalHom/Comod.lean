/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.InternalHom.Monadicity
public import TauCeti.CategoryTheory.Monoidal.Action.InternalHom.Transition
public import TauCeti.CategoryTheory.Monoidal.Comod.Dual
public import TauCeti.CategoryTheory.Monoidal.Opposite.Rigid

/-!
# Internal Homs as comodules over the dual of the internal endomorphisms

Let a monoidal category `C` act on `M`, and let `R` represent the internal Homs out of an object
`m` of `M`, so that every `R.obj Y` is a right module over the internal endomorphism monoid
`R.obj m`. If `R.obj m` has a right dual `B`, then `B` is a comonoid and `R.obj Y` is a right
`B`-comodule. This file packages the resulting functor from `M` to right `B`-comodules, shows that
it is an equivalence when the tensor comparisons `X ⊗ R.obj m ⟶ R.obj (X ⊙ₗ m)` are invertible (for
instance when the objects of `C` have right duals) and the hypotheses of Beck's monadicity theorem
hold, and compares the functors for two objects: the transition morphism `S.obj n ⟶ R.obj m` of
internal endomorphism monoids dualizes to a morphism of comonoids in the opposite direction, and a
lax left-linear functor `G : M ⥤ N` corresponds to corestriction along it when `internalHomMap` is
invertible.

This is the description of the finite pieces, and of the inclusions between them, in the relative
reconstruction theorem of Fargues and Scholze: there `M` is a full subcategory on which the given
functor to `C` is represented by `m`, and the comonoid of the theorem is the filtered colimit of the
duals `B` along the morphisms `internalEndDualTransition`.

As for right modules, right comodules over `B` in `C` are the objects of
`TauCeti.Comod Cᴹᵒᵖ (mop B)`, so no braiding is needed.

## Main definitions and results

* `internalHomRightComodFunctor`: the functor from `M` to right comodules over the dual of the
  internal endomorphism monoid.
* `isEquivalence_internalHomRightComodFunctor_of_isSplitPair`: a criterion for it to be an
  equivalence.
* `internalEndDualTransition`: the morphism between the duals, a morphism of comonoids by
  `isComonHom_internalEndDualTransition`, functorial by `internalEndDualTransition_id` and
  `internalEndDualTransition_comp`.
* `internalHomRightComodTransitionIso`: the functor `G` corresponds to corestriction.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Proposition VI.10.2 and its proof.
* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §7.9–7.10.
-/

public section

open CategoryTheory MonoidalCategory MonoidalOpposite TauCeti
open scoped MonoidalLeftAction

namespace CategoryTheory.MonoidalCategory.MonoidalLeftAction

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

section

variable {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M]
  {m : M} {R : M ⥤ C} (adj : actionRight C m ⊣ R) {B : C} (p : ExactPairing (R.obj m) B)

/-- The comonoid structure on the right dual `B` of the internal endomorphism monoid `R.obj m`,
as an object of the monoidal opposite. -/
noncomputable abbrev internalEndDualComonObj : ComonObj (mop B) :=
  letI := internalEndMonObj adj
  (MonoidalOpposite.exactPairing (R.obj m) B).comonObj

/-- The functor of internal Homs out of `m`, with values in right comodules over the right dual `B`
of the internal endomorphism monoid of `m`. -/
@[expose] noncomputable def internalHomRightComodFunctor :
    letI := internalEndDualComonObj adj p
    M ⥤ Comod Cᴹᵒᵖ (mop B) :=
  letI := internalEndMonObj adj
  internalHomRightModFunctor adj ⋙ Comod.ofMod Cᴹᵒᵖ (MonoidalOpposite.exactPairing (R.obj m) B)

/-- The underlying object of the comodule of internal Homs is the internal Hom. -/
@[simp]
theorem internalHomRightComodFunctor_obj_X (Y : M) :
    letI := internalEndDualComonObj adj p
    ((internalHomRightComodFunctor adj p).obj Y).X = mop (R.obj Y) :=
  (rfl)

/-- The functor to comodules acts on morphisms by the representing functor. -/
@[simp]
theorem internalHomRightComodFunctor_map_hom {Y Z : M} (f : Y ⟶ Z) :
    letI := internalEndDualComonObj adj p
    ((internalHomRightComodFunctor adj p).map f).hom = (R.map f).mop :=
  (rfl)

/-- The coaction on the comodule of internal Homs is the coevaluation of the dual followed by
composition with the internal endomorphisms. -/
@[simp]
theorem internalHomRightComodFunctor_obj_coact (Y : M) :
    letI := internalEndDualComonObj adj p
    ((internalHomRightComodFunctor adj p).obj Y).coact =
      actionPairingUnit (mop B) (mop (R.obj m)) (mop (R.obj Y)) ≫
        mop B ⊴ₗ (internalHomComp adj adj Y).mop :=
  (rfl)

/-- Evaluating the coaction on the comodule of internal Homs against `R.obj m` is composition with
the internal endomorphisms. -/
theorem internalHomRightComodFunctor_obj_coact_eval (Y : M) :
    letI := internalEndDualComonObj adj p
    mop (R.obj m) ⊴ₗ ((internalHomRightComodFunctor adj p).obj Y).coact ≫
        actionPairingCounit (mop B) (mop (R.obj m)) (mop (R.obj Y)) =
      (internalHomComp adj adj Y).mop := by
  rw [internalHomRightComodFunctor_obj_coact]
  -- The underlying object is `mop (R.obj Y)`, by `internalHomRightComodFunctor_obj_X`.
  exact actionPairing_transpose_eval (mop B) (mop (R.obj m)) (internalHomComp adj adj Y).mop

/-- The functor to right comodules over the dual is an equivalence when the functor to right modules
over the internal endomorphism monoid is. -/
theorem isEquivalence_internalHomRightComodFunctor
    (h : letI := internalEndMonObj adj; (internalHomRightModFunctor adj).IsEquivalence) :
    letI := internalEndDualComonObj adj p
    (internalHomRightComodFunctor adj p).IsEquivalence :=
  let _ := internalEndMonObj adj
  have := h
  have : (Comod.ofMod Cᴹᵒᵖ (MonoidalOpposite.exactPairing (R.obj m) B)).IsEquivalence :=
    (Comod.modEquivalence Cᴹᵒᵖ (MonoidalOpposite.exactPairing (R.obj m) B)).isEquivalence_functor
  by unfold internalHomRightComodFunctor; infer_instance

end

/-- Suppose that the tensor comparisons `X ⊗ R.obj m ⟶ R.obj (X ⊙ₗ m)` are invertible, for
instance because `C` is rigid, and that `M` has and `R` preserves and reflects coequalizers of
`R`-split pairs. Then `M` is equivalent to the category of right comodules over the right dual of
the internal endomorphism monoid of `m`. -/
theorem isEquivalence_internalHomRightComodFunctor_of_isSplitPair
    {M : Type u₂} [Category.{v₁} M] [MonoidalLeftAction C M] {m : M} {R : M ⥤ C}
    (adj : actionRight C m ⊣ R) {B : C} (p : ExactPairing (R.obj m) B)
    [Monad.HasCoequalizerOfIsSplitPair R] [Monad.PreservesColimitOfIsSplitPair R]
    [Monad.ReflectsColimitOfIsSplitPair R] [∀ X : C, IsIso (internalHomTensorStrength adj X m)] :
    letI := internalEndDualComonObj adj p
    (internalHomRightComodFunctor adj p).IsEquivalence :=
  isEquivalence_internalHomRightComodFunctor adj p
    (isEquivalence_internalHomRightModFunctor_of_isSplitPair adj)

/-! ### Transitions -/

section

variable {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M]
  {N : Type u₃} [Category.{v₃} N] [MonoidalLeftAction C N]
  {m : M} {n : N} {R : M ⥤ C} {S : N ⥤ C}
  (adjR : actionRight C m ⊣ R) (adjS : actionRight C n ⊣ S)
  {G : M ⥤ N} [G.LaxLeftLinear C] (t : n ⟶ G.obj m)
  {A B : C} (p : ExactPairing (R.obj m) A) (q : ExactPairing (S.obj n) B)

/-- The mate of the transition morphism `S.obj n ⟶ R.obj m`, between right duals of the internal
endomorphism monoids. It is given in the monoidal opposite, where these duals are comonoids. -/
noncomputable def internalEndDualTransition [IsIso ((internalHomMap adjR adjS t).app m)] :
    mop A ⟶ mop B :=
  ExactPairing.leftMate (MonoidalOpposite.exactPairing (S.obj n) B)
    (MonoidalOpposite.exactPairing (R.obj m) A) (internalEndTransition adjR adjS t).mop

/-- The dual transition morphism is the left mate, in the monoidal opposite, of the transition
morphism. -/
theorem internalEndDualTransition_def [IsIso ((internalHomMap adjR adjS t).app m)] :
    internalEndDualTransition adjR adjS t p q =
      ExactPairing.leftMate (MonoidalOpposite.exactPairing (S.obj n) B)
        (MonoidalOpposite.exactPairing (R.obj m) A) (internalEndTransition adjR adjS t).mop :=
  (rfl)

/-- Evaluating the dual transition morphism against `S.obj n` is evaluating against the image of
the transition morphism. -/
theorem internalEndDualTransition_comp_evaluation [IsIso ((internalHomMap adjR adjS t).app m)] :
    (internalEndDualTransition adjR adjS t p q).unmop ▷ S.obj n ≫ ε_ (S.obj n) B =
      A ◁ internalEndTransition adjR adjS t ≫ ε_ (R.obj m) A := by
  simpa only [unmop_comp, unmop_whiskerLeft, unmop_whiskerRight, MonoidalOpposite.unmop_evaluation,
    Quiver.Hom.unmop_mop, unmop_mop, internalEndDualTransition_def] using
    congrArg Quiver.Hom.unmop (ExactPairing.leftMate_comp_evaluation
      (MonoidalOpposite.exactPairing (S.obj n) B) (MonoidalOpposite.exactPairing (R.obj m) A)
      (internalEndTransition adjR adjS t).mop)

/-- The dual transition morphism is a morphism of comonoids. -/
instance isComonHom_internalEndDualTransition [IsIso ((internalHomMap adjR adjS t).app m)] :
    letI := internalEndDualComonObj adjR p
    letI := internalEndDualComonObj adjS q
    IsComonHom (internalEndDualTransition adjR adjS t p q) :=
  letI := internalEndMonObj adjR
  letI := internalEndMonObj adjS
  ExactPairing.isComonHom_leftMate _ _ _

/-- The functor `G` corresponds to corestriction of comodules along the dual transition morphism.
-/
noncomputable def internalHomRightComodTransitionIso [IsIso (internalHomMap adjR adjS t)] :
    letI := internalEndDualComonObj adjR p
    letI := internalEndDualComonObj adjS q
    internalHomRightComodFunctor adjR p ⋙
        Comod.corestrict (internalEndDualTransition adjR adjS t p q) ≅
      G ⋙ internalHomRightComodFunctor adjS q :=
  letI := internalEndMonObj adjR
  letI := internalEndMonObj adjS
  Functor.isoWhiskerLeft (internalHomRightModFunctor adjR)
      (Comod.comapCompOfMod Cᴹᵒᵖ (MonoidalOpposite.exactPairing (S.obj n) B)
        (MonoidalOpposite.exactPairing (R.obj m) A) (internalEndTransition adjR adjS t).mop).symm ≪≫
    Functor.isoWhiskerRight (asIso (internalHomRightModTransition adjR adjS t))
      (Comod.ofMod Cᴹᵒᵖ (MonoidalOpposite.exactPairing (S.obj n) B))

/-- The comparison of comodules has the comparison of internal Homs as underlying morphism. -/
@[simp]
theorem internalHomRightComodTransitionIso_hom_app_hom [IsIso (internalHomMap adjR adjS t)]
    (Y : M) :
    letI := internalEndDualComonObj adjS q
    ((internalHomRightComodTransitionIso adjR adjS t p q).hom.app Y).hom =
      ((internalHomMap adjR adjS t).app Y).mop := by
  let _ := internalEndMonObj adjR
  let _ := internalEndMonObj adjS
  let _ := internalEndDualComonObj adjS q
  -- Write the component of the composite isomorphism as the inverse of `Comod.comapCompOfMod`
  -- followed by the image of `internalHomRightModTransition` under `Comod.ofMod`.
  change ((Comod.comapCompOfMod Cᴹᵒᵖ (MonoidalOpposite.exactPairing (S.obj n) B)
      (MonoidalOpposite.exactPairing (R.obj m) A) (internalEndTransition adjR adjS t).mop).inv.app
        ((internalHomRightModFunctor adjR).obj Y)).hom ≫
      ((internalHomRightModTransition adjR adjS t).app Y).hom = _
  rw [Comod.comapCompOfMod_inv_app_hom, internalHomRightModTransition_app_hom]
  -- The identity is that of `mop (R.obj Y)`, by `internalHomRightModFunctor_obj_X`.
  exact Category.id_comp ((internalHomMap adjR adjS t).app Y).mop

/-- The inverse of the comparison of comodules has the inverse of the comparison of internal Homs as
underlying morphism. -/
@[simp]
theorem internalHomRightComodTransitionIso_inv_app_hom [IsIso (internalHomMap adjR adjS t)]
    (Y : M) :
    letI := internalEndDualComonObj adjS q
    ((internalHomRightComodTransitionIso adjR adjS t p q).inv.app Y).hom =
      (inv ((internalHomMap adjR adjS t).app Y)).mop := by
  let _ := internalEndDualComonObj adjR p
  let _ := internalEndDualComonObj adjS q
  have h := congrArg Comod.Hom.hom
    ((internalHomRightComodTransitionIso adjR adjS t p q).hom_inv_id_app Y)
  rw [Comod.comp_hom, internalHomRightComodTransitionIso_hom_app_hom] at h
  -- By `internalHomRightComodFunctor_obj_X`, `h` says that this component is right inverse to the
  -- comparison in `Cᴹᵒᵖ`.
  have : IsIso ((internalHomMap adjR adjS t).app Y).mop := inferInstance
  exact (IsIso.eq_inv_of_hom_inv_id (f := ((internalHomMap adjR adjS t).app Y).mop) h).trans
    ((mopFunctor C).map_inv ((internalHomMap adjR adjS t).app Y)).symm

/-! ### Functoriality of the dual transition morphisms -/

/-- The dual transition morphism of the identity functor and the identity morphism is the identity.
-/
@[simp]
theorem internalEndDualTransition_id :
    internalEndDualTransition adjR adjR (G := 𝟭 M) (𝟙 m) p p = 𝟙 (mop A) := by
  rw [internalEndDualTransition_def, internalEndTransition_id, mop_id,
    ExactPairing.leftMate_id]

variable {P : Type u₄} [Category.{v₄} P] [MonoidalLeftAction C P] {o : P} {T : P ⥤ C}
  (adjT : actionRight C o ⊣ T) {H : N ⥤ P} [H.LaxLeftLinear C] (s : o ⟶ H.obj n)
  {D : C} (r : ExactPairing (T.obj o) D)

/-- The dual transition morphism of a composite is the composite of the dual transition
morphisms. -/
theorem internalEndDualTransition_comp [IsIso ((internalHomMap adjR adjS t).app m)]
    [IsIso ((internalHomMap adjS adjT s).app n)]
    [IsIso ((internalHomMap adjR adjT (G := G ⋙ H) (s ≫ H.map t)).app m)] :
    internalEndDualTransition adjR adjT (G := G ⋙ H) (s ≫ H.map t) p r =
      internalEndDualTransition adjR adjS t p q ≫ internalEndDualTransition adjS adjT s q r := by
  rw [internalEndDualTransition_def, internalEndDualTransition_def, internalEndDualTransition_def,
    internalEndTransition_comp adjR adjS t adjT s, mop_comp,
    ExactPairing.comp_leftMate _ (MonoidalOpposite.exactPairing (S.obj n) B)]

end

end CategoryTheory.MonoidalCategory.MonoidalLeftAction
