/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.CategoryTheory.Sites.SheafCohomology.Terminal
public import TauCeti.CategoryTheory.Sites.SheafCohomology.LongExactSequence
import TauCeti.Algebra.Homology.ShortComplex.FunctorCategory

/-!
# The long exact sequence of cohomology presheaves

Let `0 ⟶ F₁ ⟶ F₂ ⟶ F₃ ⟶ 0` be a short exact sequence of abelian sheaves on a site. For every object
`U` there is a connecting map `Hⁿ(U, F₃) ⟶ Hⁿ⁺¹(U, F₁)`, given by the Yoneda product with the class
of the extension. These maps are natural in `U`, so they form a morphism of presheaves
(`CategoryTheory.ShortComplex.ShortExact.cohomologyPresheafδ`), and the long sequence of cohomology
presheaves is exact. The connecting map is natural in the short exact sequence. At a terminal object
it agrees with the connecting map in the cohomology of the site.

The construction adapts Brian Nugent’s `CategoryTheory.Sheaf.H.δ` in Mathlib to cohomology over
an object. Exactness uses Joël Riou’s lemmas
`Ext.covariant_sequence_exact₁'`, `Ext.covariant_sequence_exact₂'` and
`Ext.covariant_sequence_exact₃'` in Mathlib.
-/

public section

noncomputable section

open CategoryTheory Abelian Limits Sheaf TauCeti.CategoryTheory

universe w v u

namespace CategoryTheory.ShortComplex.ShortExact

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{v}] [HasExt.{w} (Sheaf J AddCommGrpCat.{v})]
  {S T : ShortComplex (Sheaf J AddCommGrpCat.{v})} (hS : S.ShortExact) (hT : T.ShortExact)

/-- The connecting map `Hⁿ(U, F₃) ⟶ Hⁿ⁺¹(U, F₁)` of a short exact sequence of abelian sheaves, as a
morphism of presheaves in `U`. -/
def cohomologyPresheafδ (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) :
    S.X₃.cohomologyPresheaf n₀ ⟶ S.X₁.cohomologyPresheaf n₁ where
  app U := AddCommGrpCat.ofHom (hS.extClass.postcomp ((freeYonedaSheafFunctor J).obj U.unop) h)
  naturality U _ i :=
    -- Restriction is the Yoneda product with a morphism of free sheaves on the other side.
    AddCommGrpCat.ext fun (x : Ext ((freeYonedaSheafFunctor J).obj U.unop) S.X₃ n₀) ↦
      Ext.comp_assoc_of_first_deg_zero (Ext.mk₀ ((freeYonedaSheafFunctor J).map i.unop)) x
        hS.extClass h

/-- The connecting map is the Yoneda product with the class of the extension. -/
lemma cohomologyPresheafδ_app_apply (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) (U : C) (x : S.X₃.H' n₀ U) :
    (hS.cohomologyPresheafδ n₀ n₁ h).app (Opposite.op U) x =
      Ext.comp (X := (freeYonedaSheafFunctor J).obj U) x hS.extClass h :=
  (rfl)

/-- The connecting map is the Yoneda product with the class of the extension, on classes transported
by `Sheaf.H'AddEquivExt`. -/
lemma H'AddEquivExt_cohomologyPresheafδ_app_apply (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) (U : C)
    (x : S.X₃.H' n₀ U) :
    S.X₁.H'AddEquivExt n₁ U ((hS.cohomologyPresheafδ n₀ n₁ h).app (Opposite.op U) x) =
      (S.X₃.H'AddEquivExt n₀ U x).comp hS.extClass h :=
  (rfl)

/-- The connecting map is natural in the short exact sequence. -/
@[reassoc]
lemma cohomologyPresheafδ_naturality (φ : S ⟶ T) (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) :
    (cohomologyPresheafFunctor J n₀).map φ.τ₃ ≫ hT.cohomologyPresheafδ n₀ n₁ h =
      hS.cohomologyPresheafδ n₀ n₁ h ≫ (cohomologyPresheafFunctor J n₁).map φ.τ₁ := by
  ext U x
  apply (T.X₁.H'AddEquivExt n₁ U.unop).injective
  rw [NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply]
  rw [H'AddEquivExt_cohomologyPresheafδ_app_apply,
    cohomologyPresheafFunctor_map_app_apply, cohomologyPresheafFunctor_map_app_apply,
    H'AddEquivExt_cohomologyPresheafδ_app_apply]
  rw [Ext.comp_assoc_of_second_deg_zero,
    Ext.comp_assoc_of_third_deg_zero, hS.extClass_naturality hT φ]

/-- The composite `Hⁿ(-, F₂) ⟶ Hⁿ(-, F₃) ⟶ Hⁿ⁺¹(-, F₁)` vanishes. -/
@[reassoc (attr := simp)]
lemma map_g_comp_cohomologyPresheafδ (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) :
    (cohomologyPresheafFunctor J n₀).map S.g ≫ hS.cohomologyPresheafδ n₀ n₁ h = 0 := by
  ext U x
  -- Over `U` both maps are postcomposition on `Ext` from the free abelian sheaf on `U`.
  exact (TauCeti.exact_postcomp₃ hS ((freeYonedaSheafFunctor J).obj U.unop) n₀ n₁
    h).apply_apply_eq_zero x

/-- The composite `Hⁿ(-, F₃) ⟶ Hⁿ⁺¹(-, F₁) ⟶ Hⁿ⁺¹(-, F₂)` vanishes. -/
@[reassoc (attr := simp)]
lemma cohomologyPresheafδ_comp_map_f (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) :
    hS.cohomologyPresheafδ n₀ n₁ h ≫ (cohomologyPresheafFunctor J n₁).map S.f = 0 := by
  ext U x
  -- Over `U` both maps are postcomposition on `Ext` from the free abelian sheaf on `U`.
  exact (TauCeti.exact_postcomp₁ hS ((freeYonedaSheafFunctor J).obj U.unop) n₀ n₁
    h).apply_apply_eq_zero x

include hS in
/-- The long sequence of cohomology presheaves is exact at `Hⁿ(-, F₂)`. -/
theorem exact_map_cohomologyPresheafFunctor (n : ℕ) :
    (S.map (cohomologyPresheafFunctor J n)).Exact :=
  (ShortComplex.exact_iff_evaluation _).mpr fun U ↦
    Ext.covariant_sequence_exact₂' ((freeYonedaSheafFunctor J).obj U.unop) hS n

/-- The long sequence of cohomology presheaves is exact at `Hⁿ(-, F₃)`. -/
theorem exact_map_g_cohomologyPresheafδ (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) :
    (ShortComplex.mk _ _ (map_g_comp_cohomologyPresheafδ hS n₀ n₁ h)).Exact :=
  (ShortComplex.exact_iff_evaluation _).mpr fun U ↦
    Ext.covariant_sequence_exact₃' ((freeYonedaSheafFunctor J).obj U.unop) hS n₀ n₁ h

/-- The long sequence of cohomology presheaves is exact at `Hⁿ⁺¹(-, F₁)`. -/
theorem exact_cohomologyPresheafδ_map_f (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) :
    (ShortComplex.mk _ _ (cohomologyPresheafδ_comp_map_f hS n₀ n₁ h)).Exact :=
  (ShortComplex.exact_iff_evaluation _).mpr fun U ↦
    Ext.covariant_sequence_exact₁' ((freeYonedaSheafFunctor J).obj U.unop) hS n₀ n₁ h

/-- At a terminal object the connecting map of cohomology presheaves is the connecting map of the
cohomology of the site. -/
lemma cohomologyPresheafObjIsoH_hom_cohomologyPresheafδ
    (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) {T : C} (hT : IsTerminal T) (x : S.X₃.H' n₀ T) :
    (S.X₁.cohomologyPresheafObjIsoH n₁ hT).hom
        ((hS.cohomologyPresheafδ n₀ n₁ h).app (Opposite.op T) x) =
      H.δ hS n₀ n₁ h ((S.X₃.cohomologyPresheafObjIsoH n₀ hT).hom x) := by
  rw [cohomologyPresheafδ_app_apply, H.δ_apply]
  refine (cohomologyPresheafObjIsoH_hom_apply _ n₁ hT _).trans (Eq.trans ?_
    (congrArg (fun y ↦ Ext.comp y hS.extClass h)
      (cohomologyPresheafObjIsoH_hom_apply _ n₀ hT x)).symm)
  exact (Ext.comp_assoc_of_first_deg_zero _ _ _ h).symm

end CategoryTheory.ShortComplex.ShortExact
