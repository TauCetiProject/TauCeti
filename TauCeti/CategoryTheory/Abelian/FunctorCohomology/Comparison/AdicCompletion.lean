/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.AdicCompletion
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.DerivedComplete
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.AdicCompletion
import TauCeti.RingTheory.AdicCompletion.Regular.Basic
import TauCeti.RingTheory.AdicCompletion.Regular.Reduction

/-!
# Comparisons of cohomology with completed coefficients

Let `S` be a commutative ring, `a : S`, and let `F`, `F'` be functors of `S`-modules with
`a`-regular values, compared by `β : φ ⋙ F ⟶ F'`. Suppose `β` induces `γ : φ ⋙ G ⟶ G'` on
reductions `F → G` and `F' → G'` modulo `a`. A reduction modulo `a` extends to the `(a)`-adic
completion, where it is again a reduction modulo `a`, and `a` stays regular there. The completed
values are derived `a`-complete, so the adic step applies: if the cohomology comparison is bijective
for `γ`, then it is bijective for the completion of `β`.

## Main results

* `CategoryTheory.Functor.IsExtComparisonBijective.adicCompletion`: a comparison that is bijective
  modulo `a` is bijective on `(a)`-adic completions.

## Provenance

Adapted from `New.Variety.exists_isReductionMod_moduleCompletion` and
`New.Variety.CoeffCompBijective.completion_wittOfMaxIdeal_of_almostCoeff` in
`src/Lib/PadicComparison/Primitive/PeriodCoefficients.lean` of
`leanprover-community/riemann-hypothesis` at `bc0e48a9c6` (Apache 2.0, descended from
`lsernau/grh-lean`), stated here for arbitrary coefficient functors.
-/

public section

open CategoryTheory Abelian TauCeti

namespace CategoryTheory.Functor

universe t t' w v v' u u'

variable {C : Type u} [Category.{v} C] {S : Type w} [CommRing S] {a : S}

/-- A map of coefficients that kills the multiples of `a` extends to the `(a)`-adic completion. -/
private noncomputable def adicCompletionReduction {F : C ⥤ ModuleCat.{w} S}
    {G : C ⥤ AddCommGrpCat.{w}} (q : moduleCoeff F ⟶ G)
    (hq : ∀ (A : C) (x : F.obj A), q.app A (a • x) = 0) :
    moduleCoeff (F ⋙ ModuleCat.adicCompletion (Ideal.span {a})) ⟶ G where
  app A := AddCommGrpCat.ofHom ((q.app A).hom.liftAdicCompletion (M := F.obj A) (hq A))
  naturality A B f := by
    ext x
    obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _
      (AdicCompletion.eval (Ideal.span {a}) (F.obj A) 1 x)
    exact (AddMonoidHom.liftAdicCompletion_apply _ (hq B)
      (AdicCompletion.eval_map_of_eval_eq_mk _ (F.map f).hom hm.symm)).trans <|
      (ConcreteCategory.congr_hom (q.naturality f) m).trans <|
        congrArg (G.map f) (AddMonoidHom.liftAdicCompletion_apply _ (hq A) hm.symm).symm

/-- **Completed coefficients.** Let `β : φ ⋙ F ⟶ F'` compare functors of `S`-modules on whose values
`a : S` is regular, and let it induce `γ` on reductions modulo `a` of `F` and `F'`. If the
cohomology comparison is bijective for `γ`, then it is bijective for the `(a)`-adic completion
of `β`. -/
theorem IsExtComparisonBijective.adicCompletion
    {C' : Type u'} [Category.{v'} C']
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})]
    {φ : C' ⥤ C} {F : C ⥤ ModuleCat.{w} S} {F' : C' ⥤ ModuleCat.{w} S}
    {G : C ⥤ AddCommGrpCat.{w}} {G' : C' ⥤ AddCommGrpCat.{w}}
    {q : moduleCoeff F ⟶ G} {q' : moduleCoeff F' ⟶ G'}
    {β : φ ⋙ F ⟶ F'} {γ : φ ⋙ G ⟶ G'}
    {N : C ⥤ AddCommGrpCat.{w}} {N' : C' ⥤ AddCommGrpCat.{w}} {α : N' ⟶ φ ⋙ N}
    (hF : ∀ A, IsSMulRegular (F.obj A) a) (hF' : ∀ A, IsSMulRegular (F'.obj A) a)
    (hq : ∀ A, IsSMulReductionMod a fun x : F.obj A ↦ q.app A x)
    (hq' : ∀ A, IsSMulReductionMod a fun x : F'.obj A ↦ q'.app A x)
    (hcomm : moduleCoeffMap β ≫ q' = φ.whiskerLeft q ≫ γ)
    (hγ : IsExtComparisonBijective.{t, t'} φ γ α) :
    IsExtComparisonBijective.{t, t'} φ
      (whiskerModuleCoeff (ModuleCat.adicCompletion (Ideal.span {a})) β) α := by
  have hzero (A : C) (x : F.obj A) : q.app A (a • x) = 0 :=
    (((isSMulReductionMod_iff _ _).1 (hq A)).2 _).2 ⟨x, rfl⟩
  have hzero' (A : C') (x : F'.obj A) : q'.app A (a • x) = 0 :=
    (((isSMulReductionMod_iff _ _).1 (hq' A)).2 _).2 ⟨x, rfl⟩
  have hdc (M : ModuleCat.{w} S) : IsDerivedComplete (Ideal.span {a})
      ((ModuleCat.adicCompletion (Ideal.span {a})).obj M) :=
    isDerivedComplete_adicCompletion (M := M) (Submodule.fg_span_singleton a)
  refine .of_mod (q := adicCompletionReduction q hzero)
    (q' := adicCompletionReduction q' hzero')
    (modShortExact_of_isSMulRegular_of_isSMulReductionMod (fun A ↦ (hF A).adicCompletion)
      fun A ↦ (hq A).liftAdicCompletion (hzero A))
    (modShortExact_of_isSMulRegular_of_isSMulReductionMod (fun A ↦ (hF' A).adicCompletion)
      fun A ↦ (hq' A).liftAdicCompletion (hzero' A))
    ?_ (fun n _ ↦ isDerivedComplete_extWithAction (fun A ↦ hdc (F.obj A)) N n)
    (isDerivedComplete_extWithAction (fun A ↦ hdc (F'.obj A)) N') hγ
  ext A x
  obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _
    (AdicCompletion.eval (Ideal.span {a}) (F.obj (φ.obj A)) 1 x)
  exact (AddMonoidHom.liftAdicCompletion_apply _ (hzero' A)
    (AdicCompletion.eval_map_of_eval_eq_mk _ (β.app A).hom hm.symm)).trans <|
    (ConcreteCategory.congr_hom (NatTrans.congr_app hcomm A) m).trans <|
      congrArg (γ.app A) (AddMonoidHom.liftAdicCompletion_apply _ (hzero (φ.obj A)) hm.symm).symm

end CategoryTheory.Functor
