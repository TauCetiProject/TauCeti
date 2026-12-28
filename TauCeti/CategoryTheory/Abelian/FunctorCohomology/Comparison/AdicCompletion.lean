/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.AdicCompletion
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.DerivedComplete
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.Regular.Basic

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

/-- An additive map that kills the multiples of `a` kills the submodule `(a) ^ 1 M`. -/
private theorem toAddSubgroup_le_ker {M G : Type*} [AddCommGroup M] [Module S M] [AddCommGroup G]
    (f : M →+ G) (hf : ∀ x, f (a • x) = 0) :
    (Ideal.span {a} ^ 1 • (⊤ : Submodule S M)).toAddSubgroup ≤ f.ker := by
  rw [pow_one, Submodule.ideal_span_singleton_smul]
  rintro _ ⟨y, -, rfl⟩
  exact hf y

/-- An additive map that kills the multiples of `a` extends to the `(a)`-adic completion, through
the quotient modulo `a`. -/
private noncomputable def liftAdicCompletion {M G : Type*} [AddCommGroup M] [Module S M]
    [AddCommGroup G] (f : M →+ G) (hf : ∀ x, f (a • x) = 0) :
    AdicCompletion (Ideal.span {a}) M →+ G :=
  (QuotientAddGroup.lift _ f (toAddSubgroup_le_ker f hf)).comp
    (AdicCompletion.eval (Ideal.span {a}) M 1).toAddMonoidHom

/-- The extension to the completion takes the value of `f` at any representative modulo `a`. -/
private theorem liftAdicCompletion_apply {M G : Type*} [AddCommGroup M] [Module S M]
    [AddCommGroup G] (f : M →+ G) (hf : ∀ x, f (a • x) = 0)
    {x : AdicCompletion (Ideal.span {a}) M} {m : M}
    (hm : AdicCompletion.eval (Ideal.span {a}) M 1 x = Submodule.Quotient.mk m) :
    liftAdicCompletion f hf x = f m :=
  congrArg (QuotientAddGroup.lift _ f (toAddSubgroup_le_ker f hf)) hm

/-- If `m` represents `x` modulo `a`, then `f m` represents the image of `x` under the completion
of `f`. -/
private theorem eval_one_map {M M' : Type*} [AddCommGroup M] [Module S M] [AddCommGroup M']
    [Module S M'] (f : M →ₗ[S] M') {x : AdicCompletion (Ideal.span {a}) M} {m : M}
    (hm : AdicCompletion.eval (Ideal.span {a}) M 1 x = Submodule.Quotient.mk m) :
    AdicCompletion.eval (Ideal.span {a}) M' 1 (AdicCompletion.map (Ideal.span {a}) f x) =
      Submodule.Quotient.mk (f m) := by
  rw [AdicCompletion.eval_apply, AdicCompletion.map_val_apply, ← AdicCompletion.eval_apply, hm]
  rfl

/-- The extension of a reduction modulo `a` to the `(a)`-adic completion is a reduction
modulo `a`. -/
private theorem isSMulReductionMod_liftAdicCompletion {M G : Type*} [AddCommGroup M] [Module S M]
    [AddCommGroup G] (f : M →+ G) (hf : ∀ x, f (a • x) = 0) (h : IsSMulReductionMod a f) :
    IsSMulReductionMod a (liftAdicCompletion f hf) := by
  obtain ⟨hsurj, hexact⟩ := (isSMulReductionMod_iff _ _).1 h
  refine (isSMulReductionMod_iff _ _).2 ⟨fun y ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨m, hm⟩ := hsurj y
    exact ⟨AdicCompletion.of _ _ m, (liftAdicCompletion_apply f hf rfl).trans hm⟩
  · obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _
      (AdicCompletion.eval (Ideal.span {a}) M 1 x)
    -- `x` is a multiple of `a` exactly when its representative `m` is.
    have hx := Submodule.ext_iff.1 (AdicCompletion.pow_smul_top_eq_ker_eval (n := 1) (M := M)
      (Submodule.fg_span_singleton a)) x
    rw [LinearMap.mem_ker, ← hm, Submodule.Quotient.mk_eq_zero, pow_one,
      Submodule.ideal_span_singleton_smul, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_smul_pointwise_iff_exists] at hx
    simp only [Submodule.mem_top, true_and] at hx
    rw [liftAdicCompletion_apply f hf hm.symm]
    exact (hexact m).trans hx.symm

/-- A map of coefficients that kills the multiples of `a` extends to the `(a)`-adic completion. -/
private noncomputable def adicCompletionReduction {F : C ⥤ ModuleCat.{w} S}
    {G : C ⥤ AddCommGrpCat.{w}} (q : moduleCoeff F ⟶ G)
    (hq : ∀ (A : C) (x : F.obj A), q.app A (a • x) = 0) :
    moduleCoeff (F ⋙ ModuleCat.adicCompletion (Ideal.span {a})) ⟶ G where
  app A := AddCommGrpCat.ofHom (liftAdicCompletion (M := F.obj A) (q.app A).hom (hq A))
  naturality A B f := by
    ext x
    obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _
      (AdicCompletion.eval (Ideal.span {a}) (F.obj A) 1 x)
    exact (liftAdicCompletion_apply _ (hq B) (eval_one_map (F.map f).hom hm.symm)).trans <|
      (ConcreteCategory.congr_hom (q.naturality f) m).trans <|
        congrArg (G.map f) (liftAdicCompletion_apply _ (hq A) hm.symm).symm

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
    have : IsAdicComplete (Ideal.span {a}) (AdicCompletion (Ideal.span {a}) M) :=
      AdicCompletion.isAdicComplete (Submodule.fg_span_singleton a)
    .of_isAdicComplete (M := AdicCompletion (Ideal.span {a}) M)
  refine .of_mod (q := adicCompletionReduction q hzero)
    (q' := adicCompletionReduction q' hzero')
    (modShortExact_of_isSMulRegular_of_isSMulReductionMod (fun A ↦ (hF A).adicCompletion)
      fun A ↦ isSMulReductionMod_liftAdicCompletion _ (hzero A) (hq A))
    (modShortExact_of_isSMulRegular_of_isSMulReductionMod (fun A ↦ (hF' A).adicCompletion)
      fun A ↦ isSMulReductionMod_liftAdicCompletion _ (hzero' A) (hq' A))
    ?_ (fun n _ ↦ isDerivedComplete_extWithAction (fun A ↦ hdc (F.obj A)) N n)
    (isDerivedComplete_extWithAction (fun A ↦ hdc (F'.obj A)) N') hγ
  ext A x
  obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _
    (AdicCompletion.eval (Ideal.span {a}) (F.obj (φ.obj A)) 1 x)
  exact (liftAdicCompletion_apply _ (hzero' A) (eval_one_map (β.app A).hom hm.symm)).trans <|
    (ConcreteCategory.congr_hom (NatTrans.congr_app hcomm A) m).trans <|
      congrArg (γ.app A) (liftAdicCompletion_apply _ (hzero (φ.obj A)) hm.symm).symm

end CategoryTheory.Functor
