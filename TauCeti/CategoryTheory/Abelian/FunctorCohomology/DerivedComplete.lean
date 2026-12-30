/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
public import TauCeti.Algebra.Category.ModuleCat.Basic
public import TauCeti.Algebra.Regular.SMul
public import TauCeti.Algebra.Homology.DerivedCategory.Ext.Product
public import TauCeti.Algebra.Homology.DerivedCategory.Ext.WithAction
public import TauCeti.Algebra.Homology.Ext.Basic
public import TauCeti.Algebra.Homology.ShortComplex.FunctorCategory
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.UliftCoeff
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Module

/-!
# Derived completeness of functor cohomology and comparisons modulo a scalar

Let `S` be a ring, `Φ : C ⥤ ModuleCat S` a functor of coefficients,
`N : C ⥤ AddCommGrpCat` and `a : S`. The mod-`a` sequence API (`ModShortExact` and its
constructor) works over any ring `S`; commutativity of `S` is needed only for the scalar
action on cohomology, in the `CategoryTheory.Functor` section below.

The cohomology groups `Extⁿ(N, Φ)` carry an `S`-module
structure (`TauCeti.Abelian.ExtWithAction (CategoryTheory.Functor.moduleScalarAction Φ) N n`),
in which `a • x` is the push-forward of `x` along multiplication by `a` on the coefficients.

## Main results

* `TauCeti.ModShortExact`: the short exact sequence `0 → Φ → Φ → G → 0` whose first map is
  multiplication by `a` and whose second map is a reduction `q` modulo `a`; it is produced
  from objectwise torsion-freeness and reduction data by
  `TauCeti.modShortExact_of_isSMulRegular_of_isSMulReductionMod`, and a class killed by `q`
  is a multiple of `a` (`TauCeti.ModShortExact.exists_smul_eq_of_comp_mk₀_eq_zero`).
  The sequence stays short exact after lifting both coefficients to a larger universe
  (`TauCeti.ModShortExact.uliftCoeff`), because the lift preserves the scalar map
  (`CategoryTheory.Functor.uliftCoeff_map_moduleScalarAction`).
* `CategoryTheory.Functor.isDerivedComplete_extWithAction`: if every value `Φ(A)` is derived
  `I`-complete for an ideal `I` of `S`, then every cohomology group `Extⁿ(N, Φ)` is derived
  `I`-complete.
* `CategoryTheory.Functor.IsExtComparisonBijective.of_mod`: the adic step. If a comparison of
  coefficient functors is bijective after reduction modulo `a`, and the cohomology groups are
  derived `a`-complete, then the comparison is bijective.

## References

* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean, file
  `src/Lib/PadicComparison/Completion.lean` (declarations
  `New.Variety.IsDerivedComplete.cohomology`,
  `New.Variety.modShortExact_of_isSMulRegular_of_isReductionMod`,
  `New.Variety.ModShortExact.exists_smul_eq_of_push_eq_zero`,
  `New.Variety.Comparison.IsBijective.of_mod`) and
  `src/Lib/PadicComparison/Descent/TestCategory.lean` (`New.Variety.IsReductionMod`);
  Apache 2.0, Copyright 2026 Anthropic, PBC. The statements and proof plans are adapted from
  these declarations, restated with Mathlib's `Ext` groups, the telescope definition of
  derived completeness of `TauCeti.RingTheory.AdicCompletion.DerivedComplete`, and the
  comparison maps of `TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison`. The
  ported constructor `New.Variety.modShortExact_of_isSMulRegular_of_isReductionMod` lives in
  this file, as `TauCeti.modShortExact_of_isSMulRegular_of_isSMulReductionMod`.
* Stacks Project, Section 15.94, Tag 091N, in particular the derived Nakayama lemma
  (Tag 0G1U) and successive approximation.
-/

public section

open CategoryTheory Abelian Function TauCeti TauCeti.Abelian

universe t t' w v u u' w'

namespace TauCeti

variable {C : Type u} [Category.{v} C]
  {S : Type*} [Ring S] {Φ : C ⥤ ModuleCat.{w} S}

/-- The sequence `0 → Φ → Φ → G → 0` whose first map is multiplication by `a` on the
coefficients `Φ` and whose second map is `q` is short exact. -/
def ModShortExact {G : C ⥤ AddCommGrpCat.{w}} (a : S) (q : Functor.moduleCoeff Φ ⟶ G) :
    Prop :=
  ∃ zero_comp : (Functor.moduleScalarAction Φ a).asHom ≫ q = 0,
    (ShortComplex.mk (Functor.moduleScalarAction Φ a).asHom q zero_comp).ShortExact

/-- The defining property of the mod-`a` short exact sequence, stated as an `Iff` so that
it can be used from other modules. -/
theorem modShortExact_iff {G : C ⥤ AddCommGrpCat.{w}} (a : S) (q : Functor.moduleCoeff Φ ⟶ G) :
    ModShortExact a q ↔ ∃ zero_comp : (Functor.moduleScalarAction Φ a).asHom ≫ q = 0,
      (ShortComplex.mk (Functor.moduleScalarAction Φ a).asHom q zero_comp).ShortExact :=
  Iff.rfl

/-- Lifting the underlying additive coefficients agrees with taking the additive coefficients of
the lifted module functor, by unfolding the two universe lifts. -/
theorem _root_.CategoryTheory.Functor.uliftCoeff_obj_moduleCoeff (Φ : C ⥤ ModuleCat.{w} S) :
    (Functor.uliftCoeff.{w'} C).obj (Functor.moduleCoeff Φ) =
      Functor.moduleCoeff (Φ ⋙ ModuleCat.uliftFunctor.{w'} S) :=
  (rfl)

/-- Raising the universe of the additive coefficients carries the scalar map of `Φ` to the
scalar map of its universe lift as a module-valued functor. The common source and target are
identified by `Functor.uliftCoeff_obj_moduleCoeff`. -/
theorem _root_.CategoryTheory.Functor.uliftCoeff_map_moduleScalarAction
    (Φ : C ⥤ ModuleCat.{w} S) (a : S) :
    (Functor.uliftCoeff.{w'} C).map (Functor.moduleScalarAction Φ a).asHom =
      (Functor.moduleScalarAction (Φ ⋙ ModuleCat.uliftFunctor.{w'} S) a).asHom := by
  refine NatTrans.ext (funext fun A ↦ ?_)
  ext x : 2
  rw [Functor.whiskeringRight_obj_map, Functor.whiskerRight_app, AddCommGrpCat.uliftFunctor_map]
  -- The hom projection needs the object of the lifted functor to reduce to the bundled ULift.
  erw [AddCommGrpCat.hom_ofHom, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
    AddEquiv.coe_toAddMonoidHom, AddEquiv.coe_toAddMonoidHom,
    Functor.moduleScalarAction_app_apply Φ a A,
    Functor.moduleScalarAction_app_apply (Φ ⋙ ModuleCat.uliftFunctor.{w'} S) a A]
  let e := ULift.moduleEquiv (R := S) (M := Φ.obj A)
  exact e.symm.map_smul a (e x)

/-- A short exact reduction sequence modulo `a` stays short exact after lifting the coefficient
universes, with multiplication by `a` on the lifted module functor.
The source of the lifted reduction is identified by `Functor.uliftCoeff_obj_moduleCoeff`. -/
theorem ModShortExact.uliftCoeff {G : C ⥤ AddCommGrpCat.{w}} {a : S}
    {q : Functor.moduleCoeff Φ ⟶ G} (h : ModShortExact a q) :
    ModShortExact (Φ := Φ ⋙ ModuleCat.uliftFunctor.{w'} S) a
      ((Functor.uliftCoeff.{w'} C).map q) := by
  obtain ⟨hzero, hexact⟩ := (modShortExact_iff a q).mp h
  let T := (ShortComplex.mk (Functor.moduleScalarAction Φ a).asHom q hzero).map
    (Functor.uliftCoeff.{w'} C)
  apply (modShortExact_iff _ _).mpr
  -- The rewrite uses the common source of the lifted reductions (uliftCoeff_obj_moduleCoeff).
  erw [← Functor.uliftCoeff_map_moduleScalarAction Φ a]
  exact ⟨T.zero, hexact.map_of_exact (Functor.uliftCoeff.{w'} C)⟩

/-- If every `Φ A` is `b`-torsion-free and `q` is a reduction modulo `b` at every `A`, then
`0 → Φ → Φ → G → 0` is short exact, the first map being multiplication by `b`.

Adapted from `grh-lean`, https://github.com/lsernau/grh-lean, file
`src/Lib/PadicComparison/Completion.lean`, declaration
`New.Variety.modShortExact_of_isSMulRegular_of_isReductionMod`; Apache 2.0,
Copyright 2026 Anthropic, PBC. -/
theorem modShortExact_of_isSMulRegular_of_isSMulReductionMod
    {G : C ⥤ AddCommGrpCat.{w}} {q : Functor.moduleCoeff Φ ⟶ G} {b : S}
    (h_regular : ∀ A : C, IsSMulRegular (Φ.obj A) b)
    (h_reduction : ∀ A : C, TauCeti.IsSMulReductionMod b (fun x : Φ.obj A ↦ (q.app A) x)) :
    ModShortExact b q := by
  have h_act (A : C) (x : Φ.obj A) :
      ((Functor.moduleScalarAction Φ b).asHom.app A) x = b • x :=
    Functor.moduleScalarAction_app_apply Φ b A x
  have h_red (A : C) : Function.Surjective (fun x : Φ.obj A ↦ (q.app A) x) ∧
      Function.Exact (b • ·) (fun x : Φ.obj A ↦ (q.app A) x) :=
    (TauCeti.isSMulReductionMod_iff b _).mp (h_reduction A)
  have h_zero : (Functor.moduleScalarAction Φ b).asHom ≫ q = 0 := by
    ext A x
    -- `change` unfolds the application of the composite morphism to its pointwise form;
    -- the composite's hom is not a rewrite normal form here.
    change (q.app A) (((Functor.moduleScalarAction Φ b).asHom.app A) x) = 0
    rw [h_act]
    exact ((h_red A).2 _).2 ⟨x, rfl⟩
  refine ⟨h_zero, ShortComplex.shortExact_of_forall_function_exact ?_ ?_ ?_⟩
  · intro A x y hxy
    exact h_regular A (by rwa [h_act A x, h_act A y] at hxy)
  · intro A x
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := ((h_red A).2 x).1 hx
      exact ⟨y, by rw [h_act]; exact hy⟩
    · rintro ⟨y, hy⟩
      rw [← hy, h_act]
      exact ((h_red A).2 _).2 ⟨y, rfl⟩
  · intro A
    exact (h_red A).1

/-- A class of `Extⁿ(N, Φ)` killed by the reduction `q` modulo `a` is a multiple of `a`. -/
theorem ModShortExact.exists_smul_eq_of_comp_mk₀_eq_zero [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
    {N : C ⥤ AddCommGrpCat.{w}} {a : S} {G : C ⥤ AddCommGrpCat.{w}}
    {q : Functor.moduleCoeff Φ ⟶ G} (h_exact : ModShortExact a q) {n : ℕ}
    (x : ExtWithAction (Functor.moduleScalarAction Φ) N n)
    (hx : (ExtWithAction.toExt _ x).comp (Ext.mk₀ q) (add_zero n) = 0) :
    ∃ y : ExtWithAction (Functor.moduleScalarAction Φ) N n, a • y = x := by
  obtain ⟨zero_comp, h_short⟩ := (modShortExact_iff a q).mp h_exact
  obtain ⟨y, hy⟩ := Abelian.Ext.covariant_sequence_exact₂ N h_short
    (ExtWithAction.toExt _ x) hx
  -- The exactness lemma states its witness over the short complex's first object, which is
  -- `moduleCoeff Φ` by the definition of the complex; the ascription records this
  -- identification so that the scalar action on cohomology applies to `y`.
  set y' : ExtWithAction (Functor.moduleScalarAction Φ) N n := y
  refine ⟨y', ?_⟩
  apply (ExtWithAction.toExt _).injective
  rw [ExtWithAction.toExt_smul, ExtWithAction.toExt_apply]
  exact hy

end TauCeti

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
  {C' : Type u'} [Category.{v'} C'] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})]
  {S : Type*} [CommRing S] {Φ : C ⥤ ModuleCat.{w} S} {Φ' : C' ⥤ ModuleCat.{w} S}
  {N : C ⥤ AddCommGrpCat.{w}} {N' : C' ⥤ AddCommGrpCat.{w}} {a : S}

/-! ### Derived completeness of cohomology -/

omit [HasExt (C ⥤ AddCommGrpCat)] in
variable (Φ) in
/-- The functor `A ↦ (ℕ → Φ A)` of sequences in the values of `Φ`. -/
private def seqCoeff : C ⥤ AddCommGrpCat.{w} where
  obj A := AddCommGrpCat.of (ℕ → Φ.obj A)
  map φ := AddCommGrpCat.ofHom ((Φ.map φ).hom.toAddMonoidHom.compLeft ℕ)

omit [HasExt (C ⥤ AddCommGrpCat)] in
variable (Φ) in
/-- The evaluation of sequences at `k`. -/
private def seqCoeffProj (k : ℕ) : seqCoeff Φ ⟶ moduleCoeff Φ where
  app A := AddCommGrpCat.ofHom (Pi.evalAddMonoidHom (fun _ ↦ Φ.obj A) k)

omit [HasExt (C ⥤ AddCommGrpCat)] in
variable (Φ) in
/-- `seqCoeff Φ` as a fan over the constant family `moduleCoeff Φ`, with the evaluations. -/
private def seqCoeffFan : Limits.Fan fun _ : ℕ ↦ moduleCoeff Φ :=
  Limits.Fan.mk (seqCoeff Φ) (seqCoeffProj Φ)

omit [HasExt (C ⥤ AddCommGrpCat)] in
private lemma seqCoeffProj_app_apply (k : ℕ) (A : C) (x : (seqCoeff Φ).obj A) :
    ((seqCoeffProj Φ k).app A).hom x = (x : ℕ → Φ.obj A) k :=
  rfl

omit [HasExt (C ⥤ AddCommGrpCat)] in
/-- `seqCoeff Φ` is the product of countably many copies of `moduleCoeff Φ`: at every object it
is the product cone of `AddCommGrpCat`. -/
private def isLimitSeqCoeffFan : Limits.IsLimit (seqCoeffFan Φ) :=
  Limits.evaluationJointlyReflectsLimits _ fun A ↦
    (Limits.isLimitMapConeFanMkEquiv ((evaluation _ _).obj A) _ (seqCoeffProj Φ)).symm
      (AddCommGrpCat.HasLimit.productLimitCone fun _ : ℕ ↦ (moduleCoeff Φ).obj A).isLimit

omit [HasExt (C ⥤ AddCommGrpCat)] in
/-- The telescope map of `f`, applied pointwise to sequences in the values of `Φ`. -/
private def telescopeNatTrans (f : S) : seqCoeff Φ ⟶ seqCoeff Φ where
  app A := AddCommGrpCat.ofHom (telescope (Φ.obj A) f).toAddMonoidHom
  naturality A B φ := by
    ext x
    funext k
    -- the components of `seqCoeff Φ` on morphisms are `compLeft` and those of this map are
    -- `telescope`, by definition, so naturality is `compLeft_comp_telescope`
    exact congrFun (LinearMap.congr_fun (compLeft_comp_telescope f (Φ.map φ).hom) x).symm k

omit [HasExt (C ⥤ AddCommGrpCat)] in
private lemma telescopeNatTrans_app_apply (f : S) (A : C) (x : (seqCoeff Φ).obj A) (k : ℕ) :
    (((telescopeNatTrans f).app A).hom x : ℕ → Φ.obj A) k =
      (x : ℕ → Φ.obj A) k - f • (x : ℕ → Φ.obj A) (k + 1) :=
  telescope_apply f _ k

omit [HasExt (C ⥤ AddCommGrpCat)] in
/-- Evaluating the pointwise telescope map at `k` gives `x k - f • x (k + 1)`. -/
private lemma telescopeNatTrans_comp_proj (f : S) (k : ℕ) :
    telescopeNatTrans f ≫ seqCoeffProj Φ k =
      seqCoeffProj Φ k - seqCoeffProj Φ (k + 1) ≫ (moduleScalarAction Φ f).asHom := by
  refine NatTrans.ext (funext fun A ↦ ?_)
  rw [NatTrans.comp_app, NatTrans.app_sub, NatTrans.comp_app]
  ext x
  rw [AddCommGrpCat.hom_sub, AddCommGrpCat.hom_comp, AddCommGrpCat.hom_comp,
    AddMonoidHom.comp_apply, sub_apply, AddMonoidHom.comp_apply, moduleScalarAction_app_apply,
    seqCoeffProj_app_apply, seqCoeffProj_app_apply, seqCoeffProj_app_apply,
    telescopeNatTrans_app_apply]

/-- If every value of `Φ` is derived `I`-complete, then every cohomology group
`Extⁿ(N, Φ)` is derived `I`-complete: derived completeness of the coefficients passes to
functor cohomology in every degree. For the principal ideal `I = Ideal.span {a}` this is
the completeness input that the adic comparison step `IsExtComparisonBijective.of_mod`
consumes. -/
theorem isDerivedComplete_extWithAction {I : Ideal S}
    (hΦ : ∀ A : C, IsDerivedComplete I (Φ.obj A))
    (N : C ⥤ AddCommGrpCat.{w}) (n : ℕ) :
    IsDerivedComplete I (ExtWithAction (moduleScalarAction Φ) N n) := by
  -- Since `Ext` commutes with countable products, the telescope map of `f` on sequences in
  -- `Extⁿ(N, Φ)` is postcomposition with the pointwise telescope map, which is an isomorphism.
  refine isDerivedComplete_iff.2 fun f hf ↦ ?_
  let ρ := moduleScalarAction Φ
  let B : Ext N (seqCoeff Φ) n → (ℕ → ExtWithAction ρ N n) := fun e j ↦
    (ExtWithAction.toExt ρ).symm (e.comp (Ext.mk₀ (seqCoeffProj Φ j)) (add_zero n))
  have hB : Bijective B :=
    (Equiv.piCongrRight fun _ ↦ (ExtWithAction.toExt ρ).symm.toEquiv).bijective.comp
      (Ext.bijective_comp_mk₀_fan_proj N isLimitSeqCoeffFan n)
  -- the underlying map of each component is `telescope (Φ.obj A) f`
  -- (`telescopeNatTrans_app_apply`), which is bijective by derived completeness
  have (A : C) : IsIso ((telescopeNatTrans (Φ := Φ) f).app A) :=
    (ConcreteCategory.isIso_iff_bijective _).2 ((hΦ A).bijective hf)
  have : IsIso (telescopeNatTrans (Φ := Φ) f) := NatIso.isIso_of_isIso_app _
  let τ := asIso (telescopeNatTrans (Φ := Φ) f)
  let T := extAddEquivOfIso (Iso.refl N) τ n
  have hcomm : telescope _ f ∘ B = B ∘ T := by
    funext e j
    apply (ExtWithAction.toExt ρ).injective
    simp only [Function.comp_apply, telescope_apply, B, T, ρ, extAddEquivOfIso_apply,
      Iso.refl_inv, Ext.mk₀_id_comp,
      ExtWithAction.toExt_smul, AddEquiv.apply_symm_apply, Ext.comp_assoc_of_second_deg_zero,
      Ext.mk₀_comp_mk₀, τ, asIso_hom, telescopeNatTrans_comp_proj, sub_eq_add_neg, Ext.mk₀_add,
      Ext.mk₀_neg, Ext.comp_add, Ext.comp_neg, _root_.map_add, _root_.map_neg]
  have h := hB.comp T.bijective
  rw [← hcomm] at h
  exact (Bijective.of_comp_iff _ hB).1 h

/-! ### The adic step -/

/-- Step 1 of `IsExtComparisonBijective.of_mod`: the kernel of the comparison is
`a`-divisible. A diagram chase on the two long exact sequences: a class in the kernel has
vanishing reduction, hence is a multiple of `a` by exactness, and the multiple can be
corrected into the kernel (in degree `0` by injectivity of multiplication by `a`, in
higher degrees by the connecting homomorphism). -/
private lemma isSMulDivisible_ker_extComparisonLinearMap {φ : C' ⥤ C}
    {G : C ⥤ AddCommGrpCat.{w}} {G' : C' ⥤ AddCommGrpCat.{w}}
    {q : moduleCoeff Φ ⟶ G} {q' : moduleCoeff Φ' ⟶ G'}
    {β : φ ⋙ Φ ⟶ Φ'} {γ : φ ⋙ G ⟶ G'} {α : N' ⟶ φ ⋙ N}
    (h_exact : ModShortExact a q) (h_exact' : ModShortExact a q')
    (h_comm : moduleCoeffMap β ≫ q' = φ.whiskerLeft q ≫ γ)
    (hγ : IsExtComparisonBijective φ γ α) (n : ℕ) :
    IsSMulDivisible a (LinearMap.ker (extComparisonLinearMap β α n)) := by
  obtain ⟨zero_comp, h_short⟩ := (modShortExact_iff a q).mp h_exact
  obtain ⟨zero_comp', h_short'⟩ := (modShortExact_iff a q').mp h_exact'
  have hγ' : ∀ n : ℕ, Function.Bijective (extComparison φ γ α n) :=
    (isExtComparisonBijective_iff φ γ α).mp hγ
  -- The ladder squares for the comparison maps: compatibility with multiplication by `a`,
  -- with the reductions, and with the connecting homomorphisms.
  have sq_A : ∀ (n : ℕ) (x : Ext N (moduleCoeff Φ) n),
      extComparison φ (moduleCoeffMap β) α n
          (x.comp (Ext.mk₀ (moduleScalarAction Φ a).asHom) (add_zero n)) =
        (extComparison φ (moduleCoeffMap β) α n x).comp
          (Ext.mk₀ (moduleScalarAction Φ' a).asHom) (add_zero n) :=
    fun n x ↦ extComparison_comp_mk₀ φ (whiskerLeft_moduleScalarAction_comp_moduleCoeffMap β) α x
  have sq_Q : ∀ (n : ℕ) (x : Ext N (moduleCoeff Φ) n),
      extComparison φ γ α n (x.comp (Ext.mk₀ q) (add_zero n)) =
        (extComparison φ (moduleCoeffMap β) α n x).comp (Ext.mk₀ q') (add_zero n) :=
    fun n x ↦ extComparison_comp_mk₀ φ h_comm.symm α x
  have sq_D : ∀ (n : ℕ) (x : Ext N G n),
      extComparison φ (moduleCoeffMap β) α (n + 1)
          (x.comp h_short.extClass rfl) =
        (extComparison φ γ α n x).comp h_short'.extClass rfl :=
    fun n x ↦ extComparison_comp_extClass h_short h_short'
      (whiskerLeft_moduleScalarAction_comp_moduleCoeffMap β).symm h_comm α x
  -- Exactness in the two long exact sequences, in element form.
  have ex₁' : ∀ (n : ℕ) (x : Ext N' (moduleCoeff Φ') (n + 1)),
      x.comp (Ext.mk₀ (moduleScalarAction Φ' a).asHom) (add_zero (n + 1)) = 0 →
        ∃ w : Ext N' G' n, w.comp h_short'.extClass rfl = x :=
    fun n x hx ↦ Abelian.Ext.covariant_sequence_exact₁ N' h_short' x hx rfl
  have ex₂ : ∀ (n : ℕ) (x : Ext N (moduleCoeff Φ) n),
      x.comp (Ext.mk₀ q) (add_zero n) = 0 →
        ∃ y : Ext N (moduleCoeff Φ) n, y.comp (Ext.mk₀ (moduleScalarAction Φ a).asHom)
          (add_zero n) = x :=
    fun n x hx ↦ Abelian.Ext.covariant_sequence_exact₂ N h_short x hx
  have zero_DA : ∀ (n : ℕ) (x : Ext N G n),
      (x.comp h_short.extClass rfl).comp
        (Ext.mk₀ (moduleScalarAction Φ a).asHom) (add_zero (n + 1)) = 0 := by
    intro n x
    have h0 : h_short.extClass.comp (Ext.mk₀ (moduleScalarAction Φ a).asHom)
        (add_zero 1) = 0 := h_short.extClass_comp
    rw [Ext.comp_assoc_of_third_deg_zero, h0, Ext.comp_zero]
  -- Multiplication by `a` on `Ext⁰(N', Φ')` is injective.
  have injA'₀ : Function.Injective fun x : Ext N' (moduleCoeff Φ') 0 ↦
      x.comp (Ext.mk₀ (moduleScalarAction Φ' a).asHom) (add_zero 0) :=
    letI : Mono (moduleScalarAction Φ' a).asHom := h_short'.mono_f
    Ext.postcomp_mk₀_injective_of_mono N' (moduleScalarAction Φ' a).asHom
  rw [TauCeti.isSMulDivisible_iff]
  intro x
  have hu0 : extComparison φ (moduleCoeffMap β) α n (ExtWithAction.toExt _ x.val) = 0 := by
    have h := LinearMap.mem_ker.mp x.property
    have h' := congrArg (ExtWithAction.toExt _) h
    rwa [extComparisonLinearMap_apply, map_zero] at h'
  -- The reduction of the class vanishes, since the comparison for `γ` is injective.
  have hqu : (ExtWithAction.toExt _ x.val).comp (Ext.mk₀ q) (add_zero n) = 0 := by
    apply (hγ' n).left
    rw [sq_Q, hu0]
    simp
  obtain ⟨z, hz⟩ := ex₂ n _ hqu
  -- The comparison of `z` is killed by multiplication by `a`.
  have hcβz : (extComparison φ (moduleCoeffMap β) α n z).comp
      (Ext.mk₀ (moduleScalarAction Φ' a).asHom) (add_zero n) = 0 := by
    rw [← sq_A, hz, hu0]
  -- Correct `z` into the kernel: in degree `0` by injectivity of multiplication by `a`,
  -- in higher degrees by the connecting homomorphism.
  obtain ⟨v, hv0, hv⟩ : ∃ v : Ext N (moduleCoeff Φ) n,
      extComparison φ (moduleCoeffMap β) α n v = 0 ∧
        v.comp (Ext.mk₀ (moduleScalarAction Φ a).asHom) (add_zero n) =
          ExtWithAction.toExt _ x.val := by
    cases n with
    | zero => exact ⟨z, injA'₀ (by
        -- `change` beta-reduces the injective map's lambda application.
        change (extComparison φ (moduleCoeffMap β) α 0 z).comp
            (Ext.mk₀ (moduleScalarAction Φ' a).asHom) (add_zero 0) =
          (0 : Ext N' (moduleCoeff Φ') 0).comp
            (Ext.mk₀ (moduleScalarAction Φ' a).asHom) (add_zero 0)
        rw [hcβz, Ext.zero_comp]), hz⟩
    | succ m =>
      obtain ⟨w', hw'⟩ := ex₁' m _ hcβz
      obtain ⟨w, hw⟩ := (hγ' m).right w'
      refine ⟨z - w.comp h_short.extClass rfl, ?_, ?_⟩
      · rw [_root_.map_sub, sq_D, hw, hw', sub_self]
      · rw [Ext.sub_comp, zero_DA, sub_zero]
        exact hz
  -- Transport `v` back to the kernel submodule.
  refine ⟨⟨(ExtWithAction.toExt _).symm v, ?_⟩, ?_⟩
  · rw [LinearMap.mem_ker, extComparisonLinearMap_toExt_symm, hv0, map_zero]
  · apply Subtype.ext
    -- `change` unfolds the submodule's scalar action to the ambient one.
    change a • (ExtWithAction.toExt _).symm v = x.val
    rw [ExtWithAction.smul_toExt_symm]
    apply (ExtWithAction.toExt _).injective
    rw [AddEquiv.apply_symm_apply]
    exact hv
/-- Step 3 of `IsExtComparisonBijective.of_mod`: the comparison is surjective modulo
`a` in every degree. The reduction of a target class lifts along the mod-`a` comparison;
its boundary vanishes by injectivity of the comparison in degree `n + 1`, so it comes
from the source, and the remainder is killed by the reduction, hence is a multiple
of `a`. -/
private lemma exists_extComparison_add_smul {φ : C' ⥤ C}
    {G : C ⥤ AddCommGrpCat.{w}} {G' : C' ⥤ AddCommGrpCat.{w}}
    {q : moduleCoeff Φ ⟶ G} {q' : moduleCoeff Φ' ⟶ G'}
    {β : φ ⋙ Φ ⟶ Φ'} {γ : φ ⋙ G ⟶ G'} {α : N' ⟶ φ ⋙ N}
    (h_exact : ModShortExact a q) (h_exact' : ModShortExact a q')
    (h_comm : moduleCoeffMap β ≫ q' = φ.whiskerLeft q ≫ γ)
    (hγ : IsExtComparisonBijective φ γ α)
    (hinj : ∀ n : ℕ, Function.Injective (extComparisonLinearMap β α n)) (n : ℕ)
    (y' : Ext N' (moduleCoeff Φ') n) :
    ∃ x : Ext N (moduleCoeff Φ) n, ∃ z' : Ext N' (moduleCoeff Φ') n,
      y' = extComparison φ (moduleCoeffMap β) α n x + z'.comp
        (Ext.mk₀ (moduleScalarAction Φ' a).asHom) (add_zero n) := by
  obtain ⟨zero_comp, h_short⟩ := (modShortExact_iff a q).mp h_exact
  obtain ⟨zero_comp', h_short'⟩ := (modShortExact_iff a q').mp h_exact'
  have hγ' : ∀ n : ℕ, Function.Bijective (extComparison φ γ α n) :=
    (isExtComparisonBijective_iff φ γ α).mp hγ
  -- The ladder squares for the comparison maps: compatibility with multiplication by `a`,
  -- with the reductions, and with the connecting homomorphisms.
  have sq_D : ∀ (n : ℕ) (x : Ext N G n),
      extComparison φ (moduleCoeffMap β) α (n + 1)
          (x.comp h_short.extClass rfl) =
        (extComparison φ γ α n x).comp h_short'.extClass rfl :=
    fun n x ↦ extComparison_comp_extClass h_short h_short'
      (whiskerLeft_moduleScalarAction_comp_moduleCoeffMap β).symm h_comm α x
  -- Exactness in the two long exact sequences, in element form.
  have sq_Q : ∀ (n : ℕ) (x : Ext N (moduleCoeff Φ) n),
      extComparison φ γ α n (x.comp (Ext.mk₀ q) (add_zero n)) =
        (extComparison φ (moduleCoeffMap β) α n x).comp (Ext.mk₀ q') (add_zero n) :=
    fun n x ↦ extComparison_comp_mk₀ φ h_comm.symm α x
  have ex₂' : ∀ (n : ℕ) (x : Ext N' (moduleCoeff Φ') n),
      x.comp (Ext.mk₀ q') (add_zero n) = 0 →
        ∃ y : Ext N' (moduleCoeff Φ') n, y.comp (Ext.mk₀ (moduleScalarAction Φ' a).asHom)
          (add_zero n) = x :=
    fun n x hx ↦ Abelian.Ext.covariant_sequence_exact₂ N' h_short' x hx
  have ex₃ : ∀ (n : ℕ) (x : Ext N G n),
      x.comp h_short.extClass rfl = 0 →
        ∃ y : Ext N (moduleCoeff Φ) n, y.comp (Ext.mk₀ q) (add_zero n) = x :=
    fun n x hx ↦ Abelian.Ext.covariant_sequence_exact₃ N h_short x rfl hx
  -- Consecutive maps in the long exact sequences compose to zero.
  have zero_Q'D' : ∀ (n : ℕ) (x : Ext N' (moduleCoeff Φ') n),
      (x.comp (Ext.mk₀ q') (add_zero n)).comp h_short'.extClass rfl = 0 := by
    intro n x
    have h0 : (Ext.mk₀ q').comp h_short'.extClass (zero_add 1) = 0 :=
      h_short'.comp_extClass
    rw [Ext.comp_assoc_of_second_deg_zero, h0, Ext.comp_zero]
  obtain ⟨w, hw⟩ := (hγ' n).right (y'.comp (Ext.mk₀ q') (add_zero n))
  -- The boundary of `w` maps to zero, hence vanishes by injectivity in degree `n + 1`.
  have hDw : w.comp h_short.extClass rfl = 0 := by
    have h0 : extComparisonLinearMap β α (n + 1)
        ((ExtWithAction.toExt _).symm (w.comp h_short.extClass rfl)) = 0 := by
      rw [extComparisonLinearMap_toExt_symm]
      apply (ExtWithAction.toExt _).injective
      rw [AddEquiv.apply_symm_apply, map_zero, sq_D, hw]
      exact zero_Q'D' n y'
    have h1 : (ExtWithAction.toExt _).symm (w.comp h_short.extClass rfl) = 0 :=
      hinj (n + 1) (by rwa [map_zero])
    have h2 := congrArg (ExtWithAction.toExt _) h1
    rwa [AddEquiv.apply_symm_apply, map_zero] at h2
  obtain ⟨x, hx⟩ := ex₃ n w hDw
  have hq : (y' - extComparison φ (moduleCoeffMap β) α n x).comp (Ext.mk₀ q')
      (add_zero n) = 0 := by
    rw [Ext.sub_comp, ← sq_Q, hx, hw, sub_self]
  obtain ⟨z', hz'⟩ := ex₂' n _ hq
  exact ⟨x, z', by rw [hz']; exact (add_sub_cancel _ _).symm⟩
/-- The adic step. Let `0 → Φ → Φ → G → 0` and `0 → Φ' → Φ' → G' → 0` be the mod-`a`
short exact sequences, let `β : φ ⋙ Φ ⟶ Φ'` induce `γ : φ ⋙ G ⟶ G'` on the quotients, and
suppose the comparison for `γ` along `α` is bijective. If every `Extⁿ(N', Φ')` is derived
`a`-complete, and every `Extⁿ(N, Φ)` is derived `a`-complete whenever the degree-`n`
comparison kernel is `a`-divisible, then the comparison for `β` is bijective. -/
theorem IsExtComparisonBijective.of_mod {φ : C' ⥤ C} {G : C ⥤ AddCommGrpCat.{w}}
    {G' : C' ⥤ AddCommGrpCat.{w}} {q : moduleCoeff Φ ⟶ G} {q' : moduleCoeff Φ' ⟶ G'}
    {β : φ ⋙ Φ ⟶ Φ'} {γ : φ ⋙ G ⟶ G'} {α : N' ⟶ φ ⋙ N}
    (h_exact : ModShortExact a q) (h_exact' : ModShortExact a q')
    (h_comm : moduleCoeffMap β ≫ q' = φ.whiskerLeft q ≫ γ)
    (h_source : ∀ n : ℕ, IsSMulDivisible a (LinearMap.ker (extComparisonLinearMap β α n)) →
      IsDerivedComplete (Ideal.span {a}) (ExtWithAction (moduleScalarAction Φ) N n))
    (h_target : ∀ n : ℕ, IsDerivedComplete (Ideal.span {a})
      (ExtWithAction (moduleScalarAction Φ') N' n))
    (hγ : IsExtComparisonBijective φ γ α) :
    IsExtComparisonBijective φ (moduleCoeffMap β) α := by
  classical
  -- Step 1: the kernel of the comparison is `a`-divisible.
  have ker_div : ∀ n : ℕ, IsSMulDivisible a
      (LinearMap.ker (extComparisonLinearMap β α n)) :=
    fun n ↦ isSMulDivisible_ker_extComparisonLinearMap h_exact h_exact' h_comm hγ n
  -- Discharge the conditional completeness hypothesis with Step 1's unconditional
  -- divisibility: the source groups are derived `a`-complete in every degree.
  have h_source_full : ∀ n : ℕ, IsDerivedComplete (Ideal.span {a})
      (ExtWithAction (moduleScalarAction Φ) N n) :=
    fun n ↦ h_source n (ker_div n)
  -- Step 2: the comparison is injective in every degree, by completeness and divisibility.
  have inj : ∀ n : ℕ, Function.Injective (extComparisonLinearMap β α n) := by
    intro n
    rw [← LinearMap.ker_eq_bot]
    apply IsDerivedComplete.eq_bot_of_le_pointwise_smul (h_source_full n)
      (Ideal.subset_span (Set.mem_singleton a))
    intro y hy
    obtain ⟨z, hz⟩ := (TauCeti.isSMulDivisible_iff a _).mp (ker_div n) ⟨y, hy⟩
    refine ⟨z.val, z.property, ?_⟩
    have h2 := congrArg Subtype.val hz
    exact h2
  -- Step 3: the comparison is surjective modulo `a` in every degree.
  have surj_mod : ∀ (n : ℕ) (y' : Ext N' (moduleCoeff Φ') n),
      ∃ x : Ext N (moduleCoeff Φ) n, ∃ z' : Ext N' (moduleCoeff Φ') n,
        y' = extComparison φ (moduleCoeffMap β) α n x + z'.comp
          (Ext.mk₀ (moduleScalarAction Φ' a).asHom) (add_zero n) :=
    fun n ↦ exists_extComparison_add_smul h_exact h_exact' h_comm hγ inj n
  -- Transport injectivity to the Ext comparison map.
  have inj' : ∀ n : ℕ, Function.Injective (extComparison φ (moduleCoeffMap β) α n) := by
    intro n x₁ x₂ h
    have h2 : extComparisonLinearMap β α n ((ExtWithAction.toExt _).symm x₁) =
        extComparisonLinearMap β α n ((ExtWithAction.toExt _).symm x₂) := by
      rw [extComparisonLinearMap_toExt_symm, extComparisonLinearMap_toExt_symm]
      apply (ExtWithAction.toExt _).injective
      rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
      exact h
    exact (ExtWithAction.toExt _).symm.injective (inj n h2)
  -- Step 4: successive approximation gives surjectivity.
  have surj : ∀ n : ℕ, Function.Surjective (extComparison φ (moduleCoeffMap β) α n) := by
    intro n y'
    have hmem : (ExtWithAction.toExt _).symm y' ∈
        LinearMap.range (extComparisonLinearMap β α n) := by
      have hsub : (Set.univ : Set (ExtWithAction (moduleScalarAction Φ') N' n)) ⊆
          LinearMap.range (extComparisonLinearMap β α n) := by
        apply IsDerivedComplete.subset_range_of_subset_range_add_smul
          (h_source_full n) (h_target n)
          (Ideal.subset_span (Set.mem_singleton a)) (extComparisonLinearMap β α n)
        intro Z _
        obtain ⟨x, z', hz'⟩ := surj_mod n (ExtWithAction.toExt _ Z)
        refine ⟨extComparisonLinearMap β α n ((ExtWithAction.toExt _).symm x),
          LinearMap.mem_range_self _ _, a • (ExtWithAction.toExt _).symm z',
          Set.smul_mem_smul_set (Set.mem_univ _), ?_⟩
        rw [ExtWithAction.smul_toExt_symm]
        apply (ExtWithAction.toExt _).injective
        rw [_root_.map_add, extComparisonLinearMap_apply, AddEquiv.apply_symm_apply,
          AddEquiv.apply_symm_apply]
        exact hz'.symm
      exact hsub (Set.mem_univ _)
    obtain ⟨X, hX⟩ := hmem
    refine ⟨ExtWithAction.toExt _ X, ?_⟩
    have h2 : ExtWithAction.toExt _ (extComparisonLinearMap β α n X) =
        ExtWithAction.toExt _ ((ExtWithAction.toExt _).symm y') := congrArg _ hX
    rwa [extComparisonLinearMap_apply, AddEquiv.apply_symm_apply] at h2
  exact (isExtComparisonBijective_iff φ (moduleCoeffMap β) α).mpr
    (fun n ↦ ⟨inj' n, surj n⟩)
end CategoryTheory.Functor
