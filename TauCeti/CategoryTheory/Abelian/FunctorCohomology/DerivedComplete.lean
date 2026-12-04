/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import TauCeti.Algebra.Category.ModuleCat.Basic
public import TauCeti.Algebra.Homology.DerivedCategory.Ext.WithAction
public import TauCeti.Algebra.Homology.ShortComplex.FunctorCategory
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Basic
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison
public import TauCeti.CategoryTheory.Preadditive.Projective.FunctorCategory
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Module

/-!
# Derived completeness of functor cohomology and comparisons modulo a scalar

Let `S` be a commutative ring, `Φ : C ⥤ ModuleCat S` a functor of coefficients,
`N : C ⥤ AddCommGrpCat` and `a : S`. The cohomology groups `Extⁿ(N, Φ)` carry an `S`-module
structure (`TauCeti.Abelian.ExtWithAction (CategoryTheory.Functor.moduleScalarAction Φ) N n`),
in which `a • x` is the push-forward of `x` along multiplication by `a` on the coefficients.

## Main results

* `CategoryTheory.Functor.isDerivedComplete_extWithAction`: if every value `Φ(A)` is derived
  `a`-complete (for the principal ideal `Ideal.span {a}`), then every cohomology group
  `Extⁿ(N, Φ)` is derived `a`-complete.
* `CategoryTheory.Functor.ModShortExact`: the short exact sequence `0 → Φ → Φ → G → 0` whose
  first map is multiplication by `a` and whose second map is a reduction `q` modulo `a`; it is
  produced from objectwise torsion-freeness and reduction data by
  `CategoryTheory.Functor.modShortExact_of_isSMulRegular_of_isReductionMod`, and a class
  killed by `q` is a multiple of `a`
  (`CategoryTheory.Functor.ModShortExact.exists_smul_eq_of_push_eq_zero`).
* `CategoryTheory.Functor.IsExtComparisonBijective.of_mod`: the adic step. If a comparison of
  coefficient functors is bijective after reduction modulo `a`, and the cohomology groups are
  derived `a`-complete (on the source side under the hypothesis that the kernel of the
  comparison is `a`-divisible, which the proof verifies), then the comparison is bijective.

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
  comparison maps of `TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison`.
* Stacks Project, Section 15.93, Tag 091N, in particular the derived Nakayama lemma
  (Tag 0G1U) and successive approximation.
-/

public section

open CategoryTheory Abelian Function TauCeti TauCeti.Abelian

universe t t' w v u u'

namespace TauCeti

/-- A type `M` with an action of `R` is *`c`-divisible* if multiplication by `c` is surjective
on `M`. -/
def IsSMulDivisible {R : Type*} (c : R) (M : Type*) [SMul R M] : Prop :=
  Function.Surjective (c • · : M → M)

/-- The defining property of `c`-divisibility, stated as an `Iff` so that it can be used
from other modules. -/
theorem isSMulDivisible_iff {R : Type*} (c : R) (M : Type*) [SMul R M] :
    IsSMulDivisible c M ↔ Function.Surjective (c • · : M → M) :=
  Iff.rfl

end TauCeti

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
  {C' : Type u'} [Category.{v'} C'] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})]
  {S : Type w} [CommRing S] {Φ : C ⥤ ModuleCat.{w} S} {Φ' : C' ⥤ ModuleCat.{w} S}
  {N : C ⥤ AddCommGrpCat.{w}} {N' : C' ⥤ AddCommGrpCat.{w}} {a : S}

/-- A function `f : A → B`, where `A` carries an action of `R`, is a *reduction modulo `m`* if
it is surjective and `f x = 0` exactly when `x` is a multiple of `m`. This is the notion of
that name in the source formalization; it is unrelated to `TauCeti.IsReductionMod`, which
concerns ring homomorphisms. -/
def IsReductionMod {R A B : Type*} [SMul R A] [Zero B] (m : R) (f : A → B) : Prop :=
  Function.Surjective f ∧ Function.Exact (m • ·) f

/-- The defining property of a reduction modulo `m`, stated as an `Iff` so that it can be
used from other modules. -/
theorem isReductionMod_iff {R A B : Type*} [SMul R A] [Zero B] (m : R) (f : A → B) :
    IsReductionMod m f ↔ Function.Surjective f ∧ Function.Exact (m • ·) f :=
  Iff.rfl

/-- The sequence `0 → Φ → Φ → G → 0` whose first map is multiplication by `a` on the
coefficients `Φ` and whose second map is `q` is short exact. -/
def ModShortExact (a : S) {G : C ⥤ AddCommGrpCat.{w}} (q : moduleCoeff Φ ⟶ G) : Prop :=
  ∃ zero_comp : (moduleScalarAction Φ a).asHom ≫ q = 0,
    (ShortComplex.mk (moduleScalarAction Φ a).asHom q zero_comp).ShortExact

omit [HasExt (C ⥤ AddCommGrpCat)] in
/-- The defining property of the mod-`a` short exact sequence, stated as an `Iff` so that
it can be used from other modules. -/
theorem modShortExact_iff {G : C ⥤ AddCommGrpCat.{w}} (q : moduleCoeff Φ ⟶ G) :
    ModShortExact a q ↔ ∃ zero_comp : (moduleScalarAction Φ a).asHom ≫ q = 0,
      (ShortComplex.mk (moduleScalarAction Φ a).asHom q zero_comp).ShortExact :=
  Iff.rfl

/-! ### The mod-`a` short exact sequence -/

omit [HasExt (C ⥤ AddCommGrpCat)] in
/-- If every `Φ A` is `b`-torsion-free and `q` is a reduction modulo `b` at every `A`, then
`0 → Φ → Φ → G → 0` is short exact, the first map being multiplication by `b`. -/
theorem modShortExact_of_isSMulRegular_of_isReductionMod {G : C ⥤ AddCommGrpCat.{w}}
    {q : moduleCoeff Φ ⟶ G} {b : S}
    (h_regular : ∀ A : C, IsSMulRegular (Φ.obj A) b)
    (h_reduction : ∀ A : C, IsReductionMod b (fun x : Φ.obj A ↦ (q.app A) x)) :
    ModShortExact b q := by
  have h_act (A : C) (x : Φ.obj A) :
      ((moduleScalarAction Φ b).asHom.app A) x = b • x :=
    moduleScalarAction_app_apply Φ b A x
  have h_zero : (moduleScalarAction Φ b).asHom ≫ q = 0 := by
    ext A x
    -- `change` unfolds the application of the composite morphism to its pointwise form;
    -- the composite's hom is not a rewrite normal form here.
    change (q.app A) (((moduleScalarAction Φ b).asHom.app A) x) = 0
    rw [h_act]
    exact ((h_reduction A).2 _).2 ⟨x, rfl⟩
  refine ⟨h_zero, ShortComplex.shortExact_of_forall_function_exact ?_ ?_ ?_⟩
  · intro A x y hxy
    exact h_regular A (by rwa [h_act A x, h_act A y] at hxy)
  · intro A x
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := ((h_reduction A).2 x).1 hx
      exact ⟨y, by rw [h_act]; exact hy⟩
    · rintro ⟨y, hy⟩
      rw [← hy, h_act]
      exact ((h_reduction A).2 _).2 ⟨y, rfl⟩
  · intro A
    exact (h_reduction A).1

omit [HasExt (C ⥤ AddCommGrpCat)] in
/-- `modShortExact_of_isSMulRegular_of_isReductionMod` with both conditions in one
hypothesis. -/
theorem modShortExact_of_isReductionMod {G : C ⥤ AddCommGrpCat.{w}}
    {q : moduleCoeff Φ ⟶ G} {b : S}
    (h : ∀ A : C, IsSMulRegular (Φ.obj A) b ∧
      IsReductionMod b (fun x : Φ.obj A ↦ (q.app A) x)) :
    ModShortExact b q :=
  modShortExact_of_isSMulRegular_of_isReductionMod (fun A ↦ (h A).1) fun A ↦ (h A).2

/-- A class of `Extⁿ(N, Φ)` killed by the reduction `q` modulo `a` is a multiple of `a`. -/
theorem ModShortExact.exists_smul_eq_of_push_eq_zero {G : C ⥤ AddCommGrpCat.{w}}
    {q : moduleCoeff Φ ⟶ G} (h_exact : ModShortExact a q) {n : ℕ}
    (x : ExtWithAction (moduleScalarAction Φ) N n)
    (hx : (ExtWithAction.toExt _ x).comp (Ext.mk₀ q) (add_zero n) = 0) :
    ∃ y : ExtWithAction (moduleScalarAction Φ) N n, a • y = x := by
  obtain ⟨zero_comp, h_short⟩ := h_exact
  obtain ⟨y, hy⟩ := Abelian.Ext.covariant_sequence_exact₂ N h_short
    (ExtWithAction.toExt _ x) hx
  -- The exactness lemma states its witness over the short complex's first object, which is
  -- `moduleCoeff Φ` by the definition of the complex; the ascription records this
  -- identification so that the scalar action on cohomology applies to `y`.
  set y' : ExtWithAction (moduleScalarAction Φ) N n := y
  refine ⟨y', ?_⟩
  apply (ExtWithAction.toExt _).injective
  rw [ExtWithAction.toExt_smul, ExtWithAction.toExt_apply]
  exact hy

/-! ### Derived completeness of cohomology -/

omit [HasExt (C ⥤ AddCommGrpCat)] in
/-- Injectivity of the telescope map on sequences of morphisms `N ⟶ Φ`: a sequence killed
by it vanishes at every object and every element, by derived completeness of the values. -/
private lemma injective_telescope_hom {f : S} (hf : f ∈ Ideal.span {a})
    (hΦ : ∀ A : C, IsDerivedComplete (Ideal.span {a}) (Φ.obj A)) (N : C ⥤ AddCommGrpCat.{w}) :
    Function.Injective fun (g : ℕ → (N ⟶ moduleCoeff Φ)) (j : ℕ) ↦
      g j - g (j + 1) ≫ (moduleScalarAction Φ f).asHom := by
  classical
  have h_act (A : C) (x : Φ.obj A) :
      ((moduleScalarAction Φ f).asHom.app A) x = f • x :=
    moduleScalarAction_app_apply Φ f A x
  intro g₁ g₂ h
  funext j
  ext A x
  have key : ∀ (g : ℕ → (N ⟶ moduleCoeff Φ)) (i : ℕ),
      ((g i).app A) x - ((moduleScalarAction Φ f).asHom.app A) (((g (i + 1)).app A) x) =
        ((g i - g (i + 1) ≫ (moduleScalarAction Φ f).asHom).app A) x := by
    intro g i
    rfl
  have ht : telescope (Φ.obj A) f (fun i ↦ (g₁ i).app A x) =
      telescope (Φ.obj A) f (fun i ↦ (g₂ i).app A x) := by
    funext i
    rw [telescope_apply, telescope_apply, ← h_act, ← h_act, key, key]
    exact congrArg (fun θ ↦ (θ.app A) x) (congrFun h i)
  have hinj := ((hΦ A).bijective hf).1 ht
  rw [funext_iff] at hinj
  exact hinj j

omit [HasExt (C ⥤ AddCommGrpCat)] in
/-- Surjectivity of the telescope map on sequences of morphisms `N ⟶ Φ`: solve the telescope
equation at every object and element; the solutions are additive and natural because the
telescope inverse is linear and commutes with postcomposition by linear maps. -/
private lemma surjective_telescope_hom {f : S} (hf : f ∈ Ideal.span {a})
    (hΦ : ∀ A : C, IsDerivedComplete (Ideal.span {a}) (Φ.obj A)) (N : C ⥤ AddCommGrpCat.{w}) :
    Function.Surjective fun (g : ℕ → (N ⟶ moduleCoeff Φ)) (j : ℕ) ↦
      g j - g (j + 1) ≫ (moduleScalarAction Φ f).asHom := by
  classical
  -- The inverse of the telescope map on sequences in `Φ A`.
  set e : ∀ A : C, (ℕ → Φ.obj A) ≃ₗ[S] (ℕ → Φ.obj A) :=
    fun A ↦ LinearEquiv.ofBijective (telescope (Φ.obj A) f) ((hΦ A).bijective hf)
  have h_act (A : C) (x : Φ.obj A) :
      ((moduleScalarAction Φ f).asHom.app A) x = f • x :=
    moduleScalarAction_app_apply Φ f A x
  intro h
  let g : ℕ → (N ⟶ moduleCoeff Φ) := fun j ↦
    { app := fun A ↦ AddCommGrpCat.ofHom
        { toFun := fun x ↦ (e A).symm (fun k ↦ (h k).app A x) j
          map_zero' := by
            rw [show (fun k ↦ (h k).app A (0 : N.obj A)) = 0 from
              funext fun k ↦ by simp, map_zero]
            rfl
          map_add' := fun x y ↦ by
            rw [show (fun k ↦ (h k).app A (x + y)) =
                (fun k ↦ (h k).app A x) + (fun k ↦ (h k).app A y) from
              funext fun k ↦ by simp]
            exact congrFun (_root_.map_add (e A).symm _ _) j }
      naturality := by
        intro A B φ
        ext x
        -- `change` unfolds the applications of the two composite morphisms to the
        -- pointwise telescope-inverse expressions; the composites' homs are not a
        -- rewrite normal form here.
        change (e B).symm (fun k ↦ (h k).app B ((N.map φ) x)) j =
          (Φ.map φ).hom ((e A).symm (fun k ↦ (h k).app A x) j)
        rw [show (fun k ↦ (h k).app B ((N.map φ) x)) =
            fun k ↦ (Φ.map φ).hom ((h k).app A x) from
          funext fun k ↦ (h k).naturality_apply φ x]
        rw [telescope_symm_compLeft ((hΦ A).bijective hf) ((hΦ B).bijective hf)
          (Φ.map φ).hom (fun k ↦ (h k).app A x)] }
  refine ⟨g, funext fun j ↦ ?_⟩
  ext A x
  have hg (i : ℕ) : ((g i).app A) x = (e A).symm (fun k ↦ (h k).app A x) i := rfl
  -- `change` unfolds the application of the difference of the two morphisms pointwise.
  change ((g j).app A) x - ((moduleScalarAction Φ f).asHom.app A) (((g (j + 1)).app A) x) =
    ((h j).app A) x
  rw [hg, hg, h_act]
  have htel : telescope (Φ.obj A) f ((e A).symm (fun k ↦ (h k).app A x)) =
      fun k ↦ (h k).app A x :=
    (e A).apply_symm_apply _
  have hcong := congrFun htel j
  rw [telescope_apply] at hcong
  exact hcong

omit [HasExt (C ⥤ AddCommGrpCat)] in
/-- The telescope map for `f ∈ Ideal.span {a}` on `Ext⁰(N, Φ)`, transferred along
`Ext.addEquiv₀` to sequences of morphisms `N ⟶ Φ`, is bijective when every `Φ A` is derived
`a`-complete: at every object it is the telescope map of `Φ A`, evaluated pointwise. -/
private lemma bijective_telescope_hom {f : S} (hf : f ∈ Ideal.span {a})
    (hΦ : ∀ A : C, IsDerivedComplete (Ideal.span {a}) (Φ.obj A)) (N : C ⥤ AddCommGrpCat.{w}) :
    Bijective fun (g : ℕ → (N ⟶ moduleCoeff Φ)) (j : ℕ) ↦
      g j - g (j + 1) ≫ (moduleScalarAction Φ f).asHom :=
  ⟨injective_telescope_hom hf hΦ N, surjective_telescope_hom hf hΦ N⟩

/-- Degree zero of `isDerivedComplete_extWithAction`: the telescope map on `Ext⁰(N, Φ)` is
bijective, by transfer along `Ext.addEquiv₀`. -/
private lemma bijective_telescope_extWithAction_zero {f : S} (hf : f ∈ Ideal.span {a})
    (hΦ : ∀ A : C, IsDerivedComplete (Ideal.span {a}) (Φ.obj A)) (N : C ⥤ AddCommGrpCat.{w}) :
    Bijective (telescope (ExtWithAction (moduleScalarAction Φ) N 0) f) := by
  classical
  -- The additive identification of `Ext⁰` classes with morphisms, applied degreewise.
  let E : (ℕ → ExtWithAction (moduleScalarAction Φ) N 0) ≃ (ℕ → (N ⟶ moduleCoeff Φ)) :=
    Equiv.piCongrRight fun _ ↦
      ((ExtWithAction.toExt (moduleScalarAction Φ)).trans Ext.addEquiv₀).toEquiv
  -- The identification `E` is the composite of the two wrappers `toExt` and `addEquiv₀`;
  -- its pointwise form is a definitional unfolding of the wrappers, recorded by `change`
  -- and the `rfl` identification below, since no rewrite lemma crosses the wrappers.
  have hE : ∀ (x : ℕ → ExtWithAction (moduleScalarAction Φ) N 0) (j : ℕ),
      E x j = Ext.addEquiv₀ (ExtWithAction.toExt (moduleScalarAction Φ) (x j)) := by
    intro x j
    change ((ExtWithAction.toExt (moduleScalarAction Φ)).trans Ext.addEquiv₀).toEquiv (x j) =
      Ext.addEquiv₀ (ExtWithAction.toExt (moduleScalarAction Φ) (x j))
    rw [show ((ExtWithAction.toExt (moduleScalarAction Φ)).trans Ext.addEquiv₀).toEquiv
          (x j) =
        ((ExtWithAction.toExt (moduleScalarAction Φ)).trans Ext.addEquiv₀) (x j) from rfl,
      AddEquiv.trans_apply]
  have hadd (y : Ext N (moduleCoeff Φ) 0) (θ : moduleCoeff Φ ⟶ moduleCoeff Φ) :
      Ext.addEquiv₀ (y.comp (Ext.mk₀ θ) (add_zero 0)) = Ext.addEquiv₀ y ≫ θ := by
    apply Ext.addEquiv₀.symm.injective
    rw [AddEquiv.symm_apply_apply, Ext.addEquiv₀_symm_apply, ← Ext.mk₀_comp_mk₀,
      Ext.mk₀_addEquiv₀_apply]
  have hcomm : ∀ x : ℕ → ExtWithAction (moduleScalarAction Φ) N 0,
      E (telescope _ f x) = (fun (g : ℕ → (N ⟶ moduleCoeff Φ)) (j : ℕ) ↦
        g j - g (j + 1) ≫ (moduleScalarAction Φ f).asHom) (E x) := by
    intro x
    funext j
    -- `change` beta-reduces the application of the telescope-shaped lambda on the right.
    change E (telescope _ f x) j =
      E x j - E x (j + 1) ≫ (moduleScalarAction Φ f).asHom
    rw [hE, hE, hE, telescope_apply, _root_.map_sub, ExtWithAction.toExt_smul,
      _root_.map_sub]
    congr 1
    exact hadd _ _
  have hbij := bijective_telescope_hom hf hΦ N
  have hcomp : Bijective (E ∘ (telescope _ f)) := by
    have h1 : E ∘ (telescope _ f) = (fun (g : ℕ → (N ⟶ moduleCoeff Φ)) (j : ℕ) ↦
        g j - g (j + 1) ≫ (moduleScalarAction Φ f).asHom) ∘ E := funext hcomm
    rw [h1]
    exact hbij.comp E.bijective
  exact (E.bijective.of_comp_iff' _).1 hcomp

/-- (a) If every value of `Φ` is derived `a`-complete, then every cohomology group
`Extⁿ(N, Φ)` is derived `a`-complete: derived completeness of the coefficients passes to
functor cohomology in every degree. This is the completeness input that the adic
comparison step `IsExtComparisonBijective.of_mod` consumes. The two size hypotheses are
what the projective presentation of a functor consumes: coproducts in `AddCommGrpCat`
over the objects and the morphisms of `C`. -/
theorem isDerivedComplete_extWithAction
    [Limits.HasColimitsOfShape (Discrete C) AddCommGrpCat.{w}]
    [∀ a b : C, Limits.HasCoproductsOfShape (a ⟶ b) AddCommGrpCat.{w}]
    (hΦ : ∀ A : C, IsDerivedComplete (Ideal.span {a}) (Φ.obj A))
    (N : C ⥤ AddCommGrpCat.{w}) (n : ℕ) :
    IsDerivedComplete (Ideal.span {a}) (ExtWithAction (moduleScalarAction Φ) N n) := by
  have key : ∀ n : ℕ, ∀ N : C ⥤ AddCommGrpCat.{w},
      IsDerivedComplete (Ideal.span {a}) (ExtWithAction (moduleScalarAction Φ) N n) := by
    intro n
    induction n with
    | zero =>
      intro N
      exact isDerivedComplete_iff.mpr
        (fun f hf ↦ bijective_telescope_extWithAction_zero hf hΦ N)
    | succ n ih =>
      -- Dimension shifting: for a projective presentation `0 → K → P → N → 0`, the
      -- connecting homomorphism identifies `Extⁿ⁺¹(N, Φ)` with the quotient of
      -- `Extⁿ(K, Φ)` by the image of `Extⁿ(P, Φ)`, and derived completeness passes to
      -- that quotient (`IsDerivedComplete.quotient_range`).
      intro N
      classical
      obtain ⟨pres⟩ :=
        letI : EnoughProjectives AddCommGrpCat.{w} :=
          (CategoryTheory.Equivalence.enoughProjectives_iff
            (forget₂ (ModuleCat.{w} ℤ) AddCommGrpCat.{w}).asEquivalence).mp inferInstance
        EnoughProjectives.presentation N
      let S : ShortComplex (C ⥤ AddCommGrpCat.{w}) :=
        ShortComplex.mk (Limits.kernel.ι pres.f) pres.f (Limits.kernel.condition pres.f)
      have hS : S.ShortExact :=
        ShortComplex.ShortExact.mk' (S.exact_of_f_is_kernel (Limits.kernelIsKernel _))
          inferInstance pres.epi
      have hSub : Subsingleton (ExtWithAction (moduleScalarAction Φ) S.X₂ (n + 1)) :=
        letI : Projective pres.p := pres.projective
        Ext.subsingleton_of_projective S.X₂ _ _
      -- The connecting homomorphism `Extⁿ(N, Φ) → Extⁿ⁺¹` in the contravariant long exact
      -- sequence, as an `S`-linear map out of the syzygy's cohomology.
      let δ := ExtWithAction.precompLinearMap (moduleScalarAction Φ) hS.extClass (add_comm 1 n)
      let gP := ExtWithAction.precompLinearMap (moduleScalarAction Φ) (Ext.mk₀ S.f) (zero_add n)
      have hexact₂ : Function.Exact gP δ :=
        ExtWithAction.exact_precompLinearMap_mk₀_f_extClass (moduleScalarAction Φ) hS n
      have hexact₃ : Function.Exact δ
          (ExtWithAction.precompLinearMap (moduleScalarAction Φ) (Ext.mk₀ S.g)
            (zero_add (n + 1))) :=
        ExtWithAction.exact_precompLinearMap_extClass_mk₀_g (moduleScalarAction Φ) hS n
      have hsurj : Surjective δ := by
        intro y
        refine (hexact₃ y).1 ?_
        exact @Subsingleton.elim _ hSub _ _
      have hker : LinearMap.ker δ = LinearMap.range gP := by
        apply Submodule.ext
        intro x
        simp only [LinearMap.mem_ker, LinearMap.mem_range]
        exact hexact₂ x
      have e := LinearMap.quotKerEquivOfSurjective δ hsurj
      rw [hker] at e
      exact (ih S.X₂).quotient_range (ih S.X₁) gP |>.of_linearEquiv e
  exact key n N

/-! ### The adic step -/

/-- (c) The adic step. Let `0 → Φ → Φ → G → 0` and `0 → Φ' → Φ' → G' → 0` be the mod-`a`
short exact sequences, let `β : φ ⋙ Φ ⟶ Φ'` induce `γ : φ ⋙ G ⟶ G'` on the quotients, and
suppose the comparison for `γ` along `α` is bijective. If every `Extⁿ(N', Φ')` is derived
`a`-complete, and `Extⁿ(N, Φ)` is derived `a`-complete whenever the kernel of the degree-`n`
comparison for `β` is `a`-divisible, then the comparison for `β` is bijective. -/
theorem IsExtComparisonBijective.of_mod {φ : C' ⥤ C} {G : C ⥤ AddCommGrpCat.{w}}
    {G' : C' ⥤ AddCommGrpCat.{w}} {q : moduleCoeff Φ ⟶ G} {q' : moduleCoeff Φ' ⟶ G'}
    {β : φ ⋙ Φ ⟶ Φ'} {γ : φ ⋙ G ⟶ G'} {α : N' ⟶ φ ⋙ N}
    (h_exact : ModShortExact a q) (h_exact' : ModShortExact a q')
    (h_comm : moduleCoeffMap β ≫ q' = φ.whiskerLeft q ≫ γ)
    (h_source : ∀ n : ℕ,
      IsSMulDivisible a (LinearMap.ker (extComparisonLinearMap β α n)) →
        IsDerivedComplete (Ideal.span {a}) (ExtWithAction (moduleScalarAction Φ) N n))
    (h_target : ∀ n : ℕ, IsDerivedComplete (Ideal.span {a})
      (ExtWithAction (moduleScalarAction Φ') N' n))
    (hγ : IsExtComparisonBijective φ γ α) :
    IsExtComparisonBijective φ (moduleCoeffMap β) α := by
  classical
  obtain ⟨zero_comp, h_short⟩ := h_exact
  obtain ⟨zero_comp', h_short'⟩ := h_exact'
  have hγ' : ∀ n : ℕ, Function.Bijective (extComparison φ γ α n) :=
    (isExtComparisonBijective_iff φ γ α).mp hγ
  -- The ladder squares for the comparison maps: compatibility with multiplication by `a`,
  -- with the reductions, and with the connecting homomorphisms.
  have sq_A : ∀ (n : ℕ) (x : Ext N (moduleCoeff Φ) n),
      extComparison φ (moduleCoeffMap β) α n
          (x.comp (Ext.mk₀ (moduleScalarAction Φ a).asHom) (add_zero n)) =
        (extComparison φ (moduleCoeffMap β) α n x).comp
          (Ext.mk₀ (moduleScalarAction Φ' a).asHom) (add_zero n) :=
    fun n x ↦ extComparison_comp_mk₀ φ (moduleCoeffMap_comp_smulHom β) α x
  have sq_Q : ∀ (n : ℕ) (x : Ext N (moduleCoeff Φ) n),
      extComparison φ γ α n (x.comp (Ext.mk₀ q) (add_zero n)) =
        (extComparison φ (moduleCoeffMap β) α n x).comp (Ext.mk₀ q') (add_zero n) :=
    fun n x ↦ extComparison_comp_mk₀ φ h_comm.symm α x
  have sq_D : ∀ (n : ℕ) (x : Ext N G n),
      extComparison φ (moduleCoeffMap β) α (n + 1)
          (x.comp h_short.extClass rfl) =
        (extComparison φ γ α n x).comp h_short'.extClass rfl :=
    fun n x ↦ extComparison_comp_extClass h_short h_short'
      (moduleCoeffMap_comp_smulHom β).symm h_comm α x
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
  -- Step 1: the kernel of the comparison is `a`-divisible.
  have ker_div : ∀ n : ℕ, IsSMulDivisible a
      (LinearMap.ker (extComparisonLinearMap β α n)) := by
    intro n x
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
    · rw [LinearMap.mem_ker]
      apply (ExtWithAction.toExt _).injective
      rw [extComparisonLinearMap_apply, AddEquiv.apply_symm_apply, map_zero]
      exact hv0
    · apply Subtype.ext
      -- `change` unfolds the submodule's scalar action to the ambient one.
      change a • (ExtWithAction.toExt _).symm v = x.val
      apply (ExtWithAction.toExt _).injective
      rw [ExtWithAction.toExt_smul, AddEquiv.apply_symm_apply]
      exact hv
  -- Step 2: the comparison is injective in every degree, by completeness and divisibility.
  have inj : ∀ n : ℕ, Function.Injective (extComparisonLinearMap β α n) := by
    intro n
    rw [← LinearMap.ker_eq_bot]
    apply IsDerivedComplete.eq_bot_of_le_pointwise_smul (h_source n (ker_div n))
      (Ideal.subset_span (Set.mem_singleton a))
    intro y hy
    obtain ⟨z, hz⟩ := ker_div n ⟨y, hy⟩
    refine ⟨z.val, z.property, ?_⟩
    have h2 := congrArg Subtype.val hz
    exact h2
  -- Step 3: the comparison is surjective modulo `a` in every degree.
  have surj_mod : ∀ (n : ℕ) (y' : Ext N' (moduleCoeff Φ') n),
      ∃ x : Ext N (moduleCoeff Φ) n, ∃ z' : Ext N' (moduleCoeff Φ') n,
        y' = extComparison φ (moduleCoeffMap β) α n x + z'.comp
          (Ext.mk₀ (moduleScalarAction Φ' a).asHom) (add_zero n) := by
    intro n y'
    obtain ⟨w, hw⟩ := (hγ' n).right (y'.comp (Ext.mk₀ q') (add_zero n))
    -- The boundary of `w` maps to zero, hence vanishes by injectivity in degree `n + 1`.
    have hDw : w.comp h_short.extClass rfl = 0 := by
      have h0 : extComparisonLinearMap β α (n + 1)
          ((ExtWithAction.toExt _).symm (w.comp h_short.extClass rfl)) = 0 := by
        apply (ExtWithAction.toExt _).injective
        rw [extComparisonLinearMap_apply, AddEquiv.apply_symm_apply, sq_D, hw, map_zero]
        exact zero_Q'D' n y'
      have h1 : (ExtWithAction.toExt _).symm (w.comp h_short.extClass rfl) = 0 :=
        inj (n + 1) (by rwa [map_zero])
      have h2 := congrArg (ExtWithAction.toExt _) h1
      rwa [AddEquiv.apply_symm_apply, map_zero] at h2
    obtain ⟨x, hx⟩ := ex₃ n w hDw
    have hq : (y' - extComparison φ (moduleCoeffMap β) α n x).comp (Ext.mk₀ q')
        (add_zero n) = 0 := by
      rw [Ext.sub_comp, ← sq_Q, hx, hw, sub_self]
    obtain ⟨z', hz'⟩ := ex₂' n _ hq
    exact ⟨x, z', by rw [hz']; exact (add_sub_cancel _ _).symm⟩
  -- Transport injectivity to the Ext comparison map.
  have inj' : ∀ n : ℕ, Function.Injective (extComparison φ (moduleCoeffMap β) α n) := by
    intro n x₁ x₂ h
    have h2 : extComparisonLinearMap β α n ((ExtWithAction.toExt _).symm x₁) =
        extComparisonLinearMap β α n ((ExtWithAction.toExt _).symm x₂) := by
      apply (ExtWithAction.toExt _).injective
      rw [extComparisonLinearMap_apply, extComparisonLinearMap_apply,
        AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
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
          (h_source n (ker_div n)) (h_target n)
          (Ideal.subset_span (Set.mem_singleton a)) (extComparisonLinearMap β α n)
        intro Z _
        obtain ⟨x, z', hz'⟩ := surj_mod n (ExtWithAction.toExt _ Z)
        refine ⟨extComparisonLinearMap β α n ((ExtWithAction.toExt _).symm x),
          LinearMap.mem_range_self _ _, a • (ExtWithAction.toExt _).symm z',
          Set.smul_mem_smul_set (Set.mem_univ _), ?_⟩
        apply (ExtWithAction.toExt _).injective
        rw [_root_.map_add, extComparisonLinearMap_apply, AddEquiv.apply_symm_apply,
          ExtWithAction.toExt_smul, AddEquiv.apply_symm_apply]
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
