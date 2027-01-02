/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Countable.Small
public import Mathlib.CategoryTheory.Limits.Constructions.Filtered
public import Mathlib.CategoryTheory.Presentable.Finite
public import TauCeti.CategoryTheory.Preadditive.ModCat.Basic

import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.CategoryTheory.Limits.Preserves.Ulift
import TauCeti.CategoryTheory.Limits.Shapes.Products

/-!
# Evaluation of modules over a preadditive category

Evaluation at an object followed by forgetting the abelian group structure preserves filtered
colimits. The preadditive Yoneda lemma then makes representable modules finitely presentable.
A map from a finitely generated module into a small coproduct factors through a finite
subcoproduct, and so a map from a countable coproduct of finitely generated modules factors through
a countable subcoproduct.

The lifted Yoneda evaluation isomorphism follows the construction in Tau Ceti PR
[#47257](https://github.com/TauCetiProject/TauCeti/pull/47257).
-/

public section

universe w v u

open CategoryTheory Category Limits Opposite
open CoproductsFromFiniteFiltered

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- Evaluate a module at an object and take the underlying type. -/
abbrev forgetEval (X : C) : ModCat.{w} C ⥤ Type w :=
  ((additiveFunctor Cᵒᵖ AddCommGrpCat.{w}).ι ⋙ (evaluation _ _).obj (op X)) ⋙
    forget AddCommGrpCat

/-- Evaluation sends a module map to its component at the evaluation object. -/
@[simp]
theorem forgetEval_map_apply (X : C) {M N : ModCat.{w} C}
    (m : M ⟶ N) (x : (forgetEval X).obj M) :
    (forgetEval X).map m x = m.hom.app (op X) x := (rfl)

/-- The Yoneda equivalence identifies maps out of the representable at `X` with evaluation
at `X`, naturally in the target module. The lift allows the universe of module morphisms
to exceed that of module values. -/
def coyonedaObjYonedaIsoForgetEvalCompUliftFunctor (X : C) :
    coyoneda.obj (op ((yoneda C).obj X)) ≅ forgetEval X ⋙ uliftFunctor.{u} :=
  (Functor.corepresentableByUliftFunctorEquiv.symm
    { homEquiv := yonedaHomEquiv.toEquiv
      homEquiv_comp := fun g f ↦ by
        rw [forgetEval_map_apply]
        exact yonedaHomEquiv_comp f g }).toIso

/-- The natural Yoneda isomorphism sends a morphism to its value at the identity. -/
@[simp]
theorem coyonedaObjYonedaIsoForgetEvalCompUliftFunctor_hom_app (X : C) {M : ModCat.{v} C}
    (f : (yoneda C).obj X ⟶ M) :
    dsimp% (coyonedaObjYonedaIsoForgetEvalCompUliftFunctor X).hom.app M f =
      ULift.up (yonedaHomEquiv f) := (rfl)

/-- The inverse of the natural Yoneda isomorphism sends a lifted section to its Yoneda morphism. -/
@[simp]
theorem coyonedaObjYonedaIsoForgetEvalCompUliftFunctor_inv_app (X : C) {M : ModCat.{v} C}
    (x : ULift.{u} ((forgetEval X).obj M)) :
    dsimp% (coyonedaObjYonedaIsoForgetEvalCompUliftFunctor X).inv.app M x =
      yonedaHomEquiv.symm x.down := (rfl)

/-- Evaluation into types preserves filtered colimits of shapes small in the value universe. -/
instance (X : C) {J : Type*} [Category* J] [IsFiltered J] [Small.{w} J] [LocallySmall.{w} J] :
    PreservesColimitsOfShape J (forgetEval.{w} X) := by
  -- `ShrinkHoms J` is definitionally `J` as a type, so it inherits smallness of objects.
  have : Small.{w} (ShrinkHoms J) := ‹Small.{w} J›
  let e := ((ShrinkHoms.equivalence.{w} J).trans (Shrink.equivalence.{w} _)).symm
  have := IsFiltered.of_equivalence e.symm
  exact preservesColimitsOfShape_of_equiv e (forgetEval X)

/-- Representable modules are finitely presentable. -/
instance isFinitelyPresentable_yoneda_obj (X : C) :
    IsFinitelyPresentable.{v} ((yoneda C).obj X) := by
  rw [isFinitelyPresentable_iff_preservesFilteredColimitsOfSize]
  exact ⟨fun J _ _ ↦
    preservesColimitsOfShape_of_natIso (coyonedaObjYonedaIsoForgetEvalCompUliftFunctor X).symm⟩

/-- Maps from a representable module agree if their evaluations agree on the identity. -/
theorem yoneda_hom_ext_of_forgetEval {X : C} {M : ModCat.{v} C}
    {a b : (yoneda C).obj X ⟶ M}
    (h : (forgetEval X).map a (𝟙 X) = (forgetEval X).map b (𝟙 X)) : a = b := by
  exact ObjectProperty.hom_ext _ (preadditiveYoneda_obj_hom_ext
    ((forgetEval_map_apply X a (𝟙 X)).symm.trans (h.trans (forgetEval_map_apply X b (𝟙 X)))))

/-- A map from a finitely generated module into a small coproduct factors through a finite
subcoproduct. -/
theorem exists_factorization_through_finiteSubcoproduct_of_isFinitelyGeneratedFunctor
    {ι : Type*} [Small.{v} ι] (F : ι → ModCat.{v} C) {U : ModCat.{v} C}
    (hU : IsFinitelyGeneratedFunctor U.obj) (f : U ⟶ ∐ F) :
    ∃ (S : Finset ι) (g : U ⟶ ∐ fun a : S ↦ F a.val),
      g ≫ Sigma.map' Subtype.val (fun a : S ↦ 𝟙 (F a.val)) = f := by
  classical
  obtain ⟨n, Y, q, hq⟩ := isFinitelyGeneratedFunctor_def.mp hU
  let u (i : Fin n) : (yoneda C).obj (Y i) ⟶ U := ObjectProperty.homMk
    (Sigma.ι (fun j ↦ preadditiveYoneda.obj (Y j)) i ≫ q)
  have : Small.{v} (Finset (Discrete ι)) := small_map (equivShrink.{v} (Discrete ι)).finsetCongr
  have := essentiallySmall_of_small_of_locallySmall.{v} (Finset (Discrete ι))
  have := Cardinal.fact_isRegular_aleph0.{v}
  have := (isCardinalFiltered_aleph0_iff.{v} (Finset (Discrete ι))).2 inferInstance
  choose S g hg using fun i ↦ IsCardinalPresentable.exists_hom_of_isColimit Cardinal.aleph0.{v}
    (isColimitFiniteSubproductsCocone F) (u i ≫ f)
  let K := finiteSubcoproductsCocone F
  let T := Finset.univ.biUnion S
  have hT (i : Fin n) : S i ≤ T := Finset.subset_biUnion_of_mem S (Finset.mem_univ i)
  let m := Sigma.map' (Subtype.val : T.image Discrete.as → ι) (fun a ↦ 𝟙 (F a.val))
  have : IsSplitMono m := isSplitMono_sigmaMap' F Subtype.val Subtype.val_injective
  -- The leg of `K` at `T` is the finite coproduct inclusion, which factors through `m`.
  let e : (liftToFinsetObj (Discrete.functor F)).obj T ⟶ ∐ fun b : T.image Discrete.as ↦ F b.val :=
    Sigma.desc fun a ↦ Sigma.ι (fun b : T.image Discrete.as ↦ F b.val)
      ⟨a.val.as, Finset.mem_image_of_mem _ a.property⟩
  have he : e ≫ m = K.ι.app T := by
    rw [finiteSubcoproductsCocone_ι_app]
    refine Sigma.hom_ext _ _ fun a ↦ ?_
    exact (Sigma.ι_comp_desc_assoc _ _ _).trans (by simp [m])
  have hfac (i : Fin n) : g i ≫ (liftToFinsetObj _).map (homOfLE (hT i)) ≫ e ≫ m = u i ≫ f := by
    rw [he]
    exact (g i ≫= K.w (homOfLE (hT i))).trans (hg i)
  have hu (i : Fin n) : u i ≫ f ≫ retraction m ≫ m = u i ≫ f := by
    rw [← reassoc_of% (hfac i), IsSplitMono.id_assoc, hfac i]
  refine ⟨_, f ≫ retraction m, ObjectProperty.hom_ext _ ((cancel_epi q).mp
    (Sigma.hom_ext _ _ fun i ↦ ?_))⟩
  simpa [u] using congrArg (fun φ ↦ φ.hom) (hu i)

/-- A map from a countable coproduct of finitely generated modules into a small coproduct factors
through the subcoproduct indexed by an injection from a countable type. -/
theorem exists_factorization_through_countableSubcoproduct_of_isFinitelyGeneratedFunctor
    {ι : Type*} [Small.{v} ι] (F : ι → ModCat.{v} C) {κ : Type*} [Countable κ]
    {U : κ → ModCat.{v} C} (hU : ∀ k, IsFinitelyGeneratedFunctor (U k).obj) (f : ∐ U ⟶ ∐ F) :
    ∃ (ι' : Type) (_ : Countable ι') (p : ι' → ι) (_ : Function.Injective p)
      (g : ∐ U ⟶ ∐ fun i ↦ F (p i)), g ≫ Sigma.map' p (fun i ↦ 𝟙 (F (p i))) = f := by
  choose S g hg using fun k ↦
    exists_factorization_through_finiteSubcoproduct_of_isFinitelyGeneratedFunctor F (hU k)
      (Sigma.ι U k ≫ f)
  -- The countably many finite sets `S k` lie in the range of an injection `p` from a type in
  -- `Type`, so `f` factors through the countable subcoproduct indexed by `p`.
  let T : Set ι := ⋃ k, (S k : Set ι)
  have : Countable T := (Set.countable_iUnion fun k ↦ (S k).countable_toSet).to_subtype
  let e := equivShrink.{0} T
  have : Countable (Shrink.{0} T) := Countable.of_equiv _ e
  let p (i : Shrink.{0} T) : ι := (e.symm i).val
  have hp : Function.Injective p := Subtype.val_injective.comp e.symm.injective
  have hpS (k : κ) (a : S k) : a.val ∈ Set.range p :=
    ⟨e ⟨a.val, Set.mem_iUnion.2 ⟨k, a.property⟩⟩, by simp [p]⟩
  let m := Sigma.map' p fun i ↦ 𝟙 (F (p i))
  have : IsSplitMono m := isSplitMono_sigmaMap' F p hp
  have hm (i : ι) (hi : i ∈ Set.range p) : Sigma.ι F i ≫ retraction m ≫ m = Sigma.ι F i := by
    obtain ⟨i, rfl⟩ := hi
    have hι : Sigma.ι F (p i) = Sigma.ι (fun i ↦ F (p i)) i ≫ m := by simp [m]
    rw [hι, Category.assoc, IsSplitMono.id_assoc]
  refine ⟨_, inferInstance, p, hp, f ≫ retraction m, Sigma.hom_ext _ _ fun k ↦ ?_⟩
  have hS : Sigma.map' Subtype.val (fun a : S k ↦ 𝟙 (F a.val)) ≫ retraction m ≫ m =
      Sigma.map' Subtype.val fun a : S k ↦ 𝟙 (F a.val) :=
    Sigma.hom_ext _ _ fun a ↦ by
      rw [Sigma.ι_comp_map'_assoc, Category.id_comp, hm _ (hpS k a), Sigma.ι_comp_map',
        Category.id_comp]
  calc Sigma.ι U k ≫ (f ≫ retraction m) ≫ m = (Sigma.ι U k ≫ f) ≫ retraction m ≫ m := by
        simp only [Category.assoc]
    _ = Sigma.ι U k ≫ f := by rw [← hg k, Category.assoc, hS]

/-- A morphism from a finitely generated module into a coproduct equals a finite sum of
projections followed by coproduct inclusions. -/
lemma exists_finset_eq_sum_π
    {ι' : Type v} [DecidableEq ι'] (F : ι' → ModCat.{v} C) {U : ModCat.{v} C}
    (hU : IsFinitelyGeneratedFunctor U.obj) (f : U ⟶ ∐ F) :
    ∃ G : Finset ι', f = ∑ j ∈ G, (f ≫ Sigma.π F j) ≫ Sigma.ι F j := by
  obtain ⟨G, g, hg⟩ := exists_factorization_through_finiteSubcoproduct_of_isFinitelyGeneratedFunctor
    F hU f
  have hincl : Sigma.map' Subtype.val (fun a : G ↦ 𝟙 (F a.val)) ≫
      ∑ j ∈ G, Sigma.π F j ≫ Sigma.ι F j = Sigma.map' Subtype.val fun a : G ↦ 𝟙 (F a.val) :=
    Sigma.hom_ext _ _ fun a ↦ by
      rw [Sigma.ι_comp_map'_assoc, Category.id_comp, Sigma.ι_comp_sum_π_comp_ι F a.property,
        Sigma.ι_comp_map', Category.id_comp]
  refine ⟨G, ?_⟩
  simp_rw [Category.assoc]
  rw [← Preadditive.comp_sum, ← hg, Category.assoc, hincl]

end TauCeti.ModCat
