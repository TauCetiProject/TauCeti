/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Presentable.Finite
public import Mathlib.CategoryTheory.Presentable.LocallyPresentable
public import TauCeti.CategoryTheory.FinitelyPresentedFunctor.Basic
public import TauCeti.CategoryTheory.Preadditive.ModCat.Evaluation

import Mathlib.CategoryTheory.Comma.CardinalArrow
import Mathlib.CategoryTheory.Preadditive.Transfer
import Mathlib.CategoryTheory.Presentable.Adjunction
import Mathlib.CategoryTheory.Presentable.StrongGenerator
import TauCeti.CategoryTheory.Functor.LocallySmall
import TauCeti.CategoryTheory.Preadditive.ModCat.FiniteFree

/-!
# Finite presentability of modules over preadditive categories

Representable modules are finitely presentable by the Yoneda lemma and pointwise computation of
filtered colimits. For an essentially small source category, representatives of the isomorphism
classes of representable modules give a small strong generating family. Its finite-colimit
closure consists exactly of the cokernels of maps between finite sums of representables.

This extends the theorem of Crawley-Boevey, *Locally finitely presented additive categories*,
§1.2, p. 1645, from additive to preadditive source categories.
-/

public section

universe w v u

open CategoryTheory Limits Opposite

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- A representable module is finitely presentable in the morphism universe of the source. -/
instance (X : C) : IsFinitelyPresentable.{v} ((yoneda C).obj X) := by
  rw [isFinitelyPresentable_iff_preservesFilteredColimitsOfSize]
  exact ⟨fun _ _ _ ↦ preservesColimitsOfShape_of_natIso (coyonedaYonedaIsoForgetEval X).symm⟩

attribute [local instance] Cardinal.fact_isRegular_aleph0

private lemma isFinitelyPresentable_of_isFiniteFree {P : ModCat.{v} C}
    (hP : isFiniteFree C P) : IsFinitelyPresentable.{v} P := by
  obtain ⟨n, X, ⟨e⟩⟩ := isFiniteFree_def.mp hP
  have (j : Discrete (Fin n)) :
      IsFinitelyPresentable.{v} ((Discrete.functor fun i ↦ (yoneda C).obj (X i)).obj j) :=
    inferInstanceAs (IsFinitelyPresentable.{v} ((yoneda C).obj (X j.as)))
  have : IsFinitelyPresentable.{v} (∐ fun j ↦ (yoneda C).obj (X j)) :=
    isCardinalPresentable_of_isColimit' _ (coproductIsCoproduct _)
      Cardinal.aleph0 ((hasCardinalLT_aleph0_iff _).2 inferInstance)
  exact isCardinalPresentable_of_iso e.symm Cardinal.aleph0

/-- A module presented by finite sums of representables is finitely presentable, even when the
source is large. -/
theorem isFinitelyPresentable_of_isFinitelyPresentedFunctor {F : ModCat.{v} C}
    (hF : IsFinitelyPresentedFunctor F.obj) : IsFinitelyPresentable.{v} F := by
  obtain ⟨U, V, hU, hV, d, p, hp, ⟨hc⟩⟩ :=
    isFinitelyPresentedFunctor_iff_exists_finiteFree_presentation.mp hF
  have := isFinitelyPresentable_of_isFiniteFree hU
  have := isFinitelyPresentable_of_isFiniteFree hV
  have (j : WalkingParallelPair) :
      IsFinitelyPresentable.{v} ((parallelPair d 0).obj j) := by
    cases j <;> assumption
  exact isCardinalPresentable_of_isColimit' (CokernelCofork.ofπ p hp) hc
    Cardinal.aleph0 ((hasCardinalLT_aleph0_iff _).2 inferInstance)

section EssentiallySmall

variable [EssentiallySmall.{v} C]

/-- The Yoneda embedding indexed by a small model of the source category. -/
noncomputable abbrev smallYoneda : SmallModel.{v} C ⥤ ModCat.{v} C :=
  (equivSmallModel.{v} C).inverse ⋙ yoneda C

/-- The representable modules indexed by a small model form a strong generator of `ModCat C`. -/
lemma isStrongGenerator_smallYoneda :
    (ObjectProperty.ofObj (smallYoneda (C := C)).obj).IsStrongGenerator := by
  have hsep : (ObjectProperty.ofObj (smallYoneda (C := C)).obj).IsSeparating := by
    intro F G f g h
    apply isSeparating_yoneda f g
    rintro _ ⟨X⟩ a
    let e := (yoneda C).mapIso ((equivSmallModel.{v} C).unitIso.app X)
    have he := h _ (ObjectProperty.ofObj_apply (smallYoneda (C := C)).obj _) (e.inv ≫ a)
    simpa using congrArg (e.hom ≫ ·) he
  exact ObjectProperty.isStrongGenerator_iff.2
    ⟨hsep, fun _ _ i _ hi ↦ (hsep.isDetecting.isIso_iff_of_mono i).2 hi⟩

/-- Every module in the small Yoneda family is finitely presentable. -/
lemma smallYoneda_le_isCardinalPresentable :
    ObjectProperty.ofObj (smallYoneda (C := C)).obj ≤
      isCardinalPresentable (ModCat.{v} C) Cardinal.aleph0.{v} := by
  rintro _ ⟨X⟩
  rw [isCardinalPresentable_iff]
  dsimp only [smallYoneda, Functor.comp_obj]
  infer_instance

/-- The case of `isLocallyFinitelyPresentable` with values in the morphism universe. -/
private lemma isLocallyFinitelyPresentable_self : IsLocallyFinitelyPresentable.{v} (ModCat.{v} C) :=
  (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator _ Cardinal.aleph0).2
    ⟨_, inferInstance, isStrongGenerator_smallYoneda, smallYoneda_le_isCardinalPresentable⟩

/-- For an essentially small preadditive source, a module is finitely presentable exactly when
it has a presentation by finite sums of representables. -/
theorem isFinitelyPresentedFunctor_iff_isFinitelyPresentable {F : ModCat.{v} C} :
    IsFinitelyPresentedFunctor F.obj ↔ IsFinitelyPresentable.{v} F := by
  refine ⟨isFinitelyPresentable_of_isFinitelyPresentedFunctor, fun hF ↦ ?_⟩
  let Q := ObjectProperty.ofObj (smallYoneda (C := C)).obj
  let P := (isFinitelyPresentedFunctor C).inverseImage (additiveFunctor Cᵒᵖ AddCommGrpCat.{v}).ι
  have hclosure : Q.colimitsCardinalClosure Cardinal.aleph0 ≤ P := by
    apply Q.colimitsCardinalClosure_le
    · intro J _ hJ
      obtain ⟨_⟩ := (Arrow.finite_iff J).1 ((hasCardinalLT_aleph0_iff _).1 hJ)
      exact ObjectProperty.IsClosedUnderColimitsOfShape.inverseImage J
        (isFinitelyPresentedFunctor C) _
    · rintro _ ⟨X⟩
      exact isFinitelyPresentedFunctor_preadditiveYoneda_obj _
  have heq : isCardinalPresentable (ModCat.{v} C) Cardinal.aleph0.{v} =
      Q.colimitsCardinalClosure Cardinal.aleph0 :=
    IsStrongGenerator.colimitsCardinalClosure_eq_isCardinalPresentable
      isStrongGenerator_smallYoneda smallYoneda_le_isCardinalPresentable
  exact hclosure F (heq.le F hF)

end EssentiallySmall

/-- The module category `ModCat.{w} C` of a `w`-essentially small preadditive category is locally
finitely presentable in the universe `w`. -/
instance isLocallyFinitelyPresentable [EssentiallySmall.{w} C] :
    IsLocallyFinitelyPresentable.{w} (ModCat.{w} C) := by
  let e := equivSmallModel.{w} C
  let : Preadditive (SmallModel.{w} C) := Preadditive.ofFullyFaithful e.fullyFaithfulInverse
  have : e.functor.Additive := e.symm.additive_inverse_of_FullyFaithful
  have : e.op.functor.Additive := Functor.op_additive e.functor
  have := isLocallyFinitelyPresentable_self (C := SmallModel.{w} C)
  exact (e.op.additiveCongrLeft (E := AddCommGrpCat.{w})).symm.isCardinalLocallyPresentable _

end TauCeti.ModCat
