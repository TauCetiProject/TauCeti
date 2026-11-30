/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Presentable.Finite
public import Mathlib.CategoryTheory.Presentable.LocallyPresentable
public import TauCeti.CategoryTheory.Preadditive.ModCat.Proj

import Mathlib.CategoryTheory.Comma.CardinalArrow
import Mathlib.CategoryTheory.Limits.Preserves.Ulift
import Mathlib.CategoryTheory.Presentable.StrongGenerator
import TauCeti.CategoryTheory.FinitelyPresentedFunctor.FiniteColimits
import TauCeti.CategoryTheory.Functor.LocallySmall
import TauCeti.CategoryTheory.Preadditive.ModCat.Evaluation

/-!
# Finite presentability of modules over a preadditive category

Evaluation preserves filtered colimits, so representables are finitely presentable.
Finite colimits then give finite presentability for modules presented by finite sums of
representables. For an essentially small source, a small family of representables is a strong
generator, so the module category is locally finitely presentable, and every finitely
presentable module has a finite presentation.

## References

* W. Crawley-Boevey, *Locally finitely presented additive categories*, Comm. Algebra 22 (1994),
  1641–1674, §1.2, p. 1645.
-/

public section

universe v u

open CategoryTheory Limits Opposite

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C]

attribute [local instance] Cardinal.fact_isRegular_aleph0

/-- Representable modules are finitely presentable. -/
instance isFinitelyPresentable_yoneda_obj (X : C) :
    IsFinitelyPresentable.{v} ((yoneda C).obj X) := by
  rw [isFinitelyPresentable_iff_preservesFilteredColimitsOfSize]
  exact ⟨fun J _ _ ↦ preservesColimitsOfShape_of_natIso (coyonedaObjYonedaIsoForgetEval X).symm⟩

/-- Finite sums of representable modules are finitely presentable. -/
theorem isFinitelyPresentable_of_isFiniteFree {F : ModCat.{v} C}
    (hF : isFiniteFree C F) : IsFinitelyPresentable.{v} F := by
  obtain ⟨n, Y, ⟨e⟩⟩ := isFiniteFree_def.mp hF
  let G (j : Fin n) := (yoneda C).obj (Y j)
  have (j : Discrete (Fin n)) : IsFinitelyPresentable.{v} ((Discrete.functor G).obj j) :=
    isFinitelyPresentable_yoneda_obj (Y j.as)
  have : IsFinitelyPresentable.{v} (∐ G) :=
    isCardinalPresentable_of_isColimit' _ (coproductIsCoproduct G) _
      ((hasCardinalLT_aleph0_iff _).2 inferInstance)
  exact isCardinalPresentable_of_iso e.symm _

/-- A finite presentation by representable modules implies finite presentability. -/
theorem isFinitelyPresentable_of_isFinitelyPresentedFunctor {F : ModCat.{v} C}
    (hF : IsFinitelyPresentedFunctor F.obj) : IsFinitelyPresentable.{v} F := by
  obtain ⟨U, V, hU, hV, d, p, hp, ⟨hc⟩⟩ :=
    isFinitelyPresentedFunctor_iff_exists_finiteFree_presentation.mp hF
  have : ∀ j, IsFinitelyPresentable.{v} ((parallelPair d 0).obj j) := by
    rintro (_ | _)
    · exact isFinitelyPresentable_of_isFiniteFree hU
    · exact isFinitelyPresentable_of_isFiniteFree hV
  exact isCardinalPresentable_of_isColimit' (CokernelCofork.ofπ p hp) hc _
    ((hasCardinalLT_aleph0_iff _).2 inferInstance)

/-- For an essentially small source, a small family of representable modules is a strong
generator of the module category. -/
theorem exists_small_strongGenerator_yoneda [EssentiallySmall.{v} C] :
    ∃ (P : ObjectProperty (ModCat.{v} C)) (_ : ObjectProperty.Small.{v} P),
      P.IsStrongGenerator ∧ P ≤ (yoneda C).essImage := by
  obtain ⟨P, hP, h⟩ := ObjectProperty.EssentiallySmall.exists_small.{v} (yoneda C).essImage
  have hsep : P.IsSeparating := by
    intro M N f g hfg
    apply isSeparating_yoneda f g
    rintro _ ⟨X⟩ a
    have hX := (yoneda C).obj_mem_essImage X
    rw [h] at hX
    obtain ⟨Z, hZ, ⟨e⟩⟩ := hX
    exact (cancel_epi e.inv).mp (by simpa only [Category.assoc] using hfg Z hZ (e.inv ≫ a))
  refine ⟨P, hP, ObjectProperty.isStrongGenerator_iff.2 ⟨hsep, ?_⟩, ?_⟩
  · intro X Y i hi hsurj
    exact (hsep.isDetecting.isIso_iff_of_mono i).2 hsurj
  · rw [h]
    exact P.le_isoClosure

private theorem le_isCardinalPresentable_yoneda :
    (yoneda C).essImage ≤ isCardinalPresentable (ModCat.{v} C) Cardinal.aleph0.{v} := by
  rintro F ⟨X, ⟨e⟩⟩
  exact isCardinalPresentable_of_iso e Cardinal.aleph0

local instance : HasColimitsOfSize.{v, v} (ModCat.{v} C) :=
  ⟨fun _ _ ↦ inferInstance⟩

/-- Over an essentially small preadditive category, the module category is locally finitely
presentable. -/
instance isLocallyFinitelyPresentable [EssentiallySmall.{v} C] :
    IsLocallyFinitelyPresentable.{v} (ModCat.{v} C) := by
  obtain ⟨P, hP, hgen, hY⟩ := exists_small_strongGenerator_yoneda (C := C)
  exact (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator _ _).2
    ⟨P, hP, hgen, hY.trans le_isCardinalPresentable_yoneda⟩

/-- Over an essentially small preadditive category, finite presentability is equivalent to
admitting a presentation by finite sums of representables. -/
theorem isFinitelyPresentable_iff_isFinitelyPresentedFunctor [EssentiallySmall.{v} C]
    (F : ModCat.{v} C) : IsFinitelyPresentable.{v} F ↔ IsFinitelyPresentedFunctor F.obj := by
  refine ⟨fun hF ↦ ?_, isFinitelyPresentable_of_isFinitelyPresentedFunctor⟩
  obtain ⟨P, hP, hgen, hY⟩ := exists_small_strongGenerator_yoneda (C := C)
  let ι := (additiveFunctor Cᵒᵖ AddCommGrpCat.{v}).ι
  let Q := (isFinitelyPresentedFunctor C).inverseImage ι
  have hQ (J : Type v) [SmallCategory J] (hJ : HasCardinalLT (Arrow J) Cardinal.aleph0.{v}) :
      Q.IsClosedUnderColimitsOfShape J := by
    obtain ⟨_⟩ := (Arrow.finite_iff J).1 ((hasCardinalLT_aleph0_iff _).1 hJ)
    have : (isFinitelyPresentedFunctor C).IsClosedUnderColimitsOfShape J :=
      ObjectProperty.IsClosedUnderColimitsOfShape.of_equivalence (FinCategory.equivAsType J)
    exact inferInstanceAs
      (((isFinitelyPresentedFunctor C).inverseImage ι).IsClosedUnderColimitsOfShape J)
  have hPQ : P ≤ Q := by
    intro M hM
    obtain ⟨X, ⟨e⟩⟩ := hY M hM
    exact (isFinitelyPresentedFunctor_preadditiveYoneda_obj X).of_iso (ι.mapIso e)
  have he := IsStrongGenerator.colimitsCardinalClosure_eq_isCardinalPresentable hgen
    (hY.trans le_isCardinalPresentable_yoneda)
  have hF' : isCardinalPresentable (ModCat.{v} C) Cardinal.aleph0.{v} F := hF
  rw [he] at hF'
  exact P.colimitsCardinalClosure_le _ hQ hPQ F hF'

/-- Cokernel presentations by finitely generated projectives, presentations by finite sums of
representables, and finite presentability in the module category characterize the same modules. -/
theorem isFinitelyPresentedFunctor_tfae [EssentiallySmall.{v} C] (F : ModCat.{v} C) :
    List.TFAE
      [∃ (P₁ P₀ : (proj C).FullSubcategory) (f : P₁ ⟶ P₀), Nonempty (cokernel f.hom ≅ F),
        IsFinitelyPresentedFunctor F.obj,
        IsFinitelyPresentable.{v} F] := by
  tfae_have 1 ↔ 2 := (isFinitelyPresentedFunctor_iff_exists_cokernel_proj F).symm
  tfae_have 2 ↔ 3 := (isFinitelyPresentable_iff_isFinitelyPresentedFunctor F).symm
  tfae_finish

end TauCeti.ModCat
