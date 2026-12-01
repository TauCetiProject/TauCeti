/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Presentable.Finite
public import Mathlib.CategoryTheory.Presentable.LocallyPresentable
public import TauCeti.CategoryTheory.Preadditive.ModCat.Proj

import Mathlib.CategoryTheory.Presentable.StrongGenerator
import TauCeti.CategoryTheory.Functor.LocallySmall
import TauCeti.CategoryTheory.Preadditive.ModCat.Evaluation

/-!
# Finite presentability of modules over a preadditive category

Evaluation preserves filtered colimits, so representables are finitely presentable.
Finite colimits then give finite presentability for modules presented by finite sums of
representables. For an essentially small source, a small family of representables is a strong
generator, so the module category is locally finitely presentable, and every finitely
presentable module has a finite presentation. The argument specializes the construction in
Tau Ceti PR [#47257](https://github.com/TauCetiProject/TauCeti/pull/47257) to finite
presentability. It uses Mathlib's
`IsCardinalLocallyPresentable.iff_exists_isStrongGenerator` for local presentability
(Adámek and Rosický, Theorem 1.20) and
`IsStrongGenerator.colimitsCardinalClosure_eq_isCardinalPresentable` for the converse.

## References

* J. Adámek and J. Rosický, *Locally Presentable and Accessible Categories*, Cambridge
  University Press (1994), Theorem 1.20.

* W. Crawley-Boevey, *Locally finitely presented additive categories*, Comm. Algebra 22 (1994),
  1641–1674, §1.2, p. 1645.
-/

public section

universe v u

open CategoryTheory Limits Opposite

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C]

attribute [local instance] Cardinal.fact_isRegular_aleph0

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

/-- Every representable module is `κ`-presentable for every regular cardinal `κ` in the
hom universe of the source category. -/
theorem isCardinalPresentable_yoneda_obj (X : C) (κ : Cardinal.{v}) [Fact κ.IsRegular] :
    IsCardinalPresentable ((yoneda C).obj X) κ :=
  isCardinalPresentable_of_le (κ := Cardinal.aleph0) ((yoneda C).obj X)
    (Cardinal.IsRegular.aleph0_le Fact.out)

/-- Modules isomorphic to representables are `κ`-presentable for every regular cardinal `κ` in
the hom universe of the source category. -/
theorem le_isCardinalPresentable_yoneda {κ : Cardinal.{v}} [Fact κ.IsRegular] :
    (yoneda C).essImage ≤ isCardinalPresentable (ModCat.{v} C) κ := by
  rintro F ⟨X, ⟨e⟩⟩
  have := isCardinalPresentable_yoneda_obj X κ
  exact isCardinalPresentable_of_iso e κ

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
  set Q := (isFinitelyPresentedFunctor C).inverseImage ι with hQ
  have hclosed (J : Type v) [SmallCategory J]
      (hJ : HasCardinalLT (Arrow J) Cardinal.aleph0.{v}) :
      Q.IsClosedUnderColimitsOfShape J := by
    rw [hQ]
    obtain ⟨_⟩ := (Arrow.finite_iff J).1 ((hasCardinalLT_aleph0_iff _).1 hJ)
    have : (isFinitelyPresentedFunctor C).IsClosedUnderColimitsOfShape J :=
      ObjectProperty.IsClosedUnderColimitsOfShape.of_equivalence (FinCategory.equivAsType J)
    infer_instance
  have hPQ : P ≤ Q := by
    intro M hM
    obtain ⟨X, ⟨e⟩⟩ := hY M hM
    rw [hQ, ObjectProperty.prop_inverseImage_iff]
    exact (isFinitelyPresentedFunctor C).prop_of_iso (ι.mapIso e)
      (isFinitelyPresentedFunctor_of_isFiniteFree (isFiniteFree_yoneda_obj X))
  have he := IsStrongGenerator.colimitsCardinalClosure_eq_isCardinalPresentable hgen
    (hY.trans (le_isCardinalPresentable_yoneda (κ := Cardinal.aleph0.{v})))
  have hF' := (isCardinalPresentable_iff (κ := Cardinal.aleph0.{v}) F).2 hF
  rw [he] at hF'
  have hQF := P.colimitsCardinalClosure_le _ hclosed hPQ F hF'
  simpa only [hQ, ObjectProperty.prop_inverseImage_iff, ι, ObjectProperty.ι_obj] using hQF

/-- When the source is essentially small in its morphism universe, cokernel presentations by
finitely generated projectives, presentations by finite sums of representables, and finite
presentability in the module category characterize the same modules. -/
theorem isFinitelyPresentedFunctor_tfae [EssentiallySmall.{v} C] (F : ModCat.{v} C) :
    List.TFAE
      [(proj C).presented F,
        IsFinitelyPresentedFunctor F.obj,
        IsFinitelyPresentable.{v} F] := by
  tfae_have 1 ↔ 2 := (isFinitelyPresentedFunctor_iff_presented_proj F).symm
  tfae_have 2 ↔ 3 := (isFinitelyPresentable_iff_isFinitelyPresentedFunctor F).symm
  tfae_finish

end TauCeti.ModCat
