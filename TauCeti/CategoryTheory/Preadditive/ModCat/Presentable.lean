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
generator, so the module category is locally finitely presentable. This uses Mathlib's
`IsCardinalLocallyPresentable.iff_exists_isStrongGenerator` (Adámek and Rosický, Theorem 1.20).
The converse, that every finitely presentable module has a finite presentation, is the case
`κ = ℵ₀` of the presentability criterion in
`TauCeti.CategoryTheory.Preadditive.ModCat.Presentability`. The argument specializes the
construction in Tau Ceti PR [#47257](https://github.com/TauCetiProject/TauCeti/pull/47257) to
finite presentability.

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
theorem essImage_yoneda_le_isCardinalPresentable {κ : Cardinal.{v}} [Fact κ.IsRegular] :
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
    ⟨P, hP, hgen, hY.trans essImage_yoneda_le_isCardinalPresentable⟩

end TauCeti.ModCat
