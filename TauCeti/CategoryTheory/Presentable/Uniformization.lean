/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Presentable.LocallyPresentable
public import Mathlib.CategoryTheory.Presentable.PreservesCardinalPresentable

import Mathlib.CategoryTheory.Presentable.Uniformization
import TauCeti.SetTheory.Cardinal.HasCardinalLT

/-!
# Uniformization at two cardinals

Mathlib's uniformization theorem
(`CategoryTheory.IsCardinalAccessibleCategory.uniformization_of_small`) gives, for a small family of
accessible functors `H j : K ⥤ L` between accessible categories, one regular cardinal `κ` such that
`K`, `L` and all `H j` are `κ`-accessible and every `H j` preserves `κ`-presentable objects.

Constructions such as inserters and equifiers need in addition colimits of chains which are shorter
than `κ`. So here `κ` is found together with a smaller regular cardinal `κ₀` for which `K` has and
every `H j` preserves colimits of chains indexed by `κ₀`
(`CategoryTheory.IsCardinalAccessibleCategory.exists_lt_uniformization_of_small`). The cardinal `κ`
can be chosen larger than any given one.

## References

* J. Adámek, J. Rosický, *Locally Presentable and Accessible Categories*, London Mathematical
  Society Lecture Note Series 189, Cambridge University Press, 1994, Theorem 2.19 (the
  uniformization theorem).
-/

public section

universe w

namespace CategoryTheory.IsCardinalAccessibleCategory

open Limits

/-- **Uniformization at two cardinals.** Let `H j : K ⥤ L` be a small family of accessible functors
between accessible categories and let `μ` be a cardinal. There are regular cardinals `κ₀ < κ` with
`μ < κ` such that `K` and `L` are `κ`-accessible, every `H j` is `κ`-accessible and preserves
`κ`-presentable objects, and `K` has and every `H j` preserves colimits of chains indexed by
`κ₀`. -/
theorem exists_lt_uniformization_of_small {K L : Type*} [Category* K] [Category* L]
    [IsAccessibleCategory.{w} K] [IsAccessibleCategory.{w} L] {ι : Type*} [Small.{w} ι]
    (H : ι → K ⥤ L) [∀ j, (H j).IsAccessible.{w}] (μ : Cardinal.{w}) :
    ∃ (κ₀ κ : Cardinal.{w}) (_ : Fact κ₀.IsRegular) (_ : Fact κ.IsRegular), κ₀ < κ ∧ μ < κ ∧
      IsCardinalAccessibleCategory K κ ∧ IsCardinalAccessibleCategory L κ ∧
      HasColimitsOfShape κ₀.ord.ToType K ∧
      (∀ j, PreservesColimitsOfShape κ₀.ord.ToType (H j)) ∧
      (∀ j, (H j).IsCardinalAccessible κ) ∧ ∀ j, (H j).PreservesCardinalPresentable κ := by
  obtain ⟨κ₀, _, _, _, _, _⟩ := uniformization_of_small.{w} H
  -- `κ` is sharply larger than `κ₀` and larger than a regular cardinal above `μ`.
  obtain ⟨κ₁, _, hκ₁⟩ := HasCardinalLT.exists_regular_cardinal.{w} μ.ord.ToType
  have : Fact κ₁.IsRegular := ⟨‹_›⟩
  rw [Cardinal.hasCardinalLT_ord_toType_iff] at hκ₁
  obtain ⟨κ, _, hκ₀κ, hκ₁κ⟩ := Cardinal.SharplyLT.exists_of_pair κ₀ κ₁
  exact ⟨κ₀, κ, inferInstance, inferInstance, hκ₀κ.lt, hκ₁.trans hκ₁κ.lt,
    hκ₀κ.isCardinalAccessibleCategory K, hκ₀κ.isCardinalAccessibleCategory L,
    HasCardinalFilteredColimits.hasColimitsOfShape K κ₀ κ₀.ord.ToType,
    fun j ↦ (H j).preservesColimitsOfShape_of_isCardinalAccessible κ₀ κ₀.ord.ToType,
    fun j ↦ Functor.isCardinalAccessible_of_le (H j) hκ₀κ.le,
    fun j ↦ uniformization_aux (H j) hκ₀κ fun X hX ↦ isCardinalPresentable_monotone _ hκ₀κ.le _
      (Functor.le_inverseImage_isCardinalPresentable (H j) κ₀ X hX)⟩

end CategoryTheory.IsCardinalAccessibleCategory
