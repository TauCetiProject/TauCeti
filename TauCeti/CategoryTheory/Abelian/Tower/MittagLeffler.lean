/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.Replete
public import TauCeti.CategoryTheory.Abelian.Tower.SixTerm
public import TauCeti.CategoryTheory.Functor.StableImageSubtower

/-!
# `lim¹` of Mittag–Leffler towers in a replete abelian category

Let `C` be a replete abelian category with countable products (`TauCeti.IsReplete`). Every tower
`F : ℕᵒᵖ ⥤ C` satisfying the Mittag–Leffler condition
(`CategoryTheory.Functor.IsMittagLefflerTower`) has vanishing `lim¹`: the product–difference map
`1 - s` of `∏ₙ Fₙ` is an epimorphism. Consequently a short exact sequence of towers
`0 ⟶ F₁ ⟶ F₂ ⟶ F₃ ⟶ 0` whose first term is Mittag–Leffler gives a short exact sequence of limits
`0 ⟶ lim F₁ ⟶ lim F₂ ⟶ lim F₃ ⟶ 0`.

The stable images `F′ₙ` of a Mittag–Leffler tower form a subtower with epimorphic transitions
(`CategoryTheory.Functor.IsMittagLefflerTower.epi_stableSubtower_map`), so `lim¹ F′ = 0` by
repleteness (`CategoryTheory.Functor.epi_towerDifference`), and the quotient `F / F′` is pro-zero
(`CategoryTheory.Functor.IsMittagLefflerTower.isProZero_cokernel_stableSubtowerι`), so
`lim¹ (F / F′) = 0`. The six-term exact sequence of `lim` and `lim¹` of
`0 ⟶ F′ ⟶ F ⟶ F / F′ ⟶ 0`, which applies because countable products are exact in a replete
abelian category (`TauCeti.IsReplete.countableAB4Star`), then gives `lim¹ F = 0`.

Repleteness cannot be weakened to the exactness of countable products: Neeman constructs an
abelian category with exact countable products in which some Mittag–Leffler tower has nonzero
`lim¹`, as the Stacks project records after Tag 02N0.

## Main results

* `CategoryTheory.Functor.IsMittagLefflerTower.isZero_towerLimOne`: a Mittag–Leffler tower in a
  replete abelian category with countable products has `lim¹ F = 0`.
* `CategoryTheory.Functor.IsMittagLefflerTower.epi_towerDifference`: equivalently, its
  product–difference map is an epimorphism.
* `CategoryTheory.ShortComplex.ShortExact.towerLim_shortExact_of_isMittagLefflerTower`: a short
  exact sequence of towers with Mittag–Leffler first term gives a short exact sequence of limits.

## References

* [Stacks, Tag 02N1](https://stacks.math.columbia.edu/tag/02N1), for abelian groups.
* A. Neeman, *A counterexample to a 1961 theorem in homological algebra*, Invent. Math. 148
  (2002), for the failure without repleteness.
* B. Bhatt and P. Scholze, *The pro-étale topology for schemes*, Astérisque 369 (2015), §3.1, for
  replete topoi.
-/

public section

noncomputable section

namespace CategoryTheory

open Limits Opposite TauCeti

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C] [IsReplete C]

namespace Functor.IsMittagLefflerTower

variable {F : ℕᵒᵖ ⥤ C} (hF : F.IsMittagLefflerTower)
include hF

/-- **Mittag–Leffler towers have vanishing `lim¹` in a replete abelian category.** In a replete
abelian category with countable products, a Mittag–Leffler tower `F` has `lim¹ F = 0`. -/
theorem isZero_towerLimOne : IsZero F.towerLimOne := by
  -- The short exact sequence `0 ⟶ F′ ⟶ F ⟶ F / F′ ⟶ 0` of the stable-image subtower.
  have hS : (ShortComplex.mk _ _ (cokernel.condition hF.stableSubtowerι)).ShortExact :=
    { exact := ShortComplex.exact_cokernel _ }
  have : Epi hF.stableSubtower.towerDifference :=
    hF.stableSubtower.epi_towerDifference hF.epi_stableSubtower_map
  exact hS.isZero_towerLimOne_of_isZero_towerLimOne_of_isZero_towerLimOne
    (isZero_cokernel_of_epi _) hF.isProZero_cokernel_stableSubtowerι.isZero_towerLimOne

/-- **The product–difference map of a Mittag–Leffler tower is an epimorphism** in a replete
abelian category with countable products: this restates `isZero_towerLimOne`. -/
theorem epi_towerDifference : Epi F.towerDifference :=
  Abelian.epi_of_cokernel_π_eq_zero _ (hF.isZero_towerLimOne.eq_of_tgt _ _)

end Functor.IsMittagLefflerTower

namespace ShortComplex.ShortExact

variable {S : ShortComplex (ℕᵒᵖ ⥤ C)} (hS : S.ShortExact)
include hS

/-- **Limits are exact on short exact sequences with Mittag–Leffler first term.** In a replete
abelian category with countable products, a short exact sequence of towers
`0 ⟶ F₁ ⟶ F₂ ⟶ F₃ ⟶ 0` with `F₁` Mittag–Leffler gives a short exact sequence
`0 ⟶ lim F₁ ⟶ lim F₂ ⟶ lim F₃ ⟶ 0`. -/
theorem towerLim_shortExact_of_isMittagLefflerTower (h : S.X₁.IsMittagLefflerTower) :
    S.towerLim.ShortExact where
  exact := hS.towerLim_exact
  mono_f := hS.mono_towerLimMap
  epi_g := hS.epi_towerLimMap_of_isZero_towerLimOne h.isZero_towerLimOne

end ShortComplex.ShortExact

end CategoryTheory
