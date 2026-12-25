/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Dense

/-!
# Comparisons along equivalences, and dense ranges

* `CategoryTheory.Functor.isExtComparisonBijective_iff_of_isExtEquivFor`: in a square
  `a' ≫ a = b ≫ φ.whiskerLeft γ` whose sides `γ` and `a'` are equivalences for the coefficients,
  the comparison is bijective along `a` exactly when it is bijective along `b`. With `γ` and `a'`
  the inclusions of dense subfunctors, a comparison may be checked on dense subfunctors.
* `CategoryTheory.Functor.injective_precomp_of_isExtComparisonBijective`: in such a square with
  bijective comparisons along `a` and `b`, pull-back along `a'` is injective where pull-back along
  `γ` is.
* `CategoryTheory.Subfunctor.IsDenseFor.isExtEquivFor_whiskerRight_of_range`: a map of functors
  injective at every object, whose range is dense, induces bijections on `Ext(-, F)` of free
  functors.

## References

* `leanprover-community/riemann-hypothesis` at commit `bc0e48a9c6` (Apache 2.0, descended from
  https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC), file
  `src/Lib/PadicComparison/HodgeTate/Map.lean`: the reduction to dense subfunctors in
  `New.Variety.IsChartCovered.pairRestrictBijective`.
-/

public section

open CategoryTheory Abelian

universe t t' w v u v' u'

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})]
  {F M N : C ⥤ AddCommGrpCat.{w}} {F' M' N' : C' ⥤ AddCommGrpCat.{w}}

/-- **Comparisons along equivalences.** In a square `a' ≫ a = b ≫ φ.whiskerLeft γ` in which `γ` is
an equivalence for `F` and `a'` an equivalence for `F'`, the comparison of `(φ, β)` is bijective
along `a` exactly when it is bijective along `b`: pulling back along `a'` after comparing along `a`
is comparing along `b` after pulling back along `γ`. -/
theorem isExtComparisonBijective_iff_of_isExtEquivFor (φ : C' ⥤ C) (β : φ ⋙ F ⟶ F')
    {a' : M' ⟶ N'} {a : N' ⟶ φ ⋙ N} {γ : M ⟶ N} {b : M' ⟶ φ ⋙ M}
    (h : a' ≫ a = b ≫ φ.whiskerLeft γ) (hγ : IsExtEquivFor.{t} F γ)
    (ha' : IsExtEquivFor.{t'} F' a') :
    IsExtComparisonBijective.{t, t'} φ β a ↔ IsExtComparisonBijective.{t, t'} φ β b := by
  rw [isExtComparisonBijective_iff, isExtComparisonBijective_iff]
  refine forall_congr' fun n ↦ ?_
  have key : (Ext.mk₀ a').precomp F' (zero_add n) ∘ extComparison φ β a n =
      extComparison φ β b n ∘ (Ext.mk₀ γ).precomp F (zero_add n) :=
    funext fun x ↦ mk₀_comp_extComparison φ β h x
  rw [← (ha'.bijective n).of_comp_iff' (extComparison φ β a n), key,
    Function.Bijective.of_comp_iff _ (hγ.bijective n)]

/-- **Injectivity along bijective comparisons.** In a square `a' ≫ a = b ≫ φ.whiskerLeft γ` whose
comparisons along `a` and `b` are bijective, if pulling back along `γ` is injective in degree `n`,
so is pulling back along `a'`. -/
theorem injective_precomp_of_isExtComparisonBijective (φ : C' ⥤ C) (β : φ ⋙ F ⟶ F')
    {a' : M' ⟶ N'} {a : N' ⟶ φ ⋙ N} {γ : M ⟶ N} {b : M' ⟶ φ ⋙ M}
    (h : a' ≫ a = b ≫ φ.whiskerLeft γ) (ha : IsExtComparisonBijective.{t, t'} φ β a)
    (hb : IsExtComparisonBijective.{t, t'} φ β b) (n : ℕ)
    (hγ : Function.Injective ((Ext.mk₀ γ).precomp F (zero_add n))) :
    Function.Injective ((Ext.mk₀ a').precomp F' (zero_add n)) := by
  have key : (Ext.mk₀ a').precomp F' (zero_add n) ∘ extComparison φ β a n =
      extComparison φ β b n ∘ (Ext.mk₀ γ).precomp F (zero_add n) :=
    funext fun x ↦ mk₀_comp_extComparison φ β h x
  rw [← Function.Injective.of_comp_iff' _ (ha.bijective n), key]
  exact (hb.bijective n).injective.comp hγ

end CategoryTheory.Functor

namespace CategoryTheory.Subfunctor

variable {C : Type u} [Category.{v} C] [HasExt.{t} (C ⥤ AddCommGrpCat.{max u v w})]
  {F : C ⥤ AddCommGrpCat.{max u v w}}

/-- If `ι : Y' ⟶ Y` is injective at every object and its range is dense for `F`, then
`ℤ[ι] : ℤ[Y'] ⟶ ℤ[Y]` induces bijections on `Ext(-, F)`: `ι` is an isomorphism onto its
range. -/
theorem IsDenseFor.isExtEquivFor_whiskerRight_of_range {Y' Y : C ⥤ Type (max u v w)}
    (ι : Y' ⟶ Y) (hι : ∀ A, Function.Injective (ι.app A)) (h : (range ι).IsDenseFor.{t} F) :
    IsExtEquivFor.{t} F (Functor.whiskerRight ι AddCommGrpCat.free) := by
  have (A : C) : Mono (ι.app A) := (mono_iff_injective _).2 (hι A)
  have : Mono ι := NatTrans.mono_of_mono_app ι
  rw [← toRange_ι ι, Functor.whiskerRight_comp]
  exact (isExtEquivFor_of_isIso _).comp h.isExtEquivFor

end CategoryTheory.Subfunctor
