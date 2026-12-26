/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison
public import TauCeti.Algebra.Homology.Ext.EquivFor

/-!
# Comparisons along equivalences

* `CategoryTheory.Functor.isExtComparisonBijective_iff_of_isExtEquivFor`: in a square
  `a' ≫ a = b ≫ φ.whiskerLeft γ` whose sides `γ` and `a'` are equivalences for the coefficients,
  the comparison is bijective along `a` exactly when it is bijective along `b`. With `γ` and `a'`
  the inclusions of dense subfunctors, a comparison may be checked on dense subfunctors.
* `CategoryTheory.Functor.precomp_injective_of_isExtComparisonBijective`: in any commutative square
  `a' ≫ a = b ≫ φ.whiskerLeft γ` whose comparisons along `a` and `b` are bijective, pull-back along
  `a'` is injective in degree `n` if pull-back along `γ` is.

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
along `a` exactly when it is bijective along `b`. -/
theorem isExtComparisonBijective_iff_of_isExtEquivFor (φ : C' ⥤ C) (β : φ ⋙ F ⟶ F')
    {a' : M' ⟶ N'} {a : N' ⟶ φ ⋙ N} {γ : M ⟶ N} {b : M' ⟶ φ ⋙ M}
    (h : a' ≫ a = b ≫ φ.whiskerLeft γ) (hγ : IsExtEquivFor.{t} F γ)
    (ha' : IsExtEquivFor.{t'} F' a') :
    IsExtComparisonBijective.{t, t'} φ β a ↔ IsExtComparisonBijective.{t, t'} φ β b := by
  rw [isExtComparisonBijective_iff, isExtComparisonBijective_iff]
  refine forall_congr' fun n ↦ ?_
  -- pulling back along `a'` after comparing along `a` is comparing along `b` after pulling back
  -- along `γ`
  have key : (Ext.mk₀ a').precomp F' (zero_add n) ∘ extComparison φ β a n =
      extComparison φ β b n ∘ (Ext.mk₀ γ).precomp F (zero_add n) :=
    funext fun x ↦ mk₀_comp_extComparison φ β h x
  rw [← (ha'.bijective n).of_comp_iff' (extComparison φ β a n), key,
    Function.Bijective.of_comp_iff _ (hγ.bijective n)]

/-- **Injectivity along bijective comparisons.** In a square `a' ≫ a = b ≫ φ.whiskerLeft γ` whose
comparisons along `a` and `b` are bijective, if pulling back along `γ` is injective in degree `n`,
so is pulling back along `a'`. -/
theorem precomp_injective_of_isExtComparisonBijective (φ : C' ⥤ C) (β : φ ⋙ F ⟶ F')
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
