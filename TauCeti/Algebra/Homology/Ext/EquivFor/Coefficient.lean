/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import Mathlib.CategoryTheory.Preadditive.Projective.Resolution
public import TauCeti.Algebra.Homology.Ext.EquivFor
public import TauCeti.CategoryTheory.Limits.Replete

import TauCeti.Algebra.Homology.Ext.CovariantSequence
import TauCeti.Algebra.Homology.Ext.Product
import TauCeti.CategoryTheory.Abelian.Replete

/-!
# Changing the coefficients of an Ext-equivalence

Let `α : X' ⟶ X` be a morphism in an abelian category. The coefficient objects `F` for which `α`
induces bijections `Extⁿ(X, F) ⟶ Extⁿ(X', F)` in all degrees (`CategoryTheory.IsExtEquivFor F α`)
have the following closure properties.

* Short exact sequences `0 ⟶ F₁ ⟶ F₂ ⟶ F₃ ⟶ 0`: if `α` is an equivalence for `F₃`, it is one for
  `F₂` if and only if it is one for `F₁`. In particular these coefficients are closed under
  extensions.
* Products, when `X` and `X'` have projective resolutions: `α` is an equivalence for a product if
  and only if it is one for every factor.
* Limits of towers `⋯ ⟶ F₂ ⟶ F₁ ⟶ F₀` of epimorphisms, when `X` and `X'` have projective
  resolutions and the category is replete, for instance when there are enough projectives: the
  limit is then the kernel of an epimorphism `∏ Fₙ ⟶ ∏ Fₙ`.

## Main results

* `CategoryTheory.isExtEquivFor_X₂_iff_X₁_of_shortExact` and
  `CategoryTheory.isClosedUnderExtensions_isExtEquivFor`: coefficients in a short exact sequence.
* `CategoryTheory.isExtEquivFor_iff_of_isLimit_fan`: products of coefficients.
* `CategoryTheory.isExtEquivFor_of_isLimit_tower`: limits of towers of coefficients.

## References

* C. A. Weibel, *An Introduction to Homological Algebra*, Section 3.5, for limits of towers as
  kernels of maps between products.
-/

public section

open CategoryTheory Limits Abelian Opposite

universe t

namespace CategoryTheory

variable {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜] [HasExt.{t} 𝒜] {X X' : 𝒜} {α : X' ⟶ X}

/-- **Coefficients in a short exact sequence.** If `α` is an equivalence for the quotient `S.X₃` of
a short exact sequence `0 ⟶ S.X₁ ⟶ S.X₂ ⟶ S.X₃ ⟶ 0`, then it is an equivalence for `S.X₂` if and
only if it is one for `S.X₁`. -/
theorem isExtEquivFor_X₂_iff_X₁_of_shortExact {S : ShortComplex 𝒜} (hS : S.ShortExact)
    (h₃ : IsExtEquivFor.{t} S.X₃ α) : IsExtEquivFor.{t} S.X₂ α ↔ IsExtEquivFor.{t} S.X₁ α := by
  rw [isExtEquivFor_iff, isExtEquivFor_iff]
  exact (hS.isHom_precomp_extCovariantLongExactSeq α).five_lemma h₃.bijective

/-- The coefficient objects for which `α` is an equivalence are closed under extensions. -/
instance isClosedUnderExtensions_isExtEquivFor :
    ObjectProperty.IsClosedUnderExtensions fun F : 𝒜 ↦ IsExtEquivFor.{t} F α where
  prop_X₂_of_shortExact hS h₁ h₃ := (isExtEquivFor_X₂_iff_X₁_of_shortExact hS h₃).2 h₁

variable [HasProjectiveResolution X] [HasProjectiveResolution X']

/-- **Products of coefficients.** A morphism between objects with projective resolutions is an
equivalence for a product if and only if it is an equivalence for every factor. -/
theorem isExtEquivFor_iff_of_isLimit_fan {J : Type*} {F : J → 𝒜} {c : Fan F} (hc : IsLimit c) :
    IsExtEquivFor.{t} c.pt α ↔ ∀ j, IsExtEquivFor.{t} (F j) α := by
  let φ (n : ℕ) (j : J) := (Ext.mk₀ α).precomp (F j) (zero_add n)
  have key (n : ℕ) : Function.Bijective ((Ext.mk₀ α).precomp c.pt (zero_add n)) ↔
      Function.Bijective (Pi.map fun j ↦ φ n j) := by
    have hsq : Ext.addEquivProduct X' hc n ∘ (Ext.mk₀ α).precomp c.pt (zero_add n) =
        Pi.map (fun j ↦ φ n j) ∘ Ext.addEquivProduct X hc n := by
      ext e j
      simp only [Function.comp_apply, Ext.addEquivProduct_apply, Pi.map_apply]
      exact Ext.comp_assoc _ _ _ (zero_add n) (add_zero n) (by lia)
    rw [← (Ext.addEquivProduct X' hc n).bijective.of_comp_iff', hsq,
      Function.Bijective.of_comp_iff _ (Ext.addEquivProduct X hc n).bijective]
  simp only [isExtEquivFor_iff, key]
  refine ⟨fun h j n ↦ ⟨Pi.map_injective.1 (h n).1 j, fun y ↦ ?_⟩, fun h n ↦ .piMap fun j ↦ h j n⟩
  classical
  obtain ⟨x, hx⟩ := (h n).2 (Function.update (fun i ↦ (0 : Ext.{t} X' (F i) n)) j y)
  exact ⟨x j, (congrFun hx j).trans (Function.update_self ..)⟩

/-- **Limits of towers of coefficients.** In a replete abelian category, let `c` be a limit cone
over a tower `⋯ ⟶ F 2 ⟶ F 1 ⟶ F 0` of epimorphisms whose terms have a product. A morphism between
objects with projective resolutions which is an equivalence for every `F n` is an equivalence for
the limit. -/
theorem isExtEquivFor_of_isLimit_tower [TauCeti.IsReplete 𝒜] {F : ℕᵒᵖ ⥤ 𝒜}
    [HasProduct fun n : ℕ ↦ F.obj (op n)] {c : Cone F} (hc : IsLimit c)
    (hF : ∀ n, Epi (F.map (homOfLE (Nat.le_succ n)).op))
    (h : ∀ n, IsExtEquivFor.{t} (F.obj (op n)) α) : IsExtEquivFor.{t} c.pt α := by
  have hprod : IsExtEquivFor.{t} (∏ᶜ fun n : ℕ ↦ F.obj (op n)) α :=
    (isExtEquivFor_iff_of_isLimit_fan (productIsProduct _)).2 h
  have hK := Functor.isLimitKernelForkOfIsLimit hc
  let S := ShortComplex.mk _ _ (F.lift_π_app_towerDifference c)
  have hS : S.ShortExact :=
    .mk' (S.exact_of_f_is_kernel hK) (mono_of_isLimit_fork hK) (F.epi_towerDifference hF)
  exact (isExtEquivFor_X₂_iff_X₁_of_shortExact hS hprod).1 hprod

end CategoryTheory
