/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FGModuleCat.AlmostSplit.Relative
public import TauCeti.CategoryTheory.Exact.YonedaExt.Abelian.FullSubcategory
import TauCeti.Algebra.Category.FGModuleCat.Projective

/-!
# Endpoints of relative almost split sequences

For an extension-closed and summand-closed full subcategory of finitely generated
modules over an Artin algebra, the obstruction to ending an almost split sequence
at an indecomposable is projectivity in the induced exact structure. This requires
only contravariant finiteness. The dual result uses covariant finiteness.

## References

* M. Auslander and S. O. Smalø, *Almost split sequences in subcategories*, Journal of
  Algebra 69 (1981), 426–454, Theorem 2.4 and its dual. Addendum, 71 (1981), 592–594.
-/

public section

namespace FGModuleCat

open CategoryTheory CategoryTheory.Abelian CategoryTheory.ObjectProperty TauCeti

universe r u v

variable (R : Type r) [CommRing R] [IsArtinianRing R] {A : Type u} [Ring A]
  [Algebra R A] [Module.Finite R A] [Small.{v} A] {P : ObjectProperty (FGModuleCat.{v} A)}
  [P.IsStableUnderRetracts] [P.IsClosedUnderExtensions]

include R

/-- In a contravariantly finite, extension-closed and summand-closed subcategory of finitely
generated modules over an Artin algebra, an indecomposable ends a relative almost split
sequence precisely when it is not projective in the induced exact structure. -/
theorem exists_isRelativeAlmostSplit_iff_not_isProjective
    (hP : P.IsContravariantlyFinite) {X : P.FullSubcategory} (hX : Indecomposable X.obj) :
    letI : IsArtinianRing A := IsArtinianRing.of_finite R A
    letI := ObjectProperty.nonempty_of_prop X.property
    let h := (ExactStructure.isExtensionClosed_abelian_iff P).mpr inferInstance
    letI := h.isClosedUnderIsomorphisms
    letI := h.isClosedUnderBinaryProducts
    (∃ (K M : P.FullSubcategory) (i : K ⟶ M) (p : M ⟶ X) (w : i ≫ p = 0),
      (ShortComplex.mk i p w).IsRelativeAlmostSplit) ↔
      ¬ ((ExactStructure.abelian _).fullSubcategory P h).isProjective X := by
  have : IsArtinianRing A := IsArtinianRing.of_finite R A
  have := ObjectProperty.nonempty_of_prop X.property
  have h := (ExactStructure.isExtensionClosed_abelian_iff P).mpr inferInstance
  have := h.isClosedUnderIsomorphisms
  have := h.isClosedUnderBinaryProducts
  constructor
  · rintro ⟨K, M, i, p, w, hs⟩
    exact hs.not_isInjective_and_not_isProjective.2
  · have : HasExt.{v} (FGModuleCat.{v} A) := hasExt_of_enoughProjectives _
    intro hn
    obtain ⟨Y, he⟩ := not_forall.mp
      (mt (ExactStructure.isProjective_fullSubcategory_iff.{_, _, v} h X).mpr hn)
    exact exists_isRelativeAlmostSplit_of_isContravariantlyFinite R hP hX (L := Y) he

/-- In a covariantly finite, extension-closed and summand-closed subcategory of finitely
generated modules over an Artin algebra, an indecomposable begins a relative almost split
sequence precisely when it is not injective in the induced exact structure. -/
theorem exists_isRelativeAlmostSplit_iff_not_isInjective
    (hP : P.IsCovariantlyFinite) {X : P.FullSubcategory} (hX : Indecomposable X.obj) :
    letI : IsArtinianRing A := IsArtinianRing.of_finite R A
    letI := ObjectProperty.nonempty_of_prop X.property
    let h := (ExactStructure.isExtensionClosed_abelian_iff P).mpr inferInstance
    letI := h.isClosedUnderIsomorphisms
    letI := h.isClosedUnderBinaryProducts
    (∃ (M K : P.FullSubcategory) (i : X ⟶ M) (p : M ⟶ K) (w : i ≫ p = 0),
      (ShortComplex.mk i p w).IsRelativeAlmostSplit) ↔
      ¬ ((ExactStructure.abelian _).fullSubcategory P h).isInjective X := by
  have : IsArtinianRing A := IsArtinianRing.of_finite R A
  have := ObjectProperty.nonempty_of_prop X.property
  have h := (ExactStructure.isExtensionClosed_abelian_iff P).mpr inferInstance
  have := h.isClosedUnderIsomorphisms
  have := h.isClosedUnderBinaryProducts
  constructor
  · rintro ⟨M, K, i, p, w, hs⟩
    exact hs.not_isInjective_and_not_isProjective.1
  · have : HasExt.{v} (FGModuleCat.{v} A) := hasExt_of_enoughProjectives _
    intro hn
    obtain ⟨Y, he⟩ := not_forall.mp
      (mt (ExactStructure.isInjective_fullSubcategory_iff.{_, _, v} h X).mpr hn)
    exact exists_isRelativeAlmostSplit_of_isCovariantlyFinite R hP hX (N := Y) he

end FGModuleCat
