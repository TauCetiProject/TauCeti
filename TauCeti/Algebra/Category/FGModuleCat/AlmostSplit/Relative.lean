/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FGModuleCat.AlmostSplit.Approximation
public import TauCeti.CategoryTheory.AlmostSplit.Relative
public import TauCeti.Algebra.Category.FGModuleCat.Projective
public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
public import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import TauCeti.Algebra.Category.FGModuleCat.AlmostSplit.Sequence

/-!
# Auslander–Smalø almost split sequences in subcategories

Let `P` be an extension-closed and summand-closed full subcategory of finitely generated
modules over an Artin algebra. Contravariant finiteness suffices for almost split
sequences ending at indecomposables which are not Ext-projective. Covariant finiteness
suffices for the dual assertion. The endpoints are prescribed literally and the
nonvanishing test uses ambient degree-one Ext.

The approximation of the ambient middle term gives an internal almost split map.
After removing redundant summands, the nonzero extension class allows us to complete
the resulting minimal map to an almost split conflation.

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

/-- **Auslander–Smalø, ending version.** Every indecomposable which is not Ext-projective
in a contravariantly finite extension-closed, summand-closed subcategory ends an almost
split sequence there. -/
theorem exists_relativeAlmostSplit_ending (hP : P.IsContravariantlyFinite)
    {X : P.FullSubcategory} (hX : Indecomposable X.obj) {L : P.FullSubcategory} :
    letI : IsArtinianRing A := IsArtinianRing.of_finite R A
    letI : HasExt.{v} (FGModuleCat.{v} A) := hasExt_of_enoughProjectives _
    ¬ Subsingleton (Ext.{v} X.obj L.obj 1) →
      ∃ (K M : P.FullSubcategory) (i : K ⟶ M) (p : M ⟶ X) (w : i ≫ p = 0),
        (ShortComplex.mk i p w).IsRelativeAlmostSplit := by
  have : IsArtinianRing A := IsArtinianRing.of_finite R A
  let : HasExt.{v} (FGModuleCat.{v} A) := hasExt_of_enoughProjectives _
  intro he
  have hn : ¬ Projective X.obj := fun h ↦
    he ⟨fun a b ↦ (Ext.eq_zero_of_projective a).trans (Ext.eq_zero_of_projective b).symm⟩
  obtain ⟨_, E, _, g, _, hg⟩ := exists_isAlmostSplit R X.obj hX hn
  obtain ⟨Y, a, ha⟩ := isContravariantlyFinite_iff.mp hP E
  obtain ⟨M, s, _, hp, hm⟩ := exists_isRightAlmostSplit_isRightMinimal_of_rightApproximation
    (X := ⟨Y, ha.prop⟩) (Y := X) hg.isRightAlmostSplit_g ha (isFiniteLength_of_finite A Y.obj)
  obtain ⟨K, i, w, h⟩ := hp.exists_relativeAlmostSplit hm he
  exact ⟨K, M, i, _, w, h⟩

/-- **Auslander–Smalø, starting version.** Every indecomposable which is not Ext-injective
in a covariantly finite extension-closed, summand-closed subcategory starts an almost
split sequence there. -/
theorem exists_relativeAlmostSplit_starting (hP : P.IsCovariantlyFinite)
    {X : P.FullSubcategory} (hX : Indecomposable X.obj) {N : P.FullSubcategory} :
    letI : IsArtinianRing A := IsArtinianRing.of_finite R A
    letI : HasExt.{v} (FGModuleCat.{v} A) := hasExt_of_enoughProjectives _
    ¬ Subsingleton (Ext.{v} N.obj X.obj 1) →
      ∃ (M K : P.FullSubcategory) (i : X ⟶ M) (p : M ⟶ K) (w : i ≫ p = 0),
        (ShortComplex.mk i p w).IsRelativeAlmostSplit := by
  have : IsArtinianRing A := IsArtinianRing.of_finite R A
  let : HasExt.{v} (FGModuleCat.{v} A) := hasExt_of_enoughProjectives _
  intro he
  have hn : ¬ Injective X.obj := fun h ↦
    he ⟨fun a b ↦ (Ext.eq_zero_of_injective a).trans (Ext.eq_zero_of_injective b).symm⟩
  obtain ⟨E, _, g, _, _, hg⟩ := exists_isAlmostSplit_of_not_injective R X.obj hX hn
  obtain ⟨Y, a, ha⟩ := isCovariantlyFinite_iff.mp hP E
  obtain ⟨M, s, _, hi, hm⟩ := exists_isLeftAlmostSplit_isLeftMinimal_of_leftApproximation
    (X := X) (Y := ⟨Y, ha.prop⟩) hg.isLeftAlmostSplit_f ha (isFiniteLength_of_finite A Y.obj)
  obtain ⟨K, p, w, h⟩ := hi.exists_relativeAlmostSplit hm he
  exact ⟨M, K, _, p, w, h⟩

end FGModuleCat
