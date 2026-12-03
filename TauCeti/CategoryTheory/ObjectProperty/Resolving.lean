/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import Mathlib.CategoryTheory.ObjectProperty.Retract
import TauCeti.Algebra.Homology.ShortComplex.Splitting
import TauCeti.CategoryTheory.ObjectProperty.Extensions
import TauCeti.CategoryTheory.Preadditive.Projective.Basic

/-!
# Auslander–Reiten resolving and coresolving subcategories

An object property is Auslander–Reiten resolving if it contains the projectives, is closed under
retracts and extensions, and contains the initial term of each short exact sequence whose other
two terms satisfy the property. In an abelian category the last condition is closure under kernels
of epimorphisms between its objects. Coresolving properties are defined by passing to the opposite
category, where the short exact sequence condition gives closure under cokernels of monomorphisms.
Both properties are closed under binary products in a category with a zero object and binary
biproducts.
The projective and injective objects are resolving and coresolving, respectively, in every
balanced preadditive category, including every abelian category.

## References

* M. Auslander and I. Reiten, *Applications of contravariantly finite subcategories*,
  Advances in Mathematics 86 (1991), 111–152, §3.
-/

public section

namespace CategoryTheory.ObjectProperty

open Limits Opposite ZeroObject

variable {C : Type*} [Category* C]

/-- The Auslander–Reiten resolving condition for an object property in a category with zero
morphisms. -/
class IsARResolving [z : HasZeroMorphisms C] (P : ObjectProperty C) : Prop extends
    P.IsStableUnderRetracts, P.IsClosedUnderExtensions where
  /-- All projective objects satisfy the property. -/
  contains_projectives [z] (X : C) [Projective X] : P X
  /-- In a short exact sequence, the property of the middle and final terms implies the
  property of the initial term. -/
  prop_X₁_of_shortExact {S : ShortComplex C} (hS : S.ShortExact)
      (h₂ : P S.X₂) (h₃ : P S.X₃) : P S.X₁

section

variable [HasZeroMorphisms C] {P : ObjectProperty C}

/-- The Auslander–Reiten coresolving condition is the resolving condition in the opposite
category. -/
abbrev IsARCoresolving (P : ObjectProperty C) : Prop := IsARResolving P.op

/-- A resolving property contains a zero object whenever the category has one. -/
instance IsARResolving.containsZero (P : ObjectProperty C) [HasZeroObject C] [P.IsARResolving] :
    P.ContainsZero where
  exists_zero := ⟨0, isZero_zero C, IsARResolving.contains_projectives (P := P) 0⟩

/-- The coresolving condition implies closure under retracts. -/
instance IsARCoresolving.isStableUnderRetracts (P : ObjectProperty C) [P.IsARCoresolving] :
    P.IsStableUnderRetracts where
  of_retract r h := P.op.prop_of_retract r.op h

/-- The coresolving condition implies closure under extensions. -/
instance IsARCoresolving.isClosedUnderExtensions (P : ObjectProperty C) [P.IsARCoresolving] :
    P.IsClosedUnderExtensions :=
  P.isClosedUnderExtensions_op_iff.mp inferInstance

/-- A coresolving property contains all injective objects. -/
theorem IsARCoresolving.contains_injectives [P.IsARCoresolving] (X : C) [Injective X] : P X :=
  IsARResolving.contains_projectives (P := P.op) (op X)

/-- In a short exact sequence, a coresolving property of the initial and middle terms holds for
the final term. -/
theorem IsARCoresolving.prop_X₃_of_shortExact [P.IsARCoresolving] {S : ShortComplex C}
    (hS : S.ShortExact) (h₁ : P S.X₁) (h₂ : P S.X₂) : P S.X₃ :=
  IsARResolving.prop_X₁_of_shortExact (P := P.op) hS.op h₂ h₁

/-- A coresolving property contains a zero object whenever the category has one. -/
instance IsARCoresolving.containsZero (P : ObjectProperty C) [HasZeroObject C] [P.IsARCoresolving] :
    P.ContainsZero where
  exists_zero := ⟨0, isZero_zero C, IsARCoresolving.contains_injectives (P := P) 0⟩

/-- A resolving property is closed under binary products when the category has a zero object and
binary biproducts. -/
instance IsARResolving.isClosedUnderBinaryProducts (P : ObjectProperty C) [HasZeroObject C]
    [HasBinaryBiproducts C] [P.IsARResolving] : P.IsClosedUnderBinaryProducts :=
  P.isClosedUnderBinaryProducts_of_isClosedUnderExtensions

/-- A coresolving property is closed under binary products when the category has a zero object
and binary biproducts. -/
instance IsARCoresolving.isClosedUnderBinaryProducts (P : ObjectProperty C) [HasZeroObject C]
    [HasBinaryBiproducts C] [P.IsARCoresolving] : P.IsClosedUnderBinaryProducts :=
  P.isClosedUnderBinaryProducts_of_isClosedUnderExtensions

/-- Construct a coresolving property using short exact sequences in the original category. -/
theorem IsARCoresolving.mk' (P : ObjectProperty C)
    [P.IsStableUnderRetracts] [P.IsClosedUnderExtensions]
    (contains_injectives : ∀ (X : C) [Injective X], P X)
    (prop_X₃_of_shortExact : ∀ {S : ShortComplex C}, S.ShortExact → P S.X₁ → P S.X₂ → P S.X₃) :
    P.IsARCoresolving where
  of_retract r h := P.prop_of_retract
    ⟨r.r.unop, r.i.unop, Quiver.Hom.op_inj (by simp)⟩ h
  toIsClosedUnderExtensions := inferInstance
  contains_projectives X := contains_injectives X.unop
  prop_X₁_of_shortExact hS h₂ h₃ := prop_X₃_of_shortExact hS.unop h₃ h₂

end

variable [Preadditive C] [Balanced C]

/-- The projective objects form a resolving subcategory in a balanced preadditive category.

Both hypotheses matter for extension closure. In the category of groups, the inclusion and
projection of `ℤ × ℤ` give a short exact sequence with free endpoints and nonprojective middle.
For balancedness, consider vector spaces with one subspace and filtration-preserving maps.
The identity on `k` gives a monic epimorphism `u : (k, 0) ⟶ (k, k)`. The short complex
`(k, 0) ⟶ (k, k) ⟶ 0` is exact because `u` is epic. Its endpoints are projective, whereas
projectivity of the middle term would give a filtration-preserving section of `u`. -/
instance isARResolving_isProjective : (isProjective C).IsARResolving where
  toIsStableUnderRetracts := isStableUnderRetracts_isProjective
  prop_X₂_of_shortExact {S} hS h₁ h₃ := by
    have : Projective S.X₁ := h₁
    have : Projective S.X₃ := h₃
    let s := hS.splittingOfProjective
    have : HasBinaryBiproduct S.X₁ S.X₃ := .mk ⟨_, s.isBilimitBinaryBicone⟩
    exact Projective.of_iso s.isoBinaryBiproduct.symm inferInstance
  contains_projectives _ := inferInstance
  prop_X₁_of_shortExact {S} hS h₂ h₃ := by
    have : Projective S.X₂ := h₂
    have : Projective S.X₃ := h₃
    let s := hS.splittingOfProjective
    have r : Retract S.X₁ S.X₂ := ⟨S.f, s.r, s.f_r⟩
    exact r.projective

/-- The injective objects form a coresolving subcategory in a balanced preadditive category. -/
instance isARCoresolving_isInjective : (isInjective C).IsARCoresolving := by
  unfold IsARCoresolving
  rw [isInjective_op]
  infer_instance

end CategoryTheory.ObjectProperty
