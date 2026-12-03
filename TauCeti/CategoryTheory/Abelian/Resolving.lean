/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import Mathlib.CategoryTheory.ObjectProperty.Retract
import TauCeti.Algebra.Homology.ShortComplex.Splitting
import TauCeti.CategoryTheory.Preadditive.Projective.Basic

/-!
# Auslander–Reiten resolving and coresolving subcategories

An object property is Auslander–Reiten resolving if it contains the projectives, is closed under
retracts and extensions, and contains the initial term of each short exact sequence whose other
two terms satisfy the property. In an abelian category the last condition is closure under kernels
of epimorphisms between its objects. Coresolving properties are defined by passing to the opposite
category, where the short exact sequence condition gives closure under cokernels of monomorphisms.
The projective and injective objects are resolving and coresolving, respectively, in every
balanced preadditive category, including every abelian category.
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
  kernels {S : ShortComplex C} (hS : S.ShortExact) (h₂ : P S.X₂) (h₃ : P S.X₃) : P S.X₁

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
theorem IsARCoresolving.cokernels [P.IsARCoresolving] {S : ShortComplex C}
    (hS : S.ShortExact) (h₁ : P S.X₁) (h₂ : P S.X₂) : P S.X₃ :=
  IsARResolving.kernels (P := P.op) hS.op h₂ h₁

/-- A coresolving property contains a zero object whenever the category has one. -/
instance IsARCoresolving.containsZero (P : ObjectProperty C) [HasZeroObject C] [P.IsARCoresolving] :
    P.ContainsZero where
  exists_zero := ⟨0, isZero_zero C, IsARCoresolving.contains_injectives (P := P) 0⟩

/-- Construct a coresolving property using short exact sequences in the original category. -/
theorem IsARCoresolving.mk' (P : ObjectProperty C)
    [P.IsStableUnderRetracts] [P.IsClosedUnderExtensions]
    (contains_injectives : ∀ (X : C) [Injective X], P X)
    (cokernels : ∀ {S : ShortComplex C}, S.ShortExact → P S.X₁ → P S.X₂ → P S.X₃) :
    P.IsARCoresolving where
  of_retract r h := P.prop_of_retract
    ⟨r.r.unop, r.i.unop, Quiver.Hom.op_inj (by simp)⟩ h
  toIsClosedUnderExtensions := inferInstance
  contains_projectives X := contains_injectives X.unop
  kernels hS h₂ h₃ := cokernels hS.unop h₃ h₂

end

variable [Preadditive C] [Balanced C]

/-- The projective objects form a resolving subcategory in a balanced preadditive category. -/
instance isARResolving_isProjective : (isProjective C).IsARResolving where
  toIsStableUnderRetracts := isStableUnderRetracts_isProjective
  prop_X₂_of_shortExact {S} hS h₁ h₃ := by
    have : Projective S.X₁ := h₁
    have : Projective S.X₃ := h₃
    let s := hS.splittingOfProjective
    have : HasBinaryBiproduct S.X₁ S.X₃ := .mk ⟨_, s.isBilimitBinaryBicone⟩
    exact Projective.of_iso s.isoBinaryBiproduct.symm inferInstance
  contains_projectives _ := inferInstance
  kernels {S} hS h₂ h₃ := by
    have : Projective S.X₂ := h₂
    have : Projective S.X₃ := h₃
    let s := hS.splittingOfProjective
    exact (show Retract S.X₁ S.X₂ from ⟨S.f, s.r, s.f_r⟩).projective

/-- The injective objects form a coresolving subcategory in a balanced preadditive category. -/
instance isARCoresolving_isInjective : (isInjective C).IsARCoresolving := by
  change ((isInjective C).op).IsARResolving
  have h : (isInjective C).op = isProjective Cᵒᵖ := by
    funext X
    exact propext (Injective.injective_iff_projective_op (J := X.unop))
  rw [h]
  infer_instance

end CategoryTheory.ObjectProperty
