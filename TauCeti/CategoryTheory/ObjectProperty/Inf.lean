/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.EpiMono
public import Mathlib.CategoryTheory.ObjectProperty.FiniteLimits

/-!
# Closure properties of the intersection of two object properties

If two properties `P` and `Q` of objects of a category are closed under subobjects, under
quotients, or under limits or colimits of some shape, so is their intersection `P ⊓ Q`. So for a
category of objects subject to several conditions, such as continuity of an action together with a
prescribed central character, each closure property can be checked one condition at a time.

Mathlib has the corresponding instances for isomorphisms and for zero objects, and
`TauCeti.CategoryTheory.ObjectProperty.Extensions` has the one for extensions.
-/

public section

namespace CategoryTheory.ObjectProperty

variable {C : Type*} [Category* C] {P Q : ObjectProperty C}

/-- The intersection of two properties closed under subobjects is closed under subobjects. -/
instance [P.IsClosedUnderSubobjects] [Q.IsClosedUnderSubobjects] :
    (P ⊓ Q).IsClosedUnderSubobjects where
  prop_of_mono f _ h := ⟨P.prop_of_mono f h.1, Q.prop_of_mono f h.2⟩

/-- The intersection of two properties closed under quotients is closed under quotients. -/
instance [P.IsClosedUnderQuotients] [Q.IsClosedUnderQuotients] :
    (P ⊓ Q).IsClosedUnderQuotients where
  prop_of_epi f _ h := ⟨P.prop_of_epi f h.1, Q.prop_of_epi f h.2⟩

/-- The intersection of two properties closed under limits of shape `J` is closed under limits of
shape `J`. -/
instance (J : Type*) [Category* J] [P.IsClosedUnderLimitsOfShape J]
    [Q.IsClosedUnderLimitsOfShape J] : (P ⊓ Q).IsClosedUnderLimitsOfShape J where
  limitsOfShape_le := by
    rintro X ⟨p⟩
    exact ⟨P.prop_of_isLimit p.isLimit fun j => (p.prop_diag_obj j).1,
      Q.prop_of_isLimit p.isLimit fun j => (p.prop_diag_obj j).2⟩

/-- The intersection of two properties closed under colimits of shape `J` is closed under
colimits of shape `J`. -/
instance (J : Type*) [Category* J] [P.IsClosedUnderColimitsOfShape J]
    [Q.IsClosedUnderColimitsOfShape J] : (P ⊓ Q).IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le := by
    rintro X ⟨p⟩
    exact ⟨P.prop_of_isColimit p.isColimit fun j => (p.prop_diag_obj j).1,
      Q.prop_of_isColimit p.isColimit fun j => (p.prop_diag_obj j).2⟩

/-- The intersection of two properties closed under finite limits is closed under finite
limits. -/
instance [P.IsClosedUnderFiniteLimits] [Q.IsClosedUnderFiniteLimits] :
    (P ⊓ Q).IsClosedUnderFiniteLimits where

/-- The intersection of two properties closed under finite colimits is closed under finite
colimits. -/
instance [P.IsClosedUnderFiniteColimits] [Q.IsClosedUnderFiniteColimits] :
    (P ⊓ Q).IsClosedUnderFiniteColimits where

end CategoryTheory.ObjectProperty
