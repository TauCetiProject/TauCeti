/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Algebra.Star.Subsemiring

/-!
# Star structures on subrings

A subring closed under the ambient involution inherits that involution. Restricting scalars to
such a subring preserves compatibility with the involution on a star module.
-/

public section

namespace Subring

variable {A : Type*} [NonAssocRing A]

/-- A subring closed under `star`, viewed as a star subsemiring. -/
abbrev toStarSubsemiring [Star A] (S : Subring A) (hS : ∀ a ∈ S, star a ∈ S) :
    StarSubsemiring A where
  toSubsemiring := S.toSubsemiring
  star_mem' := fun ha ↦ hS _ ha

/-- A star module remains a star module after restricting scalars to a star-closed subring. -/
theorem starModuleOfStarMem [StarRing A] (S : Subring A) (hS : ∀ a ∈ S, star a ∈ S)
    {M : Type*} [SMul A M] [Star M] [StarModule A M] :
    letI : StarRing S := (S.toStarSubsemiring hS).starRing
    StarModule S M := by
  let : StarRing S := (S.toStarSubsemiring hS).starRing
  exact ⟨fun r m ↦ by
    rw [Subring.smul_def, Subring.smul_def, StarMemClass.coe_star (S.toStarSubsemiring hS) r]
    exact star_smul (r : A) m⟩

end Subring
