/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Character.Spherical

/-!
# Character of the quotient action on invariants

For a finite normal subgroup whose order is invertible in the coefficient field, the character
of the quotient action on its invariant subspace is the average of the original character on
the corresponding coset. Thus that coset average is itself a character value.
-/

public section

namespace Representation

/-- The trace of `gN` on the `N`-invariants is the average of the character on `gN`. -/
theorem character_quotientToInvariants_mk {k G V : Type*} [Field k] [Group G]
    [AddCommGroup V] [Module k V] [Module.Finite k V] (ρ : Representation k G V)
    (N : Subgroup G) [N.Normal] [Fintype N] [Invertible (Fintype.card N : k)] (g : G) :
    (ρ.quotientToInvariants N).character (QuotientGroup.mk' N g) =
      ρ.sphericalFunction N g := by
  let σ : Representation k N V := ρ.comp N.subtype
  let f := ρ.quotientToInvariants N (QuotientGroup.mk' N g)
  rw [character, ← ρ.trace_compression_eq_sphericalFunction N g]
  congr 1
  apply LinearMap.ext
  intro v
  have hv : σ.invariants.subtype (f v) = ρ g (σ.invariants.subtype v) :=
    IntertwiningMap.isIntertwining _ _ (ρ.quotientToInvariants_lift N) g v
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← hv]
  exact (σ.isProj_averageMap.codRestrict_apply_cod (f v)).symm

end Representation
