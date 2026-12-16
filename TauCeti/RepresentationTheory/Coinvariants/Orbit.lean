/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.RepresentationTheory.Coinvariants
public import Mathlib.RepresentationTheory.Subrepresentation

/-!
# Finite orbit sums and coinvariants

The sum of a finite orbit is invariant. In a subrepresentation without nonzero fixed
vectors this sum vanishes, so the orbit size kills the common coinvariant class.
-/

public section

namespace Representation

variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
  (ρ : Representation k G V)

/-- The sum of the distinct translates of a vector with finite orbit is invariant. -/
theorem sum_range_apply_mem_invariants (x : V)
    (h : (Set.range fun g ↦ ρ g x).Finite) :
    ∑ y ∈ h.toFinset, y ∈ ρ.invariants := by
  have stable (g : G) : Set.MapsTo (ρ g) ↑h.toFinset ↑h.toFinset := by
    simp only [Set.Finite.coe_toFinset]
    rintro _ ⟨a, rfl⟩
    exact ⟨g * a, by simp⟩
  rw [mem_invariants]
  intro g
  rw [map_sum]
  exact Finset.sum_nbij' (ρ g) (ρ g⁻¹) (stable g) (stable g⁻¹)
    (fun y _ ↦ ρ.inv_self_apply g y) (fun y _ ↦ ρ.self_inv_apply g y) fun _ _ ↦ rfl

/-- In a subrepresentation without fixed vectors, the size of the orbit of `x` kills its
class in the ambient coinvariants. For an infinite orbit the cardinal here is zero. -/
theorem ncard_smul_mk_eq_zero_of_disjoint {U : Subrepresentation ρ}
    (hU : Disjoint U.toSubmodule ρ.invariants) {x : V} (hx : x ∈ U.toSubmodule) :
    (Set.range fun g ↦ ρ g x).ncard • Coinvariants.mk ρ x = 0 := by
  rcases (Set.range fun g ↦ ρ g x).finite_or_infinite with h | h
  · have hsum : ∑ y ∈ h.toFinset, y = 0 := by
      refine Submodule.disjoint_def.mp hU _ (Submodule.sum_mem _ ?_)
        (ρ.sum_range_apply_mem_invariants x h)
      intro y hy
      obtain ⟨g, rfl⟩ := h.mem_toFinset.mp hy
      exact U.apply_mem_toSubmodule g hx
    rw [Set.ncard_eq_toFinset_card _ h, ← Finset.sum_const, ← map_zero (Coinvariants.mk ρ),
      ← hsum, map_sum]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    obtain ⟨g, rfl⟩ := h.mem_toFinset.mp hy
    exact (Coinvariants.mk_self_apply ρ g x).symm
  · rw [h.ncard, zero_smul]

end Representation
