/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.LinearAlgebra.RootSystem.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Points at which the roots are bounded by an integer

Let `P` be a root pairing with finitely many roots over a linearly ordered commutative ring, and let
`x` be a point of the coweight space. If every root is bounded below by an integer at `x`, then one
natural number bounds the absolute values of all roots at `x`, because the negative of a root is a
root. Over an archimedean ring the hypothesis holds at every point.

## Main results

* `RootPairing.exists_forall_abs_root'_le`: the common bound.
-/

public section

namespace RootPairing

variable {ι R M N : Type*} [Finite ι] [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {P : RootPairing ι R M N}

/-- If every root is bounded below by an integer at `x`, then one natural number bounds the absolute
values of all roots at `x`. -/
theorem exists_forall_abs_root'_le {x : N} (hx : ∀ j, ∃ n : ℤ, (n : R) < P.root' j x) :
    ∃ D : ℕ, ∀ j, |P.root' j x| ≤ D := by
  have := Fintype.ofFinite ι
  choose n hn using hx
  have hle (j : ι) : -(n j : R) ≤ (∑ i, (n i).natAbs : ℕ) := by
    have h1 := Finset.single_le_sum (f := fun i ↦ (n i).natAbs) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ j)
    have h2 : -n j ≤ ((∑ i, (n i).natAbs : ℕ) : ℤ) := by omega
    have h3 := Int.cast_le (R := R).mpr h2
    rwa [Int.cast_neg, Int.cast_natCast] at h3
  refine ⟨∑ i, (n i).natAbs, fun j ↦ abs_le.mpr ⟨by linarith [hn j, hle j], ?_⟩⟩
  have h := hn (P.reflectionPerm j j)
  rw [root', root_reflectionPerm, reflection_apply_self, map_neg, LinearMap.neg_apply] at h
  exact (lt_neg.mp h).le.trans (hle _)

end RootPairing
