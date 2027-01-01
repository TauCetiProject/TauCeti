/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.Rooted.Disk
import TauCeti.Combinatorics.CombinatorialMap.Enumeration

/-!
# The smallest counts of rooted triangulations of a polygon

`TauCeti.triangulationCount n p` times `(N - 1)!`, where `N` is the number of darts, is the number
of labelled planar triangulations of the `p`-gon on `Fin N`, because a rooted connected map has no
symmetry. For small `N` the labelled maps are counted by evaluation.

## Main statements

* `TauCeti.triangulationCount_zero_two`: the digon has one triangulation without inner vertices, the
  single edge.
* `TauCeti.triangulationCount_one_one`: the monogon has one triangulation with one inner vertex, the
  loop enclosing a pendant edge.
-/

open Equiv Finset

public section

namespace TauCeti

open CombinatorialMap

/-- The number of rooted triangulations of the `p`-gon on `Fin N`, times `(N - 1)!`, is the
cardinality of a decidable finset of permutation triples: those of the labelled planar
triangulations. -/
private theorem natCard_rootedDisk_mul_factorial {N : ℕ} (r : Fin N) (p : ℕ) :
    Nat.card (RootedClass (fun M ↦ M.IsPlanar ∧ M.IsSimpleBoundaryTriangulation r p) r) *
        (N - 1).factorial =
      #{t : PermutationTriple N | ((t.σ0 * t.σ1).cycleLenOf r = p ∧
        (∀ d, ¬ (t.σ0 * t.σ1).SameCycle d r → (t.σ0 * t.σ1).cycleLenOf d = 3) ∧
        ∀ d d', (t.σ0 * t.σ1).SameCycle d r → (t.σ0 * t.σ1).SameCycle d' r →
          t.σ0.SameCycle d d' → d = d') ∧
        IsPerfectMatching t.σ1 ∧ t.IsConnected ∧ t.computedEulerChar = 2} := by
  have h := natCard_rootedClass_mul (r := r)
    (P := fun M ↦ M.IsPlanar ∧ M.IsSimpleBoundaryTriangulation r p) (fun _ hM ↦ hM.1.isConnected)
    fun M τ hτ hM ↦ by
      rw [smul_eq_transport, isPlanar_transport_iff, isSimpleBoundaryTriangulation_transport_iff,
        τ.symm_apply_eq.2 hτ.symm]
      exact hM
  rw [Nat.card_fin] at h
  rw [h]
  refine natCard_isPlanar_and fun M _ ↦ ?_
  rw [isSimpleBoundaryTriangulation_iff_sameCycle, facePerm_def, toPermutationTriple_refl,
    PermutationTriple.ofTwo_σ0, PermutationTriple.ofTwo_σ1]

/-- The only triangulation of the digon without inner vertices is the single edge. -/
@[simp]
theorem triangulationCount_zero_two : triangulationCount 0 2 = 1 := by
  rw [triangulationCount_eq_natCard (n := 0) (p := 2) (by decide)]
  refine Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (2 - 1))
    ((natCard_rootedDisk_mul_factorial (N := 2) 0 2).trans ?_)
  decide +kernel

/-- The only triangulation of the monogon with one inner vertex is the loop enclosing a pendant
edge. -/
@[simp]
theorem triangulationCount_one_one : triangulationCount 1 1 = 1 := by
  rw [triangulationCount_eq_natCard (n := 1) (p := 1) (by decide)]
  refine Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (4 - 1))
    ((natCard_rootedDisk_mul_factorial (N := 4) 0 1).trans ?_)
  decide +kernel

end TauCeti
