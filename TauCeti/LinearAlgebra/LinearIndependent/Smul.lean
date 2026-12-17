/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Algebra.Regular.Pow
import Mathlib.Tactic.Ring

/-!
# Linear independence of a family from a rescaled family

If the rescaled family `w • v`, with `(w • v) i = w i • v i`, is linearly independent over a
commutative semiring, then so is `v` (`LinearIndependent.of_smul`). No hypothesis on the scalars
is needed: linear independence of `w • v` already makes every `w i` cancellable, and clearing the
denominators `∏ j ≠ i, w j` turns a relation among the `v i` into one among the `w i • v i`.

Mathlib has the converse directions, `LinearIndependent.smul_of_isRightRegular` and
`LinearIndependent.units_smul`, and the equivalence `LinearIndependent.units_smul_iff` for unit
scalars. Over `ℤ` the scalars of interest, such as positive integers, are not units, which is
what this file is for: a family whose positive integer multiples are linearly independent is
linearly independent.
-/

public section

variable {ι R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- A family is linearly independent if some rescaling `w • v` of it is. -/
theorem LinearIndependent.of_smul {v : ι → M} {w : ι → R} (h : LinearIndependent R (w • v)) :
    LinearIndependent R v := by
  classical
  rw [linearIndependent_iff'ₛ] at h ⊢
  intro s f g hfg i hi
  -- Each scalar `w j` is cancellable, since `a • (w j • v j) = b • (w j • v j)` forces `a = b`.
  have hw (j : ι) : IsRightRegular (w j) := fun a b hab =>
    h {j} (fun _ => a) (fun _ => b)
      (by simp only [Finset.sum_singleton, Pi.smul_apply', smul_smul]; exact congrArg (· • v j) hab)
      j (Finset.mem_singleton_self j)
  -- Multiply both sides by `∏ k ∈ s, w k` and distribute the factor `w j` back.
  have hscale (c : ι → R) : ∑ j ∈ s, (c j * ∏ k ∈ s.erase j, w k) • (w • v) j =
      (∏ k ∈ s, w k) • ∑ j ∈ s, c j • v j := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Pi.smul_apply', smul_smul, smul_smul, ← Finset.prod_erase_mul _ _ hj]
    congr 1
    ring
  have key := h s (fun j => f j * ∏ k ∈ s.erase j, w k) (fun j => g j * ∏ k ∈ s.erase j, w k)
    (by rw [hscale, hscale, hfg]) i hi
  exact IsRightRegular.prod (fun k _ => hw k) key
