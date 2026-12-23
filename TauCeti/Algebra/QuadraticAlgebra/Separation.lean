/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform separation of finitely many points of a quadratic algebra

Over an ordered commutative ring `R`, a finite multiset in `QuadraticAlgebra R a b` has a uniform
positive lower bound for the sums `(z.re - w.re) ^ 2 + (z.im - w.im) ^ 2` over its distinct points
`z`, `w`. In `R[i] = QuadraticAlgebra R (-1) 0` this sum is the squared distance.

## Main results

* `TauCeti.exists_pos_forall_ne_le_sub_sq_add_sub_sq`: the uniform lower bound.

The proof is adapted from B. Braams, `lean-POLY`, <https://github.com/bjbraams/lean-POLY>, file
`POLY/RealRoots/Isolation.lean`.
-/

public section

namespace TauCeti

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {a b : R}

/-- **Uniform separation.** The distinct points of a finite multiset in `QuadraticAlgebra R a b`
are uniformly separated: some `ε > 0` is at most the sum of the squared coordinate differences of
any two distinct points. For `R[i]` this sum is the squared distance. -/
theorem exists_pos_forall_ne_le_sub_sq_add_sub_sq (s : Multiset (QuadraticAlgebra R a b)) :
    ∃ ε > 0, ∀ z ∈ s, ∀ w ∈ s, z ≠ w → ε ≤ (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 := by
  classical
  set d : QuadraticAlgebra R a b × QuadraticAlgebra R a b → R :=
    fun p ↦ (p.1.re - p.2.re) ^ 2 + (p.1.im - p.2.im) ^ 2
  set P := (s.toFinset ×ˢ s.toFinset).filter fun p ↦ p.1 ≠ p.2
  have hP (z w) (hz : z ∈ s) (hw : w ∈ s) (hzw : z ≠ w) : (z, w) ∈ P := by
    simp [P, hz, hw, hzw]
  rcases P.eq_empty_or_nonempty with hPe | hPn
  · exact ⟨1, one_pos, fun z hz w hw hzw ↦ absurd (hP z w hz hw hzw) (by simp [hPe])⟩
  refine ⟨P.inf' hPn d, ?_, fun z hz w hw hzw ↦ Finset.inf'_le d (hP z w hz hw hzw)⟩
  obtain ⟨p, hp, hpe⟩ := Finset.exists_mem_eq_inf' hPn d
  rw [hpe]
  have hne := (Finset.mem_filter.1 hp).2
  refine lt_of_le_of_ne (by positivity) fun h ↦ hne (QuadraticAlgebra.ext ?_ ?_)
  · nlinarith [sq_nonneg (p.1.re - p.2.re), sq_nonneg (p.1.im - p.2.im)]
  · nlinarith [sq_nonneg (p.1.re - p.2.re), sq_nonneg (p.1.im - p.2.im)]

end TauCeti
