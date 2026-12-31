/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.DieudonneDeterminant

/-!
# Normal subgroups of `GLₙ` containing the diagonal matrices or a root subgroup

Over a division ring with more than two elements, the diagonal matrices are contained in no proper
normal subgroup of `GLₙ`. The commutators of the diagonal matrices with the elementary matrices give
all the elementary matrices, and these generate `GLₙ` together with the diagonal matrices.

Over any ring, a normal subgroup of `GLₙ` that contains one of the root subgroups `{1 + a Eᵢⱼ}`
contains all of them, since the permutation matrices conjugate them to each other.

## Main results

* `TauCeti.elementarySubgroup_le_of_normal_of_diagonal_mem`: over any ring with a unit `a` such
  that `a - 1` is a unit, a normal subgroup containing the diagonal matrices contains the
  elementary matrices.
* `TauCeti.eq_top_of_normal_of_diagonal_mem`: over a division ring with more than two
  elements, a normal subgroup of `GLₙ` containing the diagonal matrices is all of `GLₙ`.
* `TauCeti.elementarySubgroup_le_of_normal_of_transvectionUnit_mem`: over any ring, a normal
  subgroup containing one root subgroup contains the elementary matrices.

## References

* C. A. Weibel, *The K-book*, Chapter III, §1.
-/

public section

open Matrix

open scoped commutatorElement

namespace TauCeti

variable {n : Type*} [DecidableEq n] [Fintype n]

/-- Over a ring with a unit `a` such that `a - 1` is a unit, a normal subgroup of `GLₙ` containing
the diagonal matrices contains the elementary subgroup. -/
theorem elementarySubgroup_le_of_normal_of_diagonal_mem {A : Type*} [Ring A]
    {N : Subgroup (GL n A)} [N.Normal] (a : Aˣ) (ha : IsUnit ((a : A) - 1))
    (hN : ∀ t : n → Aˣ, GeneralLinearGroup.diagonal t ∈ N) : elementarySubgroup n A ≤ N := by
  obtain ⟨u, hu⟩ := ha
  refine elementarySubgroup_le_iff.2 fun i j hij c ↦ ?_
  rw [transvectionUnit_eq_commutatorElement_diagGL_mulSingle hij hu, commutatorElement_def,
    mul_assoc, mul_assoc, ← mul_assoc (transvectionUnit _ _)]
  exact mul_mem (hN _) (‹N.Normal›.conj_mem _ (inv_mem (hN _)) _)

/-- **Over a division ring with more than two elements, no proper normal subgroup of `GLₙ` contains
the diagonal matrices.** The hypothesis on the division ring is the existence of a unit `a ≠ 1`. -/
theorem eq_top_of_normal_of_diagonal_mem {D : Type*} [DivisionRing D] {N : Subgroup (GL n D)}
    [N.Normal] (a : Dˣ) (ha : a ≠ 1) (hN : ∀ t : n → Dˣ, GeneralLinearGroup.diagonal t ∈ N) :
    N = ⊤ := by
  have hE := elementarySubgroup_le_of_normal_of_diagonal_mem (N := N) a
    (sub_ne_zero.2 fun h ↦ ha (Units.ext h)).isUnit hN
  refine eq_top_iff.2 fun g _ ↦ ?_
  cases isEmpty_or_nonempty n with
  | inl _ => exact Subsingleton.elim 1 g ▸ one_mem N
  | inr h =>
    obtain ⟨e, he, d, rfl⟩ := exists_mem_elementarySubgroup_eq_mul_diagGL_mulSingle h.some g
    exact mul_mem (hE he) (hN _)

/-- A normal subgroup of `GLₙ` over a ring that contains the elementary matrices `1 + a Eᵢⱼ` for one
pair of indices `i ≠ j` contains the elementary subgroup. The permutation matrices permute the pairs
of distinct indices transitively. -/
theorem elementarySubgroup_le_of_normal_of_transvectionUnit_mem {A : Type*} [Ring A]
    {N : Subgroup (GL n A)} [N.Normal] {i j : n} (hij : i ≠ j)
    (hN : ∀ a : A, transvectionUnit hij a ∈ N) : elementarySubgroup n A ≤ N := by
  refine elementarySubgroup_le_iff.2 fun k l hkl a ↦ ?_
  obtain ⟨σ, hi, hj⟩ := MulAction.is_two_pretransitive_iff.1
    (Equiv.Perm.isMultiplyPretransitive n 2) hkl hij
  obtain rfl : σ.symm i = k := by simp [← hi]
  obtain rfl : σ.symm j = l := by simp [← hj]
  rw [← permutationGL_inv_mul_transvectionUnit_mul_permutationGL σ hij]
  simpa using ‹N.Normal›.conj_mem _ (hN a) (permutationGL σ)⁻¹

end TauCeti
