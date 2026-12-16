/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
Source work aided by Muse Spark and Codex.
-/
module

public import TauCeti.Algebra.Vertex.FormalDistribution

/-! Adapted from the maintained Lean_VOA source and its exact field/weak-module
comparison proofs. We deeply thank Fedor K. Popov and Leonardo Rastelli for their
foundational work. Tau Ceti integration by Jin-Cheng Guu, aided by Muse Spark
and Codex. Original author and Apache-2.0 notices are retained. -/

/-! The exponent-index/mode-index comparison for the maintained VOA locality
operator. This is one comparison in roadmap 0.2a, not the full VOA equivalence. -/

@[expose] public section

namespace TauCeti.VertexCoefficientComparison

variable {M : Type*}

/-- Convert exponent indices to the native normalized mode indices. -/
def reindex (c : FormalDistribution M) : FormalDistribution M :=
  fun m n => c (-m - 1) (-n - 1)

/-- The full index dictionary is its own inverse. -/
theorem reindex_reindex (c : FormalDistribution M) : reindex (reindex c) = c := by
  funext m n
  simp only [reindex, show -(-m - 1) - 1 = m by omega,
    show -(-n - 1) - 1 = n by omega]

/-- No coefficients are lost under the index dictionary. -/
theorem reindex_injective : Function.Injective (reindex (M := M)) := by
  intro c d h
  have h' := congrArg reindex h
  simpa only [reindex_reindex] using h'

variable [AddCommGroup M]

@[simp]
theorem reindex_zero : reindex (0 : FormalDistribution M) = 0 := rfl

/-- This is the coefficient formula of the maintained `mulBySub`. -/
def exponentMulSub (c : FormalDistribution M) : FormalDistribution M :=
  fun m n => c (m - 1) n - c m (n - 1)

/-- This recursion is the maintained `mulBySubPow` evaluated on a distribution. -/
def exponentMulSubPow : ℕ → FormalDistribution M → FormalDistribution M
  | 0, c => c
  | N + 1, c => exponentMulSub (exponentMulSubPow N c)

/-- The two multiplication operators are conjugate, with no sign or order change. -/
theorem reindex_mulSub (c : FormalDistribution M) :
    reindex (exponentMulSub c) = FormalDistribution.mulSub (reindex c) := by
  funext m n
  rw [FormalDistribution.mulSub_apply]
  change c (-m - 1 - 1) (-n - 1) - c (-m - 1) (-n - 1 - 1) =
    c (-(m + 1) - 1) (-n - 1) - c (-m - 1) (-(n + 1) - 1)
  simp only [show -(m + 1) - 1 = -m - 1 - 1 by omega,
    show -(n + 1) - 1 = -n - 1 - 1 by omega]

/-- Conjugacy holds for every locality order, including order zero. -/
theorem reindex_mulSubPow (N : ℕ) (c : FormalDistribution M) :
    reindex (exponentMulSubPow N c) =
      (FormalDistribution.mulSub ^ N) (reindex c) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [exponentMulSubPow, reindex_mulSub, ih,
      pow_succ', AddMonoid.End.coe_mul, Function.comp_apply]

/-- Vanishing is preserved and reflected by the full index dictionary. -/
theorem reindex_eq_zero_iff (c : FormalDistribution M) :
    reindex c = 0 ↔ c = 0 := by
  constructor
  · intro h
    apply reindex_injective
    simpa only [reindex_zero] using h
  · rintro rfl
    rfl

open scoped VertexOperator

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- The source exponent-indexed commutator for fields already on the native carrier. -/
def exponentCommutator (A B : VertexOperator R V) :
    FormalDistribution (Module.End R V) :=
  fun m n => A[[-m - 1]] * B[[-n - 1]] - B[[-n - 1]] * A[[-m - 1]]

theorem reindex_exponentCommutator (A B : VertexOperator R V) :
    reindex (exponentCommutator A B) = A.commutatorDistribution B := by
  funext m n
  rw [VertexOperator.commutatorDistribution_apply]
  change A[[-(-m - 1) - 1]] * B[[-(-n - 1) - 1]] -
    B[[-(-n - 1) - 1]] * A[[-(-m - 1) - 1]] =
    A[[m]] * B[[n]] - B[[n]] * A[[m]]
  simp only [show -(-m - 1) - 1 = m by omega, show -(-n - 1) - 1 = n by omega]

/-- Exact locality-order comparison for all fields, not a finite-mode check. -/
theorem exponent_locality_iff (A B : VertexOperator R V) (N : ℕ) :
    exponentMulSubPow N (exponentCommutator A B) = 0 ↔ A.IsLocalOfOrder B N := by
  rw [← reindex_eq_zero_iff, reindex_mulSubPow, reindex_exponentCommutator,
    VertexOperator.isLocalOfOrder_iff_mulSub_pow_eq_zero]

/-- The existential locality predicates agree, with the same order witnesses. -/
theorem exists_exponent_locality_iff (A B : VertexOperator R V) :
    (∃ N : ℕ, exponentMulSubPow N (exponentCommutator A B) = 0) ↔
      ∃ N : ℕ, A.IsLocalOfOrder B N := by
  simp only [exponent_locality_iff]

end TauCeti.VertexCoefficientComparison
