/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Algebra.Vertex.Comparison.Fields
public import TauCeti.Algebra.Vertex.FormalDistribution
public import Mathlib.Algebra.Group.PowIterate

/-!
# Exponent indices and locality orders

The involution on both indices conjugates multiplication by the variable difference
to native `FormalDistribution.mulSub`. Consequently it preserves and reflects
locality at every fixed order, including for pointwise regular state-field families.

The exponent multiplication formula is adapted from `mulBySub` and `mulBySubPow`
in `VOA/Maintained/Foundations/Foundations/FormalSeries.lean` of maintained
Lean_VOA revision `72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1`.
We deeply thank Fedor K. Popov and Leonardo Rastelli for their foundational work.
Tau Ceti integration by Jin-Cheng Guu, aided by Muse Spark and Codex.
Original author and Apache-2.0 notices are retained.
-/

public section

namespace TauCeti.VertexCoefficientComparison

variable {M : Type*}

/-- Convert exponent indices to native normalized mode indices. -/
def reindex (c : FormalDistribution M) : FormalDistribution M :=
  fun m n => c (-m - 1) (-n - 1)

/-- Evaluate the full index dictionary at a pair of mode indices. -/
theorem reindex_apply (c : FormalDistribution M) (m n : ℤ) :
    reindex c m n = c (-m - 1) (-n - 1) := by
  simp only [reindex]

/-- The full index dictionary is its own inverse. -/
@[simp]
theorem reindex_reindex (c : FormalDistribution M) : reindex (reindex c) = c := by
  funext m n
  simp only [reindex_apply, neg_sub, sub_neg_eq_add, add_sub_cancel_left]

/-- No coefficients are lost under the index dictionary. -/
theorem reindex_injective : Function.Injective (reindex (M := M)) := by
  intro c d h
  have h' := congrArg reindex h
  simpa only [reindex_reindex] using h'

section Zero

variable [Zero M]

@[simp]
theorem reindex_zero : reindex (0 : FormalDistribution M) = 0 := by
  simp only [reindex]
  rfl

/-- Vanishing is preserved and reflected by the full index dictionary. -/
@[simp]
theorem reindex_eq_zero_iff (c : FormalDistribution M) :
    reindex c = 0 ↔ c = 0 := by
  constructor
  · intro h
    apply reindex_injective
    simpa only [reindex_zero] using h
  · rintro rfl
    rfl

end Zero

section Sub

variable [Sub M]

/-- Multiplication by the variable difference in exponent coefficients. -/
def exponentMulSub (c : FormalDistribution M) : FormalDistribution M :=
  fun m n => c (m - 1) n - c m (n - 1)

/-- Evaluate exponent multiplication by the variable difference. -/
theorem exponentMulSub_apply (c : FormalDistribution M) (m n : ℤ) :
    exponentMulSub c m n = c (m - 1) n - c m (n - 1) := by
  simp only [exponentMulSub]

end Sub

section AddCommGroup

variable [AddCommGroup M]

/-- Reindexing conjugates multiplication by the variable difference. -/
theorem reindex_exponentMulSub (c : FormalDistribution M) :
    reindex (exponentMulSub c) = FormalDistribution.mulSub (reindex c) := by
  funext m n
  simp only [reindex_apply, exponentMulSub_apply, FormalDistribution.mulSub_apply,
    neg_add, sub_eq_add_neg]

/-- The same conjugacy holds for every standard function iterate. -/
theorem reindex_exponentMulSub_iterate (N : ℕ) (c : FormalDistribution M) :
    reindex ((exponentMulSub^[N]) c) =
      (FormalDistribution.mulSub ^ N) (reindex c) := by
  have h : Function.Semiconj (reindex (M := M)) exponentMulSub
      FormalDistribution.mulSub := reindex_exponentMulSub
  simpa only [FunLike.coe_pow_eq_iterate] using h.iterate_right N c

end AddCommGroup

end TauCeti.VertexCoefficientComparison

namespace VertexOperator

open TauCeti TauCeti.VertexCoefficientComparison
open scoped VertexOperator

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The native field commutator expressed in exponent indices. -/
def exponentCommutator (A B : VertexOperator R M) :
    FormalDistribution (Module.End R M) := reindex (A.commutatorDistribution B)

/-- Evaluate the exponent-index field commutator. -/
theorem exponentCommutator_apply (A B : VertexOperator R M) (m n : ℤ) :
    A.exponentCommutator B m n =
      A[[-m - 1]] * B[[-n - 1]] - B[[-n - 1]] * A[[-m - 1]] := by
  rw [exponentCommutator, reindex_apply, commutatorDistribution_apply]

/-- Reindexing the exponent commutator recovers the native mode commutator. -/
@[simp]
theorem reindex_exponentCommutator (A B : VertexOperator R M) :
    reindex (A.exponentCommutator B) = A.commutatorDistribution B :=
  reindex_reindex _

/-- Exponent locality is equivalent to native locality at every fixed order. -/
@[simp]
theorem exponent_locality_iff (A B : VertexOperator R M) (N : ℕ) :
    (exponentMulSub^[N]) (A.exponentCommutator B) = 0 ↔ A.IsLocalOfOrder B N := by
  rw [← reindex_eq_zero_iff, reindex_exponentMulSub_iterate,
    reindex_exponentCommutator, isLocalOfOrder_iff_mulSub_pow_eq_zero]

end VertexOperator

namespace TauCeti.VertexCoefficientComparison

open scoped VertexOperator

section StateCommutator

variable {R V M : Type*} [CommSemiring R] [AddCommMonoid V] [AddCommGroup M]
  [Module R V] [Module R M]

/-- The exponent-index commutator of two states acting on the independent module. -/
def stateCommutator (Y : StateCoefficients R V M) (a b : V) :
    FormalDistribution (Module.End R M) :=
  fun m n => Y a m * Y b n - Y b n * Y a m

/-- Evaluate the state-field commutator without unfolding its definition. -/
theorem stateCommutator_apply (Y : StateCoefficients R V M) (a b : V) (m n : ℤ) :
    stateCommutator Y a b m n = Y a m * Y b n - Y b n * Y a m := by
  simp only [stateCommutator]

end StateCommutator

section StateLocality

variable {R V M : Type*} [CommRing R] [AddCommMonoid V] [AddCommGroup M]
  [Module R V] [Module R M]

/-- The constructed native fields have exactly the source exponent commutator. -/
theorem exponentCommutator_toNativeFields (Y : StateCoefficients R V M)
    (h : IsRegular Y) (a b : V) :
    (toNativeFields Y h a).exponentCommutator (toNativeFields Y h b) =
      stateCommutator Y a b := by
  funext m n
  simp only [VertexOperator.exponentCommutator_apply, stateCommutator_apply,
    ncoeff_toNativeFields, neg_sub, sub_neg_eq_add, add_sub_cancel_left]

/-- Source locality is equivalent to native locality at the same arbitrary order. -/
@[simp]
theorem state_locality_iff (Y : StateCoefficients R V M) (h : IsRegular Y)
    (a b : V) (N : ℕ) :
    (exponentMulSub^[N]) (stateCommutator Y a b) = 0 ↔
      (toNativeFields Y h a).IsLocalOfOrder (toNativeFields Y h b) N := by
  rw [← exponentCommutator_toNativeFields Y h a b, VertexOperator.exponent_locality_iff]

end StateLocality

end TauCeti.VertexCoefficientComparison
