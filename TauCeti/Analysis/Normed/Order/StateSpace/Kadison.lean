/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Ordered
public import TauCeti.Analysis.Normed.Order.StateSpace.Basic
import TauCeti.Topology.Algebra.Module.Spaces.WeakDual

/-!
# Kadison's representation of an order-unit space

Let `E` be a real order-unit space with unit `e`. Evaluation of a vector `a : E` at a state is a
continuous real function on the weak-star state space `S(E)`. The resulting map
`a ↦ â`, `â(φ) = φ(a)`, is Kadison's representation of `E`. When the given norm of `E` is the
order-unit norm of `e`, this map is a unital isometric order embedding of `E` into
`C(S(E), ℝ)`: `‖â‖ = ‖a‖`, `ê = 1`, and `a ≤ b` if and only if `â ≤ b̂`. Each function
`â` is affine on the convex set `S(E)`.

The image of the representation consists of continuous affine functions. Density of that image in
the continuous affine functions on `S(E)`, and the dual identification of a compact convex set with
the state space of its continuous affine functions, are not treated here.

## Main definitions

* `TauCeti.OrderUnit.stateEval e a`: the continuous function `φ ↦ φ(a)` on the state space of
  `(E, e)`.
* `TauCeti.OrderUnit.kadisonMap e`: Kadison's representation as a linear map
  `E →ₗ[ℝ] C(S(E), ℝ)`.
* `TauCeti.IsOrderUnitNorm.kadisonEmbedding`: the same map as a linear isometry, when the norm
  is the order-unit norm.

## Main results

* `TauCeti.OrderUnit.stateEval_affineCombination`: each evaluation `â` is affine on the state space.
* `TauCeti.IsOrderUnitNorm.norm_stateEval`: `‖â‖ = ‖a‖`.
* `TauCeti.IsOrderUnitNorm.kadisonMap_le_iff`: `a ≤ b` if and only if `â ≤ b̂`.
* `TauCeti.OrderUnit.kadisonMap_orderUnit`: `ê = 1`.

## References

* R. V. Kadison, *A representation theory for commutative topological algebra*, Mem. Amer.
  Math. Soc. 7 (1951).
* M. A. Rieffel, *Metrics on state spaces*, Doc. Math. 4 (1999), 559–600, §1.
-/

public section

noncomputable section

open WeakDual

namespace TauCeti

namespace OrderUnit

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [Preorder E] {e : E}

/-- Evaluation of a vector `a` at a state, as a continuous real function on the weak-star state
space of `(E, e)`. -/
def stateEval (e a : E) : C(stateSpace e, ℝ) where
  toFun φ := (φ : WeakDual ℝ E) a
  continuous_toFun := continuous_eval continuous_subtypeVal a

/-- Evaluation of `a` at a state `φ` is the value `φ(a)`. -/
@[simp]
theorem stateEval_apply (a : E) (φ : stateSpace e) : stateEval e a φ = (φ : WeakDual ℝ E) a :=
  (rfl)

/-- Evaluation of the zero vector is the zero function. -/
@[simp]
theorem stateEval_zero (e : E) : stateEval e (0 : E) = 0 :=
  ContinuousMap.ext fun φ => by simp [stateEval_apply]

/-- Evaluation is additive in the vector. -/
@[simp]
theorem stateEval_add (e a b : E) : stateEval e (a + b) = stateEval e a + stateEval e b :=
  ContinuousMap.ext fun φ => by simp [stateEval_apply]

/-- Evaluation is homogeneous in the vector. -/
@[simp]
theorem stateEval_smul (e : E) (r : ℝ) (a : E) : stateEval e (r • a) = r • stateEval e a :=
  ContinuousMap.ext fun φ => by simp [stateEval_apply]

/-- Evaluation of the negation of a vector is the negation of the evaluation. -/
@[simp]
theorem stateEval_neg (e a : E) : stateEval e (-a) = -stateEval e a :=
  ContinuousMap.ext fun φ => by simp [stateEval_apply]

/-- Evaluation of a difference of vectors is the difference of the evaluations. -/
@[simp]
theorem stateEval_sub (e a b : E) : stateEval e (a - b) = stateEval e a - stateEval e b :=
  ContinuousMap.ext fun φ => by simp [stateEval_apply]

/-- Evaluation of the distinguished element `e` is the constant function `1`. -/
@[simp]
theorem stateEval_orderUnit (e : E) : stateEval e e = 1 :=
  ContinuousMap.ext fun φ => by simp [stateEval_apply, apply_eq_one_of_mem_stateSpace φ.property]

/-- **Each evaluation is affine on the state space.** If a linear combination of two states is
again a state, then `â` sends that combination to the corresponding combination of values. -/
theorem stateEval_affineCombination {s t : ℝ} {φ ψ : stateSpace e}
    (h : s • (φ : WeakDual ℝ E) + t • (ψ : WeakDual ℝ E) ∈ stateSpace e) (a : E) :
    stateEval e a ⟨s • (φ : WeakDual ℝ E) + t • (ψ : WeakDual ℝ E), h⟩ =
      s * stateEval e a φ + t * stateEval e a ψ := by
  simp [add_apply, smul_apply, smul_eq_mul]

/-- Kadison's representation as a linear map into continuous functions on the state space. -/
def kadisonMap (e : E) : E →ₗ[ℝ] C(stateSpace e, ℝ) where
  toFun := stateEval e
  map_add' := stateEval_add e
  map_smul' := stateEval_smul e

/-- Kadison's linear map sends `a` to the evaluation function `â`. -/
@[simp]
theorem kadisonMap_apply (e a : E) : kadisonMap e a = stateEval e a :=
  (rfl)

/-- Kadison's linear map is unital: the distinguished element is sent to the constant function
`1`. -/
theorem kadisonMap_orderUnit (e : E) : kadisonMap e e = 1 :=
  stateEval_orderUnit e

end OrderUnit

namespace IsOrderUnitNorm

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [PartialOrder E]
  [IsOrderedAddMonoid E] {e : E}

/-- **Kadison's representation is an order embedding.** If the norm of `E` is the order-unit norm
of `e` (`IsOrderUnitNorm e`), then `a ≤ b` if and only if `â ≤ b̂` as continuous functions on the
state space. -/
theorem kadisonMap_le_iff (h : IsOrderUnitNorm e) {a b : E} :
    OrderUnit.kadisonMap e a ≤ OrderUnit.kadisonMap e b ↔ a ≤ b := by
  rw [ContinuousMap.le_def]
  simp only [OrderUnit.kadisonMap_apply, OrderUnit.stateEval_apply]
  constructor
  · intro H
    exact (le_iff_forall_mem_stateSpace h).2 fun φ hφ => H ⟨φ, hφ⟩
  · intro hab φ
    exact (le_iff_forall_mem_stateSpace h).1 hab φ φ.property

/-- If the norm of `E` is the order-unit norm of `e` (`IsOrderUnitNorm e`), a vector is nonnegative
if and only if its evaluation is a nonnegative continuous function on the state space. -/
theorem kadisonMap_nonneg_iff (h : IsOrderUnitNorm e) {a : E} :
    0 ≤ OrderUnit.kadisonMap e a ↔ 0 ≤ a := by
  simpa using kadisonMap_le_iff h (a := 0) (b := a)

/-- If the norm of `E` is the order-unit norm of `e` (`IsOrderUnitNorm e`), Kadison's
representation is injective. -/
theorem kadisonMap_injective (h : IsOrderUnitNorm e) :
    Function.Injective (OrderUnit.kadisonMap e) := fun a b hab =>
  (eq_iff_forall_mem_stateSpace h).2 fun φ hφ => by
    simpa [OrderUnit.kadisonMap_apply] using
      congrArg (fun f : C(OrderUnit.stateSpace e, ℝ) => f ⟨φ, hφ⟩) hab

section Compact

variable [CompactSpace (OrderUnit.stateSpace e)]

/-- **Kadison's norm formula on continuous evaluations.** The uniform norm of `â` on the state
space is the order-unit norm of `a`. The compactness instance is supplied by
`compactSpace_stateSpace`. -/
theorem norm_stateEval (h : IsOrderUnitNorm e) (a : E) :
    ‖OrderUnit.stateEval e a‖ = ‖a‖ := by
  have : Nonempty (OrderUnit.stateSpace e) :=
    let ⟨φ, hφ⟩ := stateSpace_nonempty h
    ⟨⟨φ, hφ⟩⟩
  refine le_antisymm ((ContinuousMap.norm_le _ (norm_nonneg a)).2 fun φ => ?_) ?_
  · exact (Real.norm_eq_abs _).trans_le (abs_apply_le_of_mem_stateSpace h φ.property a)
  · rw [norm_eq_iSup_states h]
    refine ciSup_le fun φ => ?_
    simpa [OrderUnit.stateEval_apply, Real.norm_eq_abs] using
      ContinuousMap.norm_coe_le_norm (OrderUnit.stateEval e a) φ

/-- **Kadison's representation as a linear isometry** into continuous functions on the state
space. The compactness instance is supplied by `compactSpace_stateSpace`. -/
def kadisonEmbedding (h : IsOrderUnitNorm e) :
    E →ₗᵢ[ℝ] C(OrderUnit.stateSpace e, ℝ) where
  toLinearMap := OrderUnit.kadisonMap e
  norm_map' := norm_stateEval h

/-- Kadison's linear isometry sends `a` to the evaluation function `â`. -/
@[simp]
theorem kadisonEmbedding_apply (h : IsOrderUnitNorm e) (a : E) :
    kadisonEmbedding h a = OrderUnit.stateEval e a :=
  (rfl)

/-- Kadison's linear isometry is unital. -/
theorem kadisonEmbedding_orderUnit (h : IsOrderUnitNorm e) :
    kadisonEmbedding h e = 1 :=
  OrderUnit.kadisonMap_orderUnit e

/-- **Kadison's representation is isometric** for the uniform norm on continuous functions, when
the norm of `E` is the order-unit norm of `e` (`IsOrderUnitNorm e`) and the state space is compact
(`CompactSpace (OrderUnit.stateSpace e)`). -/
theorem isometry_kadisonMap (h : IsOrderUnitNorm e) :
    Isometry (OrderUnit.kadisonMap e) :=
  (kadisonEmbedding h).isometry

end Compact

end IsOrderUnitNorm

end TauCeti
