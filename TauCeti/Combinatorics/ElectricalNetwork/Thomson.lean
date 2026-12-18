/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.Capacity
public import TauCeti.Combinatorics.ElectricalNetwork.Flow
import TauCeti.Algebra.BigOperators.Finset.OffDiagonal
import TauCeti.Algebra.BigOperators.Ring.Finset

/-!
# Thomson's principle between sets of vertices

A unit flow between two disjoint sets has total divergence one on the source set and minus
one on the sink set. The distribution of current among the terminals is free. This lets us
estimate the capacity from below by sending a trial flow between the sets.

For a unit flow `θ` and a potential `f` equal to one on the source and zero on the sink,
subtracting the current driven by `t • f` changes the flow energy by `t² D(f) - 2t`.
In particular a unit flow forces the equilibrium potential to have positive energy, even on
a disconnected network. Conversely, for positive capacity the equilibrium potential divided
by the capacity drives a unit flow. Subtracting this flow lowers the energy by exactly the
reciprocal capacity, which gives the minimum and characterizes equality.

* `TauCeti.ElectricalNetwork.isUnitFlowBetween_singleton` identifies the admissible flows
  for singleton sets with `TauCeti.ElectricalNetwork.IsUnitFlow`.
* `TauCeti.ElectricalNetwork.capacity_pos_iff_exists_isUnitFlowBetween` characterizes
  existence of a unit flow.
* `TauCeti.ElectricalNetwork.isLeast_flowEnergy_capacity` and
  `TauCeti.ElectricalNetwork.flowEnergy_eq_one_div_capacity_iff` give Thomson's principle
  and uniqueness of the minimizing current.

## References

* C. Landim, *Metastable Markov chains*, Probab. Surveys 16 (2019), 143–227, §14,
  Theorem 14.3, reversible case. We use the vertex weights without normalizing their sum.
* The two-terminal case is `TauCeti.ElectricalNetwork.isLeast_flowEnergy`. For a formulation
  over the rationals see also `PNP.BEGKPotentialCapacityAndHittingCore.thomson_variational_duality`
  in joshlf/pnp.
-/

public section

open Finset

namespace TauCeti.ElectricalNetwork

variable {V : Type*} [Fintype V] (N : ElectricalNetwork V)

/-- A unit flow from `A` to `B` obeys Kirchhoff's node law off the terminals and sends a total
of one unit out of `A`. Only the total divergence on `A` is prescribed. -/
structure IsUnitFlowBetween (A B : Finset V) (θ : V → V → ℝ) : Prop where
  /-- Reversing an ordered pair reverses the flow. -/
  antisymm : ∀ x y, θ x y = -θ y x
  /-- Pairs of zero conductance carry no flow. -/
  support : ∀ x y, N.cond x y = 0 → θ x y = 0
  /-- No current is created or lost away from the terminals. -/
  node : ∀ x, x ∉ A → x ∉ B → ∑ y, θ x y = 0
  /-- One unit of current leaves the source set. -/
  strength : ∑ x ∈ A, ∑ y, θ x y = 1

variable {N} {A B : Finset V} {θ : V → V → ℝ}

/-- Unit flows between singletons are exactly the usual two-terminal unit flows. -/
@[simp]
theorem isUnitFlowBetween_singleton {a z : V} :
    N.IsUnitFlowBetween {a} {z} θ ↔ N.IsUnitFlow a z θ := by
  constructor
  · intro h
    refine ⟨h.antisymm, h.support, fun x hx => ?_, by simpa using h.strength⟩
    exact h.node x (by simp_all) (by simp_all)
  · intro h
    refine ⟨h.antisymm, h.support, fun x hx hz => ?_, by simpa using h.strength⟩
    exact h.node x (by simp_all)

namespace IsUnitFlowBetween

/-- For disjoint terminals the total divergence over the sink set is minus one. -/
theorem sum_eq_neg_one (hθ : N.IsUnitFlowBetween A B θ) (hAB : Disjoint A B) :
    ∑ x ∈ B, ∑ y, θ x y = -1 := by
  classical
  have htotal := univ.sum_sum_eq_zero_of_diag
    (fun x _ => CharZero.eq_neg_self_iff.mp (hθ.antisymm x x))
    (fun x _ y _ _ => by rw [hθ.antisymm x y, neg_add_cancel])
  rw [← sum_subset (subset_univ (A ∪ B)) fun x _ hx => ?_, sum_union hAB, hθ.strength] at htotal
  · exact eq_neg_of_add_eq_zero_right htotal
  · rw [mem_union, not_or] at hx
    exact hθ.node x hx.1 hx.2

/-- Negating a unit flow between disjoint sets exchanges source and sink. -/
theorem neg (hθ : N.IsUnitFlowBetween A B θ) (hAB : Disjoint A B) :
    N.IsUnitFlowBetween B A (-θ) where
  antisymm x y := by simp [hθ.antisymm x y]
  support x y hc := by simp [hθ.support x y hc]
  node x hx hy := by simp [sum_neg_distrib, hθ.node x hy hx]
  strength := by simp [sum_neg_distrib, hθ.sum_eq_neg_one hAB]

/-- Pairing a unit flow with the differences of a potential with boundary values one and
zero gives twice the unit drop, since both orientations of each edge occur. -/
theorem sum_mul_sub (hθ : N.IsUnitFlowBetween A B θ) {f : V → ℝ}
    (hA : ∀ x ∈ A, f x = 1) (hB : ∀ x ∈ B, f x = 0) :
    ∑ x, ∑ y, θ x y * (f x - f y) = 2 := by
  have hdiv : ∑ x, f x * ∑ y, θ x y = 1 := by
    rw [← sum_subset (subset_univ A) fun x _ hx => ?_]
    · exact (sum_congr rfl fun x hx => by rw [hA x hx, one_mul]).trans hθ.strength
    · by_cases hxB : x ∈ B
      · rw [hB x hxB, zero_mul]
      · rw [hθ.node x hx hxB, mul_zero]
  have hswap := univ.sum_sum_mul_eq_neg_sum_mul_sum_of_antisymm
    (fun x _ y _ => hθ.antisymm x y) f
  simp only [mul_sub, sum_sub_distrib, hswap, ← sum_mul]
  norm_num [mul_comm (∑ y, θ _ y), hdiv]

/-- The energy of the difference between a unit flow and the current driven by a potential
with boundary values one and zero, scaled by `t`. -/
theorem flowEnergy_sub (hθ : N.IsUnitFlowBetween A B θ) {f : V → ℝ}
    (hA : ∀ x ∈ A, f x = 1) (hB : ∀ x ∈ B, f x = 0) (t : ℝ) :
    N.flowEnergy (θ - fun x y => t * (N.cond x y * (f x - f y))) =
      N.flowEnergy θ + t ^ 2 * N.dirichletEnergy f - 2 * t := by
  have hedge (x y : V) :
      (θ x y - t * (N.cond x y * (f x - f y))) ^ 2 / N.cond x y =
        θ x y ^ 2 / N.cond x y + t ^ 2 * (N.cond x y * (f x - f y) ^ 2) -
          2 * t * (θ x y * (f x - f y)) := by
    by_cases hc : N.cond x y = 0
    · simp [hc, hθ.support x y hc]
    · field_simp
      ring
  simp only [flowEnergy_def, dirichletEnergy_def, Pi.sub_apply, hedge, sum_sub_distrib,
    sum_add_distrib, ← mul_sum, hθ.sum_mul_sub hA hB]
  ring

end IsUnitFlowBetween

variable [MeasurableSpace V] [MeasurableSingletonClass V]

/-- The current driven by the equilibrium potential divided by the capacity. It is zero when
the capacity vanishes. -/
noncomputable def currentBetween (N : ElectricalNetwork V) (A B : Finset V) (x y : V) : ℝ :=
  N.cond x y * (N.hitBefore A B x - N.hitBefore A B y) / N.capacity A B

/-- Ohm's law for the normalized equilibrium potential. -/
theorem currentBetween_apply (N : ElectricalNetwork V) (A B : Finset V) (x y : V) :
    N.currentBetween A B x y =
      N.cond x y * (N.hitBefore A B x - N.hitBefore A B y) / N.capacity A B := (rfl)

/-- Zero capacity gives the zero current. -/
theorem currentBetween_eq_zero_of_capacity_eq_zero (hc : N.capacity A B = 0) :
    N.currentBetween A B = 0 := by
  ext x y
  simp [currentBetween_apply, hc]

/-- Coincident terminal sets drive no current. -/
@[simp]
theorem currentBetween_self (A : Finset V) : N.currentBetween A A = 0 := by
  ext x y
  simp [currentBetween_apply, hitBefore_def]

/-- No current leaves an empty source set. -/
@[simp]
theorem currentBetween_empty_left (B : Finset V) : N.currentBetween ∅ B = 0 :=
  currentBetween_eq_zero_of_capacity_eq_zero (capacity_empty_left _)

/-- No current enters an empty sink set. -/
@[simp]
theorem currentBetween_empty_right (A : Finset V) : N.currentBetween A ∅ = 0 :=
  currentBetween_eq_zero_of_capacity_eq_zero (capacity_empty_right _)

/-- For disjoint sets of positive capacity, the normalized equilibrium potential drives a
unit flow. -/
theorem isUnitFlowBetween_currentBetween (hAB : Disjoint A B) (hc : 0 < N.capacity A B) :
    N.IsUnitFlowBetween A B (N.currentBetween A B) where
  antisymm x y := by rw [currentBetween_apply, currentBetween_apply, N.symm y x]; ring
  support x y h := by simp [currentBetween_apply, h]
  node x hx hy := by
    classical
    simp only [currentBetween_apply, ← sum_div, ← laplacian_mulVec_apply]
    rw [(harmonicAt_iff_laplacian_mulVec_apply_eq_zero N).1
      (harmonicAt_hitBefore (mem_coe.not.2 hx) (mem_coe.not.2 hy)), zero_div]
  strength := by
    simp only [currentBetween_apply, ← sum_div]
    refine (congrArg (· / N.capacity A B) ?_).trans (div_self hc.ne')
    rw [capacity_def]
    exact sum_congr rfl fun x hx => sum_cond_mul_sub_hitBefore (disjoint_coe.2 hAB) hx

/-- The energy identity specialized to the equilibrium potential, before choosing the scale. -/
private theorem IsUnitFlowBetween.flowEnergy_sub_hitBefore (hθ : N.IsUnitFlowBetween A B θ)
    (hAB : Disjoint A B) (t : ℝ) :
    N.flowEnergy (θ - fun x y => t * (N.cond x y * (N.hitBefore A B x - N.hitBefore A B y))) =
      N.flowEnergy θ + t ^ 2 * N.capacity A B - 2 * t := by
  rw [capacity_eq_dirichletEnergy hAB]
  exact hθ.flowEnergy_sub (fun _ hx => hitBefore_eq_one_of_mem_of_disjoint (disjoint_coe.2 hAB) hx)
    (fun _ hx => hitBefore_eq_zero_of_mem hx) t

/-- The existence of a unit flow between disjoint sets forces their capacity to be positive,
even if the network is disconnected. -/
theorem IsUnitFlowBetween.capacity_pos (hθ : N.IsUnitFlowBetween A B θ) (hAB : Disjoint A B) :
    0 < N.capacity A B := by
  refine (capacity_nonneg A B).lt_of_ne' fun hc => ?_
  -- At zero capacity, subtracting an arbitrarily large multiple of the equilibrium current
  -- would decrease the energy without bound.
  have h := hθ.flowEnergy_sub_hitBefore hAB (N.flowEnergy θ + 1)
  rw [hc, mul_zero] at h
  linarith [N.flowEnergy_nonneg θ, (N.flowEnergy_nonneg _).trans_eq h]

/-- Two disjoint sets admit a unit flow from the first to the second exactly when their
capacity is positive. -/
theorem capacity_pos_iff_exists_isUnitFlowBetween (hAB : Disjoint A B) :
    0 < N.capacity A B ↔ ∃ θ, N.IsUnitFlowBetween A B θ :=
  ⟨fun hc => ⟨_, isUnitFlowBetween_currentBetween hAB hc⟩,
    fun ⟨_, hθ⟩ => hθ.capacity_pos hAB⟩

/-- A unit flow has energy equal to the reciprocal capacity plus the energy of its difference
from the normalized equilibrium current. -/
theorem flowEnergy_eq_add_flowEnergy_sub_currentBetween (hAB : Disjoint A B)
    (hθ : N.IsUnitFlowBetween A B θ) :
    N.flowEnergy θ = 1 / N.capacity A B + N.flowEnergy (θ - N.currentBetween A B) := by
  have hc := hθ.capacity_pos hAB
  have h := hθ.flowEnergy_sub_hitBefore hAB (N.capacity A B)⁻¹
  rw [sq, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one] at h
  have hi : N.currentBetween A B = fun x y =>
      (N.capacity A B)⁻¹ * (N.cond x y * (N.hitBefore A B x - N.hitBefore A B y)) := by
    ext x y
    rw [currentBetween_apply, div_eq_inv_mul]
  rw [hi, h, one_div]
  ring

/-- The normalized equilibrium current has energy equal to the reciprocal capacity.
This also holds when both sides take the value zero. -/
@[simp]
theorem flowEnergy_currentBetween (hAB : Disjoint A B) :
    N.flowEnergy (N.currentBetween A B) = 1 / N.capacity A B := by
  rcases (capacity_nonneg (N := N) A B).eq_or_lt with hc | hc
  · simp [currentBetween_eq_zero_of_capacity_eq_zero hc.symm, ← hc]
  · simpa using flowEnergy_eq_add_flowEnergy_sub_currentBetween hAB
      (isUnitFlowBetween_currentBetween hAB hc)

/-- A trial unit flow gives an upper bound on the reciprocal capacity. -/
theorem one_div_capacity_le_flowEnergy (hAB : Disjoint A B) (hθ : N.IsUnitFlowBetween A B θ) :
    1 / N.capacity A B ≤ N.flowEnergy θ := by
  rw [flowEnergy_eq_add_flowEnergy_sub_currentBetween hAB hθ]
  exact le_add_of_nonneg_right (N.flowEnergy_nonneg _)

/-- **Thomson's principle for sets.** The least energy of a unit flow between disjoint sets
of positive capacity is the reciprocal capacity. On a preconnected network,
`TauCeti.ElectricalNetwork.capacity_pos` supplies positivity for nonempty sets. -/
theorem isLeast_flowEnergy_capacity (hAB : Disjoint A B) (hc : 0 < N.capacity A B) :
    IsLeast (N.flowEnergy '' {θ | N.IsUnitFlowBetween A B θ}) (1 / N.capacity A B) := by
  refine ⟨⟨_, isUnitFlowBetween_currentBetween hAB hc, flowEnergy_currentBetween hAB⟩, ?_⟩
  rintro _ ⟨θ, hθ, rfl⟩
  exact one_div_capacity_le_flowEnergy hAB hθ

/-- **Uniqueness in Thomson's principle.** A unit flow attains the reciprocal capacity
exactly when it is the normalized equilibrium current. -/
theorem flowEnergy_eq_one_div_capacity_iff (hAB : Disjoint A B) (hθ : N.IsUnitFlowBetween A B θ) :
    N.flowEnergy θ = 1 / N.capacity A B ↔ θ = N.currentBetween A B := by
  have hs : ∀ x y, N.cond x y = 0 → (θ - N.currentBetween A B) x y = 0 := by
    intro x y hc
    simp [currentBetween_apply, hc, hθ.support x y hc]
  rw [flowEnergy_eq_add_flowEnergy_sub_currentBetween hAB hθ, add_eq_left,
    N.flowEnergy_eq_zero_iff hs, sub_eq_zero]

/-- Exchanging disjoint terminals reverses the normalized equilibrium current, including the zero
current when the capacity vanishes. -/
theorem currentBetween_eq_neg (hAB : Disjoint A B) :
    N.currentBetween B A = -N.currentBetween A B := by
  rcases (capacity_nonneg (N := N) A B).eq_or_lt with hc | hc
  · rw [currentBetween_eq_zero_of_capacity_eq_zero hc.symm,
      currentBetween_eq_zero_of_capacity_eq_zero ((capacity_comm hAB.symm).trans hc.symm),
      neg_zero]
  have hθ := (isUnitFlowBetween_currentBetween hAB hc).neg hAB
  exact ((flowEnergy_eq_one_div_capacity_iff hAB.symm hθ).mp (by
    rw [flowEnergy_neg, flowEnergy_currentBetween hAB, capacity_comm hAB])).symm

/-- On a preconnected network, the current between singleton sets agrees with the current
driven by the grounded voltage. -/
theorem currentBetween_singleton [DecidableEq V] (hN : N.graph.Preconnected) (a z : V) :
    N.currentBetween {a} {z} = N.current a z := by
  rcases eq_or_ne a z with rfl | ha
  · simp
  have hAB : Disjoint ({a} : Finset V) {z} := by simpa using ha
  have hθ := isUnitFlowBetween_singleton.mpr (N.isUnitFlow_current hN ha)
  apply Eq.symm
  rw [← flowEnergy_eq_one_div_capacity_iff hAB hθ, N.flowEnergy_current, capacity_singleton hN ha,
    one_div, inv_inv]

end TauCeti.ElectricalNetwork
