/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.Energy
import TauCeti.Algebra.BigOperators.Finset.OffDiagonal
import TauCeti.Algebra.BigOperators.Ring.Finset

/-!
# Unit flows and Thomson's principle

A unit flow from `a` to `z` is an antisymmetric function on ordered pairs of vertices, supported
on positive conductances, with divergence one at `a` and zero away from the terminals. Its
divergence at `z` is necessarily minus one. Its energy is half the sum of `θ x y ^ 2 / c x y`:
each edge is counted twice, while loops carry no flow.

For a unit flow between sets, only the total divergence on the source set is prescribed.
The two-terminal flow laws follow by taking singleton sets.

The unit current driven by the grounded voltage minimizes this energy. More precisely, the
energy of any unit flow is the effective resistance plus the energy of its difference from the
unit current. This proves Thomson's principle and uniqueness of the minimizer. The lower bound
and the equality characterization hold even on disconnected networks, where effective resistance
and unit current take the junk value zero. Attainment requires connectivity.

The summation-by-parts identity for unit flows also expresses a potential's voltage drop as its
pairing with the flow. It is useful for estimating the energy carried across separating cutsets.

## References

* D. A. Levin and Y. Peres, *Markov chains and mixing times*, second edition, American
  Mathematical Society, 2017, Theorem 9.10.
* R. Lyons and Y. Peres, *Probability on trees and networks*, Cambridge University Press, 2016,
  §2.4, Thomson's Principle.
-/

public section

open Finset

namespace TauCeti.ElectricalNetwork

variable {V : Type*} [Fintype V] (N : ElectricalNetwork V)

/-- A unit flow from `a` to `z`: an antisymmetric function supported on the conductances, with
zero divergence away from the terminals and divergence one at `a`. -/
structure IsUnitFlow (a z : V) (θ : V → V → ℝ) : Prop where
  /-- Reversing an ordered pair reverses the flow. -/
  antisymm : ∀ x y, θ x y = -θ y x
  /-- No current flows across a pair of zero conductance. -/
  support : ∀ x y, N.cond x y = 0 → θ x y = 0
  /-- Kirchhoff's node law away from the terminals. -/
  node : ∀ x ∉ ({a, z} : Set V), ∑ y, θ x y = 0
  /-- One unit of current leaves the source. -/
  strength : ∑ y, θ a y = 1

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

variable {N} {a z : V} {A B : Finset V} {θ : V → V → ℝ}

/-- Unit flows between singletons are exactly the usual two-terminal unit flows. -/
@[simp]
theorem isUnitFlowBetween_singleton :
    N.IsUnitFlowBetween {a} {z} θ ↔ N.IsUnitFlow a z θ := by
  constructor
  · intro h
    refine ⟨h.antisymm, h.support, fun x hx => ?_, by simpa using h.strength⟩
    exact h.node x (by simp_all) (by simp_all)
  · intro h
    refine ⟨h.antisymm, h.support, fun x hx hz => ?_, by simpa using h.strength⟩
    exact h.node x (by simp_all)

namespace IsUnitFlowBetween

private theorem sum_sum_eq_zero (hθ : N.IsUnitFlowBetween A B θ) :
    ∑ x, ∑ y, θ x y = 0 :=
  univ.sum_sum_eq_zero_of_diag
    (fun x _ => CharZero.eq_neg_self_iff.mp (hθ.antisymm x x))
    (fun x _ y _ _ => by rw [hθ.antisymm x y, neg_add_cancel])

/-- For disjoint terminals the total divergence over the sink set is minus one. -/
theorem sum_eq_neg_one (hθ : N.IsUnitFlowBetween A B θ) (hAB : Disjoint A B) :
    ∑ x ∈ B, ∑ y, θ x y = -1 := by
  classical
  have htotal := hθ.sum_sum_eq_zero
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

/-- Pairing the divergence with a potential constant on each terminal set gives the
potential drop between the sets. -/
theorem sum_mul_sum (hθ : N.IsUnitFlowBetween A B θ) {f : V → ℝ} {u v : ℝ}
    (hA : ∀ x ∈ A, f x = u) (hB : ∀ x ∈ B, f x = v) :
    ∑ x, f x * ∑ y, θ x y = u - v := by
  have h : ∑ x, (f x - v) * ∑ y, θ x y = u - v := by
    rw [← sum_subset (subset_univ A) fun x _ hx => ?_]
    · calc
        _ = ∑ x ∈ A, (u - v) * ∑ y, θ x y := sum_congr rfl fun x hx => by rw [hA x hx]
        _ = u - v := by rw [← mul_sum, hθ.strength, mul_one]
    · by_cases hxB : x ∈ B
      · rw [hB x hxB, sub_self, zero_mul]
      · rw [hθ.node x hx hxB, mul_zero]
  simpa only [sub_mul, sum_sub_distrib, ← mul_sum, hθ.sum_sum_eq_zero, mul_zero, sub_zero] using h

/-- Pairing a unit flow with potential differences counts the drop twice, once for
each orientation of the edges. -/
theorem sum_mul_sub (hθ : N.IsUnitFlowBetween A B θ) {f : V → ℝ} {u v : ℝ}
    (hA : ∀ x ∈ A, f x = u) (hB : ∀ x ∈ B, f x = v) :
    ∑ x, ∑ y, θ x y * (f x - f y) = 2 * (u - v) := by
  have hleft : ∑ x, ∑ y, θ x y * f x = ∑ x, f x * ∑ y, θ x y := by
    exact sum_congr rfl fun x _ => by rw [← sum_mul, mul_comm]
  have hswap := univ.sum_sum_mul_eq_neg_sum_mul_sum_of_antisymm
    (fun x _ y _ => hθ.antisymm x y) f
  simp only [mul_sub, sum_sub_distrib]
  rw [hleft, hswap, hθ.sum_mul_sum hA hB]
  ring

end IsUnitFlowBetween

/-- A unit flow cannot have coincident terminals. -/
theorem IsUnitFlow.ne (hθ : N.IsUnitFlow a z θ) : a ≠ z := by
  classical
  intro haz
  have h : ∑ x, ∑ y, θ x y = 1 := by
    rw [sum_eq_single a, hθ.strength]
    · intro x _ hxa
      exact hθ.node x (by simp [← haz, hxa])
    · simp
  have ht := (isUnitFlowBetween_singleton.mpr hθ).sum_sum_eq_zero
  linarith

/-- One unit of current enters the sink of a unit flow. -/
theorem IsUnitFlow.sum_eq_neg_one (hθ : N.IsUnitFlow a z θ) : ∑ y, θ z y = -1 := by
  simpa using (isUnitFlowBetween_singleton.mpr hθ).sum_eq_neg_one (disjoint_singleton.mpr hθ.ne)

/-- Negating a unit flow reverses its source and sink. -/
theorem IsUnitFlow.neg (hθ : N.IsUnitFlow a z θ) : N.IsUnitFlow z a (-θ) :=
  isUnitFlowBetween_singleton.mp
    ((isUnitFlowBetween_singleton.mpr hθ).neg (disjoint_singleton.mpr hθ.ne))

/-- Pairing a potential with the divergence of a unit flow gives its voltage drop. -/
theorem IsUnitFlow.sum_mul_sum (hθ : N.IsUnitFlow a z θ) (f : V → ℝ) :
    ∑ x, f x * ∑ y, θ x y = f a - f z :=
  (isUnitFlowBetween_singleton.mpr hθ).sum_mul_sum (by simp) (by simp)

/-- Summation by parts for a unit flow: half its pairing with the differences of a potential
is the voltage drop between the terminals. -/
theorem IsUnitFlow.sum_mul_sub (hθ : N.IsUnitFlow a z θ) (f : V → ℝ) :
    ∑ x, ∑ y, θ x y * (f x - f y) = 2 * (f a - f z) :=
  (isUnitFlowBetween_singleton.mpr hθ).sum_mul_sub (by simp) (by simp)

variable (N)

/-- The energy of a flow, with each edge counted once. Terms of zero conductance have value zero;
flows used in the variational principle must also vanish there. -/
noncomputable def flowEnergy (θ : V → V → ℝ) : ℝ :=
  (∑ x, ∑ y, θ x y ^ 2 / N.cond x y) / 2

/-- The defining formula of flow energy. -/
theorem flowEnergy_def (θ : V → V → ℝ) :
    N.flowEnergy θ = (∑ x, ∑ y, θ x y ^ 2 / N.cond x y) / 2 := (rfl)

/-- Flow energy is nonnegative, even without the support or antisymmetry conditions. -/
theorem flowEnergy_nonneg (θ : V → V → ℝ) : 0 ≤ N.flowEnergy θ :=
  div_nonneg (sum_nonneg fun x _ => sum_nonneg fun y _ =>
    div_nonneg (sq_nonneg _) (N.nonneg x y)) zero_le_two

/-- The zero flow has zero energy. -/
@[simp]
theorem flowEnergy_zero : N.flowEnergy 0 = 0 := by
  simp [flowEnergy_def]

/-- Negating a flow preserves its energy. -/
@[simp]
theorem flowEnergy_neg (θ : V → V → ℝ) : N.flowEnergy (-θ) = N.flowEnergy θ := by
  simp only [flowEnergy_def, Pi.neg_apply, neg_sq]

/-- A flow supported on the conductances has zero energy exactly when it vanishes. No
antisymmetry or divergence condition is required. -/
theorem flowEnergy_eq_zero_iff (hs : ∀ x y, N.cond x y = 0 → θ x y = 0) :
    N.flowEnergy θ = 0 ↔ θ = 0 := by
  simp only [flowEnergy_def, div_eq_zero_iff, two_ne_zero, or_false,
    sum_eq_zero_iff_of_nonneg fun x _ => sum_nonneg fun y _ =>
      div_nonneg (sq_nonneg (θ x y)) (N.nonneg x y),
    sum_eq_zero_iff_of_nonneg fun y _ => div_nonneg (sq_nonneg (θ _ y)) (N.nonneg _ y),
    mem_univ, true_implies, div_eq_zero_iff, sq_eq_zero_iff]
  refine ⟨fun h => funext fun x => funext fun y => ?_, fun h => by simp [h]⟩
  rcases h x y with hxy | hc
  · exact hxy
  · exact hs x y hc

variable {N} in
/-- The energy of the difference between a unit flow and the current driven by a potential
with boundary values `u` and `v`, scaled by `t`. -/
theorem IsUnitFlowBetween.flowEnergy_sub (hθ : N.IsUnitFlowBetween A B θ) {f : V → ℝ}
    {u v : ℝ} (hA : ∀ x ∈ A, f x = u) (hB : ∀ x ∈ B, f x = v) (t : ℝ) :
    N.flowEnergy (θ - fun x y => t * (N.cond x y * (f x - f y))) =
      N.flowEnergy θ + t ^ 2 * N.dirichletEnergy f - 2 * t * (u - v) := by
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

section Current

variable [DecidableEq V]

/-- The current driven by the voltage of a unit source at `a` and sink at `z`. It vanishes when
the terminals coincide or the network is disconnected. -/
noncomputable def current (a z x y : V) : ℝ :=
  N.cond x y * (N.voltage a z x - N.voltage a z y)

/-- Ohm's law for the current driven by the grounded voltage. -/
theorem current_apply (a z x y : V) :
    N.current a z x y = N.cond x y * (N.voltage a z x - N.voltage a z y) := (rfl)

/-- Coincident terminals drive no current. -/
@[simp]
theorem current_self (a : V) : N.current a a = 0 := by
  ext x y
  simp [current_apply]

/-- On a disconnected network the grounded voltage drives no current. -/
theorem current_eq_zero_of_not_connected (hN : ¬N.graph.Connected) (a z : V) :
    N.current a z = 0 := by
  ext x y
  simp [current_apply, N.voltage_eq_zero_of_not_connected hN]

/-- On a preconnected network with distinct terminals, the current driven by the voltage is a
unit flow. -/
theorem isUnitFlow_current (hN : N.graph.Preconnected) (ha : a ≠ z) :
    N.IsUnitFlow a z (N.current a z) where
  antisymm x y := by rw [current_apply, current_apply, N.symm y x]; ring
  support x y hc := by simp [current_apply, hc]
  node x hx := by
    simp only [current_apply]
    rw [← N.laplacian_mulVec_apply, ← N.harmonicAt_iff_laplacian_mulVec_apply_eq_zero]
    exact N.harmonicAt_voltage hx
  strength := by
    simpa only [current_apply] using N.sum_cond_mul_voltage_sub_eq_one hN ha

/-- The energy of the unit current is the effective resistance. This includes disconnected
networks and coincident terminals, through the zero junk values. -/
@[simp]
theorem flowEnergy_current (a z : V) : N.flowEnergy (N.current a z) = N.effResistance a z := by
  rw [flowEnergy_def, ← N.dirichletEnergy_voltage a z, dirichletEnergy_def]
  congr 1
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [current_apply, mul_pow]
  by_cases hc : N.cond x y = 0
  · simp [hc]
  · field_simp

/-- The energy splits orthogonally into that of the unit current and that of the difference
from it. The identity also holds on disconnected networks, where the current is zero. -/
theorem flowEnergy_eq_add_flowEnergy_sub_current (hθ : N.IsUnitFlow a z θ) :
    N.flowEnergy θ = N.effResistance a z + N.flowEnergy (θ - N.current a z) := by
  have h := (isUnitFlowBetween_singleton.mpr hθ).flowEnergy_sub
    (f := N.voltage a z) (u := N.effResistance a z) (v := 0)
    (by simp [effResistance_def]) (by simp) 1
  simp only [one_mul, ← current_apply, one_pow, dirichletEnergy_voltage, mul_one, sub_zero] at h
  rw [h]
  ring

/-- Every unit flow has energy at least the effective resistance. Connectivity is unnecessary:
on disconnected networks the resistance is zero. -/
theorem effResistance_le_flowEnergy (hθ : N.IsUnitFlow a z θ) :
    N.effResistance a z ≤ N.flowEnergy θ := by
  rw [N.flowEnergy_eq_add_flowEnergy_sub_current hθ]
  exact le_add_of_nonneg_right (N.flowEnergy_nonneg _)

/-- **Thomson's principle**: on a preconnected network with distinct terminals, the least energy
of a unit flow is the effective resistance, attained by the unit current. -/
theorem isLeast_flowEnergy (hN : N.graph.Preconnected) (ha : a ≠ z) :
    IsLeast (N.flowEnergy '' {θ | N.IsUnitFlow a z θ}) (N.effResistance a z) := by
  refine ⟨⟨N.current a z, N.isUnitFlow_current hN ha, N.flowEnergy_current a z⟩, ?_⟩
  rintro _ ⟨θ, hθ, rfl⟩
  exact N.effResistance_le_flowEnergy hθ

/-- Equality in Thomson's energy bound forces a unit flow to be the unit current. No connectivity
is required: on a disconnected network a unit flow cannot have zero energy. -/
theorem eq_current_of_flowEnergy_eq (hθ : N.IsUnitFlow a z θ)
    (hE : N.flowEnergy θ = N.effResistance a z) : θ = N.current a z := by
  have hs : ∀ x y, N.cond x y = 0 → (θ - N.current a z) x y = 0 := by
    intro x y hc
    simp [current_apply, hc, hθ.support x y hc]
  have hzero : N.flowEnergy (θ - N.current a z) = 0 := by
    linarith [N.flowEnergy_eq_add_flowEnergy_sub_current hθ]
  exact sub_eq_zero.mp ((N.flowEnergy_eq_zero_iff hs).mp hzero)

end Current

end TauCeti.ElectricalNetwork
