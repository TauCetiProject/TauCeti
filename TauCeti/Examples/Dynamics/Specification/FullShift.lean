/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Specification.Basic
public import TauCeti.Dynamics.SymbolicDynamics.Shift
public import TauCeti.Dynamics.SymbolicDynamics.TwoSidedShift
public import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
import Mathlib.Order.Interval.Finset.Fin
import TauCeti.Dynamics.LocalProduct.FullShift
import TauCeti.Dynamics.LocalProduct.Specification
import TauCeti.Dynamics.SymbolicDynamics.TopologicalMixing

/-!
# The one-sided and the two-sided full shift have strong specification

For the metric `dist x y = (1/2)^n` on `ℕ → α`, where `n` is the first coordinate at which `x`
and `y` differ (Mathlib's `PiNat.metricSpace`), and a nonempty discrete alphabet `α`, the
one-sided full shift has strong specification
(`TauCeti.Examples.hasStrongSpecification_shift_piNat`).

At a scale `ε > (1/2)^m` the gap `τ = m` works: a segment `(x_i, n_i)` starting at time `s_i` is
`(1/2)^m`-shadowed by every sequence `y` with `y (s_i + j) = x_i j` for `j < n_i + m`, and with
gaps `m` these windows `[s_i, s_i + n_i + m)` are disjoint, so one sequence `y` copies every
`x_i` on its window (`TauCeti.Examples.FullShiftSpecification.glue`).

The two-sided full shift over a finite nonempty alphabet, with the metric `dist x y = (1/2)^N`, `N`
the least `|i|` with `x i ≠ y i`, has strong specification too
(`TauCeti.Examples.hasStrongSpecification_shift_twoSided`), because it is topologically mixing and
has hyperbolic local product structure.
-/

public section

open Function SymbolicDynamics.FullShift

namespace TauCeti.Examples

namespace FullShiftSpecification

variable {α : Type*} {k : ℕ}

/-- The start time `∑_{l < i} (n_l + τ)` of the `i`-th segment when the segments have lengths
`n_l` and all gaps are `τ`. -/
private def start (length : Fin k → ℕ) (τ : ℕ) (i : Fin k) : ℕ :=
  ∑ l ∈ Finset.Iio i, (length l + τ)

/-- The windows `[start i, start i + n_i + τ)` follow each other: an earlier window ends before
a later one starts. -/
private theorem start_add_le_start {length : Fin k → ℕ} {τ : ℕ} {i i' : Fin k} (h : i < i') :
    start length τ i + (length i + τ) ≤ start length τ i' := by
  have hsub : Finset.Iic i ⊆ Finset.Iio i' := fun l hl ↦
    Finset.mem_Iio.2 ((Finset.mem_Iic.1 hl).trans_lt h)
  calc start length τ i + (length i + τ) = ∑ l ∈ Finset.Iic i, (length l + τ) := by
        rw [Finset.Iic_eq_cons_Iio, Finset.sum_cons, add_comm, start]
    _ ≤ start length τ i' := Finset.sum_le_sum_of_subset hsub

/-- A point lies in at most one window. -/
private theorem eq_of_mem_window {length : Fin k → ℕ} {τ : ℕ} {i i' : Fin k} {j : ℕ}
    (hi : start length τ i ≤ j ∧ j < start length τ i + (length i + τ))
    (hi' : start length τ i' ≤ j ∧ j < start length τ i' + (length i' + τ)) : i = i' := by
  rcases lt_trichotomy i i' with h | h | h
  · have := start_add_le_start (length := length) (τ := τ) h
    omega
  · exact h
  · have := start_add_le_start (length := length) (τ := τ) h
    omega

open Classical in
/-- The sequence that copies `x i` on the window `[start i, start i + n_i + τ)` of each segment and
is `a` elsewhere. -/
private noncomputable def glue (x : Fin k → ℕ → α) (length : Fin k → ℕ) (τ : ℕ) (a : α) : ℕ → α :=
  fun j ↦ if h : ∃ i, start length τ i ≤ j ∧ j < start length τ i + (length i + τ) then
    x h.choose (j - start length τ h.choose) else a

/-- On the window of the `i`-th segment, the glued sequence copies `x i`. -/
private theorem glue_apply {x : Fin k → ℕ → α} {length : Fin k → ℕ} {τ : ℕ} {a : α} {i : Fin k}
    {j : ℕ} (hj : start length τ i ≤ j ∧ j < start length τ i + (length i + τ)) :
    glue x length τ a j = x i (j - start length τ i) := by
  have h : ∃ i, start length τ i ≤ j ∧ j < start length τ i + (length i + τ) := ⟨i, hj⟩
  rw [glue, dite_eq_left h, eq_of_mem_window h.choose_spec hj]

end FullShiftSpecification

open FullShiftSpecification

/-- **Check: the one-sided full shift has strong specification.** For the metric
`dist x y = (1/2)^n`, `n` the first coordinate at which `x` and `y` differ, and a nonempty discrete
alphabet, the shift on `ℕ → α` has strong specification; at a scale `ε > (1/2)^m` the gap `m`
works. -/
theorem hasStrongSpecification_shift_piNat {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    [Nonempty α] :
    letI := PiNat.metricSpace (E := fun _ : ℕ ↦ α)
    HasStrongSpecification (shift (1 : ℕ) : (ℕ → α) → ℕ → α) := by
  let := PiNat.metricSpace (E := fun _ : ℕ ↦ α)
  refine hasStrongSpecification_iff.2 fun ε hε ↦ ?_
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨m, fun k x length ↦ ⟨glue x length m (Classical.arbitrary α), fun i n hn ↦ ?_⟩⟩
  refine lt_of_le_of_lt (PiNat.mem_cylinder_iff_dist_le.1 ?_) hm
  refine PiNat.mem_cylinder_iff.2 fun c hc ↦ ?_
  have hwin : start length m i ≤ start length m i + n + c ∧
      start length m i + n + c < start length m i + (length i + m) := by omega
  simp only [shift_iterate, shift_apply, smul_eq_mul, mul_one]
  rw [← start, glue_apply hwin]
  congr 1
  simp only [start]
  omega

attribute [local instance] twoSidedMetricSpace in
/-- **Check: the two-sided full shift has strong specification**, over a finite nonempty discrete
alphabet and for the metric `dist x y = (1/2)^N`, `N` the least `|i|` with `x i ≠ y i`. -/
theorem hasStrongSpecification_shift_twoSided {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    [Finite α] [Nonempty α] : HasStrongSpecification (shift (1 : ℤ) : (ℤ → α) → ℤ → α) := by
  rw [← coe_shiftHomeomorph]
  exact hasHyperbolicLocalProductStructure_shiftHomeomorph.hasStrongSpecification
    isTopologicallyMixing_shiftHomeomorph

end TauCeti.Examples
