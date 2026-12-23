/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.SymbolicDynamics.Basic
public import Mathlib.Dynamics.TopologicalEntropy.DynamicalEntourage
public import Mathlib.Topology.MetricSpace.PiNat
import TauCeti.Dynamics.SymbolicDynamics.Shift
import TauCeti.Topology.MetricSpace.PiNat

/-!
# Bowen balls of the one-sided full shift

Give the one-sided full shift `ℕ → α` over a discrete alphabet the metric `dist x y = (1/2)^n`,
where `n` is the first coordinate at which `x` and `y` differ (Mathlib's `PiNat.metricSpace`). The
Bowen ball `B_n(x, ε)` consists of the points whose first `n` iterates stay at distance less than
`ε` from those of `x`. For `(1/2)^(m+1) < ε ≤ (1/2)^m` and `n ≥ 1` it is the cylinder of the points
that agree with `x` on the first `n + m` coordinates
(`TauCeti.ball_dynEntourage_shift_piNat`). So estimates of measures or numbers of Bowen balls of
the shift are estimates for words.
-/

public section

open Dynamics Set SymbolicDynamics.FullShift

namespace TauCeti

variable {α : Type*} [TopologicalSpace α] [DiscreteTopology α]

/-- **Bowen balls of the one-sided full shift are cylinders.** For the metric
`dist x y = (1/2)^n`, `n` the first coordinate at which `x` and `y` differ, and
`(1/2)^(m+1) < ε ≤ (1/2)^m`, the Bowen ball of radius `ε` over `n ≥ 1` iterates around `x` is the
cylinder of the first `n + m` coordinates of `x`. -/
theorem ball_dynEntourage_shift_piNat {ε : ℝ} {m : ℕ} (h₁ : (1 / 2 : ℝ) ^ (m + 1) < ε)
    (h₂ : ε ≤ (1 / 2 : ℝ) ^ m) {n : ℕ} (hn : 1 ≤ n) (x : ℕ → α) :
    letI := PiNat.metricSpace (E := fun _ : ℕ ↦ α)
    (dynEntourage (shift (1 : ℕ)) {p : (ℕ → α) × (ℕ → α) | dist p.1 p.2 < ε} n).ball x =
      PiNat.cylinder x (n + m) := by
  let := PiNat.metricSpace (E := fun _ : ℕ ↦ α)
  ext y
  have key (k : ℕ) :=
    (PiNat.dist_lt_iff_mem_cylinder h₁ h₂ (x := (shift (1 : ℕ))^[k] x)
      (y := (shift (1 : ℕ))^[k] y)).trans PiNat.mem_cylinder_iff
  simp only [shift_iterate, shift_apply, smul_eq_mul, mul_one] at key
  simp only [SetRel.mem_ball, mem_dynEntourage, mem_ofPred_eq, PiNat.mem_cylinder_iff,
    shift_iterate, smul_eq_mul, mul_one]
  constructor
  · intro h i hi
    -- Read the coordinate `i` after `min i (n - 1)` iterates.
    have := (key (min i (n - 1))).1 (h _ (by omega)) (i - min i (n - 1)) (by omega)
    rwa [show min i (n - 1) + (i - min i (n - 1)) = i by omega] at this
  · exact fun h k hk ↦ (key k).2 fun i hi ↦ h _ (by omega)

end TauCeti
