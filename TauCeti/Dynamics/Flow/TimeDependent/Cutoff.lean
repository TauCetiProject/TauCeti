/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.TimeDependent
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Cutting off a locally defined time-dependent vector field

The time-dependent flow `TauCeti.timeDependentFlow` is defined for a time-dependent field `v` on a
finite-dimensional space `V` whose suspension `(τ, z) ↦ (1, v τ z)` is globally Lipschitz. A field
`B` which is only defined and `C^n` on an open subset `N` of `ℝ × V` is brought into this setting
by a cutoff: near a point `(τ₀, z₀) ∈ N`, `B` agrees on a closed ball with a `C^n` field on the
whole of `ℝ × V` with Lipschitz suspension, and the solutions of this field starting near `z₀` at
time `τ₀` stay in the open ball for a short time, where they solve `z' = B(τ, z)`
(`TauCeti.exists_contDiff_eqOn_closedBall_timeDependentFlow_mem_ball`).

## Main results

* `TauCeti.exists_contDiff_eqOn_closedBall_timeDependentFlow_mem_ball`: a locally defined `C^n`
  time-dependent field agrees near a point with a global one with Lipschitz suspension, whose
  nearby solutions stay near the point for a short time.
-/

public section

open Metric Set
open scoped NNReal

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ∞}

/-- **Cutting off a time-dependent field near a point.** A `C^n` field `B`, `1 ≤ n`, on an open
subset `N` of `ℝ × V` agrees on a closed ball around `(τ₀, z₀) ∈ N` with a `C^n` field `v` on
`ℝ × V` with Lipschitz suspension, and the solutions of `v` starting near `z₀` at time `τ₀` stay in
the open ball for a short time. -/
theorem exists_contDiff_eqOn_closedBall_timeDependentFlow_mem_ball (hn : 1 ≤ n)
    {N : Set (ℝ × V)} (hN : IsOpen N) {B : ℝ × V → V} (hB : ContDiffOn ℝ n B N) {τ₀ : ℝ} {z₀ : V}
    (hq : (τ₀, z₀) ∈ N) :
    ∃ r > 0, closedBall (τ₀, z₀) r ⊆ N ∧ ∃ (v : ℝ → V → V) (C : ℝ≥0)
      (hv : LipschitzWith C (timeDependentSuspension v)),
      ContDiff ℝ n (fun p : ℝ × V ↦ v p.1 p.2) ∧
      EqOn (fun p : ℝ × V ↦ v p.1 p.2) B (closedBall (τ₀, z₀) r) ∧
      ∃ δ > 0, ∀ z ∈ ball z₀ δ, ∀ t ∈ Icc τ₀ (τ₀ + δ),
        (t, timeDependentFlow v hv τ₀ t z) ∈ ball (τ₀, z₀) r := by
  have := FiniteDimensional.completeSpace ℝ V
  obtain ⟨r, hr, hrN⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hN.mem_nhds hq)
  obtain ⟨χ, hχ, -, hχ1, hχc, hχN⟩ :=
    (isCompact_closedBall (τ₀, z₀) r).exists_contDiff_cutoff_eventuallyEq_one hN hrN
  have hs : ContDiff ℝ n fun p ↦ χ p • B p :=
    hB.contDiff_smul_of_tsupport_subset hN (hχ.of_le (by simp)).contDiffOn hχN
  let v (t : ℝ) (z : V) : V := χ (t, z) • B (t, z)
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (hχc.smul_right (f' := B)) hs
    (ENat.one_le_iff_ne_zero_withTop.1 (by exact_mod_cast hn))
  have hv : LipschitzWith C (timeDependentSuspension v) := lipschitzWith_timeDependentSuspension hC
  have hc : Continuous fun p : ℝ × V ↦ (p.1, timeDependentFlow v hv τ₀ p.1 p.2) :=
    continuous_fst.prodMk ((continuous_timeDependentFlow v hv).comp
      (by fun_prop : Continuous fun p : ℝ × V ↦ ((τ₀, p.1), p.2)))
  obtain ⟨δ, hδ, hδr⟩ := Metric.isOpen_iff.1
    ((isOpen_ball (x := (τ₀, z₀)) (ε := r)).preimage hc) (τ₀, z₀) (by simp [hr])
  refine ⟨r, hr, hrN, v, C, hv, hs, fun p hp ↦ by simp [v, (hχ1 p hp).self_of_nhds], δ / 2,
    half_pos hδ, fun z hz t ht ↦ hδr (a := (t, z)) ?_⟩
  rw [← ball_prod_same]
  refine ⟨?_, ball_subset_ball (half_le_self hδ.le) hz⟩
  rw [mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [ht.1, ht.2]

end TauCeti
