/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Dynamics.BirkhoffSum.Average
public import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Algebra.BigOperators.Pi
import TauCeti.Dynamics.BirkhoffSum.Basic

/-!
# Function-level identities and a limit for Birkhoff averages

Complements `Mathlib.Dynamics.BirkhoffSum.Average` with function-level expressions for
`birkhoffAverage`, its value at periodic points and a reindexed form of its pointwise limit,
requiring no normed structure or measure theory.

## Main results

* `TauCeti.birkhoffAverage_eq_smul_sum_comp_iterate` — expresses `birkhoffAverage R T f n` as
  `(n : R)⁻¹ • ∑ k ∈ Finset.range n, f ∘ T^[k]`.
* `TauCeti.tendsto_inv_add_smul_birkhoffSum` — if the Birkhoff averages at `x` converge, so do
  the Birkhoff sums `birkhoffSum T f M x` divided by `M + N` instead of `M`.
* `Function.IsPeriodicPt.birkhoffAverage_mul` — at a point of period `m`, the Birkhoff averages
  of length `m * n` are all the average over one period.
-/

public section

open Filter Topology

namespace TauCeti

/-- Function-level formula for a Birkhoff average as a scaled sum of composed iterates. -/
theorem birkhoffAverage_eq_smul_sum_comp_iterate {R Ω M : Type*} [DivisionSemiring R]
    [AddCommMonoid M] [Module R M] (T : Ω → Ω) (f : Ω → M) (n : ℕ) :
    birkhoffAverage R T f n = (n : R)⁻¹ • ∑ k ∈ Finset.range n, f ∘ T^[k] := by
  ext x
  simp [birkhoffAverage, birkhoffSum, Finset.sum_apply]

/-- If the Birkhoff averages of `f` at `x` converge to `c`, so do the Birkhoff sums
`birkhoffSum T f M x` divided by `M + N` for a fixed `N`. -/
theorem tendsto_inv_add_smul_birkhoffSum {Ω M : Type*} [AddCommMonoid M] [Module ℝ M]
    [TopologicalSpace M] [ContinuousSMul ℝ M] {T : Ω → Ω} {f : Ω → M} {x : Ω} {c : M} (N : ℕ)
    (hf : Tendsto (fun n ↦ birkhoffAverage ℝ T f n x) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ ((n + N : ℕ) : ℝ)⁻¹ • birkhoffSum T f n x) atTop (𝓝 c) := by
  have h := (tendsto_natCast_div_add_atTop (N : ℝ)).smul hf
  rw [one_smul] at h
  refine h.congr fun n ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [birkhoffSum]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [birkhoffAverage, smul_smul, Nat.cast_add]
  congr 1
  field_simp

/-- At a point of period `m`, the Birkhoff average of length `m * n`, for `n ≠ 0`, is the
Birkhoff average over one period. -/
theorem _root_.Function.IsPeriodicPt.birkhoffAverage_mul {R α M : Type*} [DivisionSemiring R]
    [AddCommMonoid M] [Module R M] {f : α → α} {m : ℕ} {x : α} (hx : Function.IsPeriodicPt f m x)
    (g : α → M) {n : ℕ} (hn : (n : R) ≠ 0) :
    birkhoffAverage R f g (m * n) x = birkhoffAverage R f g m x := by
  rw [birkhoffAverage, ← birkhoffSum_iterate_birkhoffSum, Function.IsFixedPt.birkhoffSum_eq hx,
    ← Nat.cast_smul_eq_nsmul R, mul_comm, Nat.cast_mul, mul_inv_rev, mul_smul,
    inv_smul_smul₀ hn, birkhoffAverage]

end TauCeti
