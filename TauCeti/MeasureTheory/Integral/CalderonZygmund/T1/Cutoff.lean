/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff

/-!
# Smooth Schwartz ball cutoffs for the `T(1)` theorem

This file specializes `ContDiffBump.cutoffAt` to a fixed bump of radii `4` and `6` to provide
the smooth compactly supported Schwartz ball cutoffs used in the David–Journé `T(1)` theorem:

* `TauCeti.schwartzBallCutoff`: smooth compactly supported cutoff in `𝓢(V, ℂ)` centered at `y`
  of scale `s > 0`, taking real values in `[0, 1]`, equal to `1` on `closedBall y (4 * s)`, and
  with topological support in `closedBall y (6 * s)`.
* `TauCeti.coe_schwartzBallCutoff_eq_comp`, `TauCeti.im_schwartzBallCutoff`,
  `TauCeti.ofReal_re_schwartzBallCutoff`, `TauCeti.re_schwartzBallCutoff_nonneg`,
  `TauCeti.re_schwartzBallCutoff_le_one`, `TauCeti.schwartzBallCutoff_eq_one_of_mem_closedBall`,
  `TauCeti.schwartzBallCutoff_self`, `TauCeti.tsupport_schwartzBallCutoff_subset_closedBall`,
  `TauCeti.hasCompactSupport_schwartzBallCutoff`,
  `TauCeti.schwartzBallCutoff_eq_zero_of_notMem_closedBall`,
  `TauCeti.norm_schwartzBallCutoff_le_one`, and
  `TauCeti.norm_one_sub_schwartzBallCutoff_le_one`: covariance, value, support, and pointwise
  norm bounds for `schwartzBallCutoff`.
* `TauCeti.exists_norm_iteratedFDeriv_schwartzBallCutoff_le`: uniform scale-covariant `m`-th
  Fréchet derivative bound `‖D^m η(u)‖ ≤ M * s ^ (-m)` with `M ≥ 0` independent of `y`, `s`,
  and `u`.

## References

* G. David and J.-L. Journé, *A boundedness criterion for generalized Calderón–Zygmund operators*,
  Ann. of Math. **120** (1984), 371–397.
* L. Grafakos, *Modern Fourier Analysis*, Chapter 4 (the `T(1)` theorem).
-/

public section

noncomputable section

open Metric SchwartzMap

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The fixed bump equal to `1` on `closedBall 0 4` with support `closedBall 0 6`. -/
private def schwartzBallCutoffBump : ContDiffBump (0 : V) := ⟨4, 6, by norm_num, by norm_num⟩

/-- Smooth compactly supported Schwartz ball cutoff `η ∈ 𝓢(V, ℂ)` centered at `y` of scale
`s > 0`, taking real values in `[0, 1]`, equal to `1` on `closedBall y (4 * s)`, and with
topological support in `closedBall y (6 * s)`. -/
def schwartzBallCutoff (y : V) (s : ℝ) (hs : 0 < s) : 𝓢(V, ℂ) :=
  (schwartzBallCutoffBump (V := V)).cutoffAt y hs.ne'

/-- Translation and dilation covariance of `schwartzBallCutoff`. -/
theorem coe_schwartzBallCutoff_eq_comp (y : V) (s : ℝ) (hs : 0 < s) :
    ⇑(schwartzBallCutoff y s hs) = fun u ↦ schwartzBallCutoff 0 1 one_pos (s⁻¹ • (u - y)) :=
  (schwartzBallCutoffBump (V := V)).coe_cutoffAt_eq_comp y hs.ne'

/-- `schwartzBallCutoff y s hs` is real-valued. -/
@[simp]
theorem im_schwartzBallCutoff (y : V) (s : ℝ) (hs : 0 < s) (u : V) :
    (schwartzBallCutoff y s hs u).im = 0 :=
  (schwartzBallCutoffBump (V := V)).im_cutoffAt y hs.ne' u

/-- `schwartzBallCutoff y s hs` equals the coercion of its real part. -/
theorem ofReal_re_schwartzBallCutoff (y : V) (s : ℝ) (hs : 0 < s) (u : V) :
    ((schwartzBallCutoff y s hs u).re : ℂ) = schwartzBallCutoff y s hs u :=
  (schwartzBallCutoffBump (V := V)).ofReal_re_cutoffAt y hs.ne' u

/-- The real part of `schwartzBallCutoff y s hs` is nonnegative. -/
theorem re_schwartzBallCutoff_nonneg (y : V) (s : ℝ) (hs : 0 < s) (u : V) :
    0 ≤ (schwartzBallCutoff y s hs u).re :=
  (schwartzBallCutoffBump (V := V)).re_cutoffAt_nonneg y hs.ne' u

/-- The real part of `schwartzBallCutoff y s hs` is at most `1`. -/
theorem re_schwartzBallCutoff_le_one (y : V) (s : ℝ) (hs : 0 < s) (u : V) :
    (schwartzBallCutoff y s hs u).re ≤ 1 :=
  (schwartzBallCutoffBump (V := V)).re_cutoffAt_le_one y hs.ne' u

/-- `schwartzBallCutoff y s hs` equals `1` on `closedBall y (4 * s)`. -/
theorem schwartzBallCutoff_eq_one_of_mem_closedBall {y u : V} {s : ℝ} (hs : 0 < s)
    (hu : u ∈ closedBall y (4 * s)) : schwartzBallCutoff y s hs u = 1 :=
  (schwartzBallCutoffBump (V := V)).cutoffAt_eq_one_of_mem_closedBall hs (by rwa [mul_comm])

/-- `schwartzBallCutoff y s hs` equals `1` at its center `y`. -/
@[simp]
theorem schwartzBallCutoff_self (y : V) (s : ℝ) (hs : 0 < s) : schwartzBallCutoff y s hs y = 1 :=
  (schwartzBallCutoffBump (V := V)).cutoffAt_self y hs.ne'

/-- The topological support of `schwartzBallCutoff y s hs` is contained in
`closedBall y (6 * s)`. -/
theorem tsupport_schwartzBallCutoff_subset_closedBall (y : V) (s : ℝ) (hs : 0 < s) :
    tsupport (schwartzBallCutoff y s hs) ⊆ closedBall y (6 * s) := by
  rw [mul_comm]
  exact (schwartzBallCutoffBump (V := V)).tsupport_cutoffAt_subset_closedBall y hs

/-- `schwartzBallCutoff y s hs` has compact support. -/
theorem hasCompactSupport_schwartzBallCutoff (y : V) (s : ℝ) (hs : 0 < s) :
    HasCompactSupport (schwartzBallCutoff y s hs) :=
  (schwartzBallCutoffBump (V := V)).hasCompactSupport_cutoffAt y hs.ne'

/-- `schwartzBallCutoff y s hs` vanishes outside `closedBall y (6 * s)`. -/
theorem schwartzBallCutoff_eq_zero_of_notMem_closedBall {y u : V} {s : ℝ} (hs : 0 < s)
    (hu : u ∉ closedBall y (6 * s)) : schwartzBallCutoff y s hs u = 0 :=
  (schwartzBallCutoffBump (V := V)).cutoffAt_eq_zero_of_notMem_closedBall hs (by rwa [mul_comm])

/-- `‖schwartzBallCutoff y s hs u‖ ≤ 1` everywhere. -/
theorem norm_schwartzBallCutoff_le_one (y : V) (s : ℝ) (hs : 0 < s) (u : V) :
    ‖schwartzBallCutoff y s hs u‖ ≤ 1 :=
  (schwartzBallCutoffBump (V := V)).norm_cutoffAt_le_one y hs.ne' u

/-- `‖1 - schwartzBallCutoff y s hs u‖ ≤ 1` everywhere. -/
theorem norm_one_sub_schwartzBallCutoff_le_one (y : V) (s : ℝ) (hs : 0 < s) (u : V) :
    ‖(1 : ℂ) - schwartzBallCutoff y s hs u‖ ≤ 1 :=
  (schwartzBallCutoffBump (V := V)).norm_one_sub_cutoffAt_le_one y hs.ne' u

/-- Uniform `m`-th Fréchet derivative bound for `schwartzBallCutoff`: there is `M ≥ 0`,
independent of `y`, `s`, and `u`, such that
`‖iteratedFDeriv ℝ m (schwartzBallCutoff y s hs) u‖ ≤ M * s ^ (-(m : ℤ))`. -/
theorem exists_norm_iteratedFDeriv_schwartzBallCutoff_le (m : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (y : V) (s : ℝ) (hs : 0 < s) (u : V),
      ‖iteratedFDeriv ℝ m (schwartzBallCutoff y s hs) u‖ ≤ M * s ^ (-(m : ℤ)) := by
  obtain ⟨M, hM, h⟩ := (schwartzBallCutoffBump (V := V)).exists_norm_iteratedFDeriv_cutoffAt_le m
  exact ⟨M, hM, fun y s hs u ↦ h y hs u⟩

end TauCeti
