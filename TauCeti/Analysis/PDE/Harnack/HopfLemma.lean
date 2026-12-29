/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Analysis.Calculus.FDeriv.Extend
import TauCeti.Analysis.InnerProductSpace.Laplacian.StrongMaximumPrinciple
import TauCeti.Analysis.PDE.Harnack.PoissonKernel

/-!
# Hopf's boundary-point lemma for harmonic functions, from Harnack's inequality

Let `u` be harmonic in a ball `B` of radius `R` and at most `M` there. Harnack's inequality with the
Poisson-kernel constant, applied to `M - u ≥ 0` and the centre `c` of `B`, bounds `M - u` from below
by a positive multiple of the distance to the sphere,

`2 ^ (1 - n) (M - u c) (R - ‖x - c‖) / R ≤ M - u x`,

where `n` is the dimension (`InnerProductSpace.HarmonicOnNhd.mul_sub_dist_div_le_sub`). If `u` tends
to `M` at a point `x₀` of the sphere, this bounds the outward derivative of `u` at `x₀` from below.

The forms of Hopf's lemma in `TauCeti.Analysis.InnerProductSpace.Laplacian.HopfLemma` hold for
subsolutions of more general equations, but assume that `u` is differentiable at `x₀`. Here `u` need
not be differentiable at the boundary point: it is enough that its derivative in the direction of
the normal has a limit along the normal, which is how the normal derivative is understood in the
classical boundary value problems of potential theory.

## Main results

* `InnerProductSpace.HarmonicOnNhd.mul_sub_dist_div_le_sub`: the linear lower bound for `M - u`.
* `TauCeti.pos_of_harmonicOnNhd_of_tendsto_fderiv_of_le_ball`: **Hopf's boundary-point lemma** for
  the limit of the derivative along the normal.

## References

* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Chapter 2 (Harnack's inequality) and Lemma 3.4 (Hopf's lemma).
-/

public section

open Filter InnerProductSpace Metric Module Set Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {u : E → ℝ} {c x x₀ e : E} {R M ℓ : ℝ}

/-- **A harmonic function stays below its upper bound at a linear rate.** If `u` is harmonic in the
ball `B(c, R)` of an `n`-dimensional space and `u ≤ M` there, then
`2 ^ (1 - n) (M - u c) (R - ‖x - c‖) / R ≤ M - u x` for every `x` in the ball. -/
theorem InnerProductSpace.HarmonicOnNhd.mul_sub_dist_div_le_sub (hu : HarmonicOnNhd u (ball c R))
    (hM : ∀ z ∈ ball c R, u z ≤ M) (hx : x ∈ ball c R) :
    (1 / 2) ^ (finrank ℝ E - 1) * (M - u c) * ((R - dist x c) / R) ≤ M - u x := by
  have hxR : dist x c < R := hx
  have hR : 0 < R := dist_nonneg.trans_lt hxR
  have hc : 0 ≤ M - u c := sub_nonneg.2 (hM c (mem_ball_self hR))
  have : 0 ≤ (R - dist x c) / R := div_nonneg (by linarith) hR.le
  have hhalf : 1 / 2 ≤ R / (R + dist x c) := by
    rw [div_le_div_iff₀ two_pos (by positivity)]
    linarith
  have h := ((harmonicOnNhd_const M).sub hu).sub_div_mul_div_add_pow_mul_le_of_nonneg
    (fun z hz ↦ sub_nonneg.2 (hM z hz)) hx
  calc (1 / 2) ^ (finrank ℝ E - 1) * (M - u c) * ((R - dist x c) / R)
      = (R - dist x c) / R * (1 / 2) ^ (finrank ℝ E - 1) * (M - u c) := by ring
    _ ≤ (R - dist x c) / R * (R / (R + dist x c)) ^ (finrank ℝ E - 1) * (M - u c) := by gcongr
    _ ≤ M - u x := h

namespace TauCeti

/-- **Hopf's boundary-point lemma for the limit of the normal derivative.** Let `u` be harmonic in
the open ball of radius `R` about `x₀ - R e`, whose sphere passes through `x₀` with outer unit
normal `e`. Suppose that `u ≤ u x₀` in the ball, with strict inequality somewhere, and that `u` is
continuous at `x₀` from the ball. If the derivative of `u` in the direction `e` tends to `ℓ` along
the normal at `x₀`, then `ℓ > 0`. No differentiability of `u` at `x₀` is assumed. -/
theorem pos_of_harmonicOnNhd_of_tendsto_fderiv_of_le_ball (he : ‖e‖ = 1)
    (hu : HarmonicOnNhd u (ball (x₀ - R • e) R))
    (hcont : ContinuousWithinAt u (ball (x₀ - R • e) R) x₀)
    (hle : ∀ y ∈ ball (x₀ - R • e) R, u y ≤ u x₀) (hlt : ∃ y ∈ ball (x₀ - R • e) R, u y < u x₀)
    (hℓ : Tendsto (fun t : ℝ ↦ fderiv ℝ u (x₀ - t • e) e) (𝓝[>] 0) (𝓝 ℓ)) : 0 < ℓ := by
  obtain ⟨y, hy, hyx⟩ := hlt
  have hR : 0 < R := pos_of_mem_ball hy
  -- At the centre `u` is strictly below `u x₀`, by the strong maximum principle.
  have hc : u (x₀ - R • e) < u x₀ := by
    refine (hle _ (mem_ball_self hR)).lt_of_ne fun h ↦ hyx.ne ?_
    rw [← h]
    exact eqOn_const_of_harmonicOnNhd_of_isMaxOn_of_isOpen isOpen_ball (mem_ball_self hR)
      (convex_ball _ _).isPreconnected hu (fun z hz ↦ by simpa [h] using hle z hz) hy
  -- The inward ray `t ↦ x₀ - t e` runs through the ball for `0 < t < R`, at distance `R - t` from
  -- the centre.
  have hdist : ∀ t ∈ Ioo 0 R, dist (x₀ - t • e) (x₀ - R • e) = R - t := fun t ht ↦ by
    rw [dist_eq_norm, show x₀ - t • e - (x₀ - R • e) = (R - t) • e by module, norm_smul, he,
      mul_one, Real.norm_of_nonneg (sub_nonneg.2 ht.2.le)]
  have hray : ∀ t ∈ Ioo 0 R, x₀ - t • e ∈ ball (x₀ - R • e) R := fun t ht ↦ by
    rw [mem_ball, hdist t ht]
    linarith [ht.1]
  set g : ℝ → ℝ := fun t ↦ u (x₀ - t • e) with hg
  have hderiv : ∀ t ∈ Ioo 0 R, HasDerivAt g (-fderiv ℝ u (x₀ - t • e) e) t := fun t ht ↦ by
    have hline : HasDerivAt (fun t : ℝ ↦ x₀ - t • e) (-e) t := by
      simpa using ((hasDerivAt_id t).smul_const e).const_sub x₀
    simpa [hg, Function.comp_def] using
      ((hu _ (hray t ht)).1.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt t hline
  have hIoo : Ioo 0 R ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hR
  -- Hence `g` has the right derivative `-ℓ` at `0`.
  have hg0 : HasDerivWithinAt g (-ℓ) (Ici 0) 0 := by
    refine hasDerivWithinAt_Ici_of_tendsto_deriv
      (fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt) ?_ hIoo
      (hℓ.neg.congr' ?_)
    · refine ContinuousWithinAt.comp (t := ball (x₀ - R • e) R) (by simpa using hcont) ?_ hray
      exact Continuous.continuousWithinAt (by fun_prop)
    · filter_upwards [hIoo] with t ht using (hderiv t ht).deriv.symm
  -- The linear bound keeps the difference quotients of `g` at `0` below a negative constant.
  set κ := (1 / 2) ^ (finrank ℝ E - 1) * (u x₀ - u (x₀ - R • e)) / R
  have hκ : 0 < κ := div_pos (mul_pos (by positivity) (sub_pos.2 hc)) hR
  suffices -ℓ ≤ -κ by linarith
  refine le_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1
    (hg0.mono Ioi_subset_Ici_self)) ?_
  filter_upwards [hIoo] with t ht
  have hbound := hu.mul_sub_dist_div_le_sub hle (hray t ht)
  rw [hdist t ht, sub_sub_cancel, ← mul_div_assoc, mul_div_right_comm] at hbound
  rw [slope_def_field, sub_zero, div_le_iff₀ ht.1]
  simp only [hg, zero_smul, sub_zero]
  linarith

end TauCeti
