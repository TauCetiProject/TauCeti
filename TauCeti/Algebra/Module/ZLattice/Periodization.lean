/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Analysis.Normed.Group.FunctionSeries
import TauCeti.Algebra.Module.ZLattice.Rank
import TauCeti.Algebra.Module.ZLattice.Summable

/-!
# Periodization over a lattice of functions with power decay

Let `E` be a finite-dimensional real normed space, `L` a discrete subgroup of `E` of rank `k`, and
`f : E → F` a function with `‖f x‖ ≤ C (1 + ‖x‖) ^ r` for some exponent `r < -k`. Then for every
`v` the translates `ℓ ↦ f (v + ℓ)` are absolutely summable over `L`, and if `f` is continuous with
values in a Banach space, the periodization `v ↦ ∑' ℓ : L, f (v + ℓ)` is continuous.

The proof follows Grafakos (*Classical Fourier Analysis*, 3rd ed., Theorem 3.2.8, in the proof,
for `L = ℤⁿ`). For `‖v‖ ≤ R`, Peetre's inequality `1 + ‖ℓ‖ ≤ (1 + R) (1 + ‖v + ℓ‖)` gives
`‖f (v + ℓ)‖ ≤ C (1 + R) ^ (-r) (1 + ‖ℓ‖) ^ r`, whose sum over `L` converges by
`ZLattice.summable_one_add_norm_rpow`. This summable majorant, uniform on balls, gives
summability, and the Weierstrass test (`continuousOn_tsum`) gives continuity.

Since the rank of a discrete subgroup is at most `n = dim E`
(`ZLattice.finrank_int_le_finrank_real`), the decay `(1 + ‖x‖) ^ (-n - δ)` with `δ > 0` suffices
for every lattice of `E` (`ZLattice.summable_and_continuous_periodization`). These are the
convergence and continuity hypotheses of the lattice form of Poisson summation for functions with
this decay. For Schwartz functions the same conclusions are
`ZLattice.summable_norm_poisson_left` and `ZLattice.continuous_tsum_poisson_left`.

## Main statements

* `ZLattice.exists_summable_forall_norm_apply_add_le`: the translates `ℓ ↦ f (x + ℓ)` are
  dominated, uniformly for `x` in a closed ball, by one summable family over `L`.
* `ZLattice.summable_norm_apply_add_of_norm_le`: the translates are absolutely summable.
* `ZLattice.continuous_tsum_apply_add_of_norm_le`: the periodization of a continuous function is
  continuous.
* `ZLattice.summable_and_continuous_periodization`: both conclusions under the decay
  `(1 + ‖x‖) ^ (-n - δ)`, `n = dim E`, `δ > 0`.
-/

public section

open Module

namespace ZLattice

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (L : Submodule ℤ E) [DiscreteTopology L]

section Seminormed

variable [SeminormedAddCommGroup F]

/-- If `‖f x‖ ≤ C (1 + ‖x‖) ^ r` with `r` below minus the rank of a discrete subgroup `L`, then the
translates `ℓ ↦ f (x + ℓ)` are dominated, uniformly for `x` in the closed ball of radius `R`, by a
single summable family over `L`. -/
theorem exists_summable_forall_norm_apply_add_le {f : E → F} {C r : ℝ}
    (hr : r < -finrank ℤ L) (hf : ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖) ^ r) (R : ℝ) :
    ∃ u : L → ℝ, Summable u ∧
      ∀ ℓ : L, ∀ x ∈ Metric.closedBall (0 : E) R, ‖f (x + ℓ)‖ ≤ u ℓ := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hf 0)
  have hr0 : r ≤ 0 := hr.le.trans (neg_nonpos.2 (Nat.cast_nonneg _))
  refine ⟨fun ℓ ↦ C * (1 + R) ^ (-r) * (1 + ‖(ℓ : E)‖) ^ r,
    (summable_one_add_norm_rpow L r hr).mul_left _, fun ℓ x hx ↦ ?_⟩
  rw [mem_closedBall_zero_iff] at hx
  have hR : 0 < 1 + R := by linarith [norm_nonneg x]
  -- Peetre's inequality: `1 + ‖ℓ‖ ≤ (1 + R) * (1 + ‖x + ℓ‖)` for `‖x‖ ≤ R`.
  have hpeetre : 1 + ‖(ℓ : E)‖ ≤ (1 + R) * (1 + ‖x + ℓ‖) := by
    have := norm_sub_le (x + ℓ) x
    rw [add_sub_cancel_left] at this
    nlinarith [norm_nonneg x, norm_nonneg (x + ℓ)]
  -- Raising it to the nonpositive power `r` reverses it.
  have hpow : (1 + ‖x + ℓ‖) ^ r ≤ (1 + R) ^ (-r) * (1 + ‖(ℓ : E)‖) ^ r := by
    have h := Real.rpow_le_rpow_of_nonpos (by positivity) hpeetre hr0
    rw [Real.mul_rpow hR.le (by positivity)] at h
    rw [Real.rpow_neg hR.le, ← div_eq_inv_mul, le_div_iff₀' (Real.rpow_pos_of_pos hR r)]
    exact h
  calc ‖f (x + ℓ)‖ ≤ C * (1 + ‖x + ℓ‖) ^ r := hf _
    _ ≤ C * ((1 + R) ^ (-r) * (1 + ‖(ℓ : E)‖) ^ r) := mul_le_mul_of_nonneg_left hpow hC
    _ = C * (1 + R) ^ (-r) * (1 + ‖(ℓ : E)‖) ^ r := (mul_assoc _ _ _).symm

/-- If `‖f x‖ ≤ C (1 + ‖x‖) ^ r` with `r` below minus the rank of a discrete subgroup `L`, then for
every `v` the translates `ℓ ↦ f (v + ℓ)` are absolutely summable over `L`. -/
theorem summable_norm_apply_add_of_norm_le {f : E → F} {C r : ℝ}
    (hr : r < -finrank ℤ L) (hf : ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖) ^ r) (v : E) :
    Summable fun ℓ : L ↦ ‖f (v + ℓ)‖ := by
  obtain ⟨u, hu, hle⟩ := exists_summable_forall_norm_apply_add_le L hr hf ‖v‖
  exact hu.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun ℓ ↦
    hle ℓ v (mem_closedBall_zero_iff.2 le_rfl)

end Seminormed

variable [NormedAddCommGroup F] [CompleteSpace F]

/-- If `f` is continuous with values in a Banach space and `‖f x‖ ≤ C (1 + ‖x‖) ^ r` with `r`
below minus the rank of a discrete subgroup `L`, then the periodization
`v ↦ ∑' ℓ : L, f (v + ℓ)` is continuous. -/
theorem continuous_tsum_apply_add_of_norm_le {f : E → F} (hc : Continuous f) {C r : ℝ}
    (hr : r < -finrank ℤ L) (hf : ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖) ^ r) :
    Continuous fun v : E ↦ ∑' ℓ : L, f (v + ℓ) := by
  refine continuous_iff_continuousAt.2 fun v₀ ↦ ?_
  obtain ⟨u, hu, hle⟩ := exists_summable_forall_norm_apply_add_le L hr hf (‖v₀‖ + 1)
  have : ContinuousOn (fun v : E ↦ ∑' ℓ : L, f (v + ℓ)) (Metric.ball v₀ 1) :=
    continuousOn_tsum (fun ℓ ↦ (hc.comp (continuous_add_const _)).continuousOn) hu
      fun ℓ v hv ↦ hle ℓ v <| mem_closedBall_zero_iff.2 <| by
        have := norm_le_norm_add_norm_sub' v v₀
        rw [Metric.mem_ball, dist_eq_norm] at hv
        linarith
  exact this.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))

/-- **Periodization under decay.** Let `L` be a discrete subgroup, for instance a lattice, of a
real normed space `E` of dimension `n`. If `f : E → F` is continuous with values in a Banach space
and `‖f x‖ ≤ C (1 + ‖x‖) ^ (-n - δ)` for some `δ > 0`, then `∑ ℓ ∈ L, ‖f (v + ℓ)‖` converges for
every `v`, and the periodization `v ↦ ∑' ℓ : L, f (v + ℓ)` is continuous. -/
theorem summable_and_continuous_periodization {f : E → F} (hc : Continuous f) {C δ : ℝ}
    (hδ : 0 < δ) (hf : ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖) ^ (-(finrank ℝ E : ℝ) - δ)) :
    (∀ v : E, Summable fun ℓ : L ↦ ‖f (v + ℓ)‖) ∧
      Continuous fun v : E ↦ ∑' ℓ : L, f (v + ℓ) := by
  have hr : -(finrank ℝ E : ℝ) - δ < -finrank ℤ L := by
    have : (finrank ℤ L : ℝ) ≤ finrank ℝ E := by exact_mod_cast finrank_int_le_finrank_real L
    linarith
  exact ⟨summable_norm_apply_add_of_norm_le L hr hf,
    continuous_tsum_apply_add_of_norm_le L hc hr hf⟩

end ZLattice
