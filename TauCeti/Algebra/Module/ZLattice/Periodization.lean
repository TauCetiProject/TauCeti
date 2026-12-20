/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.Summable
import Mathlib.Analysis.Normed.Group.FunctionSeries
import TauCeti.Algebra.Module.ZLattice.Rank

/-!
# Periodization over a lattice of functions with power decay

Let `L` be a discrete subgroup of a finite-dimensional real normed space `E`, and let `f` be a
function on `E` with `‖f x‖ ≤ C (1 + ‖x‖) ^ r` for some `r < -rank L`. Then the periodization
`x ↦ ∑' ℓ : L, f (x + ℓ)` converges absolutely at every point, and it is continuous if `f` is. By
Peetre's inequality `1 + ‖ℓ‖ ≤ (1 + ‖x‖) (1 + ‖x + ℓ‖)` the series is dominated, uniformly for `x`
in a ball, by a multiple of the convergent series `∑ ℓ, (1 + ‖ℓ‖) ^ r`.

The rank of `L` is at most the dimension of `E`, so `r < -dim E` is enough for every `L`, and in
particular for a full lattice.

## Main results

* `ZLattice.exists_summable_forall_norm_apply_add_le`: one summable family dominates the
  translates `ℓ ↦ f (x + ℓ)` for all `x` in a ball.
* `ZLattice.summable_norm_apply_add`: the translates `ℓ ↦ f (x + ℓ)` are absolutely summable.
* `ZLattice.continuous_tsum_apply_add`: the periodization of a continuous `f` is continuous.
* `ZLattice.summable_and_continuous_periodization`: both statements under the decay
  `(1 + ‖x‖) ^ (-dim E - δ)` with `δ > 0`.

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Springer GTM 249, 2014, Theorem 3.2.8 and
  its proof, pp. 187–188, for `L = ℤⁿ`.
-/

public section

open Metric Module

namespace ZLattice

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (L : Submodule ℤ E) [DiscreteTopology L] {C r : ℝ}

section Seminormed

variable [SeminormedAddCommGroup F] {f : E → F}

/-- If `‖f x‖ ≤ C (1 + ‖x‖) ^ r` with `r < -rank L`, then one summable family dominates the
translates `ℓ ↦ f (x + ℓ)` over the discrete subgroup `L`, for all `x` in a closed ball about
`0`. -/
theorem exists_summable_forall_norm_apply_add_le (hr : r < -finrank ℤ L)
    (hf : ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖) ^ r) (R : ℝ) :
    ∃ u : L → ℝ, Summable u ∧ ∀ ℓ : L, ∀ x ∈ closedBall (0 : E) R, ‖f (x + ℓ)‖ ≤ u ℓ := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hf 0)
  have hr₀ : r ≤ 0 := hr.le.trans (neg_nonpos.2 (Nat.cast_nonneg _))
  refine ⟨fun ℓ ↦ C * ((1 + R)⁻¹ ^ r * (1 + ‖(ℓ : E)‖) ^ r),
    ((summable_one_add_norm_rpow L r hr).mul_left _).mul_left C, fun ℓ x hx ↦ ?_⟩
  rw [mem_closedBall_zero_iff] at hx
  have hR : 0 < 1 + R := by linarith [norm_nonneg x]
  -- Peetre's inequality: `1 + ‖ℓ‖ ≤ (1 + R) (1 + ‖x + ℓ‖)` for `‖x‖ ≤ R`.
  have hP : (1 + R)⁻¹ * (1 + ‖(ℓ : E)‖) ≤ 1 + ‖x + ℓ‖ := by
    have h := norm_sub_le (x + ℓ) x
    rw [add_sub_cancel_left] at h
    rw [inv_mul_le_iff₀ hR]
    nlinarith [norm_nonneg x, norm_nonneg (x + ℓ)]
  refine (hf _).trans (mul_le_mul_of_nonneg_left ?_ hC)
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) hP hr₀

/-- If `‖f x‖ ≤ C (1 + ‖x‖) ^ r` with `r < -rank L`, then the translates `ℓ ↦ f (x + ℓ)` are
absolutely summable over the discrete subgroup `L`, for every `x`. -/
theorem summable_norm_apply_add (hr : r < -finrank ℤ L) (hf : ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖) ^ r)
    (x : E) : Summable fun ℓ : L ↦ ‖f (x + ℓ)‖ := by
  obtain ⟨u, hu, hle⟩ := exists_summable_forall_norm_apply_add_le L hr hf ‖x‖
  exact hu.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun ℓ ↦ hle ℓ x (mem_closedBall_zero_iff.2 le_rfl)

end Seminormed

variable [NormedAddCommGroup F] [CompleteSpace F] {f : E → F}

omit [DiscreteTopology L] in
/-- If `f` is continuous and `‖f x‖ ≤ C (1 + ‖x‖) ^ r` with `r < -rank L`, then the periodization
`x ↦ ∑' ℓ : L, f (x + ℓ)` over the subgroup `L` is continuous. If `L` is not discrete, it is `0`:
a nonzero term comes with infinitely many large terms. -/
theorem continuous_tsum_apply_add (hr : r < -finrank ℤ L) (hc : Continuous f)
    (hf : ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖) ^ r) : Continuous fun x : E ↦ ∑' ℓ : L, f (x + ℓ) := by
  by_cases hL : DiscreteTopology L
  swap
  · refine (continuous_const (y := (0 : F))).congr fun x ↦ ?_
    by_cases hs : Summable fun ℓ : L ↦ f (x + ℓ)
    swap
    · exact (tsum_eq_zero_of_not_summable hs).symm
    suffices h0 : ∀ ℓ : L, f (x + ℓ) = 0 by simp only [h0, tsum_zero]
    by_contra! h
    obtain ⟨ℓ₀, hℓ₀⟩ := h
    -- The open set `U` of large terms is finite and contains `ℓ₀`, so `{ℓ₀}` is open.
    set U : Set L := {ℓ | ‖f (x + ℓ₀)‖ / 2 < ‖f (x + ℓ)‖}
    have hmem : ℓ₀ ∈ U := half_lt_self (norm_pos_iff.2 hℓ₀)
    have hU : U.Finite := by
      have := hs.tendsto_cofinite_zero.norm.eventually (eventually_le_nhds (by
        simpa only [norm_zero] using half_pos (norm_pos_iff.2 hℓ₀)))
      simpa only [U, Filter.eventually_cofinite, not_le] using this
    have hUo : IsOpen U :=
      isOpen_lt continuous_const (hc.comp (continuous_const.add continuous_subtypeVal)).norm
    have hopen : IsOpen ({ℓ₀} : Set L) := by
      rw [← Set.sdiff_sdiff_cancel_left (Set.singleton_subset_iff.2 hmem)]
      exact hUo.sdiff (hU.sdiff).isClosed
    refine hL (discreteTopology_of_isOpen_singleton_zero ?_)
    simpa using hopen.preimage (f := fun ℓ : L ↦ ℓ + ℓ₀) (by fun_prop)
  refine continuous_iff_continuousAt.2 fun x₀ ↦ ?_
  obtain ⟨u, hu, hle⟩ := exists_summable_forall_norm_apply_add_le L hr hf (‖x₀‖ + 1)
  have h : ContinuousOn (fun x : E ↦ ∑' ℓ : L, f (x + ℓ)) (closedBall 0 (‖x₀‖ + 1)) :=
    continuousOn_tsum (fun ℓ ↦ (hc.comp (continuous_add_const _)).continuousOn) hu hle
  exact h.continuousAt (closedBall_mem_nhds_of_mem (by simp))

/-- **Periodization under power decay.** Let `f` be continuous with
`‖f x‖ ≤ C (1 + ‖x‖) ^ (-n - δ)`, where `n` is the dimension of `E` and `δ > 0`. Then for every
discrete subgroup `L` of `E`, in particular for every full lattice, the series `∑ ℓ ∈ L, f (v + ℓ)`
converges absolutely at every `v`, and its sum is continuous in `v`. -/
theorem summable_and_continuous_periodization (hc : Continuous f) {δ : ℝ} (hδ : 0 < δ)
    (hf : ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖) ^ (-(finrank ℝ E : ℝ) - δ)) :
    (∀ v : E, Summable fun ℓ : L ↦ ‖f (v + ℓ)‖) ∧ Continuous fun v : E ↦ ∑' ℓ : L, f (v + ℓ) := by
  have hrank : finrank ℤ L ≤ finrank ℝ E := by
    rw [← setFinrank_real_eq_finrank_int]
    exact Submodule.finrank_le _
  have hr : -(finrank ℝ E : ℝ) - δ < -finrank ℤ L := by
    have : (finrank ℤ L : ℝ) ≤ finrank ℝ E := by exact_mod_cast hrank
    linarith
  exact ⟨summable_norm_apply_add L hr hf, continuous_tsum_apply_add L hr hc hf⟩

end ZLattice
