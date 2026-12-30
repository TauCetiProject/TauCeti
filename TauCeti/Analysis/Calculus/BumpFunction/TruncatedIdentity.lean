/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Algebra.Support
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Compactly supported truncations of the identity

On a finite-dimensional real normed space `F` there is a sequence of compactly supported smooth maps
`Φ n : F → F` that do not increase the norm, have uniformly bounded derivatives, and agree with the
identity near every given point for large `n`
(`TauCeti.exists_seq_contDiff_hasCompactSupport_eventuallyEq_id`). Composition with `Φ n`
truncates an unbounded map `u` into `F` to a bounded map `Φ n ∘ u`, with
`‖D(Φ n ∘ u)‖ ≤ C ‖Du‖` for a constant `C` that does not depend on `n`.

Rescaled to small balls and subtracted from the identity, these truncations collapse smaller and
smaller neighbourhoods of the kernel of a linear map `Q : F → F` by `y ↦ y - Q y`
(`TauCeti.exists_seq_contDiff_eventuallyEq_sub`). When `Q` is a projection, this pushes a
neighbourhood of `ker Q` onto `ker Q`, with derivatives bounded independently of the size of the
neighbourhood.
-/

public section

open Filter Metric
open scoped ContDiff Topology

namespace TauCeti

/-- On a finite-dimensional real normed space there are compactly supported smooth maps `Φ n` with
`‖Φ n y‖ ≤ ‖y‖` and uniformly bounded derivatives, such that for every `y` the map `Φ n` is the
identity near `y` for large `n`. -/
theorem exists_seq_contDiff_hasCompactSupport_eventuallyEq_id (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] :
    ∃ (Φ : ℕ → F → F) (C : ℝ), (∀ n, ContDiff ℝ ∞ (Φ n)) ∧ (∀ n, HasCompactSupport (Φ n)) ∧
      (∀ n y, ‖Φ n y‖ ≤ ‖y‖) ∧ (∀ n y, ‖fderiv ℝ (Φ n) y‖ ≤ C) ∧
      ∀ y, ∀ᶠ n in atTop, Φ n =ᶠ[𝓝 y] id := by
  -- `Φ₀ = b · id` for a bump function `b`, and `Φ n` is `Φ₀` rescaled by `n + 1`.
  let b : ContDiffBump (0 : F) := ⟨1, 2, one_pos, one_lt_two⟩
  let Φ₀ : F → F := fun y ↦ b y • y
  have hΦ₀ : ContDiff ℝ ∞ Φ₀ := b.contDiff.smul contDiff_id
  have hΦ₀c : HasCompactSupport Φ₀ := b.hasCompactSupport.smul_right
  obtain ⟨C, hC⟩ := (hΦ₀.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hΦ₀c.fderiv ℝ)
  have hpos (n : ℕ) : (0 : ℝ) < n + 1 := n.cast_add_one_pos
  refine ⟨fun n y ↦ ((n : ℝ) + 1) • Φ₀ (((n : ℝ) + 1)⁻¹ • y), C, fun n ↦ ?_, fun n ↦ ?_,
    fun n y ↦ ?_, fun n y ↦ ?_, fun y ↦ ?_⟩
  · exact (hΦ₀.comp (contDiff_const_smul _)).const_smul _
  · exact (hΦ₀c.comp_homeomorph
      (Homeomorph.smulOfNeZero _ (inv_ne_zero (hpos n).ne'))).smul_left
  · simp only [Φ₀, smul_comm _ (b _), smul_inv_smul₀ (hpos n).ne', norm_smul,
      Real.norm_of_nonneg b.nonneg]
    exact mul_le_of_le_one_left (norm_nonneg y) b.le_one
  · have hd : DifferentiableAt ℝ (fun z ↦ Φ₀ (((n : ℝ) + 1)⁻¹ • z)) y :=
      (hΦ₀.comp (contDiff_const_smul _)).differentiable (by simp) y
    rw [fderiv_fun_const_smul hd, fderiv_comp_smul (f := Φ₀), smul_inv_smul₀ (hpos n).ne']
    exact hC _
  · obtain ⟨m, hm⟩ := exists_nat_gt ‖y‖
    filter_upwards [eventually_ge_atTop m] with n hn
    have hyn : ‖y‖ < (n : ℝ) + 1 :=
      hm.trans ((Nat.cast_le.2 hn).trans_lt (lt_add_one _))
    filter_upwards [continuous_norm.continuousAt.eventually_lt_const hyn] with z hz
    have hb : b (((n : ℝ) + 1)⁻¹ • z) = 1 := b.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hpos n).le)]
      exact inv_mul_le_one_of_le₀ hz.le (hpos n).le)
    simp only [Φ₀, hb, one_smul, smul_inv_smul₀ (hpos n).ne', id]

/-- **Collapsing neighbourhoods of the kernel of a linear map.** For a linear endomorphism `Q` of a
finite-dimensional real normed space there are smooth maps `ψ n` with uniformly bounded derivatives,
converging uniformly to the identity, such that `ψ n` is `y ↦ y - Q y` near every point of the
kernel of `Q`, and the identity near every other point for large `n`. -/
theorem exists_seq_contDiff_eventuallyEq_sub {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] (Q : F →L[ℝ] F) :
    ∃ (ψ : ℕ → F → F) (B D : ℝ), (∀ n, ContDiff ℝ ∞ (ψ n)) ∧ (∀ n y, ‖fderiv ℝ (ψ n) y‖ ≤ B) ∧
      (∀ n y, ‖ψ n y - y‖ ≤ D / (n + 1)) ∧
      (∀ n y, Q y = 0 → ψ n =ᶠ[𝓝 y] fun z ↦ z - Q z) ∧
      ∀ y, Q y ≠ 0 → ∀ᶠ n in atTop, ψ n =ᶠ[𝓝 y] id := by
  -- `H` is the identity near `0` and has compact support; `ψ n y = y - (n + 1)⁻¹ H ((n + 1) Q y)`.
  obtain ⟨Φ, C, hΦ, hΦc, -, hΦC, hΦid⟩ := exists_seq_contDiff_hasCompactSupport_eventuallyEq_id F
  obtain ⟨m, hm⟩ := (hΦid 0).exists
  obtain ⟨D, hD⟩ := (hΦc m).exists_bound_of_continuous (hΦ m).continuous
  obtain ⟨R, hR⟩ := (hΦc m).isCompact.isBounded.subset_closedBall 0
  have hpos (n : ℕ) : (0 : ℝ) < n + 1 := n.cast_add_one_pos
  have hd (n : ℕ) (y : F) : HasFDerivAt
      (fun y ↦ y - ((n : ℝ) + 1)⁻¹ • Φ m (((n : ℝ) + 1) • Q y))
      (.id ℝ F - (fderiv ℝ (Φ m) (((n : ℝ) + 1) • Q y)).comp Q) y := by
    have h := (((hΦ m).differentiable (by simp) _).hasFDerivAt.comp y
      (Q.hasFDerivAt.const_smul ((n : ℝ) + 1))).const_smul ((n : ℝ) + 1)⁻¹
    refine ((hasFDerivAt_id y).sub h).congr_fderiv ?_
    ext v
    simp [(hpos n).ne']
  refine ⟨fun n y ↦ y - ((n : ℝ) + 1)⁻¹ • Φ m (((n : ℝ) + 1) • Q y), 1 + C * ‖Q‖, D, fun n ↦ ?_,
    fun n y ↦ ?_, fun n y ↦ ?_, fun n y hy ↦ ?_, fun y hy ↦ ?_⟩
  · exact contDiff_id.sub (contDiff_const.smul ((hΦ m).comp (contDiff_const.smul Q.contDiff)))
  · rw [(hd n y).fderiv]
    refine (norm_sub_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_))
    gcongr
    exact hΦC _ _
  · rw [sub_sub_cancel_left, norm_neg, norm_smul, norm_inv, Real.norm_of_nonneg (hpos n).le,
      div_eq_inv_mul]
    gcongr
    exact hD _
  · have h : Tendsto (fun z ↦ ((n : ℝ) + 1) • Q z) (𝓝 y) (𝓝 0) :=
      (Q.continuous.const_smul _).tendsto' _ _ (by simp [hy])
    filter_upwards [h.eventually hm] with z hz
    rw [hz, id, inv_smul_smul₀ (hpos n).ne']
  · obtain ⟨N, hN⟩ := exists_nat_gt (R / ‖Q y‖)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hlt : R < ((n : ℝ) + 1) * ‖Q y‖ := (div_lt_iff₀ (norm_pos_iff.2 hy)).1
      (hN.trans ((Nat.cast_le.2 hn).trans_lt (lt_add_one _)))
    filter_upwards [((Q.continuous.norm.const_smul ((n : ℝ) + 1)).tendsto y).eventually
      (lt_mem_nhds hlt)] with z hz
    have h0 : Φ m (((n : ℝ) + 1) • Q z) = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ by
      have := mem_closedBall_zero_iff.1 (hR hmem)
      rw [norm_smul, Real.norm_of_nonneg (hpos n).le] at this
      exact this.not_gt hz
    simp [h0]

end TauCeti
