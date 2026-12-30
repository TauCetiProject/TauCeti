/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Taylor expansion in a fixed direction, uniformly on a compact convex set

Let `f` be of class `C^n` on a compact convex set `S` with unique derivatives, and let `v` be a
fixed vector. Along `v` the function has a Taylor expansion
`f (x + r v) = ∑_{k < n} r^k d_k(x) + O(r^n)` whose coefficients `d_k` are continuous on `S` and
whose remainder is bounded uniformly in all `x ∈ S` and `r ≥ 0` with `x + r v ∈ S`. The set `S`
may have a boundary and `x` may lie on it.

This is the form of Taylor's theorem needed for a kernel `K (t, s)` that is expanded in one
variable and integrated in the other: the coefficients are then continuous functions of the
variable of integration, and the remainder can be integrated.
-/

public section

open Set

/-- **Uniform Taylor expansion in a direction.** Let `f` be of class `C^n` on a compact convex set
`S` with unique derivatives, and let `v` be a vector. There are functions `d k`, continuous on `S`,
and a constant `M` with `‖d k x‖ ≤ M` on `S` for every `k`, such that
`‖f (x + r v) - ∑_{k < n} r^k d k x‖ ≤ M r^n` whenever `r ≥ 0` and both `x` and `x + r v` lie
in `S`. -/
theorem ContDiffOn.exists_continuousOn_norm_sub_sum_pow_smul_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set E}
    {n : ℕ} {f : E → F} (hf : ContDiffOn ℝ n f S) (hS : IsCompact S) (hconv : Convex ℝ S)
    (huniq : UniqueDiffOn ℝ S) (v : E) :
    ∃ d : ℕ → E → F, (∀ k, ContinuousOn (d k) S) ∧ ∃ M : ℝ, (∀ k, ∀ x ∈ S, ‖d k x‖ ≤ M) ∧
      ∀ x ∈ S, ∀ r ≥ (0 : ℝ), x + r • v ∈ S →
        ‖f (x + r • v) - ∑ k ∈ Finset.range n, r ^ k • d k x‖ ≤ M * r ^ n := by
  obtain ⟨M₀, hM₀⟩ := hS.exists_bound_of_continuousOn hf.continuousOn
  induction n generalizing f M₀ with
  | zero =>
    refine ⟨fun _ _ ↦ 0, fun _ ↦ continuousOn_const, M₀, fun _ x hx ↦ ?_, fun x _ r _ hr ↦ ?_⟩
    · simpa using (norm_nonneg _).trans (hM₀ x hx)
    · simpa using hM₀ _ hr
  | succ n ih =>
    rw [Nat.cast_succ] at hf
    obtain ⟨f', hf', hd⟩ :=
      ((contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn huniq).1 hf).2
    have hg : ContDiffOn ℝ n (fun x ↦ f' x v) S := hf'.clm_apply contDiffOn_const
    obtain ⟨M₁, hM₁⟩ := hS.exists_bound_of_continuousOn hg.continuousOn
    obtain ⟨d, hdc, M, hdM, hM⟩ := ih hg M₁ hM₁
    -- Integrate the expansion of the directional derivative.
    refine ⟨fun | 0 => f | k + 1 => fun x ↦ ((k : ℝ) + 1)⁻¹ • d k x, ?_, max M₀ M, ?_,
      fun x hx r hr hxr ↦ ?_⟩
    · rintro (_ | k)
      exacts [hf.continuousOn, (hdc k).const_smul _]
    · rintro (_ | k) x hx
      · exact (hM₀ x hx).trans (le_max_left _ _)
      · refine le_trans ?_ ((hdM k x hx).trans (le_max_right _ _))
        rw [norm_smul, norm_inv, Real.norm_of_nonneg (by positivity)]
        exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (by simp))
    have hseg {ρ : ℝ} (hρ : ρ ∈ Icc 0 r) : x + ρ • v ∈ S := by
      rcases hr.eq_or_lt with rfl | hr
      · rwa [le_antisymm hρ.2 hρ.1]
      have h := hconv.add_smul_mem hx hxr ⟨div_nonneg hρ.1 hr.le, div_le_one_of_le₀ hρ.2 hr.le⟩
      rwa [smul_smul, div_mul_cancel₀ _ hr.ne'] at h
    have hφ (ρ : ℝ) (hρ : ρ ∈ Icc 0 r) : HasDerivWithinAt
        (fun ρ ↦ f (x + ρ • v) - ∑ k ∈ Finset.range n, ρ ^ (k + 1) • ((k : ℝ) + 1)⁻¹ • d k x)
        (f' (x + ρ • v) v - ∑ k ∈ Finset.range n, ρ ^ k • d k x) (Icc 0 r) ρ := by
      refine HasDerivWithinAt.sub ?_ (HasDerivWithinAt.fun_sum fun k _ ↦ ?_)
      · have h : HasDerivWithinAt (fun ρ : ℝ ↦ x + ρ • v) v (Icc 0 r) ρ := by
          simpa using ((hasDerivWithinAt_id ρ (Icc 0 r)).smul_const v).const_add x
        exact (hd _ (hseg hρ)).comp_hasDerivWithinAt ρ h fun σ hσ ↦ hseg hσ
      · have h := (hasDerivAt_pow (k + 1) ρ).hasDerivWithinAt (s := Icc 0 r)
          |>.smul_const (((k : ℝ) + 1)⁻¹ • d k x)
        refine h.congr_deriv ?_
        rw [smul_smul, Nat.cast_succ, Nat.add_sub_cancel, mul_right_comm,
          mul_inv_cancel₀ (by positivity), one_mul]
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (C := max M₀ M * r ^ n) hφ
      (fun ρ hρ ↦ ?_) r (right_mem_Icc.2 hr)
    · simp only [zero_smul, add_zero, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        not_false_eq_true, zero_pow, Finset.sum_const_zero, sub_zero] at h
      rw [Finset.sum_range_succ', pow_succ, ← mul_assoc]
      simpa only [pow_zero, one_smul, sub_add_eq_sub_sub, sub_right_comm] using h
    · have h0 := (norm_nonneg _).trans (hdM 0 x hx)
      exact (hM x hx ρ hρ.1 (hseg (Ico_subset_Icc_self hρ))).trans
        (mul_le_mul (le_max_right _ _) (pow_le_pow_left₀ hρ.1 hρ.2.le n) (pow_nonneg hρ.1 n)
          (h0.trans (le_max_right _ _)))
