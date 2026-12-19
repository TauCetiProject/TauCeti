/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Calculus.Deriv.MeanValue

/-!
# Quadratic remainders at a corner

Suppose `K(t) = C - D |t| + o(|t|)` near `0` and `K` is twice continuously differentiable on
`(0, 1]` with bounded second derivative there. Then `K 0 = C`, the linear expansion of `K` at
`0⁺` has a quadratic remainder, `|K(t) - (C - D t)| ≤ A t²` on `[0, 1]`, and the second
differences of `K` on `[0, 1]` with step `h` are at most `A h²`, for one constant `A`
(`TauCeti.exists_sq_bounds_of_isLittleO_of_contDiffOn`). Such covariances, with a corner at the
origin, arise for stationary processes whose paths are continuous but not differentiable.

The remainder bound comes from a dyadic summation (`TauCeti.abs_le_mul_sq_of_abs_div_sub_div_le`):
if `φ s / s → 0` as `s → 0⁺` and consecutive dyadic slopes satisfy
`|φ (2 s) / (2 s) - φ s / s| ≤ M s`, then `|φ t| ≤ M t²` on `(0, 1]`. For
`φ s = K s - (C - D s)` the left side is a second difference of `K` divided by `2 s`, which
`TauCeti.abs_add_sub_two_mul_add_le` bounds.

## Main results

* `TauCeti.abs_le_mul_sq_of_abs_div_sub_div_le`: dyadic increments of `φ s / s` of size `M s`,
  together with `φ s / s → 0`, give `|φ t| ≤ M t²`.
* `TauCeti.exists_sq_bounds_of_isLittleO_of_contDiffOn`: `K 0 = C` and the quadratic remainder
  bounds above.
-/

public section

open Filter Topology Asymptotics
open Set (Icc Ioc)

namespace TauCeti

/-- If `φ s / s → 0` as `s → 0⁺` and `|φ (2 s) / (2 s) - φ s / s| ≤ M s` for `0 < s ≤ 1 / 2`, then
`|φ t| ≤ M t²` for `0 < t ≤ 1`: sum the increments of `φ s / s` over the points `t / 2 ^ k`. -/
theorem abs_le_mul_sq_of_abs_div_sub_div_le {φ : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hlim : Tendsto (fun s ↦ φ s / s) (𝓝[>] 0) (𝓝 0))
    (hstep : ∀ s, 0 < s → 2 * s ≤ 1 → |φ (2 * s) / (2 * s) - φ s / s| ≤ M * s)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) : |φ t| ≤ M * t ^ 2 := by
  have hiter (k : ℕ) :
      |φ t / t - φ (t * (1 / 2) ^ k) / (t * (1 / 2) ^ k)| ≤ M * t * (1 - (1 / 2) ^ k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hs : 0 < t * (1 / 2) ^ (k + 1) := by positivity
      have h2s : 2 * (t * (1 / 2) ^ (k + 1)) = t * (1 / 2) ^ k := by
        rw [pow_succ]
        ring
      have hle : t * (1 / 2) ^ k ≤ 1 := by
        calc t * (1 / 2) ^ k ≤ 1 * 1 :=
              mul_le_mul ht1 (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity) zero_le_one
          _ = 1 := one_mul 1
      have h := hstep _ hs (h2s ▸ hle)
      rw [h2s] at h
      calc _ ≤ |φ t / t - φ (t * (1 / 2) ^ k) / (t * (1 / 2) ^ k)| +
            |φ (t * (1 / 2) ^ k) / (t * (1 / 2) ^ k) -
              φ (t * (1 / 2) ^ (k + 1)) / (t * (1 / 2) ^ (k + 1))| := abs_sub_le _ _ _
        _ ≤ M * t * (1 - (1 / 2) ^ k) + M * (t * (1 / 2) ^ (k + 1)) := add_le_add ih h
        _ = M * t * (1 - (1 / 2) ^ (k + 1)) := by
          rw [pow_succ]
          ring
  have hu : Tendsto (fun k : ℕ ↦ t * (1 / 2) ^ k) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k ↦ Set.mem_Ioi.2 (by positivity)⟩
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul t
  have hl := ((hlim.comp hu).abs).const_add (M * t)
  rw [abs_zero, add_zero] at hl
  have hρ : |φ t / t| ≤ M * t := by
    refine ge_of_tendsto' hl fun k ↦ ?_
    have h1 := abs_sub_abs_le_abs_sub (φ t / t) (φ (t * (1 / 2) ^ k) / (t * (1 / 2) ^ k))
    have h2 : M * t * (1 - (1 / 2) ^ k) ≤ M * t := by
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k, mul_nonneg hM ht0.le]
    simp only [Function.comp_apply]
    linarith [hiter k]
  rw [abs_div, abs_of_pos ht0, div_le_iff₀ ht0] at hρ
  linarith

/-- **Expansion at the origin.** If `K(t) = C - D |t| + o(|t|)` and `K` is twice
continuously differentiable on `(0, 1]` with bounded second derivative there, then `K 0 = C`,
`|K(t) - (C - D t)| ≤ A t²` on `[0, 1]` and `|K(x + h) - 2 K(x) + K(x - h)| ≤ A h²` whenever
`0 ≤ x - h` and `x + h ≤ 1`, for one constant `A`. -/
theorem exists_sq_bounds_of_isLittleO_of_contDiffOn {K : ℝ → ℝ} {C D : ℝ}
    (hK : (fun t ↦ K t - (C - D * |t|)) =o[𝓝 0] fun t ↦ t)
    (hK2 : ContDiffOn ℝ 2 K (Ioc 0 1))
    (hK2b : ∃ M, ∀ t ∈ Ioc (0 : ℝ) 1, |iteratedDerivWithin 2 K (Ioc 0 1) t| ≤ M) :
    K 0 = C ∧ ∃ A, (∀ t ∈ Icc (0 : ℝ) 1, |K t - (C - D * t)| ≤ A * t ^ 2) ∧
      ∀ x h, 0 ≤ h → 0 ≤ x - h → x + h ≤ 1 → |K (x + h) - 2 * K x + K (x - h)| ≤ A * h ^ 2 := by
  obtain ⟨M, hM⟩ := hK2b
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 1 ⟨one_pos, le_rfl⟩)
  -- `K 0 = C`, and `K` is continuous on `[0, 1]`.
  have hC : K 0 = C := by
    simpa [sub_eq_zero] using (hK.isBigO.eq_zero_imp).self_of_nhds rfl
  have hcont0 : ContinuousAt K 0 := by
    have h1 : Tendsto (fun t ↦ K t - (C - D * |t|)) (𝓝 0) (𝓝 0) := hK.trans_tendsto tendsto_id
    have hc : Continuous (fun t : ℝ ↦ C - D * |t|) := by fun_prop
    simpa [ContinuousAt, hC] using h1.add (hc.tendsto 0)
  have hcont : ContinuousOn K (Icc 0 1) := by
    intro x hx
    rcases hx.1.eq_or_lt with rfl | hpos
    · exact hcont0.continuousWithinAt
    refine (hK2.continuousOn x ⟨hpos, hx.2⟩).mono_of_mem_nhdsWithin ?_
    exact mem_nhdsWithin.2 ⟨Set.Ioi 0, isOpen_Ioi, hpos, fun y hy ↦ ⟨hy.1, hy.2.2⟩⟩
  have hsd := fun x h (hh : 0 ≤ h) (h0 : 0 ≤ x - h) (h1 : x + h ≤ 1) ↦
    abs_add_sub_two_mul_add_le hcont hK2 hM hh h0 h1
  refine ⟨hC, M, fun t ht ↦ ?_, hsd⟩
  rcases ht.1.eq_or_lt with rfl | htpos
  · simp [hC]
  -- For `φ s = K s - (C - D s)`, the second difference at `(s, s)` is `φ (2 s) - 2 φ s`.
  refine (abs_le_mul_sq_of_abs_div_sub_div_le (φ := fun s ↦ K s - (C - D * s)) hM0 ?_
    (fun s hs hs1 ↦ ?_) htpos ht.2)
  · refine (hK.tendsto_div_nhds_zero.mono_left nhdsWithin_le_nhds).congr'
      (eventually_nhdsWithin_of_forall fun s (hs : 0 < s) ↦ ?_)
    simp only [abs_of_pos hs]
  · have h := hsd s s hs.le (by simp) (by linarith)
    rw [sub_self, hC, ← two_mul] at h
    have heq : (K (2 * s) - (C - D * (2 * s))) / (2 * s) - (K s - (C - D * s)) / s =
        (K (2 * s) - 2 * K s + C) / (2 * s) := by
      field_simp
      ring
    rw [heq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * s), div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hM0 (sq_nonneg s)]

end TauCeti
