/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Lipschitz estimates up to a level set

Let `φ` be a real function with a nonzero strict derivative at `x`, and let `s` agree near `x` with
`{y | 0 ≤ φ y}`. If `φ x = 0`, then `s` is the region on one side of a hypersurface, and need not be
convex near `x` in any sense. Nevertheless two points `a`, `b` of `s` near `x` are joined in `s` by
a path of length at most a constant times `‖b - a‖`: move from `a` and from `b` by a multiple of
`‖b - a‖` in a direction in which `φ` increases, and join the two end points by a segment. Hence
functions which are `C¹` within `s` at `x` are Lipschitz on `s` near `x`.

It follows that a `C¹` function on `s` which is nonnegative where `φ` vanishes is bounded below by
`-K φ` near `x`.

## Main results

* `ContDiffWithinAt.exists_lipschitzOnWith_of_nonneg`: the Lipschitz estimate. Mathlib's
  `ContDiffWithinAt.exists_lipschitzOnWith` has the same conclusion for convex `s`.
* `ContDiffWithinAt.exists_eventually_neg_mul_le`: the lower bound `-K φ`.
-/

public section

open Filter Metric Set Topology
open scoped NNReal

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {φ : E → ℝ} {φ' : E →L[ℝ] ℝ} {s : Set E} {x : E}

/-- Let `φ` have the nonzero strict derivative `φ'` at `x`. Then there are a direction `w` and a
constant `L` such that near `x` the function `φ` increases with speed at least `1` along `w`, and
decreases by at most `L ‖d‖` under any displacement `d`. -/
private theorem exists_direction (hφ : HasStrictFDerivAt φ φ' x) (h₀ : φ' ≠ 0) :
    ∃ (w : E) (L : ℝ≥0), ∃ r > 0,
      (∀ a ∈ ball x r, ∀ τ ≥ 0, a + τ • w ∈ ball x r → φ a + τ ≤ φ (a + τ • w)) ∧
        ∀ a ∈ ball x r, ∀ b ∈ ball x r, φ a - L * ‖b - a‖ ≤ φ b := by
  obtain ⟨u, hu⟩ := ContinuousLinearMap.exists_ne_zero h₀
  obtain ⟨w, hw⟩ : ∃ w, φ' w = 2 :=
    ⟨(2 * (φ' u)⁻¹) • u, by rw [map_smul, smul_eq_mul, inv_mul_cancel_right₀ hu]⟩
  have hε : 0 < (‖w‖ + 1)⁻¹ := by positivity
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hφ.isLittleO.def hε)
  have hest : ∀ a ∈ ball x r, ∀ b ∈ ball x r,
      |φ b - φ a - φ' (b - a)| ≤ (‖w‖ + 1)⁻¹ * ‖b - a‖ := fun a ha b hb ↦
    hball (b, a) (ball_prod_same x x r ▸ ⟨hb, ha⟩)
  refine ⟨w, ‖φ'‖₊ + (‖w‖₊ + 1)⁻¹, r, hr, fun a ha τ hτ hb ↦ ?_, fun a ha b hb ↦ ?_⟩
  · have h := (abs_le.1 (hest a ha _ hb)).1
    have hle : (‖w‖ + 1)⁻¹ * (τ * ‖w‖) ≤ τ := by
      rw [inv_mul_le_iff₀ (by positivity)]
      nlinarith
    rw [add_sub_cancel_left, map_smul, hw, norm_smul, Real.norm_of_nonneg hτ, smul_eq_mul] at h
    linarith
  · have h := (abs_le.1 (hest a ha b hb)).1
    have h' := (abs_le.1 ((Real.norm_eq_abs _).symm.trans_le (φ'.le_opNorm (b - a)))).1
    push_cast
    linarith

/-- A function which is `C¹` within `s` at `x` has differences bounded by `M ‖d - c‖` over the
segments `[c, d]` contained in `s` and close to `x`. -/
private theorem exists_norm_sub_le_of_segment_subset {f : E → F}
    (hf : ContDiffWithinAt ℝ 1 f s x) : ∃ M : ℝ≥0, ∃ r > 0, ∀ c d : E,
      segment ℝ c d ⊆ s ∩ ball x r → ‖f d - f c‖ ≤ M * ‖d - c‖ := by
  obtain ⟨u, hu, -, f', hf', hcont⟩ :=
    (contDiffWithinAt_succ_iff_hasFDerivWithinAt (n := 0) (by simp)).1 (by simpa using hf)
  have hM : ∀ᶠ y in 𝓝[insert x s] x, ‖f' y‖₊ ≤ ‖f' x‖₊ + 1 :=
    (hcont.continuousWithinAt.mono_of_mem_nhdsWithin hu).nnNorm.eventually_le_const
      (lt_add_one _)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (eventually_nhdsWithin_iff.1 (hM.and (eventually_mem_set.2 hu)))
  have hmem {c d : E} (h : segment ℝ c d ⊆ s ∩ ball x r) {y : E} (hy : y ∈ segment ℝ c d) :=
    hball y (h hy).2 (mem_insert_of_mem x (h hy).1)
  exact ⟨‖f' x‖₊ + 1, r, hr, fun c d h ↦
    (convex_segment c d).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun y hy ↦ (hf' y (hmem h hy).2).mono fun z hz ↦ (hmem h hz).2)
      (fun y hy ↦ NNReal.coe_le_coe.2 (hmem h hy).1) (left_mem_segment ℝ c d)
      (right_mem_segment ℝ c d)⟩

/-- **Short paths on one side of a level set.** Let `φ` have a nonzero strict derivative at `x`, and
let `s` agree near `x` with `{y | 0 ≤ φ y}`. Two points `a`, `b` of `s` near `x` are joined in `s`,
close to `x`, by the segments through `a + σ w` and `b + σ w`, for a fixed direction `w` and some
`σ ≤ L ‖b - a‖`. -/
private theorem exists_segment_subset (hφ : HasStrictFDerivAt φ φ' x) (h₀ : φ' ≠ 0)
    (hs : ∀ᶠ y in 𝓝 x, y ∈ s ↔ 0 ≤ φ y) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (w : E) (L : ℝ≥0), ∃ δ > 0, ∀ a ∈ s ∩ ball x δ, ∀ b ∈ s ∩ ball x δ, ∃ σ : ℝ, 0 ≤ σ ∧
      σ ≤ L * ‖b - a‖ ∧ segment ℝ a (a + σ • w) ⊆ s ∩ ball x ρ ∧
      segment ℝ b (b + σ • w) ⊆ s ∩ ball x ρ ∧
      segment ℝ (a + σ • w) (b + σ • w) ⊆ s ∩ ball x ρ := by
  obtain ⟨w, L, r, hr, hup, hdown⟩ := exists_direction hφ h₀
  have hr' : ∀ᶠ y in 𝓝 x, y ∈ ball x r := ball_mem_nhds x hr
  have hρ' : ∀ᶠ y in 𝓝 x, y ∈ ball x ρ := ball_mem_nhds x hρ
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hr'.and (hρ'.and hs))
  have hδ : 0 < R / (2 * (L * ‖w‖) + 3) := by positivity
  have hδR : R / (2 * (L * ‖w‖) + 3) * (2 * (L * ‖w‖) + 3) = R :=
    div_mul_cancel₀ _ (by positivity)
  set δ := R / (2 * (L * ‖w‖) + 3)
  refine ⟨w, L, δ, hδ, fun a ha b hb ↦ ⟨L * ‖b - a‖, by positivity, le_rfl, ?_⟩⟩
  have hab : ‖b - a‖ < 2 * δ := by
    linarith [dist_eq_norm b a, dist_triangle_right b a x, mem_ball.1 ha.2, mem_ball.1 hb.2]
  have hσ : 0 ≤ L * ‖b - a‖ := by positivity
  have hσw : L * ‖b - a‖ * ‖w‖ ≤ 2 * δ * (L * ‖w‖) := by
    calc L * ‖b - a‖ * ‖w‖ = ‖b - a‖ * (L * ‖w‖) := by ring
      _ ≤ _ := by gcongr
  set σ : ℝ := L * ‖b - a‖
  -- All points used are in the ball of radius `R`.
  have hin {y z : E} (hy : y ∈ ball x δ) {τ : ℝ} (hτ : τ ∈ Icc 0 σ) (hz : ‖z‖ ≤ ‖b - a‖) :
      y + τ • w + z ∈ ball x R := by
    rw [mem_ball_iff_norm] at hy ⊢
    have h₁ : ‖τ • w‖ ≤ σ * ‖w‖ := by
      rw [norm_smul, Real.norm_of_nonneg hτ.1]
      gcongr
      exact hτ.2
    calc ‖y + τ • w + z - x‖ = ‖(y - x) + τ • w + z‖ := by congr 1; abel
      _ ≤ ‖y - x‖ + ‖τ • w‖ + ‖z‖ := norm_add₃_le
      _ < R := by linarith
  have hup' {y : E} (hy : y ∈ s ∩ ball x δ) {τ : ℝ} (hτ : τ ∈ Icc 0 σ) :
      y + τ • w ∈ ball x R ∧ τ ≤ φ (y + τ • w) := by
    have h₁ : y + τ • w ∈ ball x R := by simpa using hin hy.2 hτ (z := 0) (by simp)
    have h₂ : y ∈ ball x R := by simpa using hin hy.2 ⟨le_rfl, hσ⟩ (z := 0) (by simp)
    exact ⟨h₁, by linarith [hup y (hball y h₂).1 τ hτ.1 (hball _ h₁).1, (hball y h₂).2.2.1 hy.1]⟩
  have hside {y : E} (hy : y ∈ s ∩ ball x δ) : segment ℝ y (y + σ • w) ⊆ s ∩ ball x ρ := by
    rw [segment_eq_image']
    rintro _ ⟨θ, hθ, rfl⟩
    obtain ⟨hz, hle⟩ := hup' hy ⟨mul_nonneg hθ.1 hσ, mul_le_of_le_one_left hσ hθ.2⟩
    simp only [add_sub_cancel_left, smul_smul]
    exact ⟨(hball _ hz).2.2.2 ((mul_nonneg hθ.1 hσ).trans hle), (hball _ hz).2.1⟩
  refine ⟨hside ha, hside hb, ?_⟩
  rw [segment_eq_image', add_sub_add_right_eq_sub]
  rintro _ ⟨θ, hθ, rfl⟩
  have hθb : ‖θ • (b - a)‖ ≤ ‖b - a‖ := by
    rw [norm_smul, Real.norm_of_nonneg hθ.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hθ.2
  have hz := hin ha.2 ⟨hσ, le_rfl⟩ hθb
  obtain ⟨hz', hle⟩ := hup' ha ⟨hσ, le_rfl⟩
  have h := hdown _ (hball _ hz').1 _ (hball _ hz).1
  rw [add_sub_cancel_left] at h
  exact ⟨(hball _ hz).2.2.2 (by linarith [mul_le_mul_of_nonneg_left hθb L.coe_nonneg]),
    (hball _ hz).2.1⟩

/-- **Lipschitz estimate up to a level set.** Let `φ` have a nonzero strict derivative at `x`, and
let `s` agree near `x` with `{y | 0 ≤ φ y}`. A function which is `C¹` within `s` at `x` is Lipschitz
on the part of `s` in a neighbourhood of `x`. -/
theorem _root_.ContDiffWithinAt.exists_lipschitzOnWith_of_nonneg {f : E → F}
    (hf : ContDiffWithinAt ℝ 1 f s x) (hφ : HasStrictFDerivAt φ φ' x) (h₀ : φ' ≠ 0)
    (hs : ∀ᶠ y in 𝓝 x, y ∈ s ↔ 0 ≤ φ y) :
    ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K f (s ∩ U) := by
  obtain ⟨M, ρ, hρ, hseg⟩ := exists_norm_sub_le_of_segment_subset hf
  obtain ⟨w, L, δ, hδ, hpath⟩ := exists_segment_subset hφ h₀ hs hρ
  refine ⟨M * (2 * (L * ‖w‖₊) + 1), ball x δ, ball_mem_nhds x hδ,
    lipschitzOnWith_iff_norm_sub_le.2 fun b hb a ha ↦ ?_⟩
  obtain ⟨σ, hσ, hσL, h₁, h₂, h₃⟩ := hpath a ha b hb
  replace h₁ := hseg _ _ h₁
  replace h₂ := hseg _ _ h₂
  replace h₃ := hseg _ _ h₃
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hσ] at h₁ h₂
  rw [add_sub_add_right_eq_sub] at h₃
  have hM : M * (σ * ‖w‖) ≤ M * (L * ‖b - a‖ * ‖w‖) := by gcongr
  calc ‖f b - f a‖ = ‖-(f (b + σ • w) - f b) + (f (b + σ • w) - f (a + σ • w)) +
        (f (a + σ • w) - f a)‖ := by congr 1; abel
    _ ≤ ‖f (b + σ • w) - f b‖ + ‖f (b + σ • w) - f (a + σ • w)‖ + ‖f (a + σ • w) - f a‖ := by
      simpa only [norm_neg] using norm_add₃_le (a := -(f (b + σ • w) - f b))
    _ ≤ M * (L * ‖b - a‖ * ‖w‖) + M * ‖b - a‖ + M * (L * ‖b - a‖ * ‖w‖) := by linarith
    _ = _ := by push_cast; ring

/-- **A lower bound near a level set.** Let `φ` vanish at `x` with a nonzero strict derivative, and
let `s` agree near `x` with `{y | 0 ≤ φ y}`. If `g` is `C¹` within `s` at `x` and is nonnegative at
the zeros of `φ` near `x`, then `-K φ ≤ g` on `s` near `x` for some constant `K`. -/
theorem _root_.ContDiffWithinAt.exists_eventually_neg_mul_le {g : E → ℝ}
    (hg : ContDiffWithinAt ℝ 1 g s x) (hφ : HasStrictFDerivAt φ φ' x) (h₀ : φ' ≠ 0)
    (hφx : φ x = 0) (hs : ∀ᶠ y in 𝓝 x, y ∈ s ↔ 0 ≤ φ y) (hg₀ : ∀ᶠ y in 𝓝 x, φ y = 0 → 0 ≤ g y) :
    ∃ K : ℝ≥0, ∀ᶠ y in 𝓝[s] x, -(K * φ y) ≤ g y := by
  obtain ⟨K, U, hU, hK⟩ := hg.exists_lipschitzOnWith_of_nonneg hφ h₀ hs
  obtain ⟨w, L, r, hr, hup, hdown⟩ := exists_direction hφ h₀
  have hr' : ∀ᶠ y in 𝓝 x, y ∈ ball x r := ball_mem_nhds x hr
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hr'.and ((eventually_mem_set.2 hU).and (hs.and hg₀)))
  have hlim : Tendsto (fun y ↦ ‖y - x‖ + φ y * ‖w‖) (𝓝 x) (𝓝 0) := by
    have h : ContinuousAt (fun y ↦ ‖y - x‖ + φ y * ‖w‖) x :=
      (by fun_prop : ContinuousAt (fun y ↦ ‖y - x‖) x).add (hφ.continuousAt.mul_const _)
    simpa [ContinuousAt, hφx] using h
  refine ⟨K * ‖w‖₊, ?_⟩
  filter_upwards [nhdsWithin_le_nhds (hlim.eventually_lt_const hρ), self_mem_nhdsWithin,
    nhdsWithin_le_nhds (ball_mem_nhds x hρ)] with y hy hys hyρ
  have hφy : 0 ≤ φ y := (hball y hyρ).2.2.1.1 hys
  have hmem : ∀ σ ∈ Icc 0 (φ y), y - σ • w ∈ ball x ρ := fun σ hσ ↦ by
    rw [mem_ball_iff_norm, sub_right_comm]
    refine (norm_sub_le _ _).trans_lt (lt_of_le_of_lt ?_ hy)
    rw [norm_smul, Real.norm_of_nonneg hσ.1]
    gcongr
    exact hσ.2
  -- Going back from `y` along `w` one meets the level set `{φ = 0}` at a distance at most
  -- `φ y * ‖w‖`.
  have hcont : ContinuousOn (fun σ : ℝ ↦ φ (y - σ • w)) (Icc 0 (φ y)) := by
    have hLip : LipschitzOnWith L φ (ball x ρ) := LipschitzOnWith.of_le_add_mul L fun a ha b hb ↦ by
      have h := hdown a (hball a ha).1 b (hball b hb).1
      rw [dist_comm, dist_eq_norm]
      linarith
    exact hLip.continuousOn.comp (by fun_prop) hmem
  have hend : φ (y - φ y • w) ≤ 0 := by
    have h := hup (y - φ y • w) (hball _ (hmem _ ⟨hφy, le_rfl⟩)).1 (φ y) hφy
      (by simpa using (hball y hyρ).1)
    rw [sub_add_cancel] at h
    linarith
  obtain ⟨σ, hσ, hσ₀⟩ := intermediate_value_Icc' hφy hcont ⟨hend, by simpa using hφy⟩
  simp only at hσ₀
  obtain ⟨-, hzU, hzs, hz₀⟩ := hball _ (hmem σ hσ)
  have h := hK.norm_sub_le ⟨hzs.2 hσ₀.ge, hzU⟩ ⟨hys, (hball y hyρ).2.1⟩
  have h' : ‖y - σ • w - y‖ ≤ φ y * ‖w‖ := by
    rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hσ.1]
    gcongr
    exact hσ.2
  have h'' : K * ‖y - σ • w - y‖ ≤ K * (φ y * ‖w‖) := by gcongr
  have hge := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le h)
  push_cast
  linarith [hz₀ hσ₀]

end TauCeti
