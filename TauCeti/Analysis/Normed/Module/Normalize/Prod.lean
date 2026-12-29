/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Analysis.Normed.Module.Normalize

/-!
# Mixed directions on a product sphere

A unit direction in each factor and the log ratio of the radii parametrize the part
of the unit sphere where both components are nonzero. As the log ratio tends to either end
of the real line, the direction tends to the axis of one factor.
-/

public section

open NormedSpace
open Real
open Filter Topology

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Normalization of a pair on the first axis is normalization of its first component. -/
@[simp] theorem _root_.NormedSpace.normalize_prodMk_zero (x : E) :
    NormedSpace.normalize (x, (0 : F)) = (NormedSpace.normalize x, 0) := by
  simp [NormedSpace.normalize, Prod.norm_def]

/-- Normalization of a pair on the second axis is normalization of its second component. -/
@[simp] theorem _root_.NormedSpace.normalize_zero_prodMk (y : F) :
    NormedSpace.normalize ((0 : E), y) = (0, NormedSpace.normalize y) := by
  simp [NormedSpace.normalize, Prod.norm_def]

/-- Normalize a pair after scaling its second component. For unit inputs the log ratio
of the second radius to the first is the supplied real parameter. -/
noncomputable def prodDirection (p : E × F × ℝ) : E × F :=
  NormedSpace.normalize (p.1, Real.exp p.2.2 • p.2.1)

/-- The exponential scaling formula for a mixed direction. -/
theorem prodDirection_def (p : E × F × ℝ) :
    prodDirection p = NormedSpace.normalize (p.1, Real.exp p.2.2 • p.2.1) := (rfl)

/-- The mixed direction lies on the unit sphere exactly off the common origin. -/
@[simp] theorem norm_prodDirection_eq_one_iff (p : E × F × ℝ) :
    ‖prodDirection p‖ = 1 ↔ p.1 ≠ 0 ∨ p.2.1 ≠ 0 := by
  rw [prodDirection_def, norm_normalize_eq_one_iff]
  simp [Prod.ext_iff, Real.exp_ne_zero]
  tauto

private theorem exists_prodDirection_eq_smul (x : E) (y : F) (r : ℝ) :
    ∃ c : ℝ, 0 < c ∧ prodDirection (x, y, r) = (c • x, c • Real.exp r • y) := by
  by_cases h : x ≠ 0 ∨ y ≠ 0
  swap
  · push Not at h
    refine ⟨1, one_pos, ?_⟩
    simp only [h.1, h.2, prodDirection_def, smul_zero]
    exact normalize_zero_eq_zero
  have hp : 0 < ‖(x, Real.exp r • y)‖ := by
    apply norm_pos_iff.mpr
    intro he
    rcases h with hx | hy
    · exact hx (congrArg Prod.fst he)
    · exact hy ((smul_eq_zero.mp (show Real.exp r • y = 0 from congrArg Prod.snd he)).resolve_left
        (Real.exp_ne_zero r))
  refine ⟨_, inv_pos.mpr hp, ?_⟩
  rw [prodDirection_def, NormedSpace.normalize, Prod.smul_mk]

/-- The first direction is independent of the second input and relative scale. -/
@[simp] theorem normalize_fst_prodDirection (x : E) (y : F) (r : ℝ) :
    NormedSpace.normalize (prodDirection (x, y, r)).1 = NormedSpace.normalize x := by
  obtain ⟨c, hc, he⟩ := exists_prodDirection_eq_smul x y r
  rw [he]
  exact normalize_smul_of_pos hc x

/-- Exponential scaling preserves the second direction. -/
@[simp] theorem normalize_snd_prodDirection (x : E) (y : F) (r : ℝ) :
    NormedSpace.normalize (prodDirection (x, y, r)).2 = NormedSpace.normalize y := by
  obtain ⟨c, hc, he⟩ := exists_prodDirection_eq_smul x y r
  rw [he]
  exact (normalize_smul_of_pos hc _).trans (normalize_smul_of_pos (exp_pos r) y)

/-- On nonzero inputs the relative scale translates the log ratio of the radii. -/
@[simp] theorem log_norm_snd_div_norm_fst_prodDirection {x : E} {y : F}
    (hx : x ≠ 0) (hy : y ≠ 0) (r : ℝ) :
    log (‖(prodDirection (x, y, r)).2‖ / ‖(prodDirection (x, y, r)).1‖) =
      r + log (‖y‖ / ‖x‖) := by
  obtain ⟨c, hc, he⟩ := exists_prodDirection_eq_smul x y r
  simp only [he, norm_smul, Real.norm_of_nonneg hc.le, Real.norm_of_nonneg (exp_pos r).le,
    mul_div_mul_left _ _ hc.ne']
  rw [mul_div_assoc, log_mul (exp_ne_zero r)
    (div_ne_zero (norm_ne_zero_iff.mpr hy) (norm_ne_zero_iff.mpr hx)), log_exp]

/-- The two directions and the log ratio reconstruct the normalized pair, even on the axes. -/
@[simp] theorem prodDirection_normalize (x : E) (y : F) :
    prodDirection (NormedSpace.normalize x, NormedSpace.normalize y, log (‖y‖ / ‖x‖)) =
      NormedSpace.normalize (x, y) := by
  by_cases hx : x = 0
  · subst x
    rw [prodDirection_def, normalize_zero_eq_zero, norm_zero, div_zero, log_zero,
      Real.exp_zero, one_smul, ← normalize_zero_prodMk, normalize_normalize]
  have hx' := norm_pos_iff.mpr hx
  have he : Real.exp (log (‖y‖ / ‖x‖)) • NormedSpace.normalize y = ‖x‖⁻¹ • y := by
    by_cases hy : y = 0
    · simp [hy]
    rw [exp_log (div_pos (norm_pos_iff.mpr hy) hx'), div_eq_inv_mul, mul_smul,
      norm_smul_normalize]
  dsimp only [prodDirection]
  have hn : NormedSpace.normalize x = ‖x‖⁻¹ • x := by
    rw [eq_inv_smul_iff₀ hx'.ne', norm_smul_normalize]
  rw [he, hn, ← Prod.smul_mk, normalize_smul_of_pos (inv_pos.mpr hx')]

/-- At the negative end only the first direction survives. -/
theorem tendsto_prodDirection_atBot {x : E} (hx : x ≠ 0) (y : F) :
    Tendsto (fun r ↦ prodDirection (x, y, r)) atBot (𝓝 (NormedSpace.normalize x, 0)) := by
  have h : Tendsto (fun r ↦ (x, Real.exp r • y)) atBot (𝓝 (x, (0 : F))) := by
    simpa using (tendsto_const_nhds (x := x)).prodMk_nhds
      (Real.tendsto_exp_atBot.smul (tendsto_const_nhds (x := y)))
  simpa [prodDirection_def] using
    h.normalize (fun e ↦ hx (congrArg Prod.fst e))

/-- At the positive end only the second direction survives. -/
theorem tendsto_prodDirection_atTop (x : E) {y : F} (hy : y ≠ 0) :
    Tendsto (fun r ↦ prodDirection (x, y, r)) atTop (𝓝 (0, NormedSpace.normalize y)) := by
  have h : Tendsto (fun r ↦ (Real.exp (-r) • x, y)) atTop (𝓝 ((0 : E), y)) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.smul
      (tendsto_const_nhds (x := x))).prodMk_nhds (tendsto_const_nhds (x := y))
  have he (r : ℝ) : prodDirection (x, y, r) = NormedSpace.normalize (Real.exp (-r) • x, y) := by
    rw [prodDirection_def, ← normalize_smul_of_pos (Real.exp_pos (-r)) (x, Real.exp r • y)]
    simp [Real.exp_neg, Real.exp_ne_zero]
  simpa [he] using
    h.normalize (fun e ↦ hy (congrArg Prod.snd e))

end TauCeti
