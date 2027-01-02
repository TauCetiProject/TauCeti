/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Vanishing integrals of sequences with decreasing norms

The integral in Mathlib is zero for a nonintegrable function. Once one term
is integrable, its norm dominates all later terms. This gives convergence
to zero without assuming measurability, in particular for powers of a
function strictly contractive on the support of a given field.
-/

public section

open Filter MeasureTheory
open scoped Topology

namespace MeasureTheory

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- If the norms decrease almost everywhere and the sequence tends to zero
almost everywhere, its integrals tend to zero. Terms that are not integrable
have zero integral by convention. -/
theorem tendsto_integral_zero_of_antitone_norm {F : ℕ → X → E}
    (hanti : ∀ᵐ x ∂μ, Antitone fun n ↦ ‖F n x‖)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ F n x) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, F n x ∂μ) atTop (𝓝 0) := by
  classical
  by_cases h : ∃ m, Integrable (F m) μ
  · obtain ⟨m, hm⟩ := h
    let G (n : ℕ) (x : X) := if Integrable (F n) μ then F n x else 0
    have he (n : ℕ) : ∫ x, G n x ∂μ = ∫ x, F n x ∂μ := by
      by_cases hn : Integrable (F n) μ
      · simp only [G, ite_eq_left hn]
      · simp only [G, ite_eq_right hn, integral_zero, integral_undef hn]
    have hg (n : ℕ) : AEStronglyMeasurable (G n) μ := by
      by_cases hn : Integrable (F n) μ
      · simpa only [G, ite_eq_left hn] using hn.aestronglyMeasurable
      · simp only [G, ite_eq_right hn]
        exact aestronglyMeasurable_const
    have hb : ∀ᶠ n in atTop, ∀ᵐ x ∂μ, ‖G n x‖ ≤ ‖F m x‖ := by
      filter_upwards [eventually_ge_atTop m] with n hmn
      filter_upwards [hanti] with x hx
      unfold G
      split
      · exact hx hmn
      · rw [norm_zero]
        exact norm_nonneg _
    have hl : ∀ᵐ x ∂μ, Tendsto (fun n ↦ G n x) atTop (𝓝 0) := by
      filter_upwards [hlim] with x hx
      exact hx.if' (p := fun n ↦ Integrable (F n) μ) tendsto_const_nhds
    simpa only [he, integral_zero] using
      tendsto_integral_filter_of_dominated_convergence (F := G) (f := fun _ ↦ (0 : E))
        (fun x ↦ ‖F m x‖) (Eventually.of_forall hg) hb hm.norm hl
  · have he (n : ℕ) : ∫ x, F n x ∂μ = 0 :=
      integral_undef (fun hn ↦ h ⟨n, hn⟩)
    simp only [he]
    exact tendsto_const_nhds

/-- Powers of a scalar that is strictly contractive almost everywhere where
the field is nonzero send the integral to zero. -/
theorem tendsto_integral_pow_smul_of_abs_lt_one {r : X → ℝ} {u : X → E}
    (hlt : ∀ᵐ x ∂μ, u x ≠ 0 → |r x| < 1) :
    Tendsto (fun n : ℕ ↦ ∫ x, r x ^ n • u x ∂μ) atTop (𝓝 0) := by
  apply tendsto_integral_zero_of_antitone_norm
  · filter_upwards [hlt] with x hx
    intro m n hmn
    by_cases hu : u x = 0
    · simp [hu]
    simp only [norm_smul, norm_pow, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (abs_nonneg _) (hx hu).le hmn) (norm_nonneg _)
  · filter_upwards [hlt] with x hx
    by_cases hu : u x = 0
    · simp only [hu, smul_zero]
      exact tendsto_const_nhds
    have h := tendsto_pow_atTop_nhds_zero_of_abs_lt_one (hx hu)
    simpa only [zero_smul] using h.smul_const (u x)

end MeasureTheory
