/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.Geometry.Variational.GaugeGenerator.Interval
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The endpoint charge is usually not Hamiltonian

The trace is a continuous linear functional in the uniform norm. To test if its derivative
is represented by a continuous phase field, it suffices to vary just the momentum along
smooth functions. The powers of `x` and `1 - x` isolate the two endpoints while their
integrals against any fixed continuous coefficient tend to zero.
-/

public section

noncomputable section

open MeasureTheory Filter unitInterval
open scoped Topology ContDiff

namespace TauCeti.GaugeGenerator

private theorem moment_tendsto_zero {r : ℝ → ℝ} (hr : Continuous r)
    (hrI : ∀ x : I, r x ∈ I) (hlt : ∀ᵐ x : I, r x < 1)
    {u : I → ℝ} (hu : Continuous u) :
    Tendsto (fun n : ℕ ↦ ∫ x : I, r x ^ (n + 1) * u x) atTop (𝓝 0) := by
  let F := fun (n : ℕ) (x : I) ↦ r x ^ (n + 1) * u x
  have hF (n : ℕ) : Continuous (F n) :=
    ((hr.comp continuous_subtypeVal).pow _).mul hu
  have hlim : ∀ᵐ x : I, Tendsto (fun n ↦ F n x) atTop (𝓝 0) := by
    filter_upwards [hlt] with x hx
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (hrI x).1 hx
    simpa only [F, pow_succ, zero_mul] using (h.mul_const (r x)).mul_const (u x)
  have hbound (n : ℕ) : ∀ᵐ x : I, ‖F n x‖ ≤ ‖u x‖ := by
    filter_upwards with x
    dsimp only [F]
    rw [norm_mul, Real.norm_of_nonneg (pow_nonneg (hrI x).1 _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (hrI x).1 (hrI x).2)
  simpa only [integral_zero] using
    tendsto_integral_of_dominated_convergence (F := F) (f := fun _ ↦ (0 : ℝ)) (fun x ↦ ‖u x‖)
      (fun n ↦ (hF n).aestronglyMeasurable) hu.norm.integrable_of_compactSpace hbound hlim

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
  {α : C(I, L)} {z : Phase I L}

private theorem endpoint_test
    (h : ∀ p : C(ℝ, StrongDual ℝ L), ContDiff ℝ ∞ p →
      surface α (onInterval 0 p) = fieldSymplecticForm volume z (onInterval 0 p))
    (v : StrongDual ℝ L) {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r)
    (hrI : ∀ x : I, r x ∈ I) (hlt : ∀ᵐ x : I, r x < 1)
    (hr₀ : r 0 = 0 ∨ r 0 = 1) (hr₁ : r 1 = 0 ∨ r 1 = 1) :
    r 0 * v (α 0) - r 1 * v (α 1) = 0 := by
  have hu : Continuous fun x ↦ v (z x).1 := v.continuous.comp z.continuous.fst
  have he (n : ℕ) : r 0 * v (α 0) - r 1 * v (α 1) =
      ∫ x : I, r x ^ (n + 1) * v (z x).1 := by
    let p : C(ℝ, StrongDual ℝ L) := ⟨_, ((hr.pow (n + 1)).smul_const v).continuous⟩
    have ha : r 0 ^ (n + 1) = r 0 := by rcases hr₀ with e | e <;> simp [e]
    have hb : r 1 ^ (n + 1) = r 1 := by rcases hr₁ with e | e <;> simp [e]
    have e := h p ((hr.pow (n + 1)).smul_const v)
    rw [surface_apply, fieldSymplecticForm_apply] at e
    simp only [onInterval_apply, zero_apply, map_zero, sub_zero] at e
    simp only [Set.Icc.coe_zero, Set.Icc.coe_one] at e
    simpa only [p, ContinuousMap.coe_mk, smul_apply, smul_eq_mul, ha, hb]
      using e
  exact tendsto_nhds_unique tendsto_const_nhds
    ((moment_tendsto_zero hr.continuous hrI hlt hu).congr (fun n ↦ (he n).symm))

/-- Smooth momentum variations alone detect the obstruction at either endpoint. -/
theorem endpoints_zero_of_representable
    (h : ∀ p : C(ℝ, StrongDual ℝ L), ContDiff ℝ ∞ p →
      surface α (onInterval 0 p) = fieldSymplecticForm volume z (onInterval 0 p)) :
    α 0 = 0 ∧ α 1 = 0 := by
  constructor
  · apply SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ)
    intro v
    have hlt : ∀ᵐ x : I, 1 - (x : ℝ) < 1 := by
      filter_upwards [volume.ae_ne (0 : I)] with x hx
      exact sub_lt_self _ (lt_of_le_of_ne x.property.1 (unitInterval.coe_ne_zero.mpr hx).symm)
    have hI (x : I) : 1 - (x : ℝ) ∈ I :=
      ⟨sub_nonneg.mpr x.property.2, sub_le_self _ x.property.1⟩
    simpa using endpoint_test h v (r := fun x ↦ 1 - x) (contDiff_const.sub contDiff_id)
      hI hlt (by simp) (by simp)
  · apply SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ)
    intro v
    have hlt : ∀ᵐ x : I, (x : ℝ) < 1 := by
      filter_upwards [volume.ae_ne (1 : I)] with x hx
      exact lt_of_le_of_ne x.property.2 (unitInterval.coe_ne_one.mpr hx)
    simpa using endpoint_test h v (r := id) contDiff_id (fun x ↦ x.property) hlt
      (by simp) (by simp)

/-- The surface term is represented by a continuous Hamiltonian field precisely when it
vanishes. In that case the representing field is zero. -/
theorem surface_representable_iff :
    (∃ u : Phase I L, ∀ v, surface α v = fieldSymplecticForm volume u v) ↔
      α 0 = 0 ∧ α 1 = 0 := by
  constructor
  · rintro ⟨u, h⟩
    exact endpoints_zero_of_representable (z := u) fun p _ ↦ h (onInterval 0 p)
  · rintro ⟨h₀, h₁⟩
    exact ⟨0, fun v ↦ by simp [surface_apply, h₀, h₁]⟩

end TauCeti.GaugeGenerator
