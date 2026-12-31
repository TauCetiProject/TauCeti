/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import TauCeti.Analysis.Asymptotics.ExpDecay
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.Analysis.Asymptotics.Lemmas
import TauCeti.MeasureTheory.Integral.IntegralEqImproper

/-!
# Averages over a parabola of functions with exponential decay

A function `h : ℝ → E` has *exponential decay* (`TauCeti.HasExpDecay`) at rate `r` if continuous
and `O(exp (-r * u))` at `+∞`. For `r > 0` and `c > 0`, the average
`x ↦ ∫ t in (0, ∞), h (c * (x + t ^ 2))` over a parabola is defined by an absolutely convergent
integral, can be differentiated under the integral sign when `h'` also has exponential decay,
and decreases faster than any power of `x` at `+∞`.

## Main results

* `TauCeti.HasExpDecay.integrable_comp_mul_add_sq`: `t ↦ h (c * (x + t ^ 2))` is integrable.
* `TauCeti.HasExpDecay.hasDerivAt_integral`: differentiation under the integral sign.
* `TauCeti.HasExpDecay.integral_add_two_smul_integral_smul`: integration by parts in `t`.
* `TauCeti.HasExpDecay.tendsto_pow_smul_integral`: rapid decrease of the averages.

The differentiation under the integral sign follows B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), file `DLMF/Airy/SquareTools.lean`.
-/

public section

open Asymptotics Filter MeasureTheory Set
open scoped Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] {r : ℝ}

section Average

variable {h h' : ℝ → E} {c : ℝ}

/-- For `c > 0`, a single constant `K` bounds `‖h (c * (x + t ^ 2))‖` by
`K exp(-r c x) exp(-r c t²)` for `x ≥ b` and all `t`. It is Gaussian in `t` when `r > 0`. -/
theorem HasExpDecay.exists_norm_comp_le (hh : HasExpDecay r h) (hc : 0 < c) (b : ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ x, b ≤ x → ∀ t : ℝ, ‖h (c * (x + t ^ 2))‖ ≤
      K * Real.exp (-(r * c) * x) * Real.exp (-(r * c) * t ^ 2) := by
  obtain ⟨K, hK, hbound⟩ := (hh.isBigO.isBigO_principal_Ici_of_continuousOn
    (a := c * b) hh.continuous.continuousOn (by fun_prop)
    (fun u _ ↦ norm_ne_zero_iff.mpr (Real.exp_pos _).ne')).exists_nonneg
  have hb := eventually_principal.mp hbound.bound
  simp only [mem_Ici, Real.norm_of_nonneg (Real.exp_pos _).le] at hb
  refine ⟨K, hK, fun x hx t ↦ (hb _ (by gcongr; nlinarith [sq_nonneg t])).trans_eq ?_⟩
  rw [mul_assoc, ← Real.exp_add]
  ring_nf

/-- For `h` with positive decay rate, `c > 0` and real `x`, the function
`t ↦ h (c * (x + t ^ 2))` is integrable on `ℝ`. -/
theorem HasExpDecay.integrable_comp_mul_add_sq (hh : HasExpDecay r h) (hr : 0 < r)
    (hc : 0 < c) (x : ℝ) :
    Integrable fun t : ℝ ↦ h (c * (x + t ^ 2)) := by
  obtain ⟨K, -, hK⟩ := hh.exists_norm_comp_le hc x
  have := hh.continuous
  exact ((integrable_exp_neg_mul_sq (mul_pos hr hc)).const_mul _).mono' (by fun_prop)
    (.of_forall fun t ↦ hK x le_rfl t)

variable [NormedSpace ℝ E]

/-- Differentiation under the integral sign for `x ↦ ∫ t in Ioi 0, h (c * (x + t ^ 2))`, when
`h` and its derivative `h'` have the same positive decay rate and `c > 0`. -/
theorem HasExpDecay.hasDerivAt_integral (hh : HasExpDecay r h) (hh' : HasExpDecay r h')
    (hd : ∀ u, HasDerivAt h (h' u) u) (hr : 0 < r) (hc : 0 < c) (x₀ : ℝ) :
    HasDerivAt (fun x ↦ ∫ t in Ioi 0, h (c * (x + t ^ 2)))
      (c • ∫ t in Ioi 0, h' (c * (x₀ + t ^ 2))) x₀ := by
  obtain ⟨K, hK, hb⟩ := hh'.exists_norm_comp_le hc (x₀ - 1)
  have hcont := hh.continuous
  have hcont' := hh'.continuous
  rw [← integral_smul]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F' := fun x t ↦ c • h' (c * (x + t ^ 2)))
    (bound := fun t ↦ c * (K * Real.exp (-(r * c) * (x₀ - 1)) * Real.exp (-(r * c) * t ^ 2)))
    (Ioi_mem_nhds (sub_one_lt x₀)) (.of_forall fun x ↦ ?_)
    (hh.integrable_comp_mul_add_sq hr hc x₀).restrict ?_
    (.of_forall fun t x (hx : x₀ - 1 < x) ↦ ?_)
    (((integrable_exp_neg_mul_sq (mul_pos hr hc)).const_mul _).const_mul c).restrict
    (.of_forall fun t x _ ↦ ?_)).2
  · exact (by fun_prop : Continuous fun t : ℝ ↦ h (c * (x + t ^ 2))).aestronglyMeasurable
  · exact (by fun_prop : Continuous fun t : ℝ ↦ c • h' (c * (x₀ + t ^ 2))).aestronglyMeasurable
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    refine mul_le_mul_of_nonneg_left ((hb x hx.le t).trans ?_) hc.le
    have : -(r * c) * x ≤ -(r * c) * (x₀ - 1) :=
      mul_le_mul_of_nonpos_left hx.le (neg_nonpos.mpr (mul_pos hr hc).le)
    gcongr
  · exact ((hd (c * (x + t ^ 2))).scomp x
      (((hasDerivAt_id x).add_const (t ^ 2)).const_mul c)).congr_deriv (by simp)

/-- Integration by parts in `t`, for `h` and its derivative `h'` with the same positive decay rate
and `c > 0`: with `u = c * (x + t ^ 2)`, the integral over `(0, ∞)` of the derivative
`h u + 2 (u - c x) h' u` of `t ↦ t • h u` is zero. -/
theorem HasExpDecay.integral_add_two_smul_integral_smul (hh : HasExpDecay r h)
    (hh' : HasExpDecay r h') (hd : ∀ u, HasDerivAt h (h' u) u) (hr : 0 < r) (hc : 0 < c) (x : ℝ) :
    (∫ t in Ioi 0, h (c * (x + t ^ 2))) +
      (2 : ℝ) • ∫ t in Ioi 0, (c * (x + t ^ 2)) • h' (c * (x + t ^ 2)) =
        (2 * (c * x)) • ∫ t in Ioi 0, h' (c * (x + t ^ 2)) := by
  by_cases hE : CompleteSpace E
  swap
  · simp only [integral_of_not_completeSpace hE, smul_zero, add_zero]
  have i₀ := (hh.integrable_comp_mul_add_sq hr hc x).integrableOn (s := Ioi 0)
  have i₁ := ((hh'.integrable_comp_mul_add_sq hr hc x).integrableOn (s := Ioi 0)).fun_smul
    (2 * (c * x))
  have i₂ := (((hh'.id_smul (half_lt_self hr)).integrable_comp_mul_add_sq (half_pos hr) hc
    x).integrableOn (s := Ioi 0)).fun_smul (2 : ℝ)
  have hd' (t : ℝ) : HasDerivAt (fun t ↦ t • h (c * (x + t ^ 2)))
      (h (c * (x + t ^ 2)) + (2 : ℝ) • (c * (x + t ^ 2)) • h' (c * (x + t ^ 2)) -
        (2 * (c * x)) • h' (c * (x + t ^ 2))) t := by
    refine ((hasDerivAt_id t).fun_smul ((hd _).scomp t
      (((hasDerivAt_pow 2 t).const_add x).const_mul c))).congr_deriv ?_
    simp only [id, Function.comp_apply]
    module
  have i₀₂ : IntegrableOn (fun t ↦ h (c * (x + t ^ 2)) +
      (2 : ℝ) • (c * (x + t ^ 2)) • h' (c * (x + t ^ 2))) (Ioi 0) := i₀.add i₂
  -- The boundary term vanishes: `h u` and the derivative of `t ↦ t • h u` are integrable.
  have hlim := (i₀.tendsto_id_smul_zero_of_hasDerivAt_of_integrableOn (i₀₂.sub i₁)
    fun t _ ↦ hd' t).2
  have H := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ ↦ hd' t) (i₀₂.sub i₁) hlim
  rwa [integral_sub i₀₂ i₁, integral_add i₀ i₂, integral_smul, integral_smul, zero_smul, sub_zero,
    sub_eq_zero] at H

/-- For `h` with positive decay rate and `c > 0`, the averages
`∫ t in Ioi 0, h (c * (x + t ^ 2))` decrease faster than any power of `x` at `+∞`. -/
theorem HasExpDecay.tendsto_pow_smul_integral (hh : HasExpDecay r h) (hr : 0 < r)
    (hc : 0 < c) (n : ℕ) :
    Tendsto (fun x ↦ x ^ n • ∫ t in Ioi 0, h (c * (x + t ^ 2))) atTop (𝓝 0) := by
  obtain ⟨K, -, hb⟩ := hh.exists_norm_comp_le hc 0
  have hlim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero n (r * c) (mul_pos hr hc)).mul_const
    (K * ∫ t in Ioi (0 : ℝ), Real.exp (-(r * c) * t ^ 2))
  rw [zero_mul] at hlim
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop 0] with x hx
  have hI : ‖∫ t in Ioi 0, h (c * (x + t ^ 2))‖ ≤
      K * Real.exp (-(r * c) * x) * ∫ t in Ioi (0 : ℝ), Real.exp (-(r * c) * t ^ 2) := by
    rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le
      ((integrable_exp_neg_mul_sq (mul_pos hr hc)).const_mul _).integrableOn
      (.of_forall fun t ↦ hb x hx t)
  rw [norm_smul, norm_pow, Real.norm_of_nonneg hx, Real.rpow_natCast]
  exact (mul_le_mul_of_nonneg_left hI (by positivity)).trans_eq (by ring)

end Average

end TauCeti
