/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.Analysis.Asymptotics.Lemmas

/-!
# Averages over a parabola of functions with exponential decay

A function `h : ℝ → E` has *exponential decay* (`TauCeti.HasExpDecay`) at rate `r` if continuous
and `O(exp (-r * u))` at `+∞`. For `r > 0` and `c > 0`, the average
`x ↦ ∫ t in (0, ∞), h (c * (x + t ^ 2))` over a parabola is defined by an absolutely convergent
integral, can be differentiated under the integral sign when `h'` also has exponential decay,
and decreases faster than any power of `x` at `+∞`.

## Main results

* `TauCeti.HasExpDecay`: continuity and an exponential big-O bound at `+∞`.
* `TauCeti.HasExpDecay.add`, `TauCeti.HasExpDecay.const_smul`, `TauCeti.HasExpDecay.neg`,
  `TauCeti.HasExpDecay.sub`: these functions form a linear space.
* `TauCeti.HasExpDecay.mono`: a decay bound persists at any smaller rate.
* `TauCeti.HasExpDecay.pow_smul`, `TauCeti.HasExpDecay.id_smul`: lowering the rate strictly
  allows multiplication by any natural power of the argument.
* `TauCeti.HasExpDecay.integrable_comp_mul_add_sq`: `t ↦ h (c * (x + t ^ 2))` is integrable.
* `TauCeti.HasExpDecay.hasDerivAt_integral`: differentiation under the integral sign.
* `TauCeti.HasExpDecay.tendsto_pow_smul_integral`: rapid decrease of the averages.

The differentiation under the integral sign follows B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), file `DLMF/Airy/SquareTools.lean`.
-/

public section

open Asymptotics Filter MeasureTheory Set
open scoped Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] {r : ℝ}

/-- `h : ℝ → E` is continuous and `O(exp (-r * u))` at `+∞`. -/
structure HasExpDecay (r : ℝ) (h : ℝ → E) : Prop where
  /-- A function with exponential decay is continuous. -/
  continuous : Continuous h
  /-- The exponential bound at positive infinity. -/
  isBigO : h =O[atTop] fun u ↦ Real.exp (-r * u)

/-- Exponential decay is preserved by addition. -/
theorem HasExpDecay.add {g h : ℝ → E} (hg : HasExpDecay r g) (hh : HasExpDecay r h) :
    HasExpDecay r fun u ↦ g u + h u :=
  ⟨hg.continuous.add hh.continuous, hg.isBigO.add hh.isBigO⟩

/-- Exponential decay is preserved by multiplication by a constant. -/
theorem HasExpDecay.const_smul [NormedSpace ℝ E] {h : ℝ → E} (hh : HasExpDecay r h) (a : ℝ) :
    HasExpDecay r fun u ↦ a • h u :=
  ⟨hh.continuous.const_smul a, hh.isBigO.const_smul_left a⟩

/-- Exponential decay is preserved by negation. -/
theorem HasExpDecay.neg {h : ℝ → E} (hh : HasExpDecay r h) : HasExpDecay r fun u ↦ -h u :=
  ⟨hh.continuous.neg, hh.isBigO.neg_left⟩

/-- Exponential decay is preserved by subtraction. -/
theorem HasExpDecay.sub {g h : ℝ → E} (hg : HasExpDecay r g) (hh : HasExpDecay r h) :
    HasExpDecay r fun u ↦ g u - h u :=
  ⟨hg.continuous.sub hh.continuous, hg.isBigO.sub hh.isBigO⟩

/-- A function with exponential decay at positive rate tends to `0` at `+∞`. -/
theorem HasExpDecay.tendsto {h : ℝ → E} (hh : HasExpDecay r h) (hr : 0 < r) :
    Tendsto h atTop (𝓝 0) := by
  apply hh.isBigO.trans_tendsto
  simpa only [neg_mul, Function.comp_def, id_eq] using Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop hr)

/-- Exponential decay at rate `b` implies exponential decay at every rate `r ≤ b`. -/
theorem HasExpDecay.mono {h : ℝ → E} {b : ℝ} (hh : HasExpDecay b h) (hr : r ≤ b) :
    HasExpDecay r h := by
  refine ⟨hh.continuous, hh.isBigO.trans (IsBigO.of_bound 1 ?_)⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
  simpa only [one_mul, Real.norm_of_nonneg (Real.exp_pos _).le] using
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hr) hu)

/-- At any strictly smaller rate, exponential decay absorbs any natural power of the argument. -/
theorem HasExpDecay.pow_smul [NormedSpace ℝ E] {h : ℝ → E} {b : ℝ} (hh : HasExpDecay b h)
    (hr : r < b) (n : ℕ) : HasExpDecay r fun u ↦ u ^ n • h u := by
  refine ⟨(continuous_id.pow n).smul hh.continuous, ?_⟩
  refine ((isLittleO_pow_exp_pos_mul_atTop n (sub_pos.mpr hr)).isBigO.smul
    hh.isBigO).congr_right ?_
  intro u
  rw [smul_eq_mul, ← Real.exp_add]
  ring_nf

/-- At any strictly smaller rate, exponential decay absorbs multiplication by the argument. -/
theorem HasExpDecay.id_smul [NormedSpace ℝ E] {h : ℝ → E} {b : ℝ} (hh : HasExpDecay b h)
    (hr : r < b) : HasExpDecay r fun u ↦ u • h u := by
  simpa only [pow_one] using hh.pow_smul hr 1

section Average

variable {h h' : ℝ → E} {c : ℝ}

/-- The Gaussian bound for `h (c * (x + t ^ 2))`, uniform in `x ≥ b`, for `h` with
exponential decay and `c > 0`. -/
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
