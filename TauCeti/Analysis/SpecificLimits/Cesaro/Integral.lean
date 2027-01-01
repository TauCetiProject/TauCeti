/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecialFunctions.Integrability.Rpow
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.Deriv.Inv
import TauCeti.Analysis.Asymptotics.Integration
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Continuous-time Cesàro means

Facts about the limits of the Cesàro means `T⁻¹ ∫₀ᵀ φ t dt` of functions `φ` on the half-line as
`T → ∞`, for `φ` real-valued or, where stated, with values in a normed space.

## Main results

* `Filter.Tendsto.cesaro_intervalIntegral`: if `φ → A` and `φ` is interval integrable on
  `[a, T]` for every `T ≥ a`, then `T⁻¹ ∫ₐ^T φ → A`.
* `TauCeti.tendsto_average_of_tendsto_inv_smul_intervalIntegral_rpow_smul`: if `f` and
  `u ^ β f(u)`
  are integrable on `[0, 1]` and `∫₀^t u ^ β f(u) du / t ^ (β + 1) → A`, then
  `T⁻¹ ∫₀^T f → (β + 1) A`. This gives the Cesàro form of Karamata's theorem.
* `TauCeti.tendsto_average_of_forall_le`: if a nonnegative function is bounded, up to an
  arbitrarily small additive constant, by functions whose Cesàro means tend to `0`, its Cesàro
  means tend to `0`;
* `TauCeti.tendsto_average_add`: Cesàro means of a sum converge to the sum of the limits;
* `TauCeti.tendsto_average_const_mul`: Cesàro means of `c * ψ` converge to `c` times the limit;
* `TauCeti.tendsto_average_comp_mul`: rescaling time by `c > 0` preserves Cesàro limits;
* `TauCeti.tendsto_average_mul_of_tendsto_average_abs_sub`: the Cesàro limit of a product `c₁ c₂`
  when `c₁` is Cesàro close to a constant and `c₂` is bounded;
* `TauCeti.tendsto_average_abs_iff_tendsto_average_sq`: a bounded function tends to `0` in
  Cesàro mean in absolute value exactly when its square does;
* `TauCeti.tendsto_average_norm_apply_add`, `TauCeti.isClosed_setOf_tendsto_average_norm`: for a
  continuous family `φ x` additive in `x`, the `x` for which the Cesàro means of `‖φ x t‖` tend
  to `0` are closed under addition, and form a closed set when `‖φ x t‖ ≤ C ‖x‖`;
* `TauCeti.tendsto_average_of_tendsto`: the Cesàro means of a function converging to `A` in a
  Banach space converge to `A`;
* `TauCeti.integral_inv_smul_sub_average`: the increments of the Cesàro means `m(t)` of `φ` are the
  integrals of `t⁻¹ (φ(t) - m(t))`;
* `TauCeti.isLittleO_log_of_tendsto_sub_average`: a function whose difference from its Cesàro means
  tends to `0` is `o(log t)`;
* `TauCeti.inv_smul_integral_smul_eq_integral_sub_average`: `T⁻¹ ∫₀ᵀ t f(t) dt` is the difference of
  the primitive `∫₀ᵀ f` and its Cesàro mean;
* `TauCeti.tendsto_of_tendsto_average_of_slowlyOscillating`: a slowly oscillating function with
  values in a Banach space converges to its Cesàro limit.

## References

* W. Arendt, C. J. K. Batty, M. Hieber, F. Neubrander, *Vector-valued Laplace Transforms and Cauchy
  Problems*, 2nd ed., Birkhäuser, 2011, Theorem 4.2.5 (p. 249), for the Tauberian theorem for
  slowly oscillating functions (called feebly oscillating there).
-/

public section

open Filter MeasureTheory
open scoped Topology

namespace TauCeti

/-- If a nonnegative function `φ` is bounded, up to an arbitrarily small additive constant, by
functions whose Cesàro means tend to `0`, its Cesàro means tend to `0`. -/
theorem tendsto_average_of_forall_le {φ : ℝ → ℝ} (hφ : ∀ T, IntervalIntegrable φ volume 0 T)
    (h0 : ∀ t, 0 ≤ φ t)
    (h : ∀ ε > 0, ∃ ψ : ℝ → ℝ, (∀ T, IntervalIntegrable ψ volume 0 T) ∧
      Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T, ψ t) atTop (𝓝 0) ∧ ∀ t, φ t ≤ ψ t + ε) :
    Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T, φ t) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨ψ, hψi, hψ, hφψ⟩ := h (ε / 2) (half_pos hε)
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.1 hψ (ε / 2) (half_pos hε)
  refine ⟨max T₀ 1, fun T hTmax => ?_⟩
  have hT : 0 < T := lt_of_lt_of_le one_pos (le_of_max_le_right hTmax)
  have hψT := hT₀ T (le_of_max_le_left hTmax)
  rw [Real.dist_eq, sub_zero] at hψT ⊢
  have hint : ∫ t in (0 : ℝ)..T, φ t ≤ ∫ t in (0 : ℝ)..T, (ψ t + ε / 2) :=
    intervalIntegral.integral_mono_on hT.le (hφ T) ((hψi T).add intervalIntegrable_const)
      fun t _ => hφψ t
  rw [intervalIntegral.integral_add (hψi T) intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
  have hnonneg : 0 ≤ T⁻¹ * ∫ t in (0 : ℝ)..T, φ t :=
    mul_nonneg (inv_nonneg.2 hT.le) (intervalIntegral.integral_nonneg hT.le fun t _ => h0 t)
  rw [abs_of_nonneg hnonneg]
  have hle : T⁻¹ * ∫ t in (0 : ℝ)..T, φ t ≤ (T⁻¹ * ∫ t in (0 : ℝ)..T, ψ t) + ε / 2 := by
    calc T⁻¹ * ∫ t in (0 : ℝ)..T, φ t
        ≤ T⁻¹ * ((∫ t in (0 : ℝ)..T, ψ t) + T * (ε / 2)) :=
          mul_le_mul_of_nonneg_left hint (inv_nonneg.2 hT.le)
      _ = (T⁻¹ * ∫ t in (0 : ℝ)..T, ψ t) + ε / 2 := by
          rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hT.ne', one_mul]
  linarith [le_abs_self (T⁻¹ * ∫ t in (0 : ℝ)..T, ψ t)]

/-- If the Cesàro means of `ψ₁` and `ψ₂` tend to `a₁` and `a₂`, those of `ψ₁ + ψ₂` tend to
`a₁ + a₂`. -/
theorem tendsto_average_add {ψ₁ ψ₂ : ℝ → ℝ} {a₁ a₂ : ℝ}
    (h₁i : ∀ T, IntervalIntegrable ψ₁ volume 0 T) (h₂i : ∀ T, IntervalIntegrable ψ₂ volume 0 T)
    (h₁ : Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T, ψ₁ t) atTop (𝓝 a₁))
    (h₂ : Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T, ψ₂ t) atTop (𝓝 a₂)) :
    Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T, (ψ₁ t + ψ₂ t)) atTop (𝓝 (a₁ + a₂)) := by
  simpa [intervalIntegral.integral_add (h₁i _) (h₂i _), mul_add] using h₁.add h₂

/-- If the Cesàro means of `ψ` tend to `a`, those of `c * ψ` tend to `c * a`. -/
theorem tendsto_average_const_mul {ψ : ℝ → ℝ} {a : ℝ} (c : ℝ)
    (h : Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T, ψ t) atTop (𝓝 a)) :
    Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T, c * ψ t) atTop (𝓝 (c * a)) :=
  (h.const_mul c).congr fun T => by rw [intervalIntegral.integral_const_mul, mul_left_comm]

/-- Rescaling time by `c > 0` preserves Cesàro limits: if the Cesàro means of `h` tend to `a`,
so do those of `t ↦ h (c * t)`. -/
theorem tendsto_average_comp_mul {h : ℝ → ℝ} {c a : ℝ} (hc : 0 < c)
    (H : Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T, h t) atTop (𝓝 a)) :
    Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T, h (c * t)) atTop (𝓝 a) := by
  refine (H.comp (tendsto_id.const_mul_atTop hc)).congr fun T => ?_
  simp only [Function.comp_apply, id, intervalIntegral.integral_comp_mul_left (f := h) hc.ne',
    mul_zero, smul_eq_mul, mul_inv]
  ring

/-- If `c₁` is Cesàro close to `α` in absolute value, `T⁻¹ ∫₀ᵀ |c₁ t - α| dt → 0`, and `c₂` is
bounded by `C` in absolute value with Cesàro limit `β`, then `c₁ c₂` has Cesàro limit `α β`. -/
theorem tendsto_average_mul_of_tendsto_average_abs_sub {c₁ c₂ : ℝ → ℝ}
    (h₁ : ∀ T, IntervalIntegrable c₁ volume 0 T) (h₂ : ∀ T, IntervalIntegrable c₂ volume 0 T)
    {C : ℝ} (hc₂ : ∀ t, |c₂ t| ≤ C) {α β : ℝ}
    (hα : Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T, |c₁ t - α|) atTop (𝓝 0))
    (hβ : Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T, c₂ t) atTop (𝓝 β)) :
    Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T, c₁ t * c₂ t) atTop (𝓝 (α * β)) := by
  have hsub : ∀ T, IntervalIntegrable (fun t => c₁ t - α) volume 0 T := fun T =>
    (h₁ T).sub intervalIntegrable_const
  have hprod : ∀ T, IntervalIntegrable (fun t => (c₁ t - α) * c₂ t) volume 0 T := fun T =>
    intervalIntegrable_iff.2 <| (hsub T).def'.mul_bdd (h₂ T).aestronglyMeasurable_restrict_uIoc
      (ae_of_all _ fun t => (Real.norm_eq_abs _).le.trans (hc₂ t))
  have hsplit : ∀ T : ℝ, T⁻¹ * ∫ t in (0 : ℝ)..T, c₁ t * c₂ t =
      T⁻¹ * (∫ t in (0 : ℝ)..T, (c₁ t - α) * c₂ t) + α * (T⁻¹ * ∫ t in (0 : ℝ)..T, c₂ t) := by
    intro T
    have : ∫ t in (0 : ℝ)..T, c₁ t * c₂ t =
        (∫ t in (0 : ℝ)..T, (c₁ t - α) * c₂ t) + ∫ t in (0 : ℝ)..T, α * c₂ t := by
      rw [← intervalIntegral.integral_add (hprod T) ((h₂ T).const_mul α)]
      congr 1
      ext t
      ring
    rw [this, intervalIntegral.integral_const_mul]
    ring
  simp_rw [hsplit]
  rw [← zero_add (α * β)]
  refine Tendsto.add ?_ (hβ.const_mul α)
  refine squeeze_zero_norm' ?_ (by simpa only [mul_zero] using tendsto_average_const_mul C hα)
  filter_upwards [eventually_ge_atTop 0] with T hT
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.2 hT)]
  gcongr
  refine (intervalIntegral.abs_integral_le_integral_abs hT).trans ?_
  refine intervalIntegral.integral_mono_on hT (hprod T).abs ((hsub T).abs.const_mul C)
    fun t _ => ?_
  rw [abs_mul, mul_comm C]
  exact mul_le_mul_of_nonneg_left (hc₂ t) (abs_nonneg _)

/-- A bounded function `r` tends to `0` in Cesàro mean in absolute value,
`T⁻¹ ∫₀ᵀ |r t| dt → 0`, exactly when its square does, `T⁻¹ ∫₀ᵀ r t ^ 2 dt → 0`. -/
theorem tendsto_average_abs_iff_tendsto_average_sq {r : ℝ → ℝ}
    (hr : ∀ T, IntervalIntegrable r volume 0 T) {C : ℝ} (hC : ∀ t, |r t| ≤ C) :
    Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T, |r t|) atTop (𝓝 0) ↔
      Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T, r t ^ 2) atTop (𝓝 0) := by
  have hsq : ∀ T, IntervalIntegrable (fun t => r t ^ 2) volume 0 T := fun T => by
    simpa only [pow_two] using intervalIntegrable_iff.2 <| (hr T).def'.mul_bdd
      (hr T).aestronglyMeasurable_restrict_uIoc
      (ae_of_all _ fun t => (Real.norm_eq_abs _).le.trans (hC t))
  constructor
  · intro h
    refine tendsto_average_of_forall_le hsq (fun t => sq_nonneg _) fun ε hε =>
      ⟨fun t => C * |r t|, fun T => (hr T).abs.const_mul C, ?_, fun t => ?_⟩
    · simpa only [mul_zero] using tendsto_average_const_mul C h
    · nlinarith [abs_nonneg (r t), sq_abs (r t), hC t]
  · intro h
    refine tendsto_average_of_forall_le (fun T => (hr T).abs) (fun t => abs_nonneg _)
      fun ε hε => ⟨fun t => ε⁻¹ * r t ^ 2, fun T => (hsq T).const_mul ε⁻¹, ?_, fun t => ?_⟩
    · simpa only [mul_zero] using tendsto_average_const_mul ε⁻¹ h
    · dsimp only
      rw [← div_eq_inv_mul, div_add' _ _ _ hε.ne', le_div_iff₀ hε]
      nlinarith [sq_nonneg (|r t| - ε), sq_abs (r t)]

section Family

variable {H E : Type*} [NormedAddCommGroup H] [NormedAddCommGroup E] {φ : H → ℝ → E}

/-- For a continuous family `φ` additive in `x`, the `x` for which the Cesàro means of `‖φ x t‖`
tend to `0` are closed under addition. -/
theorem tendsto_average_norm_apply_add (hc : ∀ x, Continuous (φ x))
    (hadd : ∀ x y t, φ (x + y) t = φ x t + φ y t) {x y : H}
    (hx : Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T, ‖φ x t‖) atTop (𝓝 0))
    (hy : Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T, ‖φ y t‖) atTop (𝓝 0)) :
    Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T, ‖φ (x + y) t‖) atTop (𝓝 0) := by
  have hxy := tendsto_average_add (fun T => (hc x).norm.intervalIntegrable 0 T)
    (fun T => (hc y).norm.intervalIntegrable 0 T) hx hy
  rw [add_zero] at hxy
  refine tendsto_average_of_forall_le (fun T => (hc _).norm.intervalIntegrable 0 T)
    (fun _ => norm_nonneg _) fun ε hε => ⟨fun t => ‖φ x t‖ + ‖φ y t‖,
      fun T => ((hc x).norm.add (hc y).norm).intervalIntegrable 0 T, hxy, fun t => ?_⟩
  dsimp only
  rw [hadd]
  linarith [norm_add_le (φ x t) (φ y t)]

/-- For a continuous family `φ` additive in `x` with `‖φ x t‖ ≤ C ‖x‖`, the `x` for which the
Cesàro means of `‖φ x t‖` tend to `0` form a closed set. -/
theorem isClosed_setOf_tendsto_average_norm (hc : ∀ x, Continuous (φ x))
    (hadd : ∀ x y t, φ (x + y) t = φ x t + φ y t) {C : ℝ} (hC : ∀ x t, ‖φ x t‖ ≤ C * ‖x‖) :
    IsClosed {x | Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T, ‖φ x t‖) atTop (𝓝 0)} := by
  refine isClosed_of_closure_subset fun x hx => ?_
  refine tendsto_average_of_forall_le (fun T => (hc x).norm.intervalIntegrable 0 T)
    (fun _ => norm_nonneg _) fun ε hε => ?_
  have hC' : 0 < |C| + 1 := by positivity
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 hx (ε / (|C| + 1)) (div_pos hε hC')
  refine ⟨fun t => ‖φ y t‖, fun T => (hc y).norm.intervalIntegrable 0 T, hy, fun t => ?_⟩
  have hsplit : φ x t = φ y t + φ (x - y) t := by
    rw [← hadd, add_sub_cancel]
  have hbound : ‖φ (x - y) t‖ ≤ ε :=
    calc ‖φ (x - y) t‖ ≤ C * dist x y := by
          rw [dist_eq_norm]
          exact hC _ _
      _ ≤ (|C| + 1) * dist x y :=
          mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) dist_nonneg
      _ ≤ ε := by
          rw [lt_div_iff₀ hC'] at hxy
          linarith
  dsimp only
  rw [hsplit]
  linarith [norm_add_le (φ y t) (φ (x - y) t)]

end Family

/-- **Slowly oscillating functions converge to their Cesàro limit.** Let `φ`, with values in a
Banach space, be locally integrable on `[0, ∞)` and slowly oscillating: for every `ε > 0` there is
`c > 1` such that `‖φ u - φ t‖ ≤ ε` for all large `t` and all `u ∈ [t, c t]`. If the Cesàro means of
`φ` tend to `A`, then so does `φ`. -/
theorem tendsto_of_tendsto_average_of_slowlyOscillating {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {φ : ℝ → E} {A : E}
    (hφ : LocallyIntegrableOn φ (Set.Ici 0))
    (hosc : ∀ ε > 0, ∃ c > 1, ∀ᶠ t in atTop, ∀ u ∈ Set.Icc t (c * t), ‖φ u - φ t‖ ≤ ε)
    (hA : Tendsto (fun T : ℝ => T⁻¹ • ∫ t in (0 : ℝ)..T, φ t) atTop (𝓝 A)) :
    Tendsto φ atTop (𝓝 A) := by
  have hint {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : IntervalIntegrable φ volume a b :=
    hφ.intervalIntegrable (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.2 (le_min ha hb)))
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨c, hc, hosc⟩ := hosc (ε / 2) (half_pos hε)
  have hc1 : 0 < c - 1 := sub_pos.2 hc
  have hc0 : 0 < c := one_pos.trans hc
  -- The averages of `φ` over the windows `[t, c t]` tend to `A`.
  have hwin : Tendsto (fun t : ℝ => ((c - 1) * t)⁻¹ • ∫ u in t..c * t, φ u) atTop (𝓝 A) := by
    have h := (((hA.comp (tendsto_id.const_mul_atTop hc0)).const_smul c).sub hA).const_smul
      (c - 1)⁻¹
    have hlim : (c - 1)⁻¹ • (c • A - A) = A := by
      rw [← one_smul ℝ A, smul_smul, ← sub_smul, mul_one, smul_smul, inv_mul_cancel₀ hc1.ne']
    rw [hlim] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    have hct : 0 ≤ c * t := by positivity
    have hcoef : c * (c * t)⁻¹ = t⁻¹ := by field_simp
    simp only [Function.comp_apply, id]
    rw [smul_smul c, hcoef, ← smul_sub, smul_smul, ← mul_inv,
      intervalIntegral.integral_interval_sub_left (hint le_rfl hct) (hint le_rfl ht.le)]
  filter_upwards [hosc, Metric.tendsto_nhds.1 hwin (ε / 2) (half_pos hε),
    eventually_gt_atTop 0] with t ht hwt ht0
  have hct : t ≤ c * t := le_mul_of_one_le_left ht0.le hc.le
  have hlen : 0 < (c - 1) * t := mul_pos hc1 ht0
  have hdiff : ((c - 1) * t)⁻¹ • (∫ u in t..c * t, φ u) - φ t =
      ((c - 1) * t)⁻¹ • ∫ u in t..c * t, (φ u - φ t) := by
    rw [intervalIntegral.integral_sub (hint ht0.le (ht0.le.trans hct)) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_sub, smul_smul,
      show c * t - t = (c - 1) * t by ring, inv_mul_cancel₀ hlen.ne', one_smul]
  have hle : dist (((c - 1) * t)⁻¹ • ∫ u in t..c * t, φ u) (φ t) ≤ ε / 2 := by
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hlen.le),
      inv_mul_le_iff₀ hlen]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 2) fun u hu => ?_).trans_eq
      (by rw [abs_of_nonneg (sub_nonneg.2 hct)]; ring)
    rw [Set.uIoc_of_le hct] at hu
    exact ht u ⟨hu.1.le, hu.2⟩
  calc dist (φ t) A
      ≤ dist (((c - 1) * t)⁻¹ • ∫ u in t..c * t, φ u) (φ t) +
          dist (((c - 1) * t)⁻¹ • ∫ u in t..c * t, φ u) A := dist_triangle_left _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hle hwt
    _ = ε := add_halves ε

end TauCeti

open Set
open scoped Asymptotics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Cesàro means of a convergent function.** If `φ(s) → A` as `s → ∞` and `φ` is interval
integrable on `[a, T]` for every `T ≥ a`, then `T⁻¹ ∫ₐ^T φ → A`. -/
theorem Filter.Tendsto.cesaro_intervalIntegral [CompleteSpace E] {φ : ℝ → E} {a : ℝ} {A : E}
    (hφ : Tendsto φ atTop (𝓝 A)) (hφi : ∀ T, a ≤ T → IntervalIntegrable φ volume a T) :
    Tendsto (fun T ↦ T⁻¹ • ∫ s in a..T, φ s) atTop (𝓝 A) := by
  have ho : (fun T ↦ ∫ s in a..T, (φ s - A)) =o[atTop] fun T : ℝ ↦ T ^ ((0 : ℝ) + 1) := by
    refine Asymptotics.IsLittleO.intervalIntegral_rpow ?_ (by norm_num)
    simp only [Real.rpow_zero]
    exact (Asymptotics.isLittleO_one_iff ℝ).mpr (tendsto_sub_nhds_zero_iff.mpr hφ)
  have hlim := ho.tendsto_inv_smul_nhds_zero.add
    (((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.const_mul a)).smul_const A)
  simp only [zero_add, mul_zero, sub_zero, one_smul, Real.rpow_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop a, eventually_gt_atTop 0] with T haT hT
  rw [intervalIntegral.integral_sub (hφi T haT) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_sub, smul_smul,
    show T⁻¹ * (T - a) = 1 - a * T⁻¹ by field_simp, sub_add_cancel]

namespace TauCeti

/-- If `φ` is locally integrable on `[0, ∞)` and `φ t → A` as `t → ∞`, then the Cesàro means
`T⁻¹ ∫₀ᵀ φ` tend to `A`. -/
theorem tendsto_average_of_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {φ : ℝ → E} {A : E} (hφ : LocallyIntegrableOn φ (Set.Ici 0))
    (hA : Tendsto φ atTop (𝓝 A)) :
    Tendsto (fun T : ℝ => T⁻¹ • ∫ t in (0 : ℝ)..T, φ t) atTop (𝓝 A) := by
  exact hA.cesaro_intervalIntegral fun T hT ↦ hφ.intervalIntegrable
    (by rw [Set.uIcc_of_le hT]; exact Set.Icc_subset_Ici_self)

/-- **The increments of the Cesàro means.** Let `φ` be integrable on `[0, b]`, with Cesàro means
`m(t) = t⁻¹ ∫₀ᵗ φ`. Then `∫ₐᵇ t⁻¹ (φ(t) - m(t)) dt = m(b) - m(a)` for `0 < a ≤ b`. -/
theorem integral_inv_smul_sub_average {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℝ → E} {a b : ℝ} (hφ : IntervalIntegrable φ volume 0 b) (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in a..b, t⁻¹ • (φ t - t⁻¹ • ∫ u in (0 : ℝ)..t, φ u) =
      b⁻¹ • (∫ u in (0 : ℝ)..b, φ u) - a⁻¹ • ∫ u in (0 : ℝ)..a, φ u := by
  -- Integrate by parts on `[0, a]` and on `[0, b]` against a `C¹` cutoff `g` of `t⁻¹`.
  set g : ℝ → ℝ := positiveCutoff a fun t => t⁻¹
  have hg : ContDiff ℝ 1 g := contDiff_positiveCutoff ha fun t ht => contDiffAt_inv ℝ ht.ne'
  have hgi {t : ℝ} (ht : a ≤ t) : g t = t⁻¹ := positiveCutoff_of_ge ha _ (by linarith)
  set ψ : ℝ → E := fun t => ∫ u in (0 : ℝ)..t, φ u
  have hb : 0 < b := ha.trans_le hab
  have hsub {c : ℝ} (hc : 0 ≤ c) (hcb : c ≤ b) : Set.uIcc 0 c ⊆ Set.uIcc 0 b := by
    rw [Set.uIcc_of_le hc, Set.uIcc_of_le hb.le]
    exact Set.Icc_subset_Icc_right hcb
  have hψ : ContinuousOn ψ (Set.uIcc 0 b) :=
    intervalIntegral.continuousOn_primitive_interval' hφ Set.left_mem_uIcc
  have h1 {c : ℝ} (hc : 0 ≤ c) (hcb : c ≤ b) :
      IntervalIntegrable (fun t => g t • φ t) volume 0 c :=
    (hφ.mono_set (hsub hc hcb)).continuousOn_smul hg.continuous.continuousOn
  have h2 {c : ℝ} (hc : 0 ≤ c) (hcb : c ≤ b) :
      IntervalIntegrable (fun t => deriv g t • ψ t) volume 0 c :=
    ((hg.continuous_deriv le_rfl).continuousOn.smul (hψ.mono (hsub hc hcb))).intervalIntegrable
  have hparts {c : ℝ} (hc : a ≤ c) (hcb : c ≤ b) :
      ∫ t in (0 : ℝ)..c, (g t • φ t + deriv g t • ψ t) = c⁻¹ • ψ c := by
    have hc0 : 0 ≤ c := ha.le.trans hc
    rw [intervalIntegral.integral_add (h1 hc0 hcb) (h2 hc0 hcb),
      intervalIntegral.integral_deriv_smul_primitive_eq_sub_of_le hc0 hg
        (hφ.mono_set (hsub hc0 hcb)), hgi hc, add_sub_cancel]
  rw [← hparts hab le_rfl, ← hparts le_rfl hab, intervalIntegral.integral_interval_sub_left
    ((h1 hb.le le_rfl).add (h2 hb.le le_rfl)) ((h1 ha.le hab).add (h2 ha.le hab))]
  refine intervalIntegral.integral_congr_ae (.of_forall fun t ht => ?_)
  rw [Set.uIoc_of_le hab] at ht
  have hd : deriv g t = -(t ^ 2)⁻¹ := by
    rw [deriv_positiveCutoff ha _ (by linarith [ht.1]), deriv_inv]
  rw [hd, hgi ht.1.le, smul_sub, smul_smul, neg_smul, ← sub_eq_add_neg, ← mul_inv, ← pow_two]

/-- If `φ` is locally integrable on `[0, ∞)` and `φ(t) - t⁻¹ ∫₀ᵗ φ → 0` as `t → ∞`, then
`φ(t) = o(log t)`. -/
theorem isLittleO_log_of_tendsto_sub_average {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℝ → E} (hφ : LocallyIntegrableOn φ (Set.Ici 0))
    (h : Tendsto (fun t : ℝ => φ t - t⁻¹ • ∫ u in (0 : ℝ)..t, φ u) atTop (𝓝 0)) :
    φ =o[atTop] Real.log := by
  have h1 := (Asymptotics.isLittleO_one_iff ℝ).2 h
  have h2 : (fun t : ℝ => t⁻¹ • (φ t - t⁻¹ • ∫ u in (0 : ℝ)..t, φ u)) =o[atTop]
      fun t : ℝ => t⁻¹ := by
    simpa using (Asymptotics.isBigO_refl (fun t : ℝ => t⁻¹) atTop).smul_isLittleO h1
  refine ((h1.trans Real.isLittleO_const_log_atTop).add
    ((h2.intervalIntegral_inv (a := 1)).add
      (Real.isLittleO_const_log_atTop (c := ‖∫ u in (0 : ℝ)..1, φ u‖)).of_norm_left)).congr' ?_ .rfl
  filter_upwards [eventually_ge_atTop 1] with t ht
  have hφt : IntervalIntegrable φ volume 0 t := hφ.intervalIntegrable
    (by rw [Set.uIcc_of_le (zero_le_one.trans ht)]; exact Set.Icc_subset_Ici_self)
  rw [integral_inv_smul_sub_average hφt one_pos ht, inv_one, one_smul]
  abel

/-- For `f` integrable on `[0, T]` with primitive `Φ(t) = ∫₀ᵗ f`, the mean `T⁻¹ ∫₀ᵀ t f(t) dt` is
`Φ(T) - T⁻¹ ∫₀ᵀ Φ`. -/
theorem inv_smul_integral_smul_eq_integral_sub_average {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {T : ℝ} (hf : IntervalIntegrable f volume 0 T) (hT : 0 ≤ T) :
    T⁻¹ • ∫ t in (0 : ℝ)..T, t • f t =
      (∫ t in (0 : ℝ)..T, f t) - T⁻¹ • ∫ t in (0 : ℝ)..T, ∫ u in (0 : ℝ)..t, f u := by
  rcases hT.eq_or_lt with rfl | hT
  · simp
  have h := intervalIntegral.integral_deriv_smul_primitive_eq_sub_of_le (𝕜 := ℝ) hT.le contDiff_id
    hf
  simp only [deriv_id, one_smul, id] at h
  rw [h, smul_sub, inv_smul_smul₀ hT.ne', sub_sub_cancel]

open Real

/-- **From a weighted primitive to Cesàro means.** Let `f` and `u ^ β f(u)` be integrable on
`[0, 1]`. If `∫₀^t u ^ β f(u) du / t ^ (β + 1) → A` as `t → ∞`, then the Cesàro means
`T⁻¹ ∫₀^T f` tend to `(β + 1) A`. -/
theorem tendsto_average_of_tendsto_inv_smul_intervalIntegral_rpow_smul
    {f : ℝ → E} {β : ℝ} {A : E}
    (hf : IntervalIntegrable f volume 0 1)
    (hg : IntervalIntegrable (fun u ↦ u ^ β • f u) volume 0 1)
    (h : Tendsto (fun t ↦ (t ^ (β + 1))⁻¹ • ∫ u in (0 : ℝ)..t, u ^ β • f u) atTop (𝓝 A)) :
    Tendsto (fun T ↦ T⁻¹ • ∫ t in (0 : ℝ)..T, f t) atTop (𝓝 ((β + 1) • A)) := by
  by_cases hE : CompleteSpace E
  swap
  · simp only [intervalIntegral, integral_of_not_completeSpace hE, sub_zero, smul_zero] at h ⊢
    rw [tendsto_nhds_unique h tendsto_const_nhds, smul_zero]
    exact tendsto_const_nhds
  by_cases! hgi : ∀ T, 1 ≤ T → IntervalIntegrable (fun u ↦ u ^ β • f u) volume 1 T
  swap
  · -- Otherwise both primitives vanish near `∞`, and `A = 0`.
    obtain ⟨T₀, hT₀, hT₀i⟩ := hgi
    have hT₀' : (0 : ℝ) ≤ T₀ := zero_le_one.trans hT₀
    have hsub : uIcc 1 T₀ ⊆ uIcc 0 T₀ := uIcc_subset_uIcc_right (mem_uIcc_of_le zero_le_one hT₀)
    have hG := intervalIntegral.eventually_integral_eq_zero_of_not_intervalIntegrable hT₀'
      fun hi ↦ hT₀i (hi.mono_set hsub)
    have hF := intervalIntegral.eventually_integral_eq_zero_of_not_intervalIntegrable
      (f := f) hT₀' fun hi ↦ hT₀i ((hi.mono_set hsub).continuousOn_smul
        (continuousOn_rpow_const (p := β)
          (.inl (notMem_uIcc_of_lt one_pos (one_pos.trans_le hT₀)))))
    have hA : A = 0 := tendsto_nhds_unique h <|
      tendsto_const_nhds.congr' (hG.mono fun t ht ↦ by simp only [ht, smul_zero])
    rw [hA, smul_zero]
    exact tendsto_const_nhds.congr' (hF.mono fun T hT ↦ by simp only [hT, smul_zero])
  have h0T (T : ℝ) (hT : 1 ≤ T) := hg.trans (hgi T hT)
  have hφ : Tendsto (fun s ↦ s ^ (-β - 1) • ∫ u in (0 : ℝ)..s, u ^ β • f u) atTop (𝓝 A) := by
    refine h.congr' ((eventually_gt_atTop 0).mono fun s hs ↦ ?_)
    simp only [show -β - 1 = -(β + 1) by ring, rpow_neg hs.le]
  have hcont (T : ℝ) (hT : 1 ≤ T) : IntervalIntegrable
      (fun s ↦ s ^ (-β - 1) • ∫ u in (0 : ℝ)..s, u ^ β • f u) volume 1 T :=
    ((continuousOn_rpow_const (p := -β - 1)
      (.inl (notMem_uIcc_of_lt one_pos (one_pos.trans_le hT)))).smul
      ((intervalIntegral.continuousOn_primitive_interval' (h0T T hT)
      left_mem_uIcc).mono (uIcc_subset_uIcc_right (mem_uIcc_of_le zero_le_one hT))))
      |>.intervalIntegrable
  have havg := hφ.cesaro_intervalIntegral hcont
  have hlim := ((tendsto_inv_atTop_zero.smul_const
    ((∫ t in (0 : ℝ)..1, f t) - ∫ u in (0 : ℝ)..1, u ^ β • f u)).add hφ).add (havg.const_smul β)
  rw [zero_smul, zero_add, add_comm A] at hlim
  rw [add_smul, one_smul]
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with T hT
  rw [← intervalIntegral.integral_add_adjacent_intervals hf
      ((hgi T hT).of_rpow_smul one_pos (one_pos.trans_le hT)),
    intervalIntegral_eq_rpow_neg_smul_sub_add one_pos (one_pos.trans_le hT)
      (mem_uIcc_of_le zero_le_one hT)
      (h0T T hT), one_rpow, rpow_sub (one_pos.trans_le hT), rpow_one]
  simp only [one_smul, div_eq_mul_inv, mul_smul, smul_add, smul_sub]
  rw [smul_comm (T ^ (-β)) T⁻¹, smul_comm β T⁻¹]
  abel

end TauCeti
