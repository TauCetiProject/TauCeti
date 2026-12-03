/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.BiotSavart.Basic
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The velocity of an integrable vorticity is large only on a set of finite measure

In an oriented Euclidean plane, let `K x = J x / (2π ‖x‖²)` be the Biot–Savart kernel
(`Orientation.biotSavartKernel`) and let `ω` be an integrable vorticity, with `A = ∫ |ω|`. Its
velocity `u = K ⋆ ω` need not be bounded, but it is bounded outside a set of finite measure: for
every radius `R > 0` and every `c > 0`,

`volume {x | A / (2π R) + c < ‖u x‖} ≤ R A / c`.

The kernel splits at the radius `R` into a part supported in the ball of radius `R`, whose
integral is `R`, and a part bounded by `1 / (2π R)`. The second contributes at most `A / (2π R)`
at every point, and the first gives a function of total integral `R A`, which exceeds `c` only on a
set of measure at most `R A / c`.

So the Biot–Savart law needs an integrability hypothesis on the vorticity. Rigid rotation
`u x = a J x` with `a ≠ 0`, which is `(−a x₂, a x₁)` on `EuclideanSpace ℝ (Fin 2)` with its
standard orientation, has constant vorticity `2a` and is large outside every ball. It is not the
velocity `K ⋆ ω` of any integrable vorticity `ω`.

## Main results

* `Orientation.volume_lt_norm_convolution_biotSavartKernel_le`: the bound above.
* `Orientation.not_convolution_biotSavartKernel_ae_eq_smul_rightAngleRotation`: rigid rotation
  is not the velocity of an integrable vorticity.

## References

* A. J. Majda and A. L. Bertozzi, *Vorticity and Incompressible Flow*, Cambridge University
  Press (2002), Proposition 2.1.
-/

public section

open ContinuousLinearMap MeasureTheory Metric Set Real
open scoped Convolution ENNReal

namespace Orientation

attribute [local instance] FiniteDimensional.of_fact_finrank_eq_two

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fact (Module.finrank ℝ E = 2)] [MeasurableSpace E] [BorelSpace E] (o : Orientation ℝ E (Fin 2))
  {ω : E → ℝ}

/-- The Biot–Savart kernel has integral `R` over the ball of radius `R` about the origin. -/
private lemma lintegral_ball_enorm_biotSavartKernel {R : ℝ} (hR : 0 ≤ R) :
    ∫⁻ z in ball (0 : E) R, ‖o.biotSavartKernel z‖ₑ = ENNReal.ofReal R := by
  have hfin : Module.finrank ℝ E = 2 := Fact.out
  have hd : 1 < Module.finrank ℝ E := by rw [hfin]; exact one_lt_two
  have hg := TauCeti.integrableOn_norm_sub_rpow_ball (mu := volume) (s := -1)
    (by rw [hfin]; norm_num) (0 : E) (R := R)
  simp only [Real.rpow_neg_one, zero_sub, norm_neg] at hg
  have hK : (fun z : E ↦ ‖o.biotSavartKernel z‖) = fun z ↦ (2 * π)⁻¹ * ‖z‖⁻¹ := by
    ext z
    rw [o.norm_biotSavartKernel, mul_inv]
  have hint : ∫ z in ball (0 : E) R, ‖o.biotSavartKernel z‖ = R := by
    have h := TauCeti.integral_norm_sub_inv_ball (mu := volume) hd hR (0 : E)
    simp only [zero_sub, norm_neg] at h
    rw [hK, integral_const_mul, h, hfin,
      TauCeti.volume_real_ball_of_finrank_eq_two hfin 0 zero_le_one]
    field_simp
    norm_num
  have hKint : IntegrableOn o.biotSavartKernel (ball (0 : E) R) := by
    refine (integrable_norm_iff o.measurable_biotSavartKernel.aestronglyMeasurable).1 ?_
    rw [hK]
    exact hg.const_mul _
  rw [← ofReal_integral_norm_eq_lintegral_eNorm hKint, hint]

/-- The part of the Biot–Savart kernel inside the ball of radius `R`, as an extended norm. -/
private lemma measurable_indicator_ball_enorm_biotSavartKernel (R : ℝ) :
    Measurable ((ball (0 : E) R).indicator fun z ↦ ‖o.biotSavartKernel z‖ₑ) :=
  (by fun_prop : Measurable fun z ↦ ‖o.biotSavartKernel z‖ₑ).indicator measurableSet_ball

private lemma aemeasurable_enorm_mul_indicator_ball (hω : Integrable ω) (R : ℝ) :
    AEMeasurable (Function.uncurry fun x t ↦
      ‖ω t‖ₑ * (ball (0 : E) R).indicator (fun z ↦ ‖o.biotSavartKernel z‖ₑ) (x - t))
      (volume.prod volume) :=
  hω.aestronglyMeasurable.eNorm.comp_snd.mul
    ((o.measurable_indicator_ball_enorm_biotSavartKernel R).comp (by fun_prop)).aemeasurable

/-- The near-field contribution of `ω` to the velocity has total integral `R ∫ |ω|`. -/
private lemma lintegral_lintegral_enorm_mul_indicator_ball (hω : Integrable ω) {R : ℝ}
    (hR : 0 ≤ R) :
    ∫⁻ x, ∫⁻ t, ‖ω t‖ₑ * (ball (0 : E) R).indicator (fun z ↦ ‖o.biotSavartKernel z‖ₑ) (x - t) =
      ENNReal.ofReal (R * ∫ y, ‖ω y‖) := by
  rw [lintegral_lintegral_swap (o.aemeasurable_enorm_mul_indicator_ball hω R)]
  simp_rw [lintegral_const_mul' _ _ eNorm_ne_top, lintegral_sub_right_eq_self,
    lintegral_indicator measurableSet_ball, o.lintegral_ball_enorm_biotSavartKernel hR]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
    ← ofReal_integral_norm_eq_lintegral_eNorm hω, ← ENNReal.ofReal_mul (by positivity), mul_comm]

/-- The velocity is at most its near-field contribution plus `(2π R)⁻¹ ∫ |ω|`, since the kernel
is at most `(2π R)⁻¹` outside the ball of radius `R`. -/
private lemma enorm_convolution_biotSavartKernel_le (hω : Integrable ω) {R : ℝ} (hR : 0 < R)
    (x : E) :
    ‖(ω ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x‖ₑ ≤
      (∫⁻ t, ‖ω t‖ₑ * (ball (0 : E) R).indicator (fun z ↦ ‖o.biotSavartKernel z‖ₑ) (x - t)) +
        ENNReal.ofReal ((2 * π * R)⁻¹ * ∫ y, ‖ω y‖) := by
  set g := (ball (0 : E) R).indicator fun z ↦ ‖o.biotSavartKernel z‖ₑ
  have hfar (z : E) : ‖o.biotSavartKernel z‖ₑ ≤ g z + ENNReal.ofReal (2 * π * R)⁻¹ := by
    by_cases hz : z ∈ ball (0 : E) R
    · simp only [g, indicator_of_mem hz]
      exact le_self_add
    · refine le_add_left ?_
      rw [← ofReal_norm, o.norm_biotSavartKernel]
      refine ENNReal.ofReal_le_ofReal (inv_anti₀ (by positivity) ?_)
      have : R ≤ ‖z‖ := by simpa using hz
      gcongr
  have hmx : AEMeasurable fun t ↦ ‖ω t‖ₑ * g (x - t) :=
    hω.aestronglyMeasurable.eNorm.mul
      ((o.measurable_indicator_ball_enorm_biotSavartKernel R).comp
        (measurable_const.sub measurable_id)).aemeasurable
  rw [convolution_lsmul]
  calc ‖∫ t, ω t • o.biotSavartKernel (x - t)‖ₑ
      ≤ ∫⁻ t, ‖ω t‖ₑ * ‖o.biotSavartKernel (x - t)‖ₑ :=
        (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun t ↦ eNorm_smul _ _)
    _ ≤ ∫⁻ t, (‖ω t‖ₑ * g (x - t) + ENNReal.ofReal (2 * π * R)⁻¹ * ‖ω t‖ₑ) := by
        gcongr with t
        rw [mul_comm _ ‖ω t‖ₑ, ← mul_add]
        gcongr
        exact hfar _
    _ = (∫⁻ t, ‖ω t‖ₑ * g (x - t)) + ENNReal.ofReal ((2 * π * R)⁻¹ * ∫ y, ‖ω y‖) := by
        rw [lintegral_add_left' hmx, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← ofReal_integral_norm_eq_lintegral_eNorm hω, ← ENNReal.ofReal_mul (by positivity)]

/-- **The velocity of an integrable vorticity is bounded outside a set of finite measure.** For an
integrable vorticity `ω` with `A = ∫ |ω|`, and for all `R > 0` and `c > 0`, the velocity
`u = K ⋆ ω` satisfies `‖u x‖ ≤ A / (2π R) + c` outside a set of measure at most `R A / c`. -/
theorem volume_lt_norm_convolution_biotSavartKernel_le (hω : Integrable ω) {R c : ℝ}
    (hR : 0 < R) (hc : 0 < c) :
    volume {x | (2 * π * R)⁻¹ * (∫ y, ‖ω y‖) + c <
        ‖(ω ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x‖} ≤
      ENNReal.ofReal (R * (∫ y, ‖ω y‖) / c) := by
  set B := (2 * π * R)⁻¹ * ∫ y, ‖ω y‖
  set N : E → ℝ≥0∞ := fun x ↦
    ∫⁻ t, ‖ω t‖ₑ * (ball (0 : E) R).indicator (fun z ↦ ‖o.biotSavartKernel z‖ₑ) (x - t)
  -- Where the velocity exceeds `B + c`, the near field exceeds `c`.
  have hsub : {x | B + c < ‖(ω ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x‖} ⊆
      {x | ENNReal.ofReal c ≤ N x} := by
    intro x hx
    have h := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).2 hx
    rw [ofReal_norm, ENNReal.ofReal_add (by positivity) hc.le] at h
    have h' := h.trans_le ((o.enorm_convolution_biotSavartKernel_le hω hR x).trans_eq
      (add_comm _ _))
    exact ((ENNReal.add_lt_add_iff_left ENNReal.ofReal_ne_top).1 h').le
  -- Markov's inequality for the near field.
  calc volume {x | B + c < ‖(ω ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x‖}
      ≤ volume {x | ENNReal.ofReal c ≤ N x} := measure_mono hsub
    _ ≤ (∫⁻ x, N x) / ENNReal.ofReal c :=
        meas_ge_le_lintegral_div
          (o.aemeasurable_enorm_mul_indicator_ball hω R).lintegral_prod_right'
          (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (R * (∫ y, ‖ω y‖) / c) := by
        rw [o.lintegral_lintegral_enorm_mul_indicator_ball hω hR.le, ENNReal.ofReal_div_of_pos hc]

/-- **Rigid rotation is not the velocity of an integrable vorticity.** For `a ≠ 0`, the rigid
rotation `x ↦ a J x`, whose vorticity is the constant `2a`, is not almost everywhere equal to the
velocity `K ⋆ ω` of any integrable vorticity `ω`: the velocity of an integrable vorticity is
bounded outside a set of finite measure, while `‖a J x‖ = |a| ‖x‖` is large outside every ball. -/
theorem not_convolution_biotSavartKernel_ae_eq_smul_rightAngleRotation (hω : Integrable ω)
    {a : ℝ} (ha : a ≠ 0) :
    ¬ (ω ⋆[lsmul ℝ ℝ] o.biotSavartKernel) =ᵐ[volume] fun x ↦ a • o.rightAngleRotation x := by
  intro h
  have : Nontrivial E := Module.nontrivial_of_finrank_eq_succ (Fact.out : Module.finrank ℝ E = 2)
  set C := (2 * π * 1)⁻¹ * (∫ y, ‖ω y‖) + 1
  have hfin := (o.volume_lt_norm_convolution_biotSavartKernel_le hω one_pos one_pos).trans_lt
    ENNReal.ofReal_lt_top
  have hset : {x | C < ‖(ω ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x‖} =ᵐ[volume]
      (closedBall (0 : E) (C / |a|))ᶜ := by
    refine Filter.eventuallyEqSet_iff.2 (h.mono fun x hx ↦ ?_)
    rw [mem_ofPred_eq, hx, norm_smul, LinearIsometryEquiv.norm_map, Real.norm_eq_abs,
      mem_compl_iff, mem_closedBall, dist_zero_right, not_le, div_lt_iff₀ (abs_pos.2 ha),
      mul_comm]
  rw [measure_congr hset] at hfin
  have htop := measure_univ_of_isAddLeftInvariant (volume : Measure E)
  have hle := measure_univ_le_add_compl (μ := volume) (closedBall (0 : E) (C / |a|))
  rw [htop, top_le_iff, ENNReal.add_eq_top] at hle
  exact hle.elim (measure_closedBall_lt_top (μ := volume)).ne hfin.ne

end Orientation
