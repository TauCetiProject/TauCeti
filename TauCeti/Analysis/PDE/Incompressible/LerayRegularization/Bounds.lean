/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.LerayRegularization.Solution
import TauCeti.Analysis.ODE.Gronwall.Quadratic
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Bounds on Leray's regularized solutions that are uniform in the kernel

Let `E` be a finite-dimensional real inner product space with an additive Haar measure `μ`, let
`ν > 0`, and let `u` be a weak solution of Leray's regularized Navier–Stokes equations

`∂ₜu + ℙ ((ρ ⋆ u) · ∇) u = ν Δu + ℙf`, `div u = 0`, `u(a) = u₀`

on `(a, b) × E` (`TauCeti.IsLerayRegularizedSolution`), for a scalar kernel `ρ`, a force
`f ∈ L²(a, b; L²(E; E))` and `u₀ ∈ L²_σ(E)`. Leray obtains weak solutions of the Navier–Stokes
equations as limits of such solutions as `ρ` runs through a mollifying sequence. The compactness
argument needs bounds on `u` and on its time derivative that do not depend on the kernel. This file
proves them, with

`M = ‖u₀‖₂ + ∫ₐᵇ ‖f‖₂`.

* The energy class: the convective term drops out of the energy equality, so
  `‖u(t)‖₂² + 2ν ∫ₐᵗ ‖∇u‖₂² ≤ (‖u₀‖₂ + ∫ₐᵗ ‖f‖₂)²` for every `t ∈ [a, b]`. Hence
  `‖u‖_{L^∞(L²)} ≤ M`, `‖∇u‖_{L²(L²)} ≤ M / √(2ν)` and
  `‖u‖_{L²(H¹_σ)} ≤ M √(b - a + 1 / (2ν))`, none of which depends on `ρ`.
* The time derivative: in dimension `d ∈ {2, 3, 4}` and for Lebesgue measure,
  `∂ₜu = ℙf - ℙ ((ρ ⋆ u) · ∇) u - ν A u` lies in `L^{4/d}(a, b; (H¹_σ)*)`, with a bound that
  depends on `ρ` only through `‖ρ‖₁`, which is `1` for every mollifier. The convective term is
  bounded by Ladyzhenskaya's inequality and the energy bounds, through
  `TauCeti.SolenoidalW1p.eLpNorm_lerayConvectiveL_comp_le`, and the viscous term by the bound on
  `∇u` in `L²(L²)` and Hölder's inequality in time.

## Main declarations

* `TauCeti.IsLerayRegularizedSolution.norm_sq_add_two_mul_integral_le_sq`: the a priori energy
  bound at every time.
* `TauCeti.IsLerayRegularizedSolution.norm_le_add_integral`: `‖u(t)‖₂ ≤ ‖u₀‖₂ + ∫ₐᵗ ‖f‖₂`.
* `TauCeti.IsLerayRegularizedSolution.eLpNorm_toLpL_comp_top_le`,
  `TauCeti.IsLerayRegularizedSolution.eLpNorm_weakFDerivL_comp_le`,
  `TauCeti.IsLerayRegularizedSolution.eLpNorm_two_le`: the bounds in `L^∞(L²)`, in `L²(L²)` for
  the gradient, and in `L²(H¹_σ)`.
* `TauCeti.IsLerayRegularizedSolution.eLpNorm_gelfandDual_add_neg_lerayConvectiveL_sub_le`: the
  bound on the time derivative in `L^{4/d}(a, b; (H¹_σ)*)`.

## References

* J. Leray, *Sur le mouvement d'un liquide visqueux emplissant l'espace*, Acta Math. **63**
  (1934), 193–248.
* W. S. Ozanski, B. C. Pooley, *Leray's fundamental work on the Navier–Stokes equations: a modern
  review of Sur le mouvement d'un liquide visqueux emplissant l'espace*, arXiv:1708.09787,
  Theorem 4.2 and Lemma 4.3 (the energy bounds for the regularized solutions, uniform in the
  mollifier).
* R. Temam, *Navier–Stokes Equations: Theory and Numerical Analysis*, AMS Chelsea, 2001,
  Chapter III, §3 (the bound on the time derivative in `L^{4/d}` that gives compactness).
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Module Set ContinuousLinearMap SolenoidalW1p
open scoped ENNReal NNReal InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace IsLerayRegularizedSolution

/-! ### The energy class -/

section Energy

variable {μ : Measure E} [μ.IsAddHaarMeasure] {ν a b : ℝ} {ρ : Lp ℝ 2 μ} {f : ℝ → Lp E 2 μ}
  {u : ℝ → SolenoidalW1p E 2 μ} {w : ℝ → (solenoidalLp E 2 μ).toSubmodule}

/-- **The a priori energy bound at every time.** Let `ν ≥ 0` and `f ∈ L²(a, b; L²)`, and let `w`
be the continuous representative of a weak solution `u` of Leray's regularized equations. Then
`‖w t‖² + 2ν ∫ₐᵗ ‖∇u‖² ≤ (‖w a‖ + ∫ₐᵗ ‖f‖)²` for every `t ∈ [a, b]`, where `‖∇u‖²` is
`TauCeti.SolenoidalW1p.gradientForm` on the diagonal. The bound does not depend on the kernel
`ρ`. -/
theorem norm_sq_add_two_mul_integral_le_sq (h : IsLerayRegularizedSolution ν ρ f a b u)
    (hν : 0 ≤ ν) (hf : MemLp f 2 (volume.restrict (Ioo a b))) (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ toLpL E 2 μ (u t)) =ᵐ[volume.restrict (Ioo a b)] w) {t : ℝ}
    (ht : t ∈ Icc a b) :
    ‖w t‖ ^ 2 + 2 * ν * ∫ s in a..t, gradientForm μ (u s) (u s) ≤
      (‖w a‖ + ∫ s in a..t, ‖f s‖) ^ 2 := by
  have ha : a ∈ Icc a b := left_mem_Icc.2 (ht.1.trans ht.2)
  have hfu : IntegrableOn (fun r ↦ ⟪f r, (toLpL E 2 μ (u r) : Lp E 2 μ)⟫_ℝ) (Ioo a b) :=
    memLp_one_iff_integrable.1 ((innerSL ℝ).memLp_of_bilin 1 hf
      ((Submodule.subtypeL _ ∘L toLpL E 2 μ).comp_memLp' h.memLp))
  have hae' : (fun s ↦ toLpL E 2 μ (u s)) =ᵐ[volume.restrict (Ioc a t)] w := by
    refine ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2) ?_
    rwa [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  -- The force term is bounded by `‖f‖ ‖w‖`, so Ou-Iang's inequality applies to `‖w‖`.
  refine sq_add_le_add_integral_sq_of_sq_add_le (φ := fun s ↦ ‖w s‖)
    (ψ := fun s ↦ 2 * ν * ∫ r in a..s, gradientForm μ (u r) (u r)) ht.1 (norm_nonneg _)
    (fun s hs ↦ mul_nonneg (mul_nonneg zero_le_two hν)
      (intervalIntegral.integral_nonneg hs.1 fun r _ ↦ gradientForm_self_nonneg (u r)))
    (IntegrableOn.intervalIntegrable_of_mem_Icc (hf.integrable one_le_two).norm ha ht)
    (.of_forall fun _ ↦ norm_nonneg _) (hfu.intervalIntegrable_of_mem_Icc ha ht) ?_
    fun s hs ↦ (h.norm_sq_add_two_mul_integral_eq hf hw hae ha
      (Icc_subset_Icc_right ht.2 hs)).le
  filter_upwards [hae'] with r hr
  rw [hr, ← Submodule.norm_coe]
  exact real_inner_le_norm _ _

/-- **The a priori bound.** Let `ν ≥ 0` and `f ∈ L²(a, b; L²)`. The continuous representative `w`
of a weak solution of Leray's regularized equations satisfies `‖w t‖ ≤ ‖w a‖ + ∫ₐᵗ ‖f‖` for every
`t ∈ [a, b]`, whatever the kernel `ρ`. -/
theorem norm_le_add_integral (h : IsLerayRegularizedSolution ν ρ f a b u) (hν : 0 ≤ ν)
    (hf : MemLp f 2 (volume.restrict (Ioo a b))) (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ toLpL E 2 μ (u t)) =ᵐ[volume.restrict (Ioo a b)] w) {t : ℝ}
    (ht : t ∈ Icc a b) :
    ‖w t‖ ≤ ‖w a‖ + ∫ s in a..t, ‖f s‖ := by
  have hE := h.norm_sq_add_two_mul_integral_le_sq hν hf hw hae ht
  have hD : 0 ≤ 2 * ν * ∫ s in a..t, gradientForm μ (u s) (u s) := mul_nonneg
    (mul_nonneg zero_le_two hν)
    (intervalIntegral.integral_nonneg ht.1 fun r _ ↦ gradientForm_self_nonneg (u r))
  have hF : 0 ≤ ∫ s in a..t, ‖f s‖ :=
    intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ norm_nonneg _
  exact (abs_le_of_sq_le_sq' (by linarith) (add_nonneg (norm_nonneg _) hF)).2

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- The integral of `‖f‖` over `[a, t]` is at most its integral over `[a, b]`. -/
private theorem integral_norm_le (hf : MemLp f 2 (volume.restrict (Ioo a b))) {t : ℝ}
    (ht : t ∈ Icc a b) : ∫ s in a..t, ‖f s‖ ≤ ∫ s in a..b, ‖f s‖ :=
  intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    (.of_forall fun _ ↦ norm_nonneg _)
    (IntegrableOn.intervalIntegrable_of_mem_Icc (hf.integrable one_le_two).norm
      (left_mem_Icc.2 (ht.1.trans ht.2)) (right_mem_Icc.2 (ht.1.trans ht.2)))

/-- The dissipation `t ↦ ‖∇u(t)‖²` of a weak solution of Leray's regularized equations is
integrable on `(a, b)`. -/
private theorem integrable_gradientForm (h : IsLerayRegularizedSolution ν ρ f a b u) :
    Integrable (fun t ↦ gradientForm μ (u t) (u t)) (volume.restrict (Ioo a b)) :=
  MemLp.integrable_apply ((gradientForm μ).comp_memLp' h.memLp) h.memLp

/-- The dissipation of a weak solution of Leray's regularized equations on `(a, b)` is at most
`(‖w a‖ + ∫ₐᵇ ‖f‖)² / (2ν)`. -/
private theorem integral_gradientForm_le (h : IsLerayRegularizedSolution ν ρ f a b u)
    (hν : 0 < ν) (hf : MemLp f 2 (volume.restrict (Ioo a b))) (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ toLpL E 2 μ (u t)) =ᵐ[volume.restrict (Ioo a b)] w) (hab : a ≤ b) :
    ∫ t in Ioo a b, gradientForm μ (u t) (u t) ≤
      (‖w a‖ + ∫ s in a..b, ‖f s‖) ^ 2 / (2 * ν) := by
  have hE := h.norm_sq_add_two_mul_integral_le_sq hν.le hf hw hae (right_mem_Icc.2 hab)
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo] at hE
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg ‖w b‖]

/-- **The bound in `L^∞(L²)`.** Let `ν ≥ 0` and `f ∈ L²(a, b; L²)`. A weak solution of Leray's
regularized equations with continuous representative `w` satisfies
`‖u‖_{L^∞(a, b; L²)} ≤ ‖w a‖ + ∫ₐᵇ ‖f‖`, whatever the kernel `ρ`. -/
theorem eLpNorm_toLpL_comp_top_le (h : IsLerayRegularizedSolution ν ρ f a b u) (hν : 0 ≤ ν)
    (hf : MemLp f 2 (volume.restrict (Ioo a b))) (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ toLpL E 2 μ (u t)) =ᵐ[volume.restrict (Ioo a b)] w) :
    eLpNorm (fun t ↦ toLpL E 2 μ (u t)) ∞ (volume.restrict (Ioo a b)) ≤
      ENNReal.ofReal (‖w a‖ + ∫ s in a..b, ‖f s‖) := by
  rw [eLpNorm_exponent_top
    ((toLpL E 2 μ).continuous.comp_aestronglyMeasurable h.memLp.aestronglyMeasurable)]
  refine eLpNormEssSup_le_of_ae_bound ?_
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t hwt ht
  rw [hwt]
  exact (h.norm_le_add_integral hν hf hw hae (Ioo_subset_Icc_self ht)).trans
    (add_le_add_right (integral_norm_le hf (Ioo_subset_Icc_self ht)) _)

/-- **The bound on the gradient in `L²(L²)`.** Let `ν > 0` and `f ∈ L²(a, b; L²)`. A weak solution
of Leray's regularized equations with continuous representative `w` satisfies
`‖∇u‖_{L²(a, b; L²)} ≤ (‖w a‖ + ∫ₐᵇ ‖f‖) / √(2ν)`, whatever the kernel `ρ`. Here `∇u(t)` is
measured in the norm of `L²(E; E →L[ℝ] E)`, with pointwise operator norms. -/
theorem eLpNorm_weakFDerivL_comp_le (h : IsLerayRegularizedSolution ν ρ f a b u) (hν : 0 < ν)
    (hf : MemLp f 2 (volume.restrict (Ioo a b))) (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ toLpL E 2 μ (u t)) =ᵐ[volume.restrict (Ioo a b)] w) :
    eLpNorm (fun t ↦ weakFDerivL E 2 μ (u t)) 2 (volume.restrict (Ioo a b)) ≤
      ENNReal.ofReal ((‖w a‖ + ∫ s in a..b, ‖f s‖) / √(2 * ν)) := by
  rcases lt_or_ge b a with hba | hab
  · simp [Ioo_eq_empty_of_le hba.le]
  have hM : 0 ≤ ‖w a‖ + ∫ s in a..b, ‖f s‖ :=
    add_nonneg (norm_nonneg _) (intervalIntegral.integral_nonneg hab fun _ _ ↦ norm_nonneg _)
  have hm : MemLp (fun t ↦ weakFDerivL E 2 μ (u t)) 2 (volume.restrict (Ioo a b)) :=
    (weakFDerivL E 2 μ).comp_memLp' h.memLp
  rw [hm.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat,
    ← one_div (2 : ℝ), ← Real.sqrt_eq_rpow]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Real.sqrt_sq hM, ← Real.sqrt_div (sq_nonneg _)]
  refine Real.sqrt_le_sqrt ((integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity)
    h.integrable_gradientForm (.of_forall fun t ↦ ?_)).trans
    (h.integral_gradientForm_le hν hf hw hae hab))
  -- Gårding's inequality with `ν = 1` is `‖∇u‖² ≤ ∫ ‖∇u‖²_{HS}`.
  have hG := mul_norm_sq_sub_le_smul_gradientForm zero_le_one (u t)
  rw [norm_sq_eq_norm_toLpL_sq_add_norm_weakFDerivL_sq, one_smul] at hG
  rw [Real.rpow_two]
  linarith

/-- **The bound in `L²(H¹_σ)`.** Let `ν > 0` and `f ∈ L²(a, b; L²)`. A weak solution of Leray's
regularized equations with continuous representative `w` satisfies
`‖u‖_{L²(a, b; H¹_σ)} ≤ (‖w a‖ + ∫ₐᵇ ‖f‖) √(b - a + 1 / (2ν))`, whatever the kernel `ρ`. -/
theorem eLpNorm_two_le (h : IsLerayRegularizedSolution ν ρ f a b u) (hν : 0 < ν)
    (hf : MemLp f 2 (volume.restrict (Ioo a b))) (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ toLpL E 2 μ (u t)) =ᵐ[volume.restrict (Ioo a b)] w) :
    eLpNorm u 2 (volume.restrict (Ioo a b)) ≤
      ENNReal.ofReal ((‖w a‖ + ∫ s in a..b, ‖f s‖) * √(b - a + (2 * ν)⁻¹)) := by
  rcases lt_or_ge b a with hba | hab
  · simp [Ioo_eq_empty_of_le hba.le]
  set M := ‖w a‖ + ∫ s in a..b, ‖f s‖ with hMdef
  have hM : 0 ≤ M :=
    add_nonneg (norm_nonneg _) (intervalIntegral.integral_nonneg hab fun _ _ ↦ norm_nonneg _)
  have hG := h.integrable_gradientForm
  rw [h.memLp.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.toReal_ofNat, ← one_div (2 : ℝ), ← Real.sqrt_eq_rpow]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Real.sqrt_sq hM, ← Real.sqrt_mul (sq_nonneg _)]
  refine Real.sqrt_le_sqrt ((integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity)
    ((integrable_const (M ^ 2)).add hG) ?_).trans ?_)
  -- Pointwise, `‖u‖²_{H¹} = ‖u‖²_{L²} + ‖∇u‖²_{L²} ≤ M² + ‖∇u‖²`.
  · filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t hwt ht
    have hL := h.norm_le_add_integral hν.le hf hw hae (Ioo_subset_Icc_self ht)
    have hI := integral_norm_le hf (Ioo_subset_Icc_self ht)
    rw [← hwt] at hL
    have hL2 : ‖toLpL E 2 μ (u t)‖ ^ 2 ≤ M ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
    have hG := mul_norm_sq_sub_le_smul_gradientForm zero_le_one (u t)
    rw [one_smul] at hG
    simp only [Real.rpow_two, Pi.add_apply]
    linarith
  -- Integrated, the dissipation is at most `M² / (2ν)`.
  · simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) hG, setIntegral_const, Real.volume_real_Ioo_of_le hab,
      smul_eq_mul]
    have hD := h.integral_gradientForm_le hν hf hw hae hab
    rw [← hMdef] at hD
    rw [div_eq_mul_inv] at hD
    nlinarith

end Energy

/-! ### The time derivative -/

section Derivative

variable (hd : finrank ℝ E ∈ Icc 2 4) {ν a b : ℝ} {ρ : Lp ℝ 2 (volume : Measure E)}
  {f : ℝ → Lp E 2 (volume : Measure E)} {u : ℝ → SolenoidalW1p E 2 (volume : Measure E)}
  {w : ℝ → (solenoidalLp E 2 (volume : Measure E)).toSubmodule}
include hd

/-- **The time derivative of a regularized solution, uniformly in the kernel.** In dimension
`d ∈ {2, 3, 4}`, let `ν > 0`, `ρ ∈ L¹ ∩ L²` and `f ∈ L²(a, b; L²)`, and let `w` be the continuous
representative of a weak solution `u` of Leray's regularized equations, with
`M = ‖w a‖ + ∫ₐᵇ ‖f‖`. Then the time derivative `ℙf - ℙ ((ρ ⋆ u) · ∇) u - ν A u` of `u`
(`TauCeti.IsLerayRegularizedSolution.hasWeakLineDerivOn_gelfandDual`) has norm in
`L^{4/d}(a, b; (H¹_σ)*)` at most

`‖f‖_{L^{4/d}(L²)} + ‖ρ‖₁ C² M ^ (2 - d / 2) (M / √(2ν)) ^ (d / 2) +
  ν d (b - a) ^ (d / 4 - 1 / 2) M / √(2ν)`,

where `C = TauCeti.ladyzhenskayaConst d` and `A` is the gradient form
`TauCeti.SolenoidalW1p.gradientForm`. The bound depends on the kernel only through `‖ρ‖₁`, so it is
uniform over mollifiers. The exponent `4 / d` is `2` for
`d = 2` and `4 / 3` for `d = 3`. -/
theorem eLpNorm_gelfandDual_add_neg_lerayConvectiveL_sub_le (hρ : MemLp ρ 1 volume)
    (h : IsLerayRegularizedSolution ν ρ f a b u) (hν : 0 < ν)
    (hf : MemLp f 2 (volume.restrict (Ioo a b))) (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ toLpL E 2 volume (u t)) =ᵐ[volume.restrict (Ioo a b)] w) :
    eLpNorm (fun t ↦ (toLpL E 2 volume).gelfandDual (solenoidalProjection volume (f t)) +
        -lerayConvectiveL ρ (toLpL E 2 volume (u t)) (toLpL E 2 volume (u t)) -
        (ν • gradientForm volume) (u t)) (4 / finrank ℝ E) (volume.restrict (Ioo a b)) ≤
      eLpNorm f (4 / finrank ℝ E) (volume.restrict (Ioo a b)) +
        eLpNorm ρ 1 volume * (ladyzhenskayaConst (finrank ℝ E) : ℝ≥0∞) ^ 2 *
          ENNReal.ofReal (‖w a‖ + ∫ s in a..b, ‖f s‖) ^ (2 - finrank ℝ E / 2 : ℝ) *
          ENNReal.ofReal ((‖w a‖ + ∫ s in a..b, ‖f s‖) / √(2 * ν)) ^ (finrank ℝ E / 2 : ℝ) +
        ENNReal.ofReal (ν * finrank ℝ E) * ENNReal.ofReal (b - a) ^ (finrank ℝ E / 4 - 1 / 2 : ℝ) *
          ENNReal.ofReal ((‖w a‖ + ∫ s in a..b, ‖f s‖) / √(2 * ν)) := by
  have h1 : (1 : ℝ≥0∞) ≤ 4 / finrank ℝ E := by
    rw [ENNReal.le_div_iff_mul_le (by simp) (by simp), one_mul]
    exact_mod_cast hd.2
  have h2 : 4 / (finrank ℝ E : ℝ≥0∞) ≤ 2 :=
    ENNReal.div_le_of_le_mul (by have := hd.1; norm_cast; omega)
  have hu := h.memLp.aestronglyMeasurable
  have hv : AEStronglyMeasurable (fun t ↦ toLpL E 2 volume (u t)) (volume.restrict (Ioo a b)) :=
    (toLpL E 2 volume).continuous.comp_aestronglyMeasurable hu
  have hF : AEStronglyMeasurable
      (fun t ↦ (toLpL E 2 volume).gelfandDual (solenoidalProjection volume (f t)))
      (volume.restrict (Ioo a b)) :=
    ((toLpL E 2 volume).gelfandDual.comp (solenoidalProjection volume)).continuous
      |>.comp_aestronglyMeasurable hf.aestronglyMeasurable
  have hN : AEStronglyMeasurable
      (fun t ↦ -lerayConvectiveL ρ (toLpL E 2 volume (u t)) (toLpL E 2 volume (u t)))
      (volume.restrict (Ioo a b)) :=
    (ContinuousLinearMap.aestronglyMeasurable_comp₂ (𝕜 := ℝ) (lerayConvectiveL ρ) hv hv).neg
  have hA : AEStronglyMeasurable (fun t ↦ (ν • gradientForm volume) (u t))
      (volume.restrict (Ioo a b)) :=
    (ν • gradientForm volume).continuous.comp_aestronglyMeasurable hu
  refine (eLpNorm_sub_le h1).trans (add_le_add ((eLpNorm_add_le h1).trans (add_le_add ?_ ?_)) ?_)
  -- The force: `‖ℙf‖_{(H¹_σ)*} ≤ ‖f‖₂`.
  · exact eLpNorm_mono hF fun t ↦ norm_gelfandDual_toLpL_solenoidalProjection_le (f t)
  -- The convective term, by Ladyzhenskaya's inequality and the energy bounds.
  · refine (eLpNorm_mono hN fun t ↦ (norm_neg _).le).trans
      ((eLpNorm_lerayConvectiveL_comp_le hd hρ hu).trans ?_)
    have hd4 : 0 ≤ (2 - finrank ℝ E / 2 : ℝ) := by
      have : (finrank ℝ E : ℝ) ≤ 4 := by exact_mod_cast hd.2
      linarith
    gcongr
    · exact h.eLpNorm_toLpL_comp_top_le hν.le hf hw hae
    · exact h.eLpNorm_weakFDerivL_comp_le hν hf hw hae
  -- The viscous term, by the bound on the gradient and Hölder's inequality in time.
  · refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ h2 hA).trans ?_
    have hexp : 1 / (4 / (finrank ℝ E : ℝ≥0∞)).toReal - 1 / (2 : ℝ≥0∞).toReal =
        finrank ℝ E / 4 - 1 / 2 := by
      rw [ENNReal.toReal_div]
      simp
    rw [hexp, Measure.restrict_apply_univ, Real.volume_Ioo, mul_right_comm]
    gcongr
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := fun t ↦ weakFDerivL E 2 volume (u t))
      (c := ν * finrank ℝ E) hA (.of_forall fun t ↦ ?_) 2).trans ?_
    · rw [smul_apply, norm_smul, Real.norm_of_nonneg hν.le, mul_assoc]
      exact mul_le_mul_of_nonneg_left (norm_gradientForm_apply_le (u t)) hν.le
    · gcongr
      exact h.eLpNorm_weakFDerivL_comp_le hν hf hw hae

end Derivative

end IsLerayRegularizedSolution

end TauCeti
