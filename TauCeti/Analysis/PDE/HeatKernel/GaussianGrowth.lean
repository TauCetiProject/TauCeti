/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential
public import TauCeti.Analysis.PDE.HeatKernel.GaussWeierstrass
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity

/-!
# The heat flow of data of Gaussian growth on the line

Let `g : ℝ → ℝ` be a function of *Gaussian growth*: `y ↦ exp(-c y²) g(y)` is integrable for some
real `c`. Such data need not be bounded (for `c > 0` the datum `exp(a y²)` with `a < c` is
allowed), and they are the initial values of the Cauchy problem for the heat equation
`∂ₜu = ∂ₓ²u` in Tychonoff's uniqueness class `|u| ≤ C exp(a x²)`. This file proves that the
Cauchy heat potential `u = TauCeti.heatCauchyPotential g`, which for `t > 0` is
`u(t, x) = ∫ K_t(x - y) g(y) dy`, is the classical solution with initial values `g` on the time
interval `0 ≤ t < 1/(4c)` (for `c > 0`; for `c ≤ 0` on every interval `0 ≤ t < T`).

For `0 < t` and `4ct < 1` the kernel satisfies
`K_t(x - y) ≤ (4πt)^(-1/2) exp(-c y²) exp(c x² / (1 - 4ct))`
(`TauCeti.heatKernel_sub_le_mul_exp`), so the integral converges absolutely and

`|u(t, x)| ≤ (4πt)^(-1/2) (∫ exp(-c y²) |g(y)| dy) exp(c x² / (1 - 4ct))`.

Writing `g = g⁺ - g⁻`, the potential is the difference of the Gauss–Weierstrass integrals of the
measures `g⁺ dy` and `g⁻ dy`, so it is smooth on the region `0 < t`, `4ct < 1` and solves the heat
equation there (`TauCeti.contDiffOn_gaussWeierstrass`, `TauCeti.hasDerivAt_gaussWeierstrass`).

If `g` is moreover continuous at `x`, then `u` is jointly continuous at every point `(t, x)` with
`4ct < 1`, including the point `(0, x)` of the initial line, where `u(0, ·) = g`. Near `(0, x₀)`
split `g = g₁ + g₂`, where `g₁` is `g` clamped to `[-M, M]` with `M = |g(x₀)| + 1`. The bounded
part `g₁` is continuous at `x₀`, so its potential attains the value `g₁(x₀) = g(x₀)`
(`TauCeti.tendsto_heatKernel_convolution`). The rest `g₂` vanishes on an interval
`(x₀ - δ, x₀ + δ)`, and for `|x - x₀| < δ/2` the kernel `K_t(x - y)` at the points `y` where
`g₂(y) ≠ 0` carries the factor `exp(-δ²/(32t))`, which beats `(4πt)^(-1/2)` as `t → 0⁺`, so the
potential of `g₂` tends to `0`.

## Main declarations

All declarations are in the `TauCeti` namespace.

* `integrable_heatKernel_sub_mul`: the integral `∫ K_t(x - y) g(y) dy` converges absolutely.
* `abs_heatCauchyPotential_le_mul_exp`: the growth bound.
* `heatCauchyPotential_eq_gaussWeierstrass_sub`: the potential is the difference of the
  Gauss–Weierstrass integrals of `g⁺ dy` and `g⁻ dy`.
* `contDiffOn_heatCauchyPotential_of_integrable_exp_mul`: joint smoothness on `0 < t`, `4ct < 1`.
* `contDiff_heatCauchyPotential_of_integrable_exp_mul`: smoothness of each time slice.
* `hasDerivAt_heatCauchyPotential_of_integrable_exp_mul`: **the heat equation**.
* `continuousAt_heatCauchyPotential_of_integrable_exp_mul`,
  `continuousOn_heatCauchyPotential_of_integrable_exp_mul`: joint continuity on `4ct < 1`, across
  the initial line, for data continuous at the point (everywhere, for the second).

## References

* S. Angenent, *The heat equation — existence and uniqueness*, lecture notes for Math 819,
  University of Wisconsin, 2016 (the existence theorem).
* A. Tychonoff, *Théorèmes d'unicité pour l'équation de la chaleur*, Mat. Sb. 42 (1935),
  199–216.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Real Set Filter Topology
open scoped ContDiff

variable {g : ℝ → ℝ} {c t : ℝ}

/-- The Gaussian-growth bound on the heat kernel, on the line. -/
private theorem heatKernel_sub_le_mul_exp_real (ht : 0 < t) (hct : 4 * c * t < 1) (x y : ℝ) :
    heatKernel t (x - y) ≤
      (4 * π * t) ^ (-(1 : ℝ) / 2) * exp (-c * y ^ 2) * exp (c * x ^ 2 / (1 - 4 * c * t)) := by
  have h := heatKernel_sub_le_mul_exp ht hct x y
  rwa [Module.finrank_self, Nat.cast_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs] at h

/-- A function `g` with `y ↦ exp(-c y²) g(y)` integrable is almost everywhere strongly
measurable. -/
private theorem aestronglyMeasurable_of_integrable_exp_mul
    (hg : Integrable fun y ↦ exp (-c * y ^ 2) * g y) : AEStronglyMeasurable g := by
  have he : Continuous fun y : ℝ ↦ exp (c * y ^ 2) := by fun_prop
  refine (he.aestronglyMeasurable.mul hg.aestronglyMeasurable).congr (ae_of_all _ fun y ↦ ?_)
  simp only [Pi.mul_apply]
  rw [← mul_assoc, ← exp_add, show c * y ^ 2 + -c * y ^ 2 = 0 by ring, exp_zero, one_mul]

/-- **Absolute convergence of the heat flow of data of Gaussian growth.** If
`y ↦ exp(-c y²) g(y)` is integrable, then so is `y ↦ K_t(x - y) g(y)` for `0 < t` and `4ct < 1`. -/
theorem integrable_heatKernel_sub_mul (hg : Integrable fun y ↦ exp (-c * y ^ 2) * g y)
    (ht : 0 < t) (hct : 4 * c * t < 1) (x : ℝ) :
    Integrable fun y ↦ heatKernel t (x - y) * g y := by
  -- `K_t(x - y) g(y) = (K_t(x - y) exp(c y²)) (exp(-c y²) g(y))`, a bounded times an integrable.
  have hK : Continuous fun y : ℝ ↦ heatKernel t (x - y) * exp (c * y ^ 2) :=
    ((contDiff_heatKernel (E := ℝ) t (k := 0)).continuous.comp
      (continuous_const.sub continuous_id)).mul (by fun_prop)
  refine (hg.bdd_mul (c := (4 * π * t) ^ (-(1 : ℝ) / 2) * exp (c * x ^ 2 / (1 - 4 * c * t)))
    hK.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)).congr (ae_of_all _ fun y ↦ ?_)
  · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity [(heatKernel_pos ht (x - y)).le])]
    calc heatKernel t (x - y) * exp (c * y ^ 2)
        ≤ (4 * π * t) ^ (-(1 : ℝ) / 2) * exp (-c * y ^ 2) *
            exp (c * x ^ 2 / (1 - 4 * c * t)) * exp (c * y ^ 2) := by
          gcongr
          exact heatKernel_sub_le_mul_exp_real ht hct x y
      _ = (4 * π * t) ^ (-(1 : ℝ) / 2) * exp (c * x ^ 2 / (1 - 4 * c * t)) := by
          rw [mul_right_comm _ (exp (-c * y ^ 2)), mul_assoc _ (exp (-c * y ^ 2)), ← exp_add,
            show -c * y ^ 2 + c * y ^ 2 = 0 by ring, exp_zero, mul_one]
  · simp only
    rw [mul_assoc, ← mul_assoc (exp (c * y ^ 2)), ← exp_add,
      show c * y ^ 2 + -c * y ^ 2 = 0 by ring, exp_zero, one_mul]

/-- **The growth bound for the heat flow of data of Gaussian growth.** If `y ↦ exp(-c y²) g(y)` is
integrable, then for `0 < t` and `4ct < 1`,
`|u(t, x)| ≤ (4πt)^(-1/2) (∫ exp(-c y²) |g(y)| dy) exp(c x² / (1 - 4ct))`. -/
theorem abs_heatCauchyPotential_le_mul_exp (hg : Integrable fun y ↦ exp (-c * y ^ 2) * g y)
    (ht : 0 < t) (hct : 4 * c * t < 1) (x : ℝ) :
    |heatCauchyPotential g t x| ≤ (4 * π * t) ^ (-(1 : ℝ) / 2) *
      (∫ y, exp (-c * y ^ 2) * |g y|) * exp (c * x ^ 2 / (1 - 4 * c * t)) := by
  have hga : Integrable fun y ↦ exp (-c * y ^ 2) * |g y| := by
    simpa only [abs_mul, abs_exp] using hg.abs
  rw [heatCauchyPotential_eq_integral g ht, ← integral_const_mul, ← integral_mul_const]
  simp only [smul_eq_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono
    (integrable_heatKernel_sub_mul hg ht hct x).abs ((hga.const_mul _).mul_const _) fun y ↦ ?_)
  rw [abs_mul, abs_of_pos (heatKernel_pos ht _)]
  calc heatKernel t (x - y) * |g y|
      ≤ (4 * π * t) ^ (-(1 : ℝ) / 2) * exp (-c * y ^ 2) *
          exp (c * x ^ 2 / (1 - 4 * c * t)) * |g y| :=
        mul_le_mul_of_nonneg_right (heatKernel_sub_le_mul_exp_real ht hct x y) (abs_nonneg _)
    _ = _ := by ring

/-- If `y ↦ exp(-c y²) f(y)` is integrable, then the measure `f⁺ dy` has Gaussian growth with the
same rate. -/
private theorem integrable_exp_withDensity_ofReal {f : ℝ → ℝ}
    (hf : Integrable fun y ↦ exp (-c * y ^ 2) * f y) :
    Integrable (fun y ↦ exp (-c * y ^ 2)) (volume.withDensity fun y ↦ ENNReal.ofReal (f y)) := by
  have hfm := (aestronglyMeasurable_of_integrable_exp_mul hf).aemeasurable
  rw [integrable_withDensity_iff_integrable_smul₀' hfm.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine hf.mono (hfm.ennreal_ofReal.ennreal_toReal.aestronglyMeasurable.smul
    (by fun_prop : Continuous fun y : ℝ ↦ exp (-c * y ^ 2)).aestronglyMeasurable)
    (ae_of_all _ fun y ↦ ?_)
  rw [ENNReal.toReal_ofReal', smul_eq_mul, norm_mul, norm_mul, mul_comm]
  gcongr
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  exact max_le (le_abs_self _) (abs_nonneg _)

/-- The Gauss–Weierstrass integral of the measure `f⁺ dy` is `∫ K_t(x - y) f⁺(y) dy`. -/
private theorem gaussWeierstrass_withDensity_ofReal {f : ℝ → ℝ} (hf : AEMeasurable f) (t x : ℝ) :
    gaussWeierstrass (volume.withDensity fun y ↦ ENNReal.ofReal (f y)) t x =
      ∫ y, heatKernel t (x - y) * max (f y) 0 := by
  rw [gaussWeierstrass_def, integral_withDensity_eq_integral_toReal_smul₀ hf.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal', smul_eq_mul, mul_comm]

/-- **The heat flow as a difference of Gauss–Weierstrass integrals.** If `y ↦ exp(-c y²) g(y)` is
integrable, then for `0 < t` and `4ct < 1` the Cauchy heat potential of `g` is the difference of
the Gauss–Weierstrass integrals of the measures `g⁺ dy` and `g⁻ dy`. -/
theorem heatCauchyPotential_eq_gaussWeierstrass_sub
    (hg : Integrable fun y ↦ exp (-c * y ^ 2) * g y) (ht : 0 < t) (hct : 4 * c * t < 1) (x : ℝ) :
    heatCauchyPotential g t x =
      gaussWeierstrass (volume.withDensity fun y ↦ ENNReal.ofReal (g y)) t x -
        gaussWeierstrass (volume.withDensity fun y ↦ ENNReal.ofReal (-g y)) t x := by
  have hgm := (aestronglyMeasurable_of_integrable_exp_mul hg).aemeasurable
  have hK := integrable_heatKernel_sub_mul hg ht hct x
  -- Both parts are dominated by `|K_t(x - y) g(y)|`.
  have hpart : ∀ f : ℝ → ℝ, AEMeasurable f → (∀ y, |f y| = |g y|) →
      Integrable fun y ↦ heatKernel t (x - y) * max (f y) 0 := fun f hf hfg ↦
    hK.mono (((contDiff_heatKernel (E := ℝ) t (k := 0)).continuous.comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
        (hf.max aemeasurable_const).aestronglyMeasurable) (ae_of_all _ fun y ↦ by
          rw [norm_mul, norm_mul, Real.norm_eq_abs (max _ _), abs_of_nonneg (le_max_right _ _),
            Real.norm_eq_abs (g y), ← hfg y]
          gcongr
          exact max_le (le_abs_self _) (abs_nonneg _))
  have hgm' : AEMeasurable fun y ↦ -g y := hgm.neg
  rw [gaussWeierstrass_withDensity_ofReal hgm, gaussWeierstrass_withDensity_ofReal hgm',
    ← integral_sub (hpart g hgm fun _ ↦ rfl) (hpart _ hgm' fun _ ↦ abs_neg _),
    heatCauchyPotential_eq_integral g ht]
  simp only [smul_eq_mul, ← mul_sub, max_zero_sub_max_neg_zero_eq_self]

/-- The measures `g⁺ dy` and `g⁻ dy` of data of Gaussian growth have Gaussian growth. -/
private theorem integrable_exp_withDensity_ofReal_pos_neg
    (hg : Integrable fun y ↦ exp (-c * y ^ 2) * g y) :
    Integrable (fun y ↦ exp (-c * y ^ 2)) (volume.withDensity fun y ↦ ENNReal.ofReal (g y)) ∧
      Integrable (fun y ↦ exp (-c * y ^ 2))
        (volume.withDensity fun y ↦ ENNReal.ofReal (-g y)) :=
  ⟨integrable_exp_withDensity_ofReal hg,
    integrable_exp_withDensity_ofReal (by simpa only [mul_neg, Pi.neg_def] using hg.neg)⟩

/-- The open region `0 < t`, `4ct < 1` of space-time. -/
private theorem isOpen_setOf_pos_and_four_mul_lt :
    IsOpen {p : ℝ × ℝ | 0 < p.1 ∧ 4 * c * p.1 < 1} :=
  (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt (continuous_const.mul continuous_fst) continuous_const)

/-- **Smoothness of the heat flow of data of Gaussian growth.** If `y ↦ exp(-c y²) g(y)` is
integrable, then `(t, x) ↦ u(t, x)` is smooth on the region `0 < t`, `4ct < 1` (for `c > 0`, the
strip `(0, 1/(4c)) × ℝ`). -/
theorem contDiffOn_heatCauchyPotential_of_integrable_exp_mul
    (hg : Integrable fun y ↦ exp (-c * y ^ 2) * g y) :
    ContDiffOn ℝ ∞ (Function.uncurry (heatCauchyPotential g))
      {p : ℝ × ℝ | 0 < p.1 ∧ 4 * c * p.1 < 1} := by
  obtain ⟨hpos, hneg⟩ := integrable_exp_withDensity_ofReal_pos_neg hg
  exact ((contDiffOn_gaussWeierstrass hpos).sub (contDiffOn_gaussWeierstrass hneg)).congr
    fun p hp ↦ heatCauchyPotential_eq_gaussWeierstrass_sub hg hp.1 hp.2 p.2

/-- If `y ↦ exp(-c y²) g(y)` is integrable, then each time slice `x ↦ u(t, x)` with `0 < t` and
`4ct < 1` is smooth. -/
theorem contDiff_heatCauchyPotential_of_integrable_exp_mul
    (hg : Integrable fun y ↦ exp (-c * y ^ 2) * g y) (ht : 0 < t) (hct : 4 * c * t < 1) :
    ContDiff ℝ ∞ (heatCauchyPotential g t) := by
  obtain ⟨hpos, hneg⟩ := integrable_exp_withDensity_ofReal_pos_neg hg
  rw [show heatCauchyPotential g t = _ from
    funext (heatCauchyPotential_eq_gaussWeierstrass_sub hg ht hct)]
  exact (contDiff_gaussWeierstrass hpos ht hct).sub (contDiff_gaussWeierstrass hneg ht hct)

/-- **The heat flow of data of Gaussian growth solves the heat equation.** If
`y ↦ exp(-c y²) g(y)` is integrable, then at every `(t, x)` with `0 < t` and `4ct < 1`, the
function `s ↦ u(s, x)` is differentiable at `t` with derivative `∂ₓ²u(t, x)`. -/
theorem hasDerivAt_heatCauchyPotential_of_integrable_exp_mul
    (hg : Integrable fun y ↦ exp (-c * y ^ 2) * g y) (ht : 0 < t) (hct : 4 * c * t < 1)
    (x : ℝ) :
    HasDerivAt (fun s ↦ heatCauchyPotential g s x)
      (iteratedDeriv 2 (heatCauchyPotential g t) x) t := by
  obtain ⟨hpos, hneg⟩ := integrable_exp_withDensity_ofReal_pos_neg hg
  set νpos := volume.withDensity fun y ↦ ENNReal.ofReal (g y)
  set νneg := volume.withDensity fun y ↦ ENNReal.ofReal (-g y)
  -- Near `t` the potential is `gaussWeierstrass νpos - gaussWeierstrass νneg`.
  have hev : (fun s ↦ heatCauchyPotential g s x) =ᶠ[𝓝 t]
      fun s ↦ gaussWeierstrass νpos s x - gaussWeierstrass νneg s x := by
    filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds ht,
      (isOpen_lt (continuous_const.mul continuous_id) continuous_const).mem_nhds hct]
      with s hs hcs
    exact heatCauchyPotential_eq_gaussWeierstrass_sub hg hs hcs x
  have hslice : heatCauchyPotential g t = fun y ↦ gaussWeierstrass νpos t y -
      gaussWeierstrass νneg t y := funext (heatCauchyPotential_eq_gaussWeierstrass_sub hg ht hct)
  rw [hslice, iteratedDeriv_fun_sub
    ((contDiff_gaussWeierstrass hpos ht hct).contDiffAt.of_le (by simp))
    ((contDiff_gaussWeierstrass hneg ht hct).contDiffAt.of_le (by simp))]
  exact ((hasDerivAt_gaussWeierstrass hpos ht hct x).sub
    (hasDerivAt_gaussWeierstrass hneg ht hct x)).congr_of_eventuallyEq hev

/-- Away from the support: if `|x - y| ≥ d ≥ 0`, `0 < t` and `8ct < 1`, then
`K_t(x - y) ≤ (4πt)^(-1/2) exp(-d²/(8t)) exp(-c y²) exp(c x² / (1 - 8ct))`. Half of the Gaussian
factor of the kernel gives the decay `exp(-d²/(8t))`, the other half the Gaussian-growth bound at
time `2t`. -/
private theorem heatKernel_sub_le_of_le_abs_sub (ht : 0 < t) (hct : 8 * c * t < 1) {x y d : ℝ}
    (hd : 0 ≤ d) (hxy : d ≤ |x - y|) :
    heatKernel t (x - y) ≤ (4 * π * t) ^ (-(1 : ℝ) / 2) * exp (-d ^ 2 / (8 * t)) *
      (exp (-c * y ^ 2) * exp (c * x ^ 2 / (1 - 8 * c * t))) := by
  -- The Gaussian-growth bound at time `2t`, with its normalizing constant cancelled.
  have h2 := heatKernel_sub_le_mul_exp_real (c := c) (by positivity : 0 < 2 * t)
    (by linarith : 4 * c * (2 * t) < 1) x y
  rw [heatKernel_real_apply, mul_assoc _ (exp (-c * y ^ 2))] at h2
  have h2' : exp (-(x - y) ^ 2 / (8 * t)) ≤
      exp (-c * y ^ 2) * exp (c * x ^ 2 / (1 - 8 * c * t)) := by
    have := le_of_mul_le_mul_left h2 (by positivity)
    rwa [show 4 * (2 * t) = 8 * t by ring, show 4 * c * (2 * t) = 8 * c * t by ring] at this
  have hd2 : d ^ 2 ≤ (x - y) ^ 2 := by
    rw [← sq_abs (x - y)]
    exact pow_le_pow_left₀ hd hxy 2
  have hsplit : exp (-(x - y) ^ 2 / (4 * t)) =
      exp (-(x - y) ^ 2 / (8 * t)) * exp (-(x - y) ^ 2 / (8 * t)) := by
    rw [← exp_add]; congr 1; field_simp; ring
  rw [heatKernel_real_apply, hsplit, mul_assoc ((4 * π * t) ^ _)]
  gcongr

/-- `(4πt)^(-1/2) exp(-b/t) → 0` as `t → 0⁺`, for `b > 0`. -/
private theorem tendsto_rpow_mul_exp_neg_div_nhdsGT_zero {b : ℝ} (hb : 0 < b) :
    Tendsto (fun t ↦ (4 * π * t) ^ (-(1 : ℝ) / 2) * exp (-b / t)) (𝓝[>] 0) (𝓝 0) := by
  have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 2) b hb).comp
    tendsto_inv_nhdsGT_zero).const_mul ((4 * π) ^ (-(1 : ℝ) / 2))
  rw [mul_zero] at h
  refine h.congr' (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ ?_)
  simp only [Function.comp_apply]
  rw [mul_rpow (by positivity) ht.le, mul_assoc, inv_rpow ht.le, ← rpow_neg ht.le]
  congr 3
  ring

/-- **Localization at the initial line.** If `y ↦ exp(-c y²) h(y)` is integrable and `h` vanishes
on `(x₀ - δ, x₀ + δ)`, then the heat flow of `h` tends to `0` as `(t, x) → (0, x₀)` with `t > 0`. -/
private theorem tendsto_heatCauchyPotential_of_eq_zero {h : ℝ → ℝ} {x₀ δ : ℝ} (hδ : 0 < δ)
    (hh : Integrable fun y ↦ exp (-c * y ^ 2) * h y) (h0 : ∀ y, |y - x₀| < δ → h y = 0) :
    Tendsto (Function.uncurry (heatCauchyPotential h)) (𝓝[{p | 0 < p.1}] (0, x₀)) (𝓝 0) := by
  have hx : ∀ᶠ p in 𝓝 ((0 : ℝ), x₀), |p.2 - x₀| < δ / 2 :=
    (continuous_snd.sub continuous_const).abs.continuousAt.eventually_lt continuousAt_const
      (by simpa using half_pos hδ)
  have hc : ∀ᶠ p in 𝓝 ((0 : ℝ), x₀), 8 * c * p.1 < 1 :=
    (continuous_const.mul continuous_fst).continuousAt.eventually_lt continuousAt_const
      (by simp)
  -- The potential is bounded by `F(t) G(t, x)`, with `F(t) → 0` as `t → 0⁺` and `G` continuous.
  set A := ∫ y, exp (-c * y ^ 2) * |h y|
  have hF := (tendsto_rpow_mul_exp_neg_div_nhdsGT_zero (by positivity : 0 < (δ / 2) ^ 2 / 8)).comp
    (continuous_fst.continuousWithinAt.tendsto_nhdsWithin (fun p hp ↦ hp) :
      Tendsto Prod.fst (𝓝[{p : ℝ × ℝ | 0 < p.1}] ((0 : ℝ), x₀)) (𝓝[>] 0))
  have hG : ContinuousAt (fun p : ℝ × ℝ ↦ exp (c * p.2 ^ 2 / (1 - 8 * c * p.1)) * A)
      (0, x₀) := by
    fun_prop (disch := simp)
  have hFG := hF.mul (hG.tendsto.mono_left nhdsWithin_le_nhds)
  rw [zero_mul] at hFG
  refine squeeze_zero_norm' ?_ hFG
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hx, nhdsWithin_le_nhds hc]
    with p (hp : 0 < p.1) hpx hpc
  have hct : 4 * c * p.1 < 1 := by linarith
  have hha : Integrable fun y ↦ exp (-c * y ^ 2) * |h y| := by
    simpa only [abs_mul, abs_exp] using hh.abs
  simp only [Function.uncurry, Function.comp_apply, Real.norm_eq_abs]
  rw [heatCauchyPotential_eq_integral h hp, ← mul_assoc, ← integral_const_mul]
  simp only [smul_eq_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono
    (integrable_heatKernel_sub_mul hh hp hct p.2).abs (hha.const_mul _) fun y ↦ ?_)
  rw [abs_mul, abs_of_pos (heatKernel_pos hp _)]
  by_cases hy : h y = 0
  · rw [hy, abs_zero, mul_zero]
    positivity
  -- Where `h(y) ≠ 0`, `|y - x₀| ≥ δ`, so `|p.2 - y| ≥ δ / 2`.
  have hyx : δ ≤ |y - x₀| := not_lt.1 fun hlt ↦ hy (h0 y hlt)
  have hd : δ / 2 ≤ |p.2 - y| := by
    have := abs_sub_le y p.2 x₀
    rw [abs_sub_comm y p.2] at this
    linarith
  calc heatKernel p.1 (p.2 - y) * |h y|
      ≤ (4 * π * p.1) ^ (-(1 : ℝ) / 2) * exp (-(δ / 2) ^ 2 / (8 * p.1)) *
          (exp (-c * y ^ 2) * exp (c * p.2 ^ 2 / (1 - 8 * c * p.1))) * |h y| :=
        mul_le_mul_of_nonneg_right
          (heatKernel_sub_le_of_le_abs_sub hp hpc (by positivity) hd) (abs_nonneg _)
    _ = (4 * π * p.1) ^ (-(1 : ℝ) / 2) * exp (-((δ / 2) ^ 2 / 8) / p.1) *
          exp (c * p.2 ^ 2 / (1 - 8 * c * p.1)) * (exp (-c * y ^ 2) * |h y|) := by
        rw [show -(δ / 2) ^ 2 / (8 * p.1) = -((δ / 2) ^ 2 / 8) / p.1 by field_simp]
        ring

/-- Clamping to `[-M, M]` moves a real number towards `0`: `|a - clamp a| ≤ |a|`. -/
private theorem abs_sub_max_neg_min_le {a M : ℝ} (hM : 0 ≤ M) :
    |a - max (-M) (min M a)| ≤ |a| := by
  rcases le_total a M with h₁ | h₁ <;> rcases le_total (-M) a with h₂ | h₂
  · rw [min_eq_right h₁, max_eq_right h₂, sub_self, abs_zero]; exact abs_nonneg _
  · rw [min_eq_right h₁, max_eq_left (by linarith), abs_le]
    constructor <;> cases abs_cases a <;> linarith
  · rw [min_eq_left h₁, max_eq_right (by linarith), abs_le]
    constructor <;> cases abs_cases a <;> linarith
  · obtain rfl : M = 0 := by linarith
    obtain rfl : a = 0 := by linarith
    simp

/-- For `0 < t` and `4ct < 1`, the heat flow of data of Gaussian growth is additive: splitting `g`
as `g₁ + (g - g₁)` splits its potential. -/
private theorem heatCauchyPotential_eq_add_sub {g₁ : ℝ → ℝ}
    (hg : Integrable fun y ↦ exp (-c * y ^ 2) * g y)
    (hg₁ : Integrable fun y ↦ exp (-c * y ^ 2) * g₁ y) (ht : 0 < t) (hct : 4 * c * t < 1)
    (x : ℝ) :
    heatCauchyPotential g t x =
      heatCauchyPotential g₁ t x + heatCauchyPotential (fun y ↦ g y - g₁ y) t x := by
  have hg₂ : Integrable fun y ↦ exp (-c * y ^ 2) * (g y - g₁ y) :=
    (hg.sub hg₁).congr (ae_of_all _ fun y ↦ by simp only [Pi.sub_apply]; ring)
  simp only [heatCauchyPotential_eq_integral _ ht, smul_eq_mul]
  rw [← integral_add (integrable_heatKernel_sub_mul hg₁ ht hct x)
    (integrable_heatKernel_sub_mul hg₂ ht hct x)]
  congr 1
  ext y
  ring

/-- **Attainment of the initial values.** If `y ↦ exp(-c y²) g(y)` is integrable and `g` is
continuous at `x₀`, then `u(t, x) → g(x₀)` as `(t, x) → (0, x₀)` with `t > 0`. -/
private theorem tendsto_heatCauchyPotential_nhdsWithin_pos
    (hg : Integrable fun y ↦ exp (-c * y ^ 2) * g y) {x₀ : ℝ} (hgx : ContinuousAt g x₀) :
    Tendsto (Function.uncurry (heatCauchyPotential g)) (𝓝[{p | 0 < p.1}] (0, x₀))
      (𝓝 (g x₀)) := by
  -- Split `g = g₁ + g₂`, with `g₁` the clamp of `g` to `[-M, M]`.
  have hgm := (aestronglyMeasurable_of_integrable_exp_mul hg).aemeasurable
  set M := |g x₀| + 1
  have hM : 0 < M := by positivity
  set g₁ : ℝ → ℝ := fun y ↦ max (-M) (min M (g y))
  set g₂ : ℝ → ℝ := fun y ↦ g y - g₁ y
  have hg₁m : AEMeasurable g₁ := aemeasurable_const.max (aemeasurable_const.min hgm)
  have hg₁M : ∀ y, ‖g₁ y‖ ≤ M := fun y ↦ by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hg₂g : ∀ y, |g₂ y| ≤ |g y| := fun y ↦ abs_sub_max_neg_min_le hM.le
  have hg₂ : Integrable fun y ↦ exp (-c * y ^ 2) * g₂ y :=
    hg.mono (((by fun_prop : Continuous fun y : ℝ ↦ exp (-c * y ^ 2)).aemeasurable.mul
      (hgm.sub hg₁m)).aestronglyMeasurable) (ae_of_all _ fun y ↦ by
        simp only [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hg₂g y) (abs_nonneg _))
  have hg₁ : Integrable fun y ↦ exp (-c * y ^ 2) * g₁ y :=
    (hg.sub hg₂).congr (ae_of_all _ fun y ↦ by simp only [Pi.sub_apply, g₂]; ring)
  -- Near `x₀`, `|g| < M`, so `g₂ = 0` and `g₁ = g`.
  obtain ⟨δ, hδ, hgδ⟩ := Metric.eventually_nhds_iff.1
    ((continuous_abs.continuousAt.comp hgx).eventually_lt continuousAt_const
      (lt_add_one |g x₀|) : ∀ᶠ y in 𝓝 x₀, |g y| < M)
  have hg₂0 : ∀ y, |y - x₀| < δ → g₂ y = 0 := fun y hy ↦ by
    have hgy := abs_lt.1 (hgδ (by rwa [Real.dist_eq]))
    simp only [g₂, g₁]
    rw [min_eq_right hgy.2.le, max_eq_right hgy.1.le, sub_self]
  have hg₁x₀ : g₁ x₀ = g x₀ := by
    have := hg₂0 x₀ (by simpa using hδ)
    simp only [g₂] at this
    linarith
  have hg₁x : ContinuousAt g₁ x₀ :=
    (continuousAt_const.max (continuousAt_const.min hgx) : ContinuousAt g₁ x₀)
  -- The bounded part attains its initial value, the part vanishing near `x₀` tends to `0`.
  have h₁ := tendsto_heatKernel_convolution hg₁m.aestronglyMeasurable (ae_of_all _ hg₁M) hg₁x
  have h₂ := tendsto_heatCauchyPotential_of_eq_zero hδ hg₂ hg₂0
  have hS : {p : ℝ × ℝ | 0 < p.1} = Ioi 0 ×ˢ univ := by ext p; simp
  rw [hS, nhdsWithin_prod_eq, nhdsWithin_univ] at h₂ ⊢
  rw [hg₁x₀] at h₁
  -- For `t > 0` with `4ct < 1`, the potential is additive in the datum.
  have ht : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s ∧ 4 * c * s < 1 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      ((continuous_const.mul continuous_id).continuousAt.eventually_lt continuousAt_const
        (by simp : 4 * c * id (0 : ℝ) < 1))] with s hs hcs
    exact ⟨hs, hcs⟩
  have hsum := h₁.add h₂
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [ht.prod_inl (𝓝 x₀)] with p ⟨hp, hpc⟩
  simp only [Function.uncurry]
  rw [← heatCauchyPotential_eq_convolution g₁ hp, heatCauchyPotential_eq_add_sub hg hg₁ hp hpc]

/-- **Joint continuity of the heat flow of data of Gaussian growth.** If `y ↦ exp(-c y²) g(y)` is
integrable and `g` is continuous at `x`, then `(t, x) ↦ u(t, x)` is continuous at `(t, x)` for
every `t` with `4ct < 1`, including `t = 0`, where `u(0, ·) = g`. -/
theorem continuousAt_heatCauchyPotential_of_integrable_exp_mul
    (hg : Integrable fun y ↦ exp (-c * y ^ 2) * g y) (hct : 4 * c * t < 1) {x : ℝ}
    (hgx : ContinuousAt g x) :
    ContinuousAt (Function.uncurry (heatCauchyPotential g)) (t, x) := by
  rcases lt_or_ge 0 t with ht | ht
  · exact (contDiffOn_heatCauchyPotential_of_integrable_exp_mul hg).continuousOn.continuousAt
      (isOpen_setOf_pos_and_four_mul_lt.mem_nhds ⟨ht, hct⟩)
  -- For `t ≤ 0` the potential is `g(x)`.
  have hle : ContinuousWithinAt (Function.uncurry (heatCauchyPotential g)) {p | p.1 ≤ 0} (t, x) :=
    (ContinuousAt.comp (x := (t, x)) hgx continuousAt_snd).continuousWithinAt.congr
      (fun p hp ↦ heatCauchyPotential_of_nonpos g hp p.2) (heatCauchyPotential_of_nonpos g ht x)
  rcases ht.lt_or_eq with ht | rfl
  · exact hle.continuousAt (mem_of_superset
      ((isOpen_lt continuous_fst continuous_const).mem_nhds ht) fun p hp ↦ le_of_lt hp)
  have hpos : ContinuousWithinAt (Function.uncurry (heatCauchyPotential g)) {p | 0 < p.1}
      (0, x) := by
    unfold ContinuousWithinAt
    rw [Function.uncurry_apply_pair, heatCauchyPotential_of_nonpos g le_rfl]
    exact tendsto_heatCauchyPotential_nhdsWithin_pos hg hgx
  have hU : {p : ℝ × ℝ | p.1 ≤ 0} ∪ {p | 0 < p.1} = univ := by
    ext
    simp [le_or_gt]
  rw [← continuousWithinAt_univ, ← hU]
  exact hle.union hpos

/-- If `g` is continuous and `y ↦ exp(-c y²) g(y)` is integrable, then `(t, x) ↦ u(t, x)` is
continuous on the region `4ct < 1` (for `c > 0`, on `(-∞, 1/(4c)) × ℝ`; `u(t, ·) = g` for
`t ≤ 0`). -/
theorem continuousOn_heatCauchyPotential_of_integrable_exp_mul (hgc : Continuous g)
    (hg : Integrable fun y ↦ exp (-c * y ^ 2) * g y) :
    ContinuousOn (Function.uncurry (heatCauchyPotential g)) {p : ℝ × ℝ | 4 * c * p.1 < 1} :=
  fun _ hp ↦ (continuousAt_heatCauchyPotential_of_integrable_exp_mul hg hp
    hgc.continuousAt).continuousWithinAt

end TauCeti
