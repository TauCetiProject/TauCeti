/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Analysis.Asymptotics.RegularVariation.Basic
public import TauCeti.Analysis.CompletelyMonotone.Laplace.MassFunction
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.CompletelyMonotone.Bernstein.OpenHalfLine
import TauCeti.Analysis.CompletelyMonotone.Laplace.Continuity
import TauCeti.Analysis.CompletelyMonotone.Laplace.Convolution
import TauCeti.Analysis.CompletelyMonotone.Power

/-!
# Karamata's Tauberian theorem

Let `μ` be a measure on `ℝ≥0` whose exponential kernel is integrable at every positive parameter,
`∫ e^{-tp} dμ < ∞` for all `t > 0`, and let `U x = μ [0, x]` be its mass function. Karamata's
theorem says that the growth of `U` at `∞` and the growth of the Laplace transform of `μ` at `0`
determine each other on the scale of regularly varying functions: for `G` regularly varying with
index `ρ > -1`,
`∫ e^{-p/x} dμ / G x → c` if and only if `U x / G x → c / Γ(1 + ρ)`, as `x → ∞`. The measure may
have infinite mass, as renewal measures do, and `G` need not be measurable.

The *Abelian* half passes from the mass function to the transform. By integration by parts
`∫ e^{-p/x} dμ = ∫_0^∞ U(x v) e^{-v} dv`, and `U(x v) / G x` converges to a multiple of `v ^ ρ`
and is dominated by a power of `v`, uniformly in large `x`. This half does not need the
integrability hypothesis on `μ`. The *Tauberian* half passes from the transform to the mass
function. The dilated measures `μ (x ·) / G x` have transforms converging to `c t ^ (-ρ)`, the
transform of the measure with mass function `c x ^ ρ / Γ(1 + ρ)`, and the continuity theorem for
Laplace transforms gives convergence of the mass functions.

## Main results

* `TauCeti.RepresentsLaplaceOnIoi.massFunction_eq_rpow_div_Gamma`: the measure with Laplace
  transform `t ^ (-ρ)` has mass function `x ^ ρ / Γ(1 + ρ)` on `[0, ∞)`.
* `TauCeti.IsRegularlyVarying.tendsto_laplaceTransform_inv_div`: the Abelian half, for an arbitrary
  measure `μ`.
* `TauCeti.IsRegularlyVarying.tendsto_massFunction_div`: the Tauberian half, for `μ` with
  exponential kernel integrable at every positive parameter.
* `TauCeti.IsRegularlyVarying.tendsto_laplaceTransform_inv_div_iff`: Karamata's theorem for a
  regularly varying comparison function `G`, under the same hypothesis on `μ`.
* `TauCeti.tendsto_laplaceTransform_div_iff`: Karamata's theorem for `s ^ (-ρ) * L (1 / s)` as
  `s ↓ 0`, where `L` is slowly varying, under the same hypothesis on `μ`.
* `TauCeti.IsRegularlyVarying.tendsto_laplaceTransform_inv_div_massFunction`: if `U` is regularly
  varying with index `ρ`, then `∫ e^{-p/x} dμ / U x → Γ(1 + ρ)`.

## References

* J. Korevaar, *Tauberian Theory: A Century of Developments*, Grundlehren der mathematischen
  Wissenschaften 329, Springer, 2004, Theorem IV.8.1, p. 193.
* J. Karamata, *Über die Hardy–Littlewoodschen Umkehrungen des Abelschen Stetigkeitssatzes*,
  Math. Z. 32 (1930), 319–320.
-/

public section

open Filter MeasureTheory Real Set Topology
open scoped ENNReal NNReal

namespace TauCeti

/-! ### The measure with Laplace transform `t ^ (-ρ)` -/

/-- The mass function of a measure representing `t ^ (-ρ)` is homogeneous of degree `ρ`. -/
private theorem massFunction_eq_rpow_mul {ν : Measure ℝ≥0} {ρ : ℝ}
    (hν : RepresentsLaplaceOnIoi ν fun t ↦ t ^ (-ρ)) {x : ℝ} (hx : 0 < x) :
    massFunction ν x = x ^ ρ * massFunction ν 1 := by
  lift x to ℝ≥0 using hx.le
  have hx' : 0 < x := by exact_mod_cast hx
  -- Dilating `ν` by `x` and scaling it by `x ^ (-ρ)` both represent `t ↦ (x t) ^ (-ρ)`.
  have h₂ := (hν.smul (x ^ (-ρ))).congr (g := fun t ↦ ((x : ℝ) * t) ^ (-ρ)) fun t ht ↦ by
    simp only [mul_rpow x.coe_nonneg (mem_Ioi.mp ht).le, NNReal.coe_rpow]
  have h := congrArg (massFunction · (x : ℝ)) ((hν.comp_const_mul hx').unique h₂)
  simp only [massFunction_map_const_mul _ hx'.ne', div_self hx.ne', massFunction_smul_measure,
    ENNReal.coe_toReal, NNReal.coe_rpow] at h
  rw [h, ← mul_assoc, ← rpow_add hx, add_neg_cancel, rpow_zero, one_mul]

/-- **The measure with Laplace transform `t ^ (-ρ)`.** Its mass function is
`x ^ ρ / Γ(1 + ρ)` on `[0, ∞)`; at `x = 0` this is the mass of the origin, `1` if `ρ = 0` and `0`
otherwise. No condition on `ρ` is imposed, since `t ^ (-ρ)` is a Laplace transform only for
`ρ ≥ 0`. -/
theorem RepresentsLaplaceOnIoi.massFunction_eq_rpow_div_Gamma {ν : Measure ℝ≥0} {ρ : ℝ}
    (hν : RepresentsLaplaceOnIoi ν fun t ↦ t ^ (-ρ)) {x : ℝ} (hx : 0 ≤ x) :
    massFunction ν x = x ^ ρ / Gamma (1 + ρ) := by
  have := Measure.isLocallyFiniteMeasure_of_integrable_of_continuous
    (by fun_prop) (fun p : ℝ≥0 ↦ exp_pos (-(1 * (p : ℝ)))) (hν.integrable one_pos)
  have hρ : 0 ≤ ρ := by
    have h := laplaceTransform_anti (hν.integrable one_pos) one_le_two
    rw [← hν.eq_laplaceTransform one_pos, ← hν.eq_laplaceTransform two_pos, one_rpow] at h
    by_contra! hneg
    exact (one_lt_rpow one_lt_two (neg_pos.mpr hneg)).not_ge h
  have h := laplaceTransform_inv_eq_integral_massFunction_mul ν one_pos
  rw [← hν.eq_laplaceTransform (inv_pos.mpr one_pos), inv_one, one_rpow,
    setIntegral_congr_fun (g := fun v ↦ massFunction ν 1 * (exp (-v) * v ^ (1 + ρ - 1)))
      measurableSet_Ioi fun v hv ↦ by
        dsimp only
        rw [one_mul, massFunction_eq_rpow_mul hν hv, add_sub_cancel_left]
        ring,
    integral_const_mul, ← Gamma_eq_integral (by linarith)] at h
  have hpos (y : ℝ) (hy : 0 < y) : massFunction ν y = y ^ ρ / Gamma (1 + ρ) := by
    rw [massFunction_eq_rpow_mul hν hy, div_eq_mul_inv, eq_inv_of_mul_eq_one_left h.symm]
  rcases hx.eq_or_lt with rfl | hx
  · -- At the origin, both sides are continuous from the right.
    have hU := (continuousWithinAt_massFunction ν 0).mono Ioi_subset_Ici_self
    have hP : ContinuousWithinAt (fun y : ℝ ↦ y ^ ρ / Gamma (1 + ρ)) (Ioi 0) 0 :=
      ((continuous_rpow_const hρ).div_const _).continuousWithinAt
    exact tendsto_nhds_unique (hU.tendsto.congr' (eventually_mem_nhdsWithin.mono hpos)) hP
  · exact hpos x hx

/-- The measure with Laplace transform `t ^ (-ρ)` has no atoms in `(0, ∞)`. -/
private theorem RepresentsLaplaceOnIoi.measure_setOf_coe_eq_zero {ν : Measure ℝ≥0} {ρ : ℝ}
    (hν : RepresentsLaplaceOnIoi ν fun t ↦ t ^ (-ρ)) {x : ℝ} (hx : 0 < x) :
    ν {p : ℝ≥0 | (p : ℝ) = x} = 0 := by
  have := Measure.isLocallyFiniteMeasure_of_integrable_of_continuous
    (by fun_prop) (fun p : ℝ≥0 ↦ exp_pos (-(1 * (p : ℝ)))) (hν.integrable one_pos)
  have hcont : ContinuousAt (fun x : ℝ ↦ x ^ ρ / Gamma (1 + ρ)) x :=
    (continuousAt_id.rpow_const (.inl hx.ne')).div_const _
  refine (continuousAt_massFunction_iff ν x).mp (hcont.congr ?_)
  filter_upwards [lt_mem_nhds hx] with y hy
  exact (hν.massFunction_eq_rpow_div_Gamma hy.le).symm

/-! ### The two halves of Karamata's theorem -/

variable {μ : Measure ℝ≥0} {ρ c : ℝ} {G : ℝ → ℝ}

/-- The quotient of the mass function by a regularly varying function has a nonnegative limit. -/
private theorem IsRegularlyVarying.limit_massFunction_div_nonneg (hG : IsRegularlyVarying ρ G)
    (h : Tendsto (fun x ↦ massFunction μ x / G x) atTop (𝓝 c)) : 0 ≤ c :=
  ge_of_tendsto h <| hG.eventually_pos.mono fun x hx ↦ div_nonneg (massFunction_nonneg μ x) hx.le

/-- Integrability of the majorant in the Abelian half. -/
private theorem integrableOn_mul_one_add_rpow_mul_exp_neg (M : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) :
    IntegrableOn (fun v : ℝ ↦ M * (1 + (2 * v) ^ σ) * exp (-v)) (Ioi 0) := by
  have h := (GammaIntegral_convergent (s := σ + 1) (by linarith)).const_mul (2 ^ σ)
  refine IntegrableOn.congr_fun (((integrableOn_exp_neg_Ioi 0).add h).const_mul M)
    (fun v hv ↦ ?_) measurableSet_Ioi
  simp only [Pi.add_apply, add_sub_cancel_right, mul_rpow zero_le_two (mem_Ioi.mp hv).le]
  ring

/-- The Abelian half for a locally finite measure, by dominated convergence. -/
private theorem IsRegularlyVarying.tendsto_laplaceTransform_inv_div_aux
    [IsLocallyFiniteMeasure μ] (hG : IsRegularlyVarying ρ G)
    (h : Tendsto (fun x ↦ massFunction μ x / G x) atTop (𝓝 c)) :
    Tendsto (fun x ↦ laplaceTransform μ x⁻¹ / G x) atTop
      (𝓝 (∫ v in Ioi (0 : ℝ), c * (exp (-v) * v ^ (1 + ρ - 1)))) := by
  have hc : 0 ≤ c := hG.limit_massFunction_div_nonneg h
  have hσ : 0 ≤ |ρ| + 1 := by positivity
  have hUG : ∀ᶠ x in atTop, massFunction μ x ≤ (c + 1) * G x := by
    filter_upwards [hG.eventually_pos, h.eventually_le_const (lt_add_one c)] with x hx hxc
    exact (div_le_iff₀ hx).1 hxc
  have hdom := hG.eventually_comp_mul_le ((monotone_massFunction μ).monotoneOn _) (by linarith) hUG
    hσ ((le_abs_self ρ).trans_lt (lt_add_one _))
  set B : ℝ → ℝ := fun v ↦ (c + 1) * (1 + (2 * v) ^ (|ρ| + 1)) * exp (-v)
  have hBint : IntegrableOn B (Ioi 0) := integrableOn_mul_one_add_rpow_mul_exp_neg _ hσ
  have hle : ∀ᶠ x in atTop, ∀ v ∈ Ioi (0 : ℝ),
      ‖massFunction μ (x * v) / G x * exp (-v)‖ ≤ B v := by
    filter_upwards [hdom, hG.eventually_pos] with x hx hGx v hv
    rw [norm_of_nonneg (mul_nonneg (div_nonneg (massFunction_nonneg _ _) hGx.le) (exp_pos _).le)]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hGx).2 (hx v (mem_Ioi.mp hv).le))
      (exp_pos _).le
  have hmeas (x : ℝ) : AEStronglyMeasurable
      (fun v ↦ massFunction μ (x * v) / G x * exp (-v)) (volume.restrict (Ioi 0)) := by
    fun_prop
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioi 0))
    (F := fun x v ↦ massFunction μ (x * v) / G x * exp (-v))
    (f := fun v ↦ c * (exp (-v) * v ^ (1 + ρ - 1))) B (.of_forall hmeas)
    (hle.mono fun x hx ↦ (ae_restrict_mem measurableSet_Ioi).mono hx) hBint
    ((ae_restrict_mem measurableSet_Ioi).mono fun v (hv : 0 < v) ↦ ?_)
  · refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx0
    rw [laplaceTransform_inv_eq_integral_massFunction_mul μ hx0, ← integral_div]
    congr 1 with v
    ring
  · have hv' : Tendsto (fun x ↦ x * v) atTop atTop := tendsto_id.atTop_mul_const hv
    have hlim := ((h.comp hv').mul (hG.tendsto_div v hv)).mul_const (exp (-v))
    rw [mul_assoc, mul_comm (v ^ ρ), ← add_sub_cancel_left 1 ρ] at hlim
    refine hlim.congr' ?_
    filter_upwards [hv'.eventually hG.eventually_pos] with x hx
    rw [Function.comp_apply, div_mul_div_cancel₀ hx.ne']

/-- **Karamata's theorem, Abelian half.** Let `G` be regularly varying with index `ρ`. If the mass
function `U` of a measure `μ` on `ℝ≥0` satisfies `U x / G x → c` as `x → ∞`, then
`∫ e^{-p/x} dμ / G x → c Γ(1 + ρ)`. Neither integrability of the kernel nor local finiteness of `μ`
is assumed. For `ρ < 0` the hypothesis forces `c = 0`, as `U` is nondecreasing. -/
theorem IsRegularlyVarying.tendsto_laplaceTransform_inv_div (hG : IsRegularlyVarying ρ G)
    (h : Tendsto (fun x ↦ massFunction μ x / G x) atTop (𝓝 c)) :
    Tendsto (fun x ↦ laplaceTransform μ x⁻¹ / G x) atTop (𝓝 (c * Gamma (1 + ρ))) := by
  by_cases hloc : IsLocallyFiniteMeasure μ
  · have hlim := hG.tendsto_laplaceTransform_inv_div_aux h
    rcases (hG.limit_massFunction_div_nonneg h).eq_or_lt' with rfl | hc
    · simpa using hlim
    -- If `c > 0`, then `U` itself is regularly varying, and `ρ ≥ 0` since `U` is nondecreasing.
    have hρ : 0 ≤ ρ := (hG.of_tendsto_div h hc).nonneg_of_monotoneOn (x₀ := 0)
      ((monotone_massFunction μ).monotoneOn _)
    rwa [integral_const_mul, ← Gamma_eq_integral (by linarith)] at hlim
  · -- Otherwise `U` vanishes near `∞` and the kernel is integrable at no parameter.
    have hU : ∀ᶠ x in atTop, massFunction μ x = 0 := by
      simpa using mt isLocallyFiniteMeasure_of_frequently_massFunction_ne_zero hloc
    have hL (t : ℝ) : laplaceTransform μ t = 0 := by
      rw [laplaceTransform_apply, integral_undef]
      exact fun hi ↦ hloc <| Measure.isLocallyFiniteMeasure_of_integrable_of_continuous
        (by fun_prop) (fun p : ℝ≥0 ↦ exp_pos (-(t * (p : ℝ)))) hi
    have hc : c = 0 := tendsto_nhds_unique h <|
      tendsto_const_nhds.congr' (hU.mono fun x hx ↦ by simp [hx])
    simp [hL, hc]

/-- The Tauberian half, given the measure `ν` with Laplace transform `t ^ (-ρ)`. The dilated
measures `μ (x ·) / G x` converge to `c ν` by the continuity theorem. -/
private theorem IsRegularlyVarying.tendsto_massFunction_div_aux (hG : IsRegularlyVarying ρ G)
    (hμ : ∀ t > (0 : ℝ), Integrable (fun p : ℝ≥0 ↦ exp (-(t * p))) μ) (hc : 0 ≤ c)
    {ν : Measure ℝ≥0} (hν : RepresentsLaplaceOnIoi ν fun t ↦ t ^ (-ρ))
    (h : Tendsto (fun x ↦ laplaceTransform μ x⁻¹ / G x) atTop (𝓝 c)) :
    Tendsto (fun x ↦ massFunction μ x / G x) atTop (𝓝 (c / Gamma (1 + ρ))) := by
  lift c to ℝ≥0 using hc
  have hatom : ((c : ℝ≥0∞) • ν) {p : ℝ≥0 | (p : ℝ) = 1} = 0 := by
    rw [smul_apply, hν.measure_setOf_coe_eq_zero one_pos, smul_zero]
  refine tendsto_of_seq_tendsto fun u hu ↦ ?_
  -- Replace the sequence by one with values in `[1, ∞)`.
  set y : ℕ → ℝ≥0 := fun k ↦ max (u k).toNNReal 1
  have hy (k : ℕ) : 0 < y k := one_pos.trans_le (le_max_right _ _)
  have huy : ∀ᶠ k in atTop, (y k : ℝ) = u k := by
    filter_upwards [hu.eventually_ge_atTop 1] with k hk
    rw [NNReal.coe_max, coe_toNNReal _ (zero_le_one.trans hk), NNReal.coe_one, max_eq_left hk]
  have hy_lim : Tendsto (fun k ↦ (y k : ℝ)) atTop atTop := hu.congr' (huy.mono fun _ ↦ Eq.symm)
  have hGy := hy_lim.eventually hG.eventually_pos
  have key := (hν.smul c).tendsto_massFunction (v := 1)
    (μ := fun k ↦ ENNReal.ofReal (G (y k))⁻¹ • μ.map ((y k)⁻¹ * ·)) (fun k t ht ↦ ?_)
    (fun t ht ↦ ?_) hatom
  · rw [massFunction_smul_measure, ENNReal.coe_toReal,
      hν.massFunction_eq_rpow_div_Gamma zero_le_one, one_rpow, mul_one_div] at key
    refine key.congr' ?_
    filter_upwards [huy, hGy] with k hk hGk
    rw [massFunction_smul_measure, massFunction_map_const_mul _ (inv_ne_zero (hy k).ne'),
      ENNReal.toReal_ofReal (inv_nonneg.mpr hGk.le), NNReal.coe_inv, one_div, inv_inv, hk,
      inv_mul_eq_div, Function.comp_apply]
  · refine (integrable_exp_neg_mul_map_const_mul_iff.mpr (hμ _ ?_)).smul_measure
      ENNReal.ofReal_ne_top
    exact mul_pos (NNReal.coe_pos.mpr (inv_pos.mpr (hy k))) ht
  · -- The transform at `t` is `∫ e^{-p/(x/t)} dμ / G (x/t)` times `G (x/t) / G x`.
    have hyt : Tendsto (fun k ↦ (y k : ℝ) * t⁻¹) atTop atTop :=
      hy_lim.atTop_mul_const (inv_pos.mpr ht)
    have hlim := (h.comp hyt).mul ((hG.tendsto_div t⁻¹ (inv_pos.mpr ht)).comp hy_lim)
    rw [inv_rpow ht.le, ← rpow_neg ht.le] at hlim
    refine hlim.congr' ?_
    filter_upwards [hGy, hyt.eventually hG.eventually_pos] with k hGk hGkt
    rw [laplaceTransform_smul_measure, laplaceTransform_map_const_mul,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hGk.le), NNReal.coe_inv, inv_mul_eq_div]
    simp only [Function.comp_apply, mul_inv, inv_inv]
    rw [div_mul_div_cancel₀ hGkt.ne']

/-- **Karamata's theorem, Tauberian half.** Let `μ` be a measure on `ℝ≥0` whose exponential kernel
is integrable at every positive parameter, and let `G` be regularly varying with index `ρ`. If
`∫ e^{-p/x} dμ / G x → c` as `x → ∞`, then the mass function `U` of `μ` satisfies
`U x / G x → c / Γ(1 + ρ)`. -/
theorem IsRegularlyVarying.tendsto_massFunction_div (hG : IsRegularlyVarying ρ G)
    (hμ : ∀ t > (0 : ℝ), Integrable (fun p : ℝ≥0 ↦ exp (-(t * p))) μ)
    (h : Tendsto (fun x ↦ laplaceTransform μ x⁻¹ / G x) atTop (𝓝 c)) :
    Tendsto (fun x ↦ massFunction μ x / G x) atTop (𝓝 (c / Gamma (1 + ρ))) := by
  have hc : 0 ≤ c := ge_of_tendsto h <| hG.eventually_pos.mono fun x hx ↦
    div_nonneg (laplaceTransform_nonneg μ _) hx.le
  rcases hc.eq_or_lt' with rfl | hc
  · -- If `c = 0`, use `U x ≤ e ∫ e^{-p/x} dμ`.
    have hlim := h.const_mul (exp 1)
    rw [mul_zero] at hlim
    rw [zero_div]
    refine squeeze_zero' ?_ ?_ hlim
    · exact hG.eventually_pos.mono fun x hx ↦ div_nonneg (massFunction_nonneg μ x) hx.le
    · filter_upwards [hG.eventually_pos, eventually_gt_atTop 0] with x hx hx0
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        (massFunction_le_exp_one_mul_laplaceTransform_inv (hμ _ (inv_pos.mpr hx0))) hx.le
  -- If `c > 0`, the transform is regularly varying and monotone, so `ρ ≥ 0`.
  have hρ : 0 ≤ ρ := (hG.of_tendsto_div h hc).nonneg_of_monotoneOn (x₀ := 1)
    fun x hx y _ hxy ↦ laplaceTransform_anti
      (hμ _ (inv_pos.mpr (one_pos.trans_le (hx.trans hxy))))
      (inv_anti₀ (one_pos.trans_le hx) hxy)
  obtain ⟨ν, hν⟩ := exists_representsLaplaceOnIoi_of_isCompletelyMonotoneOnIoi
    (isCompletelyMonotoneOnIoi_rpow_neg hρ)
  exact hG.tendsto_massFunction_div_aux hμ hc.le hν h

/-! ### Karamata's theorem -/

/-- **Karamata's Tauberian theorem.** Let `μ` be a measure on `ℝ≥0` whose exponential kernel is
integrable at every positive parameter, with mass function `U`, and let `G` be regularly varying
with index `ρ > -1`. Then, for every real `c`, `∫ e^{-p/x} dμ / G x → c` if and only if
`U x / G x → c / Γ(1 + ρ)`, as `x → ∞`. -/
theorem IsRegularlyVarying.tendsto_laplaceTransform_inv_div_iff (hG : IsRegularlyVarying ρ G)
    (hρ : -1 < ρ) (hμ : ∀ t > (0 : ℝ), Integrable (fun p : ℝ≥0 ↦ exp (-(t * p))) μ) :
    Tendsto (fun x ↦ laplaceTransform μ x⁻¹ / G x) atTop (𝓝 c) ↔
      Tendsto (fun x ↦ massFunction μ x / G x) atTop (𝓝 (c / Gamma (1 + ρ))) := by
  refine ⟨hG.tendsto_massFunction_div hμ, fun h ↦ ?_⟩
  simpa only [div_mul_cancel₀ c (Gamma_pos_of_pos (by linarith : 0 < 1 + ρ)).ne'] using
    hG.tendsto_laplaceTransform_inv_div h

/-- **Karamata's Tauberian theorem**, as `s ↓ 0` in the Laplace transform and `x → ∞` in the mass
function. Let `μ` be a measure on `ℝ≥0` whose exponential kernel is integrable at every positive
parameter, with mass function `U`, let `ρ > -1`, and let `L` be slowly varying, that is, regularly
varying with index `0`. Then, for every real `c`, `∫ e^{-sp} dμ / (s ^ (-ρ) L (1/s)) → c` as
`s ↓ 0` if and only if `U x / (x ^ ρ L x) → c / Γ(1 + ρ)` as `x → ∞`. Measurability of `L` is not
needed. -/
theorem tendsto_laplaceTransform_div_iff
    (hμ : ∀ t > (0 : ℝ), Integrable (fun p : ℝ≥0 ↦ exp (-(t * p))) μ) (hρ : -1 < ρ)
    {L : ℝ → ℝ} (hL : IsRegularlyVarying 0 L) :
    Tendsto (fun s ↦ laplaceTransform μ s / (s ^ (-ρ) * L s⁻¹)) (𝓝[>] 0) (𝓝 c) ↔
      Tendsto (fun x ↦ massFunction μ x / (x ^ ρ * L x)) atTop (𝓝 (c / Gamma (1 + ρ))) := by
  have hG : IsRegularlyVarying ρ fun x ↦ x ^ ρ * L x := by
    simpa using (isRegularlyVarying_rpow ρ).mul hL
  rw [← hG.tendsto_laplaceTransform_inv_div_iff hρ hμ, ← inv_atTop₀, ← Filter.map_inv,
    tendsto_map'_iff]
  refine tendsto_congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp only [Function.comp_apply, inv_inv, inv_rpow hx.le, rpow_neg hx.le]

/-- **Ratio form of Karamata's theorem.** If the mass function `U` of a measure on `ℝ≥0` is
regularly varying with index `ρ`, then `∫ e^{-p/x} dμ / U x → Γ(1 + ρ)` as `x → ∞`. When the
transform is known to satisfy `∫ e^{-p/x} dμ / G x → c > 0` instead, `U` is regularly varying by
`TauCeti.IsRegularlyVarying.tendsto_massFunction_div` and
`TauCeti.IsRegularlyVarying.of_tendsto_div`. -/
theorem IsRegularlyVarying.tendsto_laplaceTransform_inv_div_massFunction
    (h : IsRegularlyVarying ρ (massFunction μ)) :
    Tendsto (fun x ↦ laplaceTransform μ x⁻¹ / massFunction μ x) atTop (𝓝 (Gamma (1 + ρ))) := by
  simpa using h.tendsto_laplaceTransform_inv_div (c := 1) <|
    tendsto_const_nhds.congr' (h.eventually_pos.mono fun x hx ↦ (div_self hx.ne').symm)

end TauCeti
