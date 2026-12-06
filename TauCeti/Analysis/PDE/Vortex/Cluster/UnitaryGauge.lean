/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.Cluster
public import TauCeti.Analysis.PDE.Vortex.FramedGauge.Basic
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.Analysis.PDE.Regularity.PlanarGradientEstimate
import TauCeti.Analysis.SpecialFunctions.Log.Bounds

/-!
# A split plane vortex in the unitary gauge of its clusters

In the coordinates of `TauCeti.Vortex.equation`, a field `x = (b₁, b₂, p, q)` has connection
`a = i (b₁ ds + b₂ dt)` and section `α = 2 (p + i q)`. Let `x`, `y₁`, `y₂` be plane vortices with
zero divisors `D₁ + D₂`, `D₁` and `D₂`. Then `α_x = h α_{y₁} α_{y₂}` for a nowhere-vanishing factor
`h` (`TauCeti.Vortex.exists_contDiff_sectionValue_eq_mul_mul_of_add`), and
`TauCeti.Analysis.PDE.Vortex.Cluster` compares the moduli: `|h| ≤ 1`, `|h|` is exponentially close
to one in the separation of the clusters, pointwise and in energy. This file compares the full
fields. The phase `h / |h|` is removed by the gauge `u` with `u h = |h|`, after which `x` is
compared with the tensor product field `mulField y₁ y₂`, of connection `a_{y₁} + a_{y₂}` and section
`α_{y₁} α_{y₂}`.

**The gauge.** For smooth vortices with the end framings of degrees `m₁ + m₂`, `m₁` and `m₂`, the
ratio `h` tends to one at infinity (`TauCeti.Vortex.tendsto_of_sectionValue_eq_mul_mul`), so
`u = exp (-i arg h) = |h| / h` is a smooth framed gauge
(`TauCeti.Vortex.exists_sectionValue_eq_mul_mul_and_exp_neg_arg_mem_framedGaugeGroup`).

**The identities.** After the gauge, the section of `x` is `|h|` times that of the product field
(`TauCeti.Vortex.sectionValue_gaugeTransform_eq_norm_mul_sectionValue_mulField`), and the
holomorphicity equations `∂bar_a α = 0` of the two fields then determine the difference of their
connections through `|h|` alone:

`|h| ((b₁ - b₁') ds + (b₂ - b₂') dt) = ∂₁|h| dt - ∂₂|h| ds`,

that is, `a - a' = i ⋆d log |h|`
(`TauCeti.Vortex.norm_smul_connectionDifferenceCLM_gaugeTransform_mulField_eq`). This is the
pointwise identity `TauCeti.Vortex.smul_connectionDifferenceCLM_eq_of_sectionValue_eq_ofReal_mul`
for two fields whose sections differ by a real factor, which holds where the sections do not
vanish and extends across the finitely many zeros by continuity.

**The estimates.** For every rate `0 ≤ c < 1 / 2` and clusters at distance at least `δ`, uniformly
over all divisors of given degrees:

* the sections differ by at most `K exp (-(c δ))` at every point
  (`TauCeti.Vortex.exists_norm_sectionValue_gaugeTransform_sub_sectionValue_mulField_le_mul_exp`),
  since `|α_{u · x} - α_{y₁} α_{y₂}| = (1 - |h|) |α_{y₁} α_{y₂}|`;
* for `c > 0` and `δ` beyond a threshold, the whole fields, connections included, differ by at most
  `K exp (-(c δ))` in squared `L²` norm
  (`TauCeti.Vortex.exists_integrable_and_integral_norm_gaugeTransform_sub_mulField_sq_le_mul_exp`).
  The connection difference has norm `|∇|h|| / |h|`, which is controlled by the energy
  `∫ ‖∇ |h|²‖² / |h|²` of `TauCeti.Analysis.PDE.Vortex.Cluster` once `|h|² ≥ 1 / 2`;
* for `c > 0` and `δ` beyond a threshold, `w = log |h|²` and its derivative are at most
  `K exp (-(c δ))` at every point. Here `|w|` is small because `1 - K exp (-(c δ)) ≤ |h|² ≤ 1`
  (`TauCeti.Vortex.exists_abs_log_norm_sq_le_mul_exp`), and `|Δ w|` is small for every `c ≥ 0`
  and every `δ` (`TauCeti.Vortex.exists_abs_laplacian_log_norm_sq_le_mul_exp`), since
  `4 Δ w = (1 - s₁) (1 - s₂) - (1 - |h|²) s₁ s₂`, with `sᵢ = |α_{yᵢ}|²`
  (`TauCeti.Vortex.laplacian_log_norm_sq_eq_of_sectionValue_eq_mul`), and both terms are small at
  every point by the pointwise overlap bound. The interior gradient estimate for Poisson's equation
  (`TauCeti.norm_fderiv_le_of_abs_le_of_abs_laplacian_le`) then bounds `‖D w‖`
  (`TauCeti.Vortex.exists_norm_fderiv_log_norm_sq_le_mul_exp`);
* consequently the whole fields, connections included, differ by at most `K exp (-(c δ))` at every
  point (`TauCeti.Vortex.exists_norm_gaugeTransform_sub_mulField_le_mul_exp`), since the connection
  difference has norm `|D w| / 2` and the section difference is at most `1 - |h|² ≤ |w|`.

Bounds on the higher derivatives of the difference are not proved here.

## References

* C. H. Taubes, *Arbitrary N-vortex solutions to the first order Ginzburg–Landau equations*,
  Comm. Math. Phys. 72 (1980), 277–292.
* A. Jaffe and C. H. Taubes, *Vortices and Monopoles*, Progress in Physics 2, Birkhäuser, 1980,
  Chapter III.
-/

public section

noncomputable section

open Complex Filter Topology MeasureTheory Laplacian
open scoped ContDiff Gradient

namespace TauCeti.Vortex

variable {x y y₁ y₂ : ℂ → EuclideanSpace ℝ (Fin 4)}

/-! ### The unitary gauge -/

/-- **The ratio of a vortex to its clusters tends to one.** If the sections of `x`, `y₁`, `y₂`
carry the end framings of degrees `m₁ + m₂`, `m₁` and `m₂`, that is, `α (z / |z|)^(-m) → 1` at
infinity, and `α_x = h α_{y₁} α_{y₂}`, then `h → 1` at infinity. -/
theorem tendsto_of_sectionValue_eq_mul_mul {m₁ m₂ : ℕ} {h : ℂ → ℂ}
    (hxframe : Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ (m₁ + m₂))⁻¹)
      (cocompact ℂ) (𝓝 1))
    (hframe₁ : Tendsto (fun z ↦ sectionValue y₁ z * ((z / (‖z‖ : ℂ)) ^ m₁)⁻¹) (cocompact ℂ) (𝓝 1))
    (hframe₂ : Tendsto (fun z ↦ sectionValue y₂ z * ((z / (‖z‖ : ℂ)) ^ m₂)⁻¹) (cocompact ℂ) (𝓝 1))
    (hα : ∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z)) :
    Tendsto h (cocompact ℂ) (𝓝 1) := by
  have hden := hframe₁.mul hframe₂
  rw [one_mul] at hden
  have hq := hxframe.div hden one_ne_zero
  rw [div_one] at hq
  refine hq.congr' ?_
  filter_upwards [hden.eventually_ne one_ne_zero] with z hz
  rw [Pi.div_apply, div_eq_iff hz, hα z, pow_add, mul_inv]
  ring

/-- **The section in the unitary gauge.** If `α_x = h α_{y₁} α_{y₂}` and the gauge `u` satisfies
`u h = |h|`, then the section of `u · x` is `|h|` times the section `α_{y₁} α_{y₂}` of the product
field. -/
theorem sectionValue_gaugeTransform_eq_norm_mul_sectionValue_mulField {h : ℂ → ℂ}
    {u : ℂ → Circle} (hα : ∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z))
    (hu : ∀ z, (u z : ℂ) * h z = ‖h z‖) (z : ℂ) :
    sectionValue (gaugeTransform u x) z = ‖h z‖ * sectionValue (mulField y₁ y₂) z := by
  rw [sectionValue_gaugeTransform, hα, sectionValue_mulField, ← mul_assoc, hu]

/-- **The connection in the unitary gauge.** Let `x`, `y₁`, `y₂` be `C¹` fields satisfying the
holomorphicity rows `∂bar_a α = 0`, the zeros of `y₁` and `y₂` given by divisors `D₁` and `D₂`,
let `α_x = h α_{y₁} α_{y₂}` for a nowhere-vanishing `C²` factor `h`, and let `u h = |h|`. Then
the connection difference of `u · x` and the product field `mulField y₁ y₂` is determined by
`|h|`:

`|h| ((b₁ - b₁') ds + (b₂ - b₂') dt) = ∂₁|h| dt - ∂₂|h| ds`

at every point, zeros of the sections included. -/
theorem norm_smul_connectionDifferenceCLM_gaugeTransform_mulField_eq {D₁ D₂ : Multiset ℂ}
    {h : ℂ → ℂ} {u : ℂ → Circle}
    (hx : ContDiff ℝ 1 x) (hy₁ : ContDiff ℝ 1 y₁) (hy₂ : ContDiff ℝ 1 y₂)
    (hxhol : ∀ z, equation x z 1 = 0 ∧ equation x z 2 = 0)
    (hy₁hol : ∀ z, equation y₁ z 1 = 0 ∧ equation y₁ z 2 = 0)
    (hy₂hol : ∀ z, equation y₂ z 1 = 0 ∧ equation y₂ z 2 = 0)
    (hD₁ : IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁))
    (hD₂ : IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂))
    (hh : ContDiff ℝ 2 h) (hh₀ : ∀ z, h z ≠ 0)
    (hα : ∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z))
    (hu : ∀ z, (u z : ℂ) * h z = ‖h z‖) (z : ℂ) :
    ‖h z‖ • connectionDifferenceCLM (gaugeTransform u x z, mulField y₁ y₂ z) =
      fderiv ℝ (fun w ↦ ‖h w‖) z 1 • imCLM - fderiv ℝ (fun w ↦ ‖h w‖) z I • reCLM := by
  have hg : ContDiff ℝ 2 fun w ↦ ‖h w‖ := hh.norm ℝ hh₀
  have huc : ContDiff ℝ 2 fun w ↦ (u w : ℂ) :=
    Circle.contDiff_coe_of_mul_eq_norm hh hh₀ hu
  have hx' : ContDiff ℝ 1 (gaugeTransform u x) := contDiff_gaugeTransform (n := 1) huc hx
  have hm : ContDiff ℝ 1 (mulField y₁ y₂) := contDiff_mulField hy₁ hy₂
  have hcomp {v : ℂ → EuclideanSpace ℝ (Fin 4)} (hv : ContDiff ℝ 1 v) (i : Fin 4) (w : ℂ) :
      DifferentiableAt ℝ (fun w ↦ v w i) w :=
    ((contDiff_piLp 2).1 hv i).differentiable (by norm_num) w
  have hdg := hg.continuous_fderiv (by norm_num)
  refine congrFun ((hg.continuous.smul (connectionDifferenceCLM.continuous.comp
    (hx'.continuous.prodMk hm.continuous))).ext_on (dense_setOf_sectionValue_mul_ne_zero hD₁ hD₂)
    (((hdg.clm_apply continuous_const).smul continuous_const).sub
      ((hdg.clm_apply continuous_const).smul continuous_const)) fun w hw ↦ ?_) z
  refine smul_connectionDifferenceCLM_eq_of_sectionValue_eq_ofReal_mul (hcomp hx' 2 w)
    (hcomp hx' 3 w) (hcomp hm 2 w) (hcomp hm 3 w) (hg.differentiable (by norm_num) w) ?_ ?_
    (.of_forall fun w ↦ sectionValue_gaugeTransform_eq_norm_mul_sectionValue_mulField hα hu w)
    (by rwa [sectionValue_mulField])
  · -- The complex defect `E₁ + i E₂` of the rows is multiplied by the gauge.
    have hE := equation_gaugeTransform_one_add_two_mul_I (huc.differentiable (by norm_num) w)
      (hcomp hx 2 w) (hcomp hx 3 w)
    rw [(hxhol w).1, (hxhol w).2, ofReal_zero, zero_mul, add_zero, mul_zero] at hE
    exact ⟨by simpa using congrArg re hE, by simpa using congrArg im hE⟩
  · exact equation_mulField_apply_one_eq_zero_and_apply_two_eq_zero
      (hcomp hy₁ 2 w) (hcomp hy₁ 3 w) (hcomp hy₂ 2 w) (hcomp hy₂ 3 w) (hy₁hol w) (hy₂hol w)

/-- **The unitary gauge of a split vortex.** Let `x`, `y₁`, `y₂` be smooth plane fields satisfying
the holomorphicity rows `∂bar_a α = 0`, with the end framings of degrees `m₁ + m₂`, `m₁` and `m₂`
and zero divisors `D₁ + D₂`, `D₁` and `D₂`. Then
`α_x = h α_{y₁} α_{y₂}` for a smooth nowhere-vanishing `h`, and the gauge
`exp (-i arg h) = |h| / h`, with `exp (-i arg h) h = |h|` (`Circle.exp_neg_arg_mul_self`), is a
smooth framed gauge. -/
theorem exists_sectionValue_eq_mul_mul_and_exp_neg_arg_mem_framedGaugeGroup {m₁ m₂ : ℕ}
    {D₁ D₂ : Multiset ℂ} (hx : ContDiff ℝ ∞ x) (hy₁ : ContDiff ℝ ∞ y₁) (hy₂ : ContDiff ℝ ∞ y₂)
    (hxhol : ∀ z, equation x z 1 = 0 ∧ equation x z 2 = 0)
    (hy₁hol : ∀ z, equation y₁ z 1 = 0 ∧ equation y₁ z 2 = 0)
    (hy₂hol : ∀ z, equation y₂ z 1 = 0 ∧ equation y₂ z 2 = 0)
    (hxframe : Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ (m₁ + m₂))⁻¹)
      (cocompact ℂ) (𝓝 1))
    (hframe₁ : Tendsto (fun z ↦ sectionValue y₁ z * ((z / (‖z‖ : ℂ)) ^ m₁)⁻¹) (cocompact ℂ) (𝓝 1))
    (hframe₂ : Tendsto (fun z ↦ sectionValue y₂ z * ((z / (‖z‖ : ℂ)) ^ m₂)⁻¹) (cocompact ℂ) (𝓝 1))
    (hD : IsZeroMultiplicity (sectionValue x) (Multiset.count · (D₁ + D₂)))
    (hD₁ : IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁))
    (hD₂ : IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂)) :
    ∃ h : ℂ → ℂ, ContDiff ℝ ∞ h ∧ (∀ z, h z ≠ 0) ∧
      (∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z)) ∧
      (fun z ↦ Circle.exp (-arg (h z))) ∈ framedGaugeGroup := by
  have hc {v : ℂ → EuclideanSpace ℝ (Fin 4)} (hv : ContDiff ℝ ∞ v) (i : Fin 4) :
      ContDiff ℝ ∞ fun w ↦ v w i := (contDiff_piLp 2).1 hv i
  have hd {v : ℂ → EuclideanSpace ℝ (Fin 4)} (hv : ContDiff ℝ ∞ v) (i : Fin 4) :
      Differentiable ℝ fun w ↦ v w i := (hc hv i).differentiable (by simp)
  have hcount : (Multiset.count · (D₁ + D₂)) = (Multiset.count · D₁) + (Multiset.count · D₂) :=
    funext fun z ↦ Multiset.count_add z D₁ D₂
  obtain ⟨h, hh, hh₀, hα⟩ := exists_contDiff_sectionValue_eq_mul_mul_of_add (k := ⊤) le_top
    (hc hx 0) (hc hx 1) (hd hx 2) (hd hx 3) hxhol (hc hy₁ 0) (hc hy₁ 1) (hd hy₁ 2)
    (hd hy₁ 3) hy₁hol (hc hy₂ 0) (hc hy₂ 1) (hd hy₂ 2) (hd hy₂ 3) hy₂hol
    (hcount ▸ hD) hD₁ hD₂
  exact ⟨h, hh, hh₀, hα, exp_neg_arg_mem_framedGaugeGroup hh hh₀
    (tendsto_of_sectionValue_eq_mul_mul hxframe hframe₁ hframe₂ hα)⟩

/-! ### Uniform estimates for separated clusters -/

/-- At a point where `α_{y₁} α_{y₂} ≠ 0`, a relative lower bound
`(1 - ε) |α_{y₁}|² |α_{y₂}|² ≤ |α_x|²` for `α_x = h α_{y₁} α_{y₂}` gives `1 - ε ≤ |h|²`. -/
private theorem one_sub_le_sq_norm_of_sectionValue_eq_mul_of_ne_zero {h : ℂ → ℂ} {ε : ℝ} {z : ℂ}
    (hα : sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z))
    (hlow : (1 - ε) * (‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ z‖ ^ 2) ≤
      ‖sectionValue x z‖ ^ 2)
    (hz : sectionValue y₁ z * sectionValue y₂ z ≠ 0) :
    1 - ε ≤ ‖h z‖ ^ 2 := by
  rw [hα, norm_mul, norm_mul, mul_pow, mul_pow] at hlow
  refine le_of_mul_le_mul_right hlow ?_
  rw [← mul_pow, ← norm_mul]
  exact pow_pos (norm_pos_iff.2 hz) 2

/-- **Uniform comparison of the sections in the unitary gauge.** For all degrees `m₁` and `m₂` and
every rate `0 ≤ c < 1 / 2` there is a constant `K` with the following property. Let `y₁` and `y₂`
be smooth plane vortices with the degree-`m₁` and degree-`m₂` end framings and zero divisors `D₁`
and `D₂`, let `x` be a `C²` vortex with `|α| → 1` at infinity and zero divisor `D₁ + D₂`, let
`α_x = h α_{y₁} α_{y₂}`, and let `u h = |h|`. If every zero of `D₁` is at distance at least `δ`
from every zero of `D₂`, then at every point

`|α_{u · x} - α_{y₁} α_{y₂}| ≤ K exp (-(c δ))`.

The constant depends only on `m₁`, `m₂` and `c`. -/
theorem exists_norm_sectionValue_gaugeTransform_sub_sectionValue_mulField_le_mul_exp
    (m₁ m₂ : ℕ) {c : ℝ} (hc₀ : 0 ≤ c) (hc : c < 1 / 2) :
    ∃ K, ∀ (x y₁ y₂ : ℂ → EuclideanSpace ℝ (Fin 4)) (D₁ D₂ : Multiset ℂ) (h : ℂ → ℂ)
      (u : ℂ → Circle),
      ContDiff ℝ 2 x → ContDiff ℝ ∞ y₁ → ContDiff ℝ ∞ y₂ → (∀ z, equation x z = 0) →
      (∀ z, equation y₁ z = 0) → (∀ z, equation y₂ z = 0) →
      Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₁ z * ((z / (‖z‖ : ℂ)) ^ m₁)⁻¹) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₂ z * ((z / (‖z‖ : ℂ)) ^ m₂)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (Multiset.count · (D₁ + D₂)) →
      IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁) →
      IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂) →
      (∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z)) →
      (∀ z, (u z : ℂ) * h z = ‖h z‖) →
      ∀ δ, (∀ a ∈ D₁, ∀ a' ∈ D₂, δ ≤ ‖a - a'‖) → ∀ z,
        ‖sectionValue (gaugeTransform u x) z - sectionValue (mulField y₁ y₂) z‖ ≤
          K * Real.exp (-(c * δ)) := by
  obtain ⟨K, hK⟩ := exists_one_sub_mul_exp_mul_le_sq_norm_sectionValue m₁ m₂ hc₀ hc
  refine ⟨max K 0, fun x y₁ y₂ D₁ D₂ h u hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂ hD
    hD₁ hD₂ hα hu δ hδ z ↦ ?_⟩
  have hy₁' : ContDiff ℝ 2 y₁ := hy₁.of_le (by simp)
  have hy₂' : ContDiff ℝ 2 y₂ := hy₂.of_le (by simp)
  have hy₁lim := tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe₁
  have hy₂lim := tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe₂
  set ε := Real.exp (-(c * δ))
  have hε : 0 ≤ max K 0 * ε := by positivity
  rw [sectionValue_gaugeTransform_eq_norm_mul_sectionValue_mulField hα hu z, ← sub_one_mul,
    norm_mul, sectionValue_mulField, norm_mul]
  rcases eq_or_ne (‖sectionValue y₁ z‖ * ‖sectionValue y₂ z‖) 0 with h0 | h0
  · rw [h0, mul_zero]
    exact hε
  have hs : 0 < ‖sectionValue y₁ z‖ * ‖sectionValue y₂ z‖ :=
    lt_of_le_of_ne (by positivity) (Ne.symm h0)
  have hlow := hK x y₁ y₂ D₁ D₂ hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂ hD hD₁ hD₂ δ
    hδ z
  have hup := norm_sectionValue_le_mul_of_add hx hy₁' hy₂' hxsol hy₁sol hy₂sol hxlim hy₁lim hy₂lim
    hD hD₁ hD₂ z
  have hhK := one_sub_le_sq_norm_of_sectionValue_eq_mul_of_ne_zero (hα z) hlow
    (by rwa [← norm_mul, norm_ne_zero_iff] at h0)
  rw [hα z, norm_mul, norm_mul] at hup
  -- `|h| ≤ 1` and `1 - K ε ≤ |h|²`, so `|1 - |h|| ≤ 1 - |h|² ≤ K ε`.
  have hh₁ : ‖h z‖ ≤ 1 := by nlinarith
  have hh₂ : 1 - max K 0 * ε ≤ ‖h z‖ ^ 2 := by
    linarith [mul_le_mul_of_nonneg_right (le_max_left K 0) (Real.exp_pos (-(c * δ))).le]
  have hs₁ := sq_norm_sectionValue_le_one hy₁' hy₁sol hy₁lim z
  have hs₂ := sq_norm_sectionValue_le_one hy₂' hy₂sol hy₂lim z
  have hn₁ : ‖sectionValue y₁ z‖ ≤ 1 := by nlinarith [norm_nonneg (sectionValue y₁ z)]
  have hn₂ : ‖sectionValue y₂ z‖ ≤ 1 := by nlinarith [norm_nonneg (sectionValue y₂ z)]
  have hprod : ‖sectionValue y₁ z‖ * ‖sectionValue y₂ z‖ ≤ 1 :=
    (mul_le_mul hn₁ hn₂ (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  rw [← ofReal_one, ← ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.2 hh₁), neg_sub]
  calc (1 - ‖h z‖) * (‖sectionValue y₁ z‖ * ‖sectionValue y₂ z‖) ≤ (1 - ‖h z‖) * 1 :=
        mul_le_mul_of_nonneg_left hprod (sub_nonneg.2 hh₁)
    _ ≤ max K 0 * ε := by nlinarith [norm_nonneg (h z)]

/-- The section components of `u · x - mulField y₁ y₂`: since the section of `u · x` is `|h|`
times that of the product field, `4 (Δp² + Δq²) = (|h| - 1)² |α_{y₁}|² |α_{y₂}|²`. -/
private theorem sq_add_sq_gaugeTransform_sub_mulField_eq {h : ℂ → ℂ} {u : ℂ → Circle}
    (hα : ∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z))
    (hu : ∀ z, (u z : ℂ) * h z = ‖h z‖) (w : ℂ) :
    4 * ((gaugeTransform u x w 2 - mulField y₁ y₂ w 2) ^ 2 +
        (gaugeTransform u x w 3 - mulField y₁ y₂ w 3) ^ 2) =
      (‖h w‖ - 1) ^ 2 * (‖sectionValue y₁ w‖ ^ 2 * ‖sectionValue y₂ w‖ ^ 2) := by
  have hdiff : sectionValue (gaugeTransform u x) w - sectionValue (mulField y₁ y₂) w =
      ((‖h w‖ - 1 : ℝ) : ℂ) * (sectionValue y₁ w * sectionValue y₂ w) := by
    rw [sectionValue_gaugeTransform_eq_norm_mul_sectionValue_mulField hα hu w,
      sectionValue_mulField]
    push_cast
    ring
  have hsec := congrArg (fun a ↦ ‖a‖ ^ 2) hdiff
  simpa only [← sectionValue_sub, sq_norm_sectionValue, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, Pi.sub_apply, PiLp.sub_apply] using hsec

/-- The connection components of `u · x - mulField y₁ y₂`: since the connection difference is
determined by `|h|`, `|h|² (Δb₁² + Δb₂²) = (∂₁|h|)² + (∂₂|h|)²`. -/
private theorem sq_norm_mul_sq_add_sq_gaugeTransform_sub_mulField_eq {D₁ D₂ : Multiset ℂ}
    {h : ℂ → ℂ} {u : ℂ → Circle} (hx : ContDiff ℝ 1 x) (hy₁ : ContDiff ℝ 1 y₁)
    (hy₂ : ContDiff ℝ 1 y₂)
    (hxhol : ∀ z, equation x z 1 = 0 ∧ equation x z 2 = 0)
    (hy₁hol : ∀ z, equation y₁ z 1 = 0 ∧ equation y₁ z 2 = 0)
    (hy₂hol : ∀ z, equation y₂ z 1 = 0 ∧ equation y₂ z 2 = 0)
    (hD₁ : IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁))
    (hD₂ : IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂))
    (hh : ContDiff ℝ 2 h) (hh₀ : ∀ z, h z ≠ 0)
    (hα : ∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z))
    (hu : ∀ z, (u z : ℂ) * h z = ‖h z‖) (w : ℂ) :
    ‖h w‖ ^ 2 * ((gaugeTransform u x w 0 - mulField y₁ y₂ w 0) ^ 2 +
        (gaugeTransform u x w 1 - mulField y₁ y₂ w 1) ^ 2) =
      fderiv ℝ (fun w ↦ ‖h w‖) w 1 ^ 2 + fderiv ℝ (fun w ↦ ‖h w‖) w I ^ 2 := by
  have hcl := norm_smul_connectionDifferenceCLM_gaugeTransform_mulField_eq hx hy₁ hy₂ hxhol
    hy₁hol hy₂hol hD₁ hD₂ hh hh₀ hα hu w
  have h₀ := congrArg (fun L ↦ L I) hcl
  have h₁ := congrArg (fun L ↦ L 1) hcl
  simp only [smul_apply, connectionDifferenceCLM_apply, sub_apply, add_apply, reCLM_apply,
    imCLM_apply, I_re, I_im, one_re, one_im, smul_eq_mul] at h₀ h₁
  simp only [mul_zero, mul_one, zero_add, add_zero, sub_zero, zero_sub] at h₀ h₁
  set Δ₀ := gaugeTransform u x w 0 - mulField y₁ y₂ w 0
  set Δ₁ := gaugeTransform u x w 1 - mulField y₁ y₂ w 1
  set r := ‖h w‖
  set a := fderiv ℝ (fun w ↦ ‖h w‖) w 1
  set b := fderiv ℝ (fun w ↦ ‖h w‖) w I
  linear_combination (r * Δ₁ + a) * h₀ + (r * Δ₀ - b) * h₁

/-- The pointwise bound behind the `L²` comparison: where `|h|² ≥ 1 / 2`, the squared distance of
`u · x` from the product field is at most `4 ‖∇ |h|²‖² / |h|² + (1 - |h|²)² |α_{y₁}|² |α_{y₂}|²`. -/
private theorem norm_sq_gaugeTransform_sub_mulField_le {D₁ D₂ : Multiset ℂ} {h : ℂ → ℂ}
    {u : ℂ → Circle} (hx : ContDiff ℝ 1 x) (hy₁ : ContDiff ℝ 1 y₁) (hy₂ : ContDiff ℝ 1 y₂)
    (hxhol : ∀ z, equation x z 1 = 0 ∧ equation x z 2 = 0)
    (hy₁hol : ∀ z, equation y₁ z 1 = 0 ∧ equation y₁ z 2 = 0)
    (hy₂hol : ∀ z, equation y₂ z 1 = 0 ∧ equation y₂ z 2 = 0)
    (hD₁ : IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁))
    (hD₂ : IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂))
    (hh : ContDiff ℝ 2 h) (hh₀ : ∀ z, h z ≠ 0)
    (hα : ∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z))
    (hu : ∀ z, (u z : ℂ) * h z = ‖h z‖) {w : ℂ} (hw : 1 / 2 ≤ ‖h w‖ ^ 2) :
    ‖gaugeTransform u x w - mulField y₁ y₂ w‖ ^ 2 ≤
      4 * (‖∇ (fun w ↦ ‖h w‖ ^ 2) w‖ ^ 2 / ‖h w‖ ^ 2) +
        (1 - ‖h w‖ ^ 2) ^ 2 * (‖sectionValue y₁ w‖ ^ 2 * ‖sectionValue y₂ w‖ ^ 2) := by
  have hg : ContDiff ℝ 2 fun w ↦ ‖h w‖ := hh.norm ℝ hh₀
  have hconn := sq_norm_mul_sq_add_sq_gaugeTransform_sub_mulField_eq hx hy₁ hy₂ hxhol hy₁hol
    hy₂hol hD₁ hD₂ hh hh₀ hα hu w
  have hsec := sq_add_sq_gaugeTransform_sub_mulField_eq hα hu w
  have hgrad : ‖∇ (fun w ↦ ‖h w‖ ^ 2) w‖ ^ 2 =
      4 * ‖h w‖ ^ 2 * (fderiv ℝ (fun w ↦ ‖h w‖) w 1 ^ 2 +
        fderiv ℝ (fun w ↦ ‖h w‖) w I ^ 2) := by
    rw [norm_gradient_sq_eq_fderiv_one_sq_add_fderiv_I_sq,
      fderiv_fun_pow 2 (hg.differentiable (by norm_num) w)]
    simp only [Nat.add_one_sub_one, pow_one, nsmul_eq_mul, Nat.cast_ofNat, smul_apply, smul_eq_mul]
    ring
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, hgrad]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  set Δ₀ := gaugeTransform u x w 0 - mulField y₁ y₂ w 0
  set Δ₁ := gaugeTransform u x w 1 - mulField y₁ y₂ w 1
  set Δ₂ := gaugeTransform u x w 2 - mulField y₁ y₂ w 2
  set Δ₃ := gaugeTransform u x w 3 - mulField y₁ y₂ w 3
  set r := ‖h w‖
  set a := fderiv ℝ (fun w ↦ ‖h w‖) w 1
  set b := fderiv ℝ (fun w ↦ ‖h w‖) w I
  set S := ‖sectionValue y₁ w‖ ^ 2 * ‖sectionValue y₂ w‖ ^ 2
  have hr : 0 < r := norm_pos_iff.2 (hh₀ w)
  have hS₀ : 0 ≤ S := by positivity
  have hsec' : 4 * (Δ₂ ^ 2 + Δ₃ ^ 2) = (r - 1) ^ 2 * S := hsec
  have hcancel : 4 * r ^ 2 * (a ^ 2 + b ^ 2) / r ^ 2 = 4 * (a ^ 2 + b ^ 2) := by field_simp
  rw [hcancel]
  -- The connection part is `(a² + b²) / r² ≤ 2 (a² + b²)`, as `r² ≥ 1 / 2`, and the section
  -- part is `(1 - r)² S / 4 ≤ (1 - r²)² S`.
  have h₁' : Δ₀ ^ 2 + Δ₁ ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
    nlinarith [hw, hconn, sq_nonneg Δ₀, sq_nonneg Δ₁]
  have hfour : 0 ≤ 4 * (1 + r) ^ 2 - 1 := by nlinarith
  have h₂' : (r - 1) ^ 2 * S ≤ 4 * ((1 - r ^ 2) ^ 2 * S) := by
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (r - 1)) hS₀) hfour]
  linarith [sq_nonneg a, sq_nonneg b, hsec']

/-- A relative lower bound `(1 - ε) |α_{y₁}|² |α_{y₂}|² ≤ |α_x|²` for `α_x = h α_{y₁} α_{y₂}` gives
`1 - ε ≤ |h|²` where `α_{y₁} α_{y₂} ≠ 0`, hence everywhere when those points are dense. -/
private theorem one_sub_le_sq_norm_of_sectionValue_eq_mul {h : ℂ → ℂ} {ε : ℝ}
    (hS : Dense {z | sectionValue y₁ z * sectionValue y₂ z ≠ 0}) (hh : Continuous h)
    (hα : ∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z))
    (hlow : ∀ z, (1 - ε) * (‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ z‖ ^ 2) ≤
      ‖sectionValue x z‖ ^ 2) (z : ℂ) :
    1 - ε ≤ ‖h z‖ ^ 2 := by
  exact le_on_closure (g := fun w ↦ ‖h w‖ ^ 2)
    (fun w hw ↦ one_sub_le_sq_norm_of_sectionValue_eq_mul_of_ne_zero (hα w) (hlow w) hw)
    continuousOn_const (hh.norm.pow 2).continuousOn (hS.closure_eq ▸ Set.mem_univ z)

/-- `1 - A ε ≤ |h|² ≤ 1` for the ratio `h` of a vortex to its separated clusters, with `A ≥ 0`:
the relative comparison of the sections, transported from the dense set where the clusters do not
vanish. -/
private theorem exists_one_sub_mul_exp_le_sq_norm (m₁ m₂ : ℕ) {c : ℝ} (hc₀ : 0 ≤ c)
    (hc : c < 1 / 2) :
    ∃ A, 0 ≤ A ∧ ∀ (x y₁ y₂ : ℂ → EuclideanSpace ℝ (Fin 4)) (D₁ D₂ : Multiset ℂ) (h : ℂ → ℂ),
      ContDiff ℝ 2 x → ContDiff ℝ ∞ y₁ → ContDiff ℝ ∞ y₂ → (∀ z, equation x z = 0) →
      (∀ z, equation y₁ z = 0) → (∀ z, equation y₂ z = 0) →
      Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₁ z * ((z / (‖z‖ : ℂ)) ^ m₁)⁻¹) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₂ z * ((z / (‖z‖ : ℂ)) ^ m₂)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (Multiset.count · (D₁ + D₂)) →
      IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁) →
      IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂) →
      ContDiff ℝ 2 h → (∀ z, h z ≠ 0) →
      (∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z)) →
      ∀ δ, (∀ a ∈ D₁, ∀ a' ∈ D₂, δ ≤ ‖a - a'‖) → ∀ z,
        1 - A * Real.exp (-(c * δ)) ≤ ‖h z‖ ^ 2 ∧ ‖h z‖ ^ 2 ≤ 1 := by
  obtain ⟨K₁, hK₁⟩ := exists_one_sub_mul_exp_mul_le_sq_norm_sectionValue m₁ m₂ hc₀ hc
  refine ⟨max K₁ 0, le_max_right _ _, fun x y₁ y₂ D₁ D₂ h hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim
    hframe₁ hframe₂ hD hD₁ hD₂ hh hh₀ hα δ hδ z ↦ ⟨?_, ?_⟩⟩
  · have hS := dense_setOf_sectionValue_mul_ne_zero hD₁ hD₂
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.exp_pos _).le) 1).trans (one_sub_le_sq_norm_of_sectionValue_eq_mul hS hh.continuous
        hα (hK₁ x y₁ y₂ D₁ D₂ hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂ hD hD₁ hD₂ δ
          hδ) z)
  · exact pow_le_one₀ (norm_nonneg _) (norm_le_one_of_sectionValue_eq_mul hx (hy₁.of_le (by simp))
      (hy₂.of_le (by simp)) hxsol hy₁sol hy₂sol hxlim
      (tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe₁)
      (tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe₂) hh hh₀ hα
      (dense_setOf_sectionValue_mul_ne_zero hD₁ hD₂) z)

/-- For a rate `c > 0`, `A exp (-(c δ)) ≤ 1 / 2` beyond a threshold `δ₀`. -/
private theorem exists_mul_exp_le_one_half (A : ℝ) {c : ℝ} (hc₀ : 0 < c) :
    ∃ δ₀, ∀ δ, δ₀ ≤ δ → A * Real.exp (-(c * δ)) ≤ 1 / 2 := by
  have hlim : Tendsto (fun δ : ℝ ↦ A * Real.exp (-(c * δ))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc₀)).const_mul A
  exact eventually_atTop.1 (hlim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))

/-- **Uniform `L²` comparison of the fields in the unitary gauge.** For all degrees `m₁` and `m₂`
and every rate `0 < c < 1 / 2` there are constants `K` and `δ₀` with the following property. Let
`y₁` and `y₂` be smooth plane vortices with the degree-`m₁` and degree-`m₂` end framings and zero
divisors `D₁` and `D₂`, let `x` be a `C²` vortex with `|α| → 1` at infinity and zero divisor
`D₁ + D₂`, let `α_x = h α_{y₁} α_{y₂}` for a nowhere-vanishing `C²` factor `h`, and let `u h = |h|`.
If every zero of `D₁` is at distance at least `δ ≥ δ₀` from every zero of `D₂`, then
`|u · x - mulField y₁ y₂|²` is integrable and

`∫ |u · x - mulField y₁ y₂|² ≤ K exp (-(c δ))`,

connection and section components together. The constants depend only on `m₁`, `m₂` and `c`. -/
theorem exists_integrable_and_integral_norm_gaugeTransform_sub_mulField_sq_le_mul_exp
    (m₁ m₂ : ℕ) {c : ℝ} (hc₀ : 0 < c) (hc : c < 1 / 2) :
    ∃ K δ₀, ∀ (x y₁ y₂ : ℂ → EuclideanSpace ℝ (Fin 4)) (D₁ D₂ : Multiset ℂ) (h : ℂ → ℂ)
      (u : ℂ → Circle),
      ContDiff ℝ 2 x → ContDiff ℝ ∞ y₁ → ContDiff ℝ ∞ y₂ → (∀ z, equation x z = 0) →
      (∀ z, equation y₁ z = 0) → (∀ z, equation y₂ z = 0) →
      Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₁ z * ((z / (‖z‖ : ℂ)) ^ m₁)⁻¹) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₂ z * ((z / (‖z‖ : ℂ)) ^ m₂)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (Multiset.count · (D₁ + D₂)) →
      IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁) →
      IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂) →
      ContDiff ℝ 2 h → (∀ z, h z ≠ 0) →
      (∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z)) →
      (∀ z, (u z : ℂ) * h z = ‖h z‖) →
      ∀ δ, δ₀ ≤ δ → (∀ a ∈ D₁, ∀ a' ∈ D₂, δ ≤ ‖a - a'‖) →
        Integrable (fun z ↦ ‖gaugeTransform u x z - mulField y₁ y₂ z‖ ^ 2) ∧
          ∫ z, ‖gaugeTransform u x z - mulField y₁ y₂ z‖ ^ 2 ≤ K * Real.exp (-(c * δ)) := by
  obtain ⟨A, -, hH⟩ := exists_one_sub_mul_exp_le_sq_norm m₁ m₂ hc₀.le hc
  obtain ⟨K₂, hK₂⟩ :=
    exists_four_mul_integral_norm_gradient_sq_div_add_integral_le_mul_exp m₁ m₂ hc₀.le hc
  -- Beyond `δ₀`, `A exp (-(c δ)) ≤ 1 / 2`, so `|h|² ≥ 1 / 2` everywhere.
  obtain ⟨δ₀, hδ₀⟩ := exists_mul_exp_le_one_half A hc₀
  refine ⟨K₂, δ₀, fun x y₁ y₂ D₁ D₂ h u hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂ hD
    hD₁ hD₂ hh hh₀ hα hu δ hδ₀δ hδ ↦ ?_⟩
  have hy₁' : ContDiff ℝ 2 y₁ := hy₁.of_le (by simp)
  have hy₂' : ContDiff ℝ 2 y₂ := hy₂.of_le (by simp)
  have hy₁lim := tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe₁
  have hy₂lim := tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe₂
  have hH' := hH x y₁ y₂ D₁ D₂ h hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂ hD hD₁ hD₂
    hh hh₀ hα δ hδ
  have hh₂ (w : ℂ) : 1 / 2 ≤ ‖h w‖ ^ 2 := by linarith [hδ₀ δ hδ₀δ, (hH' w).1]
  have hbound (w : ℂ) := norm_sq_gaugeTransform_sub_mulField_le (hx.of_le (by norm_num))
    (hy₁.of_le (by simp)) (hy₂.of_le (by simp)) (fun w ↦ by simp [hxsol w])
    (fun w ↦ by simp [hy₁sol w]) (fun w ↦ by simp [hy₂sol w]) hD₁ hD₂ hh hh₀ hα hu (hh₂ w)
  have hA := (integrable_norm_gradient_sq_div_of_sectionValue_eq_mul hx hy₁' hy₂' hxsol hy₁sol
    hy₂sol hxlim hy₁lim hy₂lim hD₁ hD₂ hh hh₀ hα).const_mul 4
  have hB := integrable_one_sub_sq_norm_sq_mul_of_sectionValue_eq_mul hx hy₁' hy₂' hxsol hy₁sol
    hy₂sol hxlim hy₁lim hy₂lim hh.continuous (fun w ↦ (hH' w).2) hα
  have hFint : Integrable fun w ↦ ‖gaugeTransform u x w - mulField y₁ y₂ w‖ ^ 2 :=
    (hA.add hB).mono' ((((continuous_gaugeTransform
      ((Circle.contDiff_coe_of_mul_eq_norm hh hh₀ hu).of_le (by norm_num)) hx.continuous).sub
        (contDiff_mulField hy₁' hy₂').continuous).norm.pow 2).aestronglyMeasurable)
      (.of_forall fun w ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact hbound w)
  refine ⟨hFint, ?_⟩
  calc ∫ w, ‖gaugeTransform u x w - mulField y₁ y₂ w‖ ^ 2
      ≤ ∫ w, (4 * (‖∇ (fun w ↦ ‖h w‖ ^ 2) w‖ ^ 2 / ‖h w‖ ^ 2) +
          (1 - ‖h w‖ ^ 2) ^ 2 * (‖sectionValue y₁ w‖ ^ 2 * ‖sectionValue y₂ w‖ ^ 2)) :=
        integral_mono hFint (hA.add hB) hbound
    _ = 4 * (∫ w, ‖∇ (fun w ↦ ‖h w‖ ^ 2) w‖ ^ 2 / ‖h w‖ ^ 2) +
          ∫ w, (1 - ‖h w‖ ^ 2) ^ 2 * (‖sectionValue y₁ w‖ ^ 2 * ‖sectionValue y₂ w‖ ^ 2) := by
        rw [integral_add hA hB, integral_const_mul]
    _ ≤ K₂ * Real.exp (-(c * δ)) :=
        hK₂ x y₁ y₂ D₁ D₂ h hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂ hD₁ hD₂ hh hh₀ hα
          δ hδ

/-! ### Pointwise estimates for separated clusters -/

/-- The right side of the scalar equation of the ratio is small when both of its terms are:
if `0 ≤ s₁, s₂ ≤ 1`, `1 - t ≤ g ≤ 1` and `(1 - s₁) (1 - s₂) ≤ e`, then
`|g s₁ s₂ - s₁ - s₂ + 1| ≤ t + e`. -/
private theorem abs_mul_mul_sub_sub_add_one_le {g s₁ s₂ t e : ℝ} (hs₁₀ : 0 ≤ s₁) (hs₁ : s₁ ≤ 1)
    (hs₂₀ : 0 ≤ s₂) (hs₂ : s₂ ≤ 1) (hg : g ≤ 1) (hgt : 1 - t ≤ g)
    (he : (1 - s₁) * (1 - s₂) ≤ e) :
    |g * (s₁ * s₂) - s₁ - s₂ + 1| ≤ t + e := by
  -- `g s₁ s₂ - s₁ - s₂ + 1 = (1 - s₁) (1 - s₂) - (1 - g) s₁ s₂`, two terms in `[0, e]`, `[0, t]`.
  have hS : s₁ * s₂ ≤ 1 := (mul_le_mul hs₁ hs₂ hs₂₀ zero_le_one).trans_eq (one_mul 1)
  have hov : 0 ≤ (1 - s₁) * (1 - s₂) := mul_nonneg (by linarith) (by linarith)
  have hgs : 0 ≤ (1 - g) * (s₁ * s₂) := mul_nonneg (by linarith) (mul_nonneg hs₁₀ hs₂₀)
  have hgs' : (1 - g) * (s₁ * s₂) ≤ t :=
    (mul_le_of_le_one_right (by linarith) hS).trans (by linarith)
  rw [show g * (s₁ * s₂) - s₁ - s₂ + 1 = (1 - s₁) * (1 - s₂) - (1 - g) * (s₁ * s₂) by ring,
    abs_le]
  constructor <;> linarith

/-- **Uniform pointwise bound for the logarithm of the ratio.** For all degrees `m₁` and `m₂` and
every rate `0 < c < 1 / 2` there are constants `K` and `δ₀` with the following property. Let `y₁`
and `y₂` be smooth plane vortices with the degree-`m₁` and degree-`m₂` end framings and zero
divisors `D₁` and `D₂`, let `x` be a `C²` vortex with `|α| → 1` at infinity and zero divisor
`D₁ + D₂`, and let `α_x = h α_{y₁} α_{y₂}` for a nowhere-vanishing `C²` factor `h`. If every zero
of `D₁` is at distance at least `δ ≥ δ₀` from every zero of `D₂`, then at every point

`|log |h|²| ≤ K exp (-(c δ))`.

The constants depend only on `m₁`, `m₂` and `c`. -/
theorem exists_abs_log_norm_sq_le_mul_exp (m₁ m₂ : ℕ) {c : ℝ} (hc₀ : 0 < c) (hc : c < 1 / 2) :
    ∃ K δ₀, ∀ (x y₁ y₂ : ℂ → EuclideanSpace ℝ (Fin 4)) (D₁ D₂ : Multiset ℂ) (h : ℂ → ℂ),
      ContDiff ℝ 2 x → ContDiff ℝ ∞ y₁ → ContDiff ℝ ∞ y₂ → (∀ z, equation x z = 0) →
      (∀ z, equation y₁ z = 0) → (∀ z, equation y₂ z = 0) →
      Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₁ z * ((z / (‖z‖ : ℂ)) ^ m₁)⁻¹) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₂ z * ((z / (‖z‖ : ℂ)) ^ m₂)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (Multiset.count · (D₁ + D₂)) →
      IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁) →
      IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂) →
      ContDiff ℝ 2 h → (∀ z, h z ≠ 0) →
      (∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z)) →
      ∀ δ, δ₀ ≤ δ → (∀ a ∈ D₁, ∀ a' ∈ D₂, δ ≤ ‖a - a'‖) → ∀ z,
        |Real.log (‖h z‖ ^ 2)| ≤ K * Real.exp (-(c * δ)) := by
  obtain ⟨A, -, hA⟩ := exists_one_sub_mul_exp_le_sq_norm m₁ m₂ hc₀.le hc
  -- Beyond `δ₀`, `A exp (-(c δ)) ≤ 1 / 2`, so `|h|² ≥ 1 / 2` everywhere.
  obtain ⟨δ₀, hδ₀⟩ := exists_mul_exp_le_one_half A hc₀
  refine ⟨2 * A, δ₀, fun x y₁ y₂ D₁ D₂ h hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂ hD
    hD₁ hD₂ hh hh₀ hα δ hδ₀δ hδ z ↦ ?_⟩
  obtain ⟨hlow, hup⟩ := hA x y₁ y₂ D₁ D₂ h hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂ hD
    hD₁ hD₂ hh hh₀ hα δ hδ z
  have hAε := hδ₀ δ hδ₀δ
  calc _ ≤ 2 * (1 - ‖h z‖ ^ 2) := Real.abs_log_le_two_mul_one_sub (by linarith) hup
    _ ≤ 2 * A * Real.exp (-(c * δ)) := by linarith

/-- **Uniform pointwise bound for the Laplacian of the logarithm of the ratio.** For all degrees
`m₁` and `m₂` and every rate `0 ≤ c < 1 / 2` there is a constant `K` with the following property.
With `x`, `y₁`, `y₂`, `D₁`, `D₂` and `h` as in
`TauCeti.Vortex.exists_abs_log_norm_sq_le_mul_exp`, if every zero of `D₁` is at distance at least
`δ` from every zero of `D₂`, then at every point

`|Δ log |h|²| ≤ K exp (-(c δ))`.

Here `4 Δ log |h|² = (1 - s₁) (1 - s₂) - (1 - |h|²) s₁ s₂` with `sᵢ = |α_{yᵢ}|²`, and both terms
are small at every point. The constant depends only on `m₁`, `m₂` and `c`. -/
theorem exists_abs_laplacian_log_norm_sq_le_mul_exp (m₁ m₂ : ℕ) {c : ℝ} (hc₀ : 0 ≤ c)
    (hc : c < 1 / 2) :
    ∃ K, ∀ (x y₁ y₂ : ℂ → EuclideanSpace ℝ (Fin 4)) (D₁ D₂ : Multiset ℂ) (h : ℂ → ℂ),
      ContDiff ℝ 2 x → ContDiff ℝ ∞ y₁ → ContDiff ℝ ∞ y₂ → (∀ z, equation x z = 0) →
      (∀ z, equation y₁ z = 0) → (∀ z, equation y₂ z = 0) →
      Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₁ z * ((z / (‖z‖ : ℂ)) ^ m₁)⁻¹) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₂ z * ((z / (‖z‖ : ℂ)) ^ m₂)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (Multiset.count · (D₁ + D₂)) →
      IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁) →
      IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂) →
      ContDiff ℝ 2 h → (∀ z, h z ≠ 0) →
      (∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z)) →
      ∀ δ, (∀ a ∈ D₁, ∀ a' ∈ D₂, δ ≤ ‖a - a'‖) → ∀ z,
        |Δ (fun w ↦ Real.log (‖h w‖ ^ 2)) z| ≤ K * Real.exp (-(c * δ)) := by
  obtain ⟨A, -, hA⟩ := exists_one_sub_mul_exp_le_sq_norm m₁ m₂ hc₀ hc
  obtain ⟨Kg, hKg⟩ := exists_one_sub_sq_norm_sectionValue_mul_one_sub_le_mul_exp m₁ m₂ hc₀ hc
  refine ⟨(A + Kg) / 4, fun x y₁ y₂ D₁ D₂ h hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂
    hD hD₁ hD₂ hh hh₀ hα δ hδ z ↦ ?_⟩
  have hy₁' : ContDiff ℝ 2 y₁ := hy₁.of_le (by simp)
  have hy₂' : ContDiff ℝ 2 y₂ := hy₂.of_le (by simp)
  have hy₁lim := tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe₁
  have hy₂lim := tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe₂
  obtain ⟨hlow, hup⟩ := hA x y₁ y₂ D₁ D₂ h hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂ hD
    hD₁ hD₂ hh hh₀ hα δ hδ z
  rw [laplacian_log_norm_sq_eq_of_sectionValue_eq_mul hx hy₁' hy₂' hxsol hy₁sol hy₂sol hh hh₀ hα
    (dense_setOf_sectionValue_mul_ne_zero hD₁ hD₂), abs_div, abs_of_pos (four_pos : (0 : ℝ) < 4),
    div_le_iff₀ four_pos]
  calc _ ≤ A * Real.exp (-(c * δ)) + Kg * Real.exp (-(c * δ)) :=
        abs_mul_mul_sub_sub_add_one_le (by positivity)
          (sq_norm_sectionValue_le_one hy₁' hy₁sol hy₁lim z) (by positivity)
          (sq_norm_sectionValue_le_one hy₂' hy₂sol hy₂lim z) hup hlow
          (hKg y₁ y₂ D₁ D₂ hy₁ hy₂ hy₁sol hy₂sol hframe₁ hframe₂ hD₁ hD₂ δ hδ z)
    _ = (A + Kg) / 4 * Real.exp (-(c * δ)) * 4 := by ring

/-- **Uniform gradient bound for the logarithm of the ratio.** For all degrees `m₁` and `m₂` and
every rate `0 < c < 1 / 2` there are constants `K` and `δ₀` with the following property. With `x`,
`y₁`, `y₂`, `D₁`, `D₂` as in `TauCeti.Vortex.exists_abs_log_norm_sq_le_mul_exp` and
`α_x = h α_{y₁} α_{y₂}` for a nowhere-vanishing `C⁴` factor `h`, if every zero of `D₁` is at
distance at least `δ ≥ δ₀` from every zero of `D₂`, then at every point

`‖D log |h|²‖ ≤ K exp (-(c δ))`.

This is the interior gradient estimate for Poisson's equation applied to `log |h|²`, which is
small together with its Laplacian. The constants depend only on `m₁`, `m₂` and `c`. -/
theorem exists_norm_fderiv_log_norm_sq_le_mul_exp (m₁ m₂ : ℕ) {c : ℝ} (hc₀ : 0 < c)
    (hc : c < 1 / 2) :
    ∃ K δ₀, ∀ (x y₁ y₂ : ℂ → EuclideanSpace ℝ (Fin 4)) (D₁ D₂ : Multiset ℂ) (h : ℂ → ℂ),
      ContDiff ℝ 2 x → ContDiff ℝ ∞ y₁ → ContDiff ℝ ∞ y₂ → (∀ z, equation x z = 0) →
      (∀ z, equation y₁ z = 0) → (∀ z, equation y₂ z = 0) →
      Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₁ z * ((z / (‖z‖ : ℂ)) ^ m₁)⁻¹) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₂ z * ((z / (‖z‖ : ℂ)) ^ m₂)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (Multiset.count · (D₁ + D₂)) →
      IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁) →
      IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂) →
      ContDiff ℝ 4 h → (∀ z, h z ≠ 0) →
      (∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z)) →
      ∀ δ, δ₀ ≤ δ → (∀ a ∈ D₁, ∀ a' ∈ D₂, δ ≤ ‖a - a'‖) → ∀ z,
        ‖fderiv ℝ (fun w ↦ Real.log (‖h w‖ ^ 2)) z‖ ≤ K * Real.exp (-(c * δ)) := by
  obtain ⟨K₀, δ₀, hK₀⟩ := exists_abs_log_norm_sq_le_mul_exp m₁ m₂ hc₀ hc
  obtain ⟨K₂, hK₂⟩ := exists_abs_laplacian_log_norm_sq_le_mul_exp m₁ m₂ hc₀.le hc
  refine ⟨8 * K₀ + 340 * K₂, δ₀, fun x y₁ y₂ D₁ D₂ h hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁
    hframe₂ hD hD₁ hD₂ hh hh₀ hα δ hδ₀δ hδ z ↦ ?_⟩
  have hh₂ : ContDiff ℝ 2 h := hh.of_le (by norm_num)
  have hw : ContDiff ℝ 4 fun w ↦ Real.log (‖h w‖ ^ 2) :=
    (hh.norm_sq ℝ).log fun w ↦ pow_ne_zero 2 (norm_ne_zero_iff.2 (hh₀ w))
  -- The interior gradient estimate on discs of radius one.
  calc _ ≤ 8 * (K₀ * Real.exp (-(c * δ))) / 1 + 340 * (K₂ * Real.exp (-(c * δ))) * 1 :=
        norm_fderiv_le_of_abs_le_of_abs_laplacian_le (fun y _ ↦ hw.contDiffAt) one_pos
          (fun y _ ↦ hK₀ x y₁ y₂ D₁ D₂ h hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂ hD
            hD₁ hD₂ hh₂ hh₀ hα δ hδ₀δ hδ y)
          (fun y _ ↦ hK₂ x y₁ y₂ D₁ D₂ h hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂ hD
            hD₁ hD₂ hh₂ hh₀ hα δ hδ y)
    _ = (8 * K₀ + 340 * K₂) * Real.exp (-(c * δ)) := by ring

/-- `d|h| = (|h| / 2) d log |h|²` where `h` does not vanish, by the chain rule for
`log (|h|²)`. -/
private theorem fderiv_norm_eq_half_norm_smul_fderiv_log_norm_sq {h : ℂ → ℂ} {w : ℂ}
    (hd : DifferentiableAt ℝ (fun w ↦ ‖h w‖) w) (hw : h w ≠ 0) :
    fderiv ℝ (fun w ↦ ‖h w‖) w = (‖h w‖ / 2) • fderiv ℝ (fun w ↦ Real.log (‖h w‖ ^ 2)) w := by
  have hr : ‖h w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  rw [((hd.hasFDerivAt.pow 2).log (pow_ne_zero 2 hr)).fderiv]
  ext v
  simp only [smul_apply, smul_eq_mul, nsmul_eq_mul]
  field_simp
  ring

/-- At a point, the squared distance of `u · x` from the product field is controlled by the
derivative of `log |h|²`, which determines the connection difference, and by `1 - |h|²`, which
determines the section difference. -/
private theorem norm_sq_gaugeTransform_sub_mulField_le_of_fderiv {D₁ D₂ : Multiset ℂ}
    {h : ℂ → ℂ} {u : ℂ → Circle} (hx : ContDiff ℝ 1 x) (hy₁ : ContDiff ℝ 1 y₁)
    (hy₂ : ContDiff ℝ 1 y₂)
    (hxhol : ∀ z, equation x z 1 = 0 ∧ equation x z 2 = 0)
    (hy₁hol : ∀ z, equation y₁ z 1 = 0 ∧ equation y₁ z 2 = 0)
    (hy₂hol : ∀ z, equation y₂ z 1 = 0 ∧ equation y₂ z 2 = 0)
    (hD₁ : IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁))
    (hD₂ : IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂))
    (hh : ContDiff ℝ 2 h) (hh₀ : ∀ z, h z ≠ 0)
    (hα : ∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z))
    (hu : ∀ z, (u z : ℂ) * h z = ‖h z‖) {w : ℂ}
    (hs : ‖sectionValue y₁ w‖ ^ 2 * ‖sectionValue y₂ w‖ ^ 2 ≤ 1) :
    ‖gaugeTransform u x w - mulField y₁ y₂ w‖ ^ 2 ≤
      ‖fderiv ℝ (fun w ↦ Real.log (‖h w‖ ^ 2)) w‖ ^ 2 / 2 + (1 - ‖h w‖ ^ 2) ^ 2 / 4 := by
  have hconn := sq_norm_mul_sq_add_sq_gaugeTransform_sub_mulField_eq hx hy₁ hy₂ hxhol hy₁hol
    hy₂hol hD₁ hD₂ hh hh₀ hα hu w
  have hsec := sq_add_sq_gaugeTransform_sub_mulField_eq hα hu w
  have hd := fderiv_norm_eq_half_norm_smul_fderiv_log_norm_sq
    ((hh.norm ℝ hh₀).differentiable two_ne_zero w) (hh₀ w)
  have hd₁ := congrArg (fun L ↦ L 1) hd
  have hdI := congrArg (fun L ↦ L I) hd
  simp only [smul_apply, smul_eq_mul] at hd₁ hdI
  -- The derivative of `log |h|²` along `1` and `I` is bounded by its norm.
  have hb₁ := (fderiv ℝ (fun w ↦ Real.log (‖h w‖ ^ 2)) w).le_opNorm 1
  have hbI := (fderiv ℝ (fun w ↦ Real.log (‖h w‖ ^ 2)) w).le_opNorm I
  rw [norm_one, mul_one, Real.norm_eq_abs] at hb₁
  rw [norm_I, mul_one, Real.norm_eq_abs] at hbI
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  rw [hd₁, hdI] at hconn
  set Δ₀ := gaugeTransform u x w 0 - mulField y₁ y₂ w 0
  set Δ₁ := gaugeTransform u x w 1 - mulField y₁ y₂ w 1
  set r := ‖h w‖
  set a' := fderiv ℝ (fun w ↦ Real.log (‖h w‖ ^ 2)) w 1
  set b' := fderiv ℝ (fun w ↦ Real.log (‖h w‖ ^ 2)) w I
  set N := ‖fderiv ℝ (fun w ↦ Real.log (‖h w‖ ^ 2)) w‖
  set S := ‖sectionValue y₁ w‖ ^ 2 * ‖sectionValue y₂ w‖ ^ 2
  have hr : 0 < r := norm_pos_iff.2 (hh₀ w)
  -- The connection part: `r² (Δ₀² + Δ₁²) = r² (a'² + b'²) / 4`, so `Δ₀² + Δ₁² ≤ N² / 2`.
  have hconn' : Δ₀ ^ 2 + Δ₁ ^ 2 = (a' ^ 2 + b' ^ 2) / 4 :=
    mul_left_cancel₀ (pow_ne_zero 2 hr.ne') (by rw [hconn]; ring)
  have ha' : a' ^ 2 ≤ N ^ 2 := sq_le_sq' (abs_le.1 hb₁).1 (abs_le.1 hb₁).2
  have hb' : b' ^ 2 ≤ N ^ 2 := sq_le_sq' (abs_le.1 hbI).1 (abs_le.1 hbI).2
  -- The section part: `4 (Δ₂² + Δ₃²) = (r - 1)² S ≤ (1 - r²)²`.
  have hsec' : (r - 1) ^ 2 * S ≤ (1 - r ^ 2) ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg (r - 1)) (show 0 ≤ (1 + r) ^ 2 - S by nlinarith)]
  linarith

/-- **Uniform pointwise comparison of the fields in the unitary gauge.** For all degrees `m₁` and
`m₂` and every rate `0 < c < 1 / 2` there are constants `K` and `δ₀` with the following property.
Let `y₁` and `y₂` be smooth plane vortices with the degree-`m₁` and degree-`m₂` end framings and
zero divisors `D₁` and `D₂`, let `x` be a `C²` vortex with `|α| → 1` at infinity and zero divisor
`D₁ + D₂`, let `α_x = h α_{y₁} α_{y₂}` for a nowhere-vanishing `C⁴` factor `h`, and let
`u h = |h|`. If every zero of `D₁` is at distance at least `δ ≥ δ₀` from every zero of `D₂`, then
at every point

`|u · x - mulField y₁ y₂| ≤ K exp (-(c δ))`,

connection and section components together. The constants depend only on `m₁`, `m₂` and `c`. -/
theorem exists_norm_gaugeTransform_sub_mulField_le_mul_exp (m₁ m₂ : ℕ) {c : ℝ} (hc₀ : 0 < c)
    (hc : c < 1 / 2) :
    ∃ K δ₀, ∀ (x y₁ y₂ : ℂ → EuclideanSpace ℝ (Fin 4)) (D₁ D₂ : Multiset ℂ) (h : ℂ → ℂ)
      (u : ℂ → Circle),
      ContDiff ℝ 2 x → ContDiff ℝ ∞ y₁ → ContDiff ℝ ∞ y₂ → (∀ z, equation x z = 0) →
      (∀ z, equation y₁ z = 0) → (∀ z, equation y₂ z = 0) →
      Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₁ z * ((z / (‖z‖ : ℂ)) ^ m₁)⁻¹) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₂ z * ((z / (‖z‖ : ℂ)) ^ m₂)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (Multiset.count · (D₁ + D₂)) →
      IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁) →
      IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂) →
      ContDiff ℝ 4 h → (∀ z, h z ≠ 0) →
      (∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z)) →
      (∀ z, (u z : ℂ) * h z = ‖h z‖) →
      ∀ δ, δ₀ ≤ δ → (∀ a ∈ D₁, ∀ a' ∈ D₂, δ ≤ ‖a - a'‖) → ∀ z,
        ‖gaugeTransform u x z - mulField y₁ y₂ z‖ ≤ K * Real.exp (-(c * δ)) := by
  obtain ⟨K₀, δ₀, hK₀⟩ := exists_abs_log_norm_sq_le_mul_exp m₁ m₂ hc₀ hc
  obtain ⟨K₁, δ₁, hK₁⟩ := exists_norm_fderiv_log_norm_sq_le_mul_exp m₁ m₂ hc₀ hc
  obtain ⟨A, -, hA⟩ := exists_one_sub_mul_exp_le_sq_norm m₁ m₂ hc₀.le hc
  set K := max K₀ K₁
  refine ⟨max K 0 * 2, max δ₀ δ₁, fun x y₁ y₂ D₁ D₂ h u hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁
    hframe₂ hD hD₁ hD₂ hh hh₀ hα hu δ hδ₀δ hδ z ↦ ?_⟩
  set ε := Real.exp (-(c * δ))
  have hε : 0 < ε := Real.exp_pos _
  have hy₁' : ContDiff ℝ 2 y₁ := hy₁.of_le (by simp)
  have hy₂' : ContDiff ℝ 2 y₂ := hy₂.of_le (by simp)
  have hy₁lim := tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe₁
  have hy₂lim := tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe₂
  have hlog := (hK₀ x y₁ y₂ D₁ D₂ h hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂ hD hD₁
    hD₂ (hh.of_le (by norm_num)) hh₀ hα δ (le_of_max_le_left hδ₀δ) hδ z).trans
      (mul_le_mul_of_nonneg_right (le_max_left K₀ K₁) hε.le)
  have hgrad := (hK₁ x y₁ y₂ D₁ D₂ h hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂ hD hD₁
    hD₂ hh hh₀ hα δ (le_of_max_le_right hδ₀δ) hδ z).trans
      (mul_le_mul_of_nonneg_right (le_max_right K₀ K₁) hε.le)
  have hs : ‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ z‖ ^ 2 ≤ 1 :=
    (mul_le_mul (sq_norm_sectionValue_le_one hy₁' hy₁sol hy₁lim z)
      (sq_norm_sectionValue_le_one hy₂' hy₂sol hy₂lim z) (by positivity) zero_le_one).trans_eq
        (one_mul 1)
  have hbound := norm_sq_gaugeTransform_sub_mulField_le_of_fderiv (hx.of_le (by norm_num))
    (hy₁.of_le (by simp)) (hy₂.of_le (by simp)) (fun w ↦ by simp [hxsol w])
    (fun w ↦ by simp [hy₁sol w]) (fun w ↦ by simp [hy₂sol w]) hD₁ hD₂ (hh.of_le (by norm_num))
    hh₀ hα hu hs
  -- `|1 - |h|²| ≤ |log |h|²|`, since `|h|² ≤ 1`.
  have hh₁ : ‖h z‖ ^ 2 ≤ 1 := (hA x y₁ y₂ D₁ D₂ h hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁
    hframe₂ hD hD₁ hD₂ (hh.of_le (by norm_num)) hh₀ hα δ hδ z).2
  have hpos : 0 < ‖h z‖ ^ 2 := pow_pos (norm_pos_iff.2 (hh₀ z)) 2
  have hsub : |1 - ‖h z‖ ^ 2| ≤ |Real.log (‖h z‖ ^ 2)| := by
    rw [abs_of_nonneg (sub_nonneg.2 hh₁), abs_of_nonpos (Real.log_nonpos hpos.le hh₁)]
    linarith [Real.log_le_sub_one_of_pos hpos]
  have hK' : K * ε ≤ max K 0 * ε := mul_le_mul_of_nonneg_right (le_max_left _ _) hε.le
  have h₁ : (1 - ‖h z‖ ^ 2) ^ 2 ≤ (max K 0 * ε) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((hsub.trans hlog).trans hK') 2
  have h₂ : ‖fderiv ℝ (fun w ↦ Real.log (‖h w‖ ^ 2)) z‖ ^ 2 ≤ (max K 0 * ε) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hgrad.trans hK') 2
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  calc _ ≤ _ := hbound
    _ ≤ (max K 0 * ε) ^ 2 / 2 + (max K 0 * ε) ^ 2 / 4 := by gcongr
    _ ≤ (max K 0 * 2 * ε) ^ 2 := by nlinarith

end TauCeti.Vortex
