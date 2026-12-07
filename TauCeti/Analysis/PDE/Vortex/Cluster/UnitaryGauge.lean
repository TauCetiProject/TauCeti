/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.Cluster
public import TauCeti.Analysis.PDE.Vortex.FramedGauge.Basic
public import TauCeti.Analysis.PDE.Vortex.Product
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Complex.OperatorNorm
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.FDeriv.Mul
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.Analysis.PDE.Regularity.PlanarGradientEstimate
import TauCeti.Analysis.PDE.Vortex.UniformDerivativeDecay
import TauCeti.Analysis.SpecialFunctions.Exp.Overlap
import TauCeti.Analysis.SpecialFunctions.Log.Bounds
import TauCeti.Analysis.SpecialFunctions.Log.Deriv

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
* for `c > 0` and `δ` beyond a threshold, `log |h|²` is at most `K exp (-(c δ))` in absolute value
  at every point (`TauCeti.Vortex.exists_abs_log_norm_sq_le_mul_exp`), and so is its Laplacian,
  for every `c ≥ 0` and every `δ`
  (`TauCeti.Vortex.exists_abs_laplacian_log_norm_sq_le_mul_exp`);
* for `c > 0`, `δ` beyond a threshold and a `C⁴` factor `h`, the derivative of `log |h|²` is at
  most `K exp (-(c δ))` at every point
  (`TauCeti.Vortex.exists_norm_fderiv_log_norm_sq_le_mul_exp`), and hence so is the distance of the
  whole fields, connections included
  (`TauCeti.Vortex.exists_norm_gaugeTransform_sub_mulField_le_mul_exp`).

The pointwise bound on the connection difference `i ⋆d log |h|` comes from the scalar equation
`4 Δ log |h|² = (|h|² - 1) s₁ s₂ + (1 - s₁) (1 - s₂)` of the ratio, with `s = |α|²`
(`TauCeti.Vortex.laplacian_log_norm_sq_eq_of_sectionValue_eq_mul`). Both `log |h|²`, which is at
most `2 (1 - |h|²)` in absolute value since `1 - K exp (-(c δ)) ≤ |h|² ≤ 1`, and its Laplacian, by
the pointwise overlap bound `(1 - s₁) (1 - s₂) ≤ K exp (-(c δ))`, are at most a constant times
`exp (-(c δ))` at every point, so the interior gradient estimate for Poisson's equation in the plane
(`TauCeti.norm_fderiv_le_of_abs_le_of_abs_laplacian_le`) bounds the derivative by the same rate.

**Second derivatives.** If moreover `|∇ |α_{y₁}|²| ≤ B` and `|∇ |α_{y₂}|²| ≤ B` everywhere, then
for `δ` beyond a threshold and a `C⁵` factor `h` the second derivative of `log |h|²` is at most
`K exp (-(c δ))` at every point, with `K` depending only on `m₁`, `m₂`, `c` and `B`
(`TauCeti.Vortex.exists_norm_iteratedFDeriv_two_log_norm_sq_le_mul_exp`). Since the connection
difference is `a - a' = i ⋆d log |h|`
(`TauCeti.Vortex.connectionDifferenceCLM_gaugeTransform_mulField_eq`), its derivative of each order
`n` is at most the derivative of order `n + 1` of `log |h|²`
(`TauCeti.Vortex.norm_iteratedFDeriv_connectionDifferenceCLM_gaugeTransform_mulField_le`), so its
first derivative obeys the same bound
(`TauCeti.Vortex.exists_norm_fderiv_connectionDifferenceCLM_gaugeTransform_mulField_le_mul_exp`),
so the connections are exponentially close in the separation in `C¹`. Differentiating the scalar
equation gives

`4 D(Δ log |h|²) = D|h|² s₁ s₂ + (|h|² - 1) D(s₁ s₂) - (1 - s₂) D s₁ - (1 - s₁) D s₂`.

The first two terms are small by the first-order bound and the bound `B`. In the last two, `D s₁`
decays exponentially away from the zeros of `D₁` while `1 - s₂` decays away from those of `D₂`, and
the two zero sets are at distance at least `δ`. Such overlaps of derivatives of every order of the
two defects `1 - s₁` and `1 - s₂`, given global bounds on those derivatives, are at most a constant
times `exp (-(c δ))`
(`exists_norm_iteratedFDeriv_one_sub_sq_norm_sectionValue_mul_norm_iteratedFDeriv_le_mul_exp`).
The interior estimate for the derivatives of a solution of Poisson's equation
(`TauCeti.norm_iteratedFDeriv_succ_le_of_norm_iteratedFDeriv_laplacian_le`) then bounds
`D² log |h|²`.

**First derivatives of the section.** The section difference is `(|h| - 1) α_{y₁} α_{y₂}`, with
derivative `D|h| α_{y₁} α_{y₂} + (|h| - 1) D (α_{y₁} α_{y₂})`. Since `|h| ≤ 1`, `‖D|h|‖` is at
most `‖D log |h|‖ = ‖D log |h|²‖ / 2`, and `||h| - 1| ≤ 1 - |h|²`. So if the cluster sections have
derivatives `|D α_{y₁}|, |D α_{y₂}| ≤ B` in the gauge in which they are given, the derivative of
the section difference is at most `K exp (-(c δ))`
(`TauCeti.Vortex.exists_norm_fderiv_sectionValue_gaugeTransform_sub_mulField_le_mul_exp`). These
bounds give `|∇ |α_{y_i}|²| ≤ 2 B`, which is the hypothesis of the connection estimate, so the
derivative of the whole field difference `u · x - mulField y₁ y₂` obeys the same bound
(`TauCeti.Vortex.exists_norm_fderiv_gaugeTransform_sub_mulField_le_mul_exp`): the split vortex in
the unitary gauge of its clusters is exponentially close in the separation to the product field in
`C¹`. The second derivatives of the section and connection differences are compared in
`TauCeti.Analysis.PDE.Vortex.Cluster.SecondDerivative`.

## References

* C. H. Taubes, *Arbitrary N-vortex solutions to the first order Ginzburg–Landau equations*,
  Comm. Math. Phys. 72 (1980), 277–292.
* A. Jaffe and C. H. Taubes, *Vortices and Monopoles*, Progress in Physics 2, Birkhäuser, 1980,
  Chapter III.
-/

public section

noncomputable section

open Complex Filter Topology InnerProductSpace Laplacian MeasureTheory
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
  have hprod : ‖sectionValue y₁ z‖ * ‖sectionValue y₂ z‖ ≤ 1 :=
    (mul_le_mul (norm_sectionValue_le_one hy₁' hy₁sol hy₁lim z)
      (norm_sectionValue_le_one hy₂' hy₂sol hy₂lim z) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul 1)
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
  have hcl := norm_smul_connectionDifferenceCLM_gaugeTransform_mulField_eq hx hy₁ hy₂ hxhol
    hy₁hol hy₂hol hD₁ hD₂ hh hh₀ hα hu w
  have h₀ := congrArg (fun L ↦ L I) hcl
  have h₁ := congrArg (fun L ↦ L 1) hcl
  simp only [smul_apply, connectionDifferenceCLM_apply, sub_apply, add_apply, reCLM_apply,
    imCLM_apply, I_re, I_im, one_re, one_im, smul_eq_mul] at h₀ h₁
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
  simp only [mul_zero, mul_one, zero_add, add_zero, sub_zero, zero_sub] at h₀ h₁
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
  have hQ : r ^ 2 * (Δ₀ ^ 2 + Δ₁ ^ 2) = a ^ 2 + b ^ 2 := by
    linear_combination (r * Δ₁ + a) * h₀ + (r * Δ₀ - b) * h₁
  have hsec' : 4 * (Δ₂ ^ 2 + Δ₃ ^ 2) = (r - 1) ^ 2 * S := hsec
  have hcancel : 4 * r ^ 2 * (a ^ 2 + b ^ 2) / r ^ 2 = 4 * (a ^ 2 + b ^ 2) := by field_simp
  rw [hcancel]
  -- The connection part is `(a² + b²) / r² ≤ 2 (a² + b²)`, as `r² ≥ 1 / 2`, and the section
  -- part is `(1 - r)² S / 4 ≤ (1 - r²)² S`.
  have h₁' : Δ₀ ^ 2 + Δ₁ ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
    nlinarith [hw, sq_nonneg Δ₀, sq_nonneg Δ₁]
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

/-- The divisor `D₁ + D₂` of `x` from `α_x = h α_{y₁} α_{y₂}` with `h` continuous and nowhere
zero, in the form taken by the uniform estimates. -/
private theorem isZeroMultiplicity_sectionValue_count_add {D₁ D₂ : Multiset ℂ} {h : ℂ → ℂ}
    (hh : Continuous h) (hh₀ : ∀ z, h z ≠ 0)
    (hα : ∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z))
    (hD₁ : IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁))
    (hD₂ : IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂)) :
    IsZeroMultiplicity (sectionValue x) (Multiset.count · (D₁ + D₂)) := by
  rw [show (Multiset.count · (D₁ + D₂)) = (Multiset.count · D₁) + (Multiset.count · D₂) from
    funext fun z ↦ Multiset.count_add z D₁ D₂]
  exact isZeroMultiplicity_sectionValue_of_eq_mul_mul hh hh₀ hα hD₁ hD₂

/-- `1 - A exp (-(c δ)) ≤ |h|² ≤ 1` for the ratio `h` of a vortex to its clusters at distance at
least `δ`, with `A ≥ 0`, uniformly over all divisors of given degrees: the relative comparison of
the sections, transported from the dense set where the clusters do not vanish. -/
private theorem exists_one_sub_mul_exp_le_sq_norm (m₁ m₂ : ℕ) {c : ℝ} (hc₀ : 0 ≤ c)
    (hc : c < 1 / 2) :
    ∃ A, 0 ≤ A ∧ ∀ (x y₁ y₂ : ℂ → EuclideanSpace ℝ (Fin 4)) (D₁ D₂ : Multiset ℂ) (h : ℂ → ℂ),
      ContDiff ℝ 2 x → ContDiff ℝ ∞ y₁ → ContDiff ℝ ∞ y₂ → (∀ z, equation x z = 0) →
      (∀ z, equation y₁ z = 0) → (∀ z, equation y₂ z = 0) →
      Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₁ z * ((z / (‖z‖ : ℂ)) ^ m₁)⁻¹) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₂ z * ((z / (‖z‖ : ℂ)) ^ m₂)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁) →
      IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂) → ContDiff ℝ 2 h →
      (∀ z, h z ≠ 0) → (∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z)) →
      ∀ δ, (∀ a ∈ D₁, ∀ a' ∈ D₂, δ ≤ ‖a - a'‖) → ∀ z,
        1 - A * Real.exp (-(c * δ)) ≤ ‖h z‖ ^ 2 ∧ ‖h z‖ ^ 2 ≤ 1 := by
  obtain ⟨K₁, hK₁⟩ := exists_one_sub_mul_exp_mul_le_sq_norm_sectionValue m₁ m₂ hc₀ hc
  refine ⟨max K₁ 0, le_max_right K₁ 0, fun x y₁ y₂ D₁ D₂ h hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim
    hframe₁ hframe₂ hD₁ hD₂ hh hh₀ hα δ hδ z ↦ ⟨?_, ?_⟩⟩
  · have hlow := one_sub_le_sq_norm_of_sectionValue_eq_mul (dense_setOf_sectionValue_mul_ne_zero
      hD₁ hD₂) hh.continuous hα (hK₁ x y₁ y₂ D₁ D₂ hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁
      hframe₂ (isZeroMultiplicity_sectionValue_count_add hh.continuous hh₀ hα hD₁ hD₂) hD₁ hD₂ δ
      hδ) z
    linarith [mul_le_mul_of_nonneg_right (le_max_left K₁ 0) (Real.exp_pos (-(c * δ))).le]
  · exact pow_le_one₀ (norm_nonneg _) (norm_le_one_of_sectionValue_eq_mul hx (hy₁.of_le (by simp))
      (hy₂.of_le (by simp)) hxsol hy₁sol hy₂sol hxlim
      (tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe₁)
      (tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe₂) hh hh₀ hα
      (dense_setOf_sectionValue_mul_ne_zero hD₁ hD₂) z)

/-- Beyond a threshold separation `δ₀`, the ratio `h` of a split vortex to its clusters satisfies
`1 - K exp (-(c δ)) ≤ |h|² ≤ 1` everywhere, with `K exp (-(c δ)) ≤ 1 / 2`, uniformly over all
divisors of given degrees. -/
private theorem exists_mul_exp_le_half_and_one_sub_mul_exp_le_sq_norm_le_one (m₁ m₂ : ℕ) {c : ℝ}
    (hc₀ : 0 < c) (hc : c < 1 / 2) :
    ∃ K δ₀, 0 ≤ K ∧ ∀ (x y₁ y₂ : ℂ → EuclideanSpace ℝ (Fin 4)) (D₁ D₂ : Multiset ℂ) (h : ℂ → ℂ),
      ContDiff ℝ 2 x → ContDiff ℝ ∞ y₁ → ContDiff ℝ ∞ y₂ → (∀ z, equation x z = 0) →
      (∀ z, equation y₁ z = 0) → (∀ z, equation y₂ z = 0) →
      Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₁ z * ((z / (‖z‖ : ℂ)) ^ m₁)⁻¹) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₂ z * ((z / (‖z‖ : ℂ)) ^ m₂)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁) →
      IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂) → ContDiff ℝ 2 h →
      (∀ z, h z ≠ 0) → (∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z)) →
      ∀ δ, δ₀ ≤ δ → (∀ a ∈ D₁, ∀ a' ∈ D₂, δ ≤ ‖a - a'‖) →
        K * Real.exp (-(c * δ)) ≤ 1 / 2 ∧
          ∀ z, 1 - K * Real.exp (-(c * δ)) ≤ ‖h z‖ ^ 2 ∧ ‖h z‖ ^ 2 ≤ 1 := by
  obtain ⟨A, hA₀, hA⟩ := exists_one_sub_mul_exp_le_sq_norm m₁ m₂ hc₀.le hc
  have hlim : Tendsto (fun δ : ℝ ↦ A * Real.exp (-(c * δ))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc₀)).const_mul A
  obtain ⟨δ₀, hδ₀⟩ :=
    eventually_atTop.1 (hlim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  exact ⟨A, δ₀, hA₀, fun x y₁ y₂ D₁ D₂ h hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂ hD₁
    hD₂ hh hh₀ hα δ hδ₀δ hδ ↦ ⟨hδ₀ δ hδ₀δ, hA x y₁ y₂ D₁ D₂ h hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim
      hframe₁ hframe₂ hD₁ hD₂ hh hh₀ hα δ hδ⟩⟩

/-- **Uniform `L²` comparison of the fields in the unitary gauge.** For all degrees `m₁` and `m₂`
and every rate `0 < c < 1 / 2` there are constants `K` and `δ₀` with the following property. Let
`y₁` and `y₂` be smooth plane vortices with the degree-`m₁` and degree-`m₂` end framings and zero
divisors `D₁` and `D₂`, let `x` be a `C²` vortex with `|α| → 1` at infinity, let
`α_x = h α_{y₁} α_{y₂}` for a nowhere-vanishing `C²` factor `h`, and let `u h = |h|`.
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
      IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁) →
      IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂) →
      ContDiff ℝ 2 h → (∀ z, h z ≠ 0) →
      (∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z)) →
      (∀ z, (u z : ℂ) * h z = ‖h z‖) →
      ∀ δ, δ₀ ≤ δ → (∀ a ∈ D₁, ∀ a' ∈ D₂, δ ≤ ‖a - a'‖) →
        Integrable (fun z ↦ ‖gaugeTransform u x z - mulField y₁ y₂ z‖ ^ 2) ∧
          ∫ z, ‖gaugeTransform u x z - mulField y₁ y₂ z‖ ^ 2 ≤ K * Real.exp (-(c * δ)) := by
  -- Beyond `δ₀`, `1 / 2 ≤ |h|² ≤ 1` everywhere.
  obtain ⟨K₁, δ₀, -, hK₁⟩ :=
    exists_mul_exp_le_half_and_one_sub_mul_exp_le_sq_norm_le_one m₁ m₂ hc₀ hc
  obtain ⟨K₂, hK₂⟩ :=
    exists_four_mul_integral_norm_gradient_sq_div_add_integral_le_mul_exp m₁ m₂ hc₀.le hc
  refine ⟨K₂, δ₀, fun x y₁ y₂ D₁ D₂ h u hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂
    hD₁ hD₂ hh hh₀ hα hu δ hδ₀δ hδ ↦ ?_⟩
  have hy₁' : ContDiff ℝ 2 y₁ := hy₁.of_le (by simp)
  have hy₂' : ContDiff ℝ 2 y₂ := hy₂.of_le (by simp)
  have hy₁lim := tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe₁
  have hy₂lim := tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe₂
  obtain ⟨hhalf, hlow⟩ := hK₁ x y₁ y₂ D₁ D₂ h hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂
    hD₁ hD₂ hh hh₀ hα δ hδ₀δ hδ
  have hh₂ (w : ℂ) : 1 / 2 ≤ ‖h w‖ ^ 2 := by linarith [(hlow w).1]
  have hbound (w : ℂ) := norm_sq_gaugeTransform_sub_mulField_le (hx.of_le (by norm_num))
    (hy₁.of_le (by simp)) (hy₂.of_le (by simp)) (fun w ↦ by simp [hxsol w])
    (fun w ↦ by simp [hy₁sol w]) (fun w ↦ by simp [hy₂sol w]) hD₁ hD₂ hh hh₀ hα hu (hh₂ w)
  have hA := (integrable_norm_gradient_sq_div_of_sectionValue_eq_mul hx hy₁' hy₂' hxsol hy₁sol
    hy₂sol hxlim hy₁lim hy₂lim hD₁ hD₂ hh hh₀ hα).const_mul 4
  have hB := integrable_one_sub_sq_norm_sq_mul_of_sectionValue_eq_mul hx hy₁' hy₂' hxsol hy₁sol
    hy₂sol hxlim hy₁lim hy₂lim hh.continuous (fun w ↦ (hlow w).2) hα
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

/-- By the scalar equation of the ratio, the Laplacian of `log |h|²` is at most
`((1 - |h|²) + (1 - s₁) (1 - s₂)) / 4` in absolute value at a point where `|h| ≤ 1`, with
`s = |α|²`. -/
private theorem abs_laplacian_log_norm_sq_le {h : ℂ → ℂ}
    (hx : ContDiff ℝ 2 x) (hy₁ : ContDiff ℝ 2 y₁) (hy₂ : ContDiff ℝ 2 y₂)
    (hxsol : ∀ z, equation x z = 0) (hy₁sol : ∀ z, equation y₁ z = 0)
    (hy₂sol : ∀ z, equation y₂ z = 0)
    (hy₁lim : Tendsto (fun z ↦ 4 * (y₁ z 2 ^ 2 + y₁ z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hy₂lim : Tendsto (fun z ↦ 4 * (y₂ z 2 ^ 2 + y₂ z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hh : ContDiff ℝ 2 h) (hh₀ : ∀ z, h z ≠ 0)
    (hα : ∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z))
    (hdense : Dense {z | sectionValue y₁ z * sectionValue y₂ z ≠ 0}) {z : ℂ}
    (hup : ‖h z‖ ^ 2 ≤ 1) :
    |Δ (fun w ↦ Real.log (‖h w‖ ^ 2)) z| ≤
      (1 - ‖h z‖ ^ 2 + (1 - ‖sectionValue y₁ z‖ ^ 2) * (1 - ‖sectionValue y₂ z‖ ^ 2)) / 4 := by
  rw [laplacian_log_norm_sq_eq_of_sectionValue_eq_mul hx hy₁ hy₂ hxsol hy₁sol hy₂sol hh hh₀ hα
    hdense]
  have hs₁ := sq_norm_sectionValue_le_one hy₁ hy₁sol hy₁lim z
  have hs₂ := sq_norm_sectionValue_le_one hy₂ hy₂sol hy₂lim z
  have hP₁ := sq_norm_sectionValue_mul_sq_norm_sectionValue_le_one hy₁ hy₂ hy₁sol hy₂sol hy₁lim
    hy₂lim z
  set g := ‖h z‖ ^ 2
  set s₁ := ‖sectionValue y₁ z‖ ^ 2
  set s₂ := ‖sectionValue y₂ z‖ ^ 2
  -- The numerator is `(g - 1) s₁ s₂ + (1 - s₁) (1 - s₂)`, with `0 ≤ (1 - g) s₁ s₂ ≤ 1 - g`.
  have hQ : 0 ≤ (1 - s₁) * (1 - s₂) := mul_nonneg (by linarith) (by linarith)
  have hR : (1 - g) * (s₁ * s₂) ≤ 1 - g := mul_le_of_le_one_right (by linarith) hP₁
  have hR₀ : 0 ≤ (1 - g) * (s₁ * s₂) := mul_nonneg (by linarith) (by positivity)
  rw [abs_le]
  constructor <;> nlinarith

/-- **Uniform pointwise bound for the logarithm of the ratio.** For all degrees `m₁` and `m₂` and
every rate `0 < c < 1 / 2` there are constants `K` and `δ₀` with the following property. Let `y₁`
and `y₂` be smooth plane vortices with the degree-`m₁` and degree-`m₂` end framings and zero
divisors `D₁` and `D₂`, let `x` be a `C²` vortex with `|α| → 1` at infinity, and let
`α_x = h α_{y₁} α_{y₂}` for a nowhere-vanishing `C²` factor `h`. If every zero of `D₁` is at
distance at least `δ ≥ δ₀` from every zero of `D₂`, then at every point

`|log |h|²| ≤ K exp (-(c δ))`.

The constants depend only on `m₁`, `m₂` and `c`. -/
theorem exists_abs_log_norm_sq_le_mul_exp (m₁ m₂ : ℕ) {c : ℝ} (hc₀ : 0 < c) (hc : c < 1 / 2) :
    ∃ K δ₀, ∀ (x y₁ y₂ : ℂ → EuclideanSpace ℝ (Fin 4)) (D₁ D₂ : Multiset ℂ) (h : ℂ → ℂ),
      ContDiff ℝ 2 x → ContDiff ℝ ∞ y₁ → ContDiff ℝ ∞ y₂ → (∀ z, equation x z = 0) →
      (∀ z, equation y₁ z = 0) → (∀ z, equation y₂ z = 0) →
      Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₁ z * ((z / (‖z‖ : ℂ)) ^ m₁)⁻¹) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₂ z * ((z / (‖z‖ : ℂ)) ^ m₂)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁) →
      IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂) →
      ContDiff ℝ 2 h → (∀ z, h z ≠ 0) →
      (∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z)) →
      ∀ δ, δ₀ ≤ δ → (∀ a ∈ D₁, ∀ a' ∈ D₂, δ ≤ ‖a - a'‖) → ∀ z,
        |Real.log (‖h z‖ ^ 2)| ≤ K * Real.exp (-(c * δ)) := by
  obtain ⟨K₁, δ₀, -, hK₁⟩ :=
    exists_mul_exp_le_half_and_one_sub_mul_exp_le_sq_norm_le_one m₁ m₂ hc₀ hc
  refine ⟨2 * K₁, δ₀, fun x y₁ y₂ D₁ D₂ h hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂
    hD₁ hD₂ hh hh₀ hα δ hδ₀δ hδ z ↦ ?_⟩
  obtain ⟨hhalf, hlow⟩ := hK₁ x y₁ y₂ D₁ D₂ h hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂
    hD₁ hD₂ hh hh₀ hα δ hδ₀δ hδ
  -- `|log |h|²| ≤ 2 (1 - |h|²) ≤ 2 K₁ ε`.
  have := Real.abs_log_le_two_mul_one_sub (by linarith [(hlow z).1]) (hlow z).2
  linarith [(hlow z).1]

/-- **Uniform pointwise bound for the Laplacian of the logarithm of the ratio.** For all degrees
`m₁` and `m₂` and every rate `0 ≤ c < 1 / 2` there is a constant `K` with the following property.
With `x`, `y₁`, `y₂`, `D₁`, `D₂` and `h` as in
`TauCeti.Vortex.exists_abs_log_norm_sq_le_mul_exp`, if every zero of `D₁` is at distance at least
`δ` from every zero of `D₂`, then at every point

`|Δ log |h|²| ≤ K exp (-(c δ))`.

Here `4 Δ log |h|² = (|h|² - 1) s₁ s₂ + (1 - s₁) (1 - s₂)` with `sᵢ = |α_{yᵢ}|²`, and both terms
are small at every point. The constant depends only on `m₁`, `m₂` and `c`. -/
theorem exists_abs_laplacian_log_norm_sq_le_mul_exp (m₁ m₂ : ℕ) {c : ℝ} (hc₀ : 0 ≤ c)
    (hc : c < 1 / 2) :
    ∃ K, ∀ (x y₁ y₂ : ℂ → EuclideanSpace ℝ (Fin 4)) (D₁ D₂ : Multiset ℂ) (h : ℂ → ℂ),
      ContDiff ℝ 2 x → ContDiff ℝ ∞ y₁ → ContDiff ℝ ∞ y₂ → (∀ z, equation x z = 0) →
      (∀ z, equation y₁ z = 0) → (∀ z, equation y₂ z = 0) →
      Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₁ z * ((z / (‖z‖ : ℂ)) ^ m₁)⁻¹) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₂ z * ((z / (‖z‖ : ℂ)) ^ m₂)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁) →
      IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂) →
      ContDiff ℝ 2 h → (∀ z, h z ≠ 0) →
      (∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z)) →
      ∀ δ, (∀ a ∈ D₁, ∀ a' ∈ D₂, δ ≤ ‖a - a'‖) → ∀ z,
        |Δ (fun w ↦ Real.log (‖h w‖ ^ 2)) z| ≤ K * Real.exp (-(c * δ)) := by
  obtain ⟨A, -, hA⟩ := exists_one_sub_mul_exp_le_sq_norm m₁ m₂ hc₀ hc
  obtain ⟨Kg, hKg⟩ := exists_one_sub_sq_norm_sectionValue_mul_one_sub_le_mul_exp m₁ m₂ hc₀ hc
  refine ⟨(A + max Kg 0) / 4, fun x y₁ y₂ D₁ D₂ h hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁
    hframe₂ hD₁ hD₂ hh hh₀ hα δ hδ z ↦ ?_⟩
  obtain ⟨hlow, hup⟩ := hA x y₁ y₂ D₁ D₂ h hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂
    hD₁ hD₂ hh hh₀ hα δ hδ z
  -- Both terms of `4 Δ log |h|² = (|h|² - 1) s₁ s₂ + (1 - s₁) (1 - s₂)` are `O(ε)`.
  refine (abs_laplacian_log_norm_sq_le hx (hy₁.of_le (by simp)) (hy₂.of_le (by simp)) hxsol
    hy₁sol hy₂sol (tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe₁)
    (tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe₂) hh hh₀ hα
    (dense_setOf_sectionValue_mul_ne_zero hD₁ hD₂) hup).trans ?_
  linarith [hKg y₁ y₂ D₁ D₂ hy₁ hy₂ hy₁sol hy₂sol hframe₁ hframe₂ hD₁ hD₂ δ hδ z,
    mul_le_mul_of_nonneg_right (le_max_left Kg 0) (Real.exp_pos (-(c * δ))).le]

/-- **Uniform pointwise bound on the derivative of the ratio.** For all degrees `m₁` and `m₂` and
every rate `0 < c < 1 / 2` there are constants `K` and `δ₀` with the following property. Let `y₁`
and `y₂` be smooth plane vortices with the degree-`m₁` and degree-`m₂` end framings and zero
divisors `D₁` and `D₂`, let `x` be a `C²` vortex with `|α| → 1` at infinity, and let
`α_x = h α_{y₁} α_{y₂}` for a nowhere-vanishing `C⁴` factor `h`. If every zero of `D₁` is at
distance at least `δ ≥ δ₀` from every zero of `D₂`, then at every point

`‖D (log |h|²)‖ ≤ K exp (-(c δ))`.

In the unitary gauge `u h = |h|` the connection difference of `u · x` and the product field
`mulField y₁ y₂` is `i ⋆d log |h|`
(`TauCeti.Vortex.norm_smul_connectionDifferenceCLM_gaugeTransform_mulField_eq`), so this is a
pointwise bound on that difference. The constants depend only on `m₁`, `m₂` and `c`. -/
theorem exists_norm_fderiv_log_norm_sq_le_mul_exp (m₁ m₂ : ℕ) {c : ℝ} (hc₀ : 0 < c)
    (hc : c < 1 / 2) :
    ∃ K δ₀, ∀ (x y₁ y₂ : ℂ → EuclideanSpace ℝ (Fin 4)) (D₁ D₂ : Multiset ℂ) (h : ℂ → ℂ),
      ContDiff ℝ 2 x → ContDiff ℝ ∞ y₁ → ContDiff ℝ ∞ y₂ → (∀ z, equation x z = 0) →
      (∀ z, equation y₁ z = 0) → (∀ z, equation y₂ z = 0) →
      Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₁ z * ((z / (‖z‖ : ℂ)) ^ m₁)⁻¹) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₂ z * ((z / (‖z‖ : ℂ)) ^ m₂)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁) →
      IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂) →
      ContDiff ℝ 4 h → (∀ z, h z ≠ 0) →
      (∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z)) →
      ∀ δ, δ₀ ≤ δ → (∀ a ∈ D₁, ∀ a' ∈ D₂, δ ≤ ‖a - a'‖) → ∀ z,
        ‖fderiv ℝ (fun w ↦ Real.log (‖h w‖ ^ 2)) z‖ ≤ K * Real.exp (-(c * δ)) := by
  obtain ⟨K₀, δ₀, hK₀⟩ := exists_abs_log_norm_sq_le_mul_exp m₁ m₂ hc₀ hc
  obtain ⟨K₂, hK₂⟩ := exists_abs_laplacian_log_norm_sq_le_mul_exp m₁ m₂ hc₀.le hc
  refine ⟨8 * K₀ + 340 * K₂, δ₀, fun x y₁ y₂ D₁ D₂ h hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁
    hframe₂ hD₁ hD₂ hh hh₀ hα δ hδ₀δ hδ z ↦ ?_⟩
  have hh' : ContDiff ℝ 2 h := hh.of_le (by norm_num)
  have hw : ContDiff ℝ 4 fun w ↦ Real.log (‖h w‖ ^ 2) :=
    (hh.norm_sq ℝ).log fun w ↦ pow_ne_zero 2 (norm_ne_zero_iff.2 (hh₀ w))
  -- The interior gradient estimate on discs of radius one.
  calc _ ≤ 8 * (K₀ * Real.exp (-(c * δ))) / 1 + 340 * (K₂ * Real.exp (-(c * δ))) * 1 :=
        norm_fderiv_le_of_abs_le_of_abs_laplacian_le (fun y _ ↦ hw.contDiffAt) one_pos
          (fun y _ ↦ hK₀ x y₁ y₂ D₁ D₂ h hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂
            hD₁ hD₂ hh' hh₀ hα δ hδ₀δ hδ y)
          (fun y _ ↦ hK₂ x y₁ y₂ D₁ D₂ h hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂
            hD₁ hD₂ hh' hh₀ hα δ hδ y)
    _ = (8 * K₀ + 340 * K₂) * Real.exp (-(c * δ)) := by ring

/-- **Uniform pointwise comparison of the fields in the unitary gauge.** For all degrees `m₁` and
`m₂` and every rate `0 < c < 1 / 2` there are constants `K` and `δ₀` with the following property.
Let `y₁` and `y₂` be smooth plane vortices with the degree-`m₁` and degree-`m₂` end framings and
zero divisors `D₁` and `D₂`, let `x` be a `C²` vortex with `|α| → 1` at infinity, let
`α_x = h α_{y₁} α_{y₂}` for a nowhere-vanishing `C⁴` factor `h`, and let `u h = |h|`.
If every zero of `D₁` is at distance at least `δ ≥ δ₀` from every zero of `D₂`, then at every point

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
      IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁) →
      IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂) →
      ContDiff ℝ 4 h → (∀ z, h z ≠ 0) →
      (∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z)) →
      (∀ z, (u z : ℂ) * h z = ‖h z‖) →
      ∀ δ, δ₀ ≤ δ → (∀ a ∈ D₁, ∀ a' ∈ D₂, δ ≤ ‖a - a'‖) → ∀ z,
        ‖gaugeTransform u x z - mulField y₁ y₂ z‖ ≤ K * Real.exp (-(c * δ)) := by
  obtain ⟨KD, δD, hKD⟩ := exists_norm_fderiv_log_norm_sq_le_mul_exp m₁ m₂ hc₀ hc
  obtain ⟨K₁, δ₁, hK₁₀, hK₁⟩ :=
    exists_mul_exp_le_half_and_one_sub_mul_exp_le_sq_norm_le_one m₁ m₂ hc₀ hc
  refine ⟨3 * max KD 0 + K₁, max δD δ₁, fun x y₁ y₂ D₁ D₂ h u hx hy₁ hy₂ hxsol hy₁sol hy₂sol
    hxlim hframe₁ hframe₂ hD₁ hD₂ hh hh₀ hα hu δ hδ₀δ hδ z ↦ ?_⟩
  have hy₁' : ContDiff ℝ 2 y₁ := hy₁.of_le (by simp)
  have hy₂' : ContDiff ℝ 2 y₂ := hy₂.of_le (by simp)
  have hh' : ContDiff ℝ 2 h := hh.of_le (by norm_num)
  set ε := Real.exp (-(c * δ))
  have hε : 0 ≤ ε := (Real.exp_pos _).le
  obtain ⟨hhalf, hlow⟩ := hK₁ x y₁ y₂ D₁ D₂ h hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂
    hD₁ hD₂ hh' hh₀ hα δ (le_of_max_le_right hδ₀δ) hδ
  obtain ⟨hlow, hup⟩ := hlow z
  have hg : 1 / 2 ≤ ‖h z‖ ^ 2 := by linarith
  have hbound := norm_sq_gaugeTransform_sub_mulField_le (hx.of_le (by norm_num))
    (hy₁.of_le (by simp)) (hy₂.of_le (by simp)) (fun w ↦ by simp [hxsol w])
    (fun w ↦ by simp [hy₁sol w]) (fun w ↦ by simp [hy₂sol w]) hD₁ hD₂ hh' hh₀ hα hu hg
  -- The connection part: `‖∇ |h|²‖ ≤ ‖D log |h|²‖ ≤ KD ε`, and `|h|² ≥ 1 / 2`.
  have hgrad : ‖∇ (fun w ↦ ‖h w‖ ^ 2) z‖ ≤ max KD 0 * ε := by
    rw [norm_gradient_eq_norm_fderiv]
    exact (norm_fderiv_le_norm_fderiv_log ((hh.differentiable (by norm_num) z).norm_sq ℝ)
      (pow_pos (norm_pos_iff.2 (hh₀ z)) 2) hup).trans <| (hKD x y₁ y₂ D₁ D₂ h hx hy₁ hy₂ hxsol
        hy₁sol hy₂sol hxlim hframe₁ hframe₂ hD₁ hD₂ hh hh₀ hα δ (le_of_max_le_left hδ₀δ) hδ
          z).trans (mul_le_mul_of_nonneg_right (le_max_left KD 0) hε)
  have hcon : ‖∇ (fun w ↦ ‖h w‖ ^ 2) z‖ ^ 2 / ‖h z‖ ^ 2 ≤ 2 * (max KD 0 * ε) ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hgrad 2,
      mul_le_mul_of_nonneg_left hg (sq_nonneg (max KD 0 * ε))]
  -- The section part: `(1 - |h|²)² s₁ s₂ ≤ (K₁ ε)²`.
  have hsec : (1 - ‖h z‖ ^ 2) ^ 2 * (‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ z‖ ^ 2) ≤
      (K₁ * ε) ^ 2 :=
    (mul_le_of_le_one_right (sq_nonneg _)
      (sq_norm_sectionValue_mul_sq_norm_sectionValue_le_one hy₁' hy₂' hy₁sol hy₂sol
        (tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe₁)
        (tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe₂) z)).trans
      (pow_le_pow_left₀ (by linarith) (by linarith) 2)
  have hKDε : 0 ≤ max KD 0 * ε := mul_nonneg (le_max_right KD 0) hε
  have hK₁ε : 0 ≤ K₁ * ε := mul_nonneg hK₁₀ hε
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero]
  -- `4 (2 a²) + b² ≤ (3 a + b)²` for `a, b ≥ 0`.
  calc ‖gaugeTransform u x z - mulField y₁ y₂ z‖ ^ 2
      ≤ 4 * (2 * (max KD 0 * ε) ^ 2) + (K₁ * ε) ^ 2 := by linarith
    _ ≤ ((3 * max KD 0 + K₁) * ε) ^ 2 := by
        nlinarith [mul_nonneg hKDε hK₁ε, sq_nonneg (max KD 0 * ε)]

/-! ### Second derivatives -/

/-- **Decay of a derivative of the defect with a global bound.** For every degree `m`, order `i`,
rate `0 ≤ b < 1 / 2` and bound `B` there is a constant `L` such that, for every smooth plane
vortex `y` with the degree-`m` end framing and zero divisor `D` whose defect `1 - |α|²` has
derivative of order `i` at most `B` everywhere, that derivative is at most `L exp (-(b ρ))` at
every point at distance at least `ρ` from every zero. -/
private theorem exists_norm_iteratedFDeriv_one_sub_sq_norm_sectionValue_le_mul_exp (m i : ℕ)
    {b : ℝ} (hb₀ : 0 ≤ b) (hb : b < 1 / 2) (B : ℝ) :
    ∃ L, ∀ (y : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ y →
      (∀ z, equation y z = 0) →
      Tendsto (fun z ↦ sectionValue y z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue y) (Multiset.count · D) →
      (∀ z, ‖iteratedFDeriv ℝ i (fun w ↦ 1 - ‖sectionValue y w‖ ^ 2) z‖ ≤ B) →
      ∀ z ρ, (∀ a ∈ D, ρ ≤ ‖z - a‖) →
        ‖iteratedFDeriv ℝ i (fun w ↦ 1 - ‖sectionValue y w‖ ^ 2) z‖ ≤
          L * Real.exp (-(b * ρ)) := by
  obtain ⟨K, R, hK₀, hK⟩ :=
    exists_norm_iteratedFDeriv_one_sub_normSq_le_mul_exp_of_forall_le_norm_sub m i hb₀ hb
  refine ⟨K + max B 0 * Real.exp (b * R), fun y D hy hysol hframe hD hB z ρ hρ ↦ ?_⟩
  rcases le_or_gt R ρ with hRρ | hρR
  · -- Beyond `R`, the uniform decay away from the zeros.
    rw [show (fun w ↦ 1 - ‖sectionValue y w‖ ^ 2) = fun w ↦ 1 - 4 * (y w 2 ^ 2 + y w 3 ^ 2) from
      funext fun w ↦ by rw [sq_norm_sectionValue]]
    exact (hK y D hy hysol hframe hD z ρ hRρ hρ).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (Real.exp_pos _).le)
  · -- Below `R`, the global bound.
    calc _ ≤ max B 0 := (hB z).trans (le_max_left B 0)
      _ ≤ max B 0 * Real.exp (b * (R - ρ)) :=
        le_mul_of_one_le_right (le_max_right B 0) (Real.one_le_exp (mul_nonneg hb₀ (by linarith)))
      _ = max B 0 * Real.exp (b * R) * Real.exp (-(b * ρ)) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK₀) (Real.exp_pos _).le

/-- **Overlap of derivatives of the defects.** For all degrees `m₁` and `m₂`, orders `i` and `j`,
every rate `0 ≤ c < 1 / 2` and every bound `B` there is a constant `K` with the following property.
Let `y₁` and `y₂` be smooth plane vortices with the degree-`m₁` and degree-`m₂` end framings and
zero divisors `D₁` and `D₂`, whose defects `1 - s₁` and `1 - s₂`, `s = |α|²`, have derivatives of
orders `i` and `j` at most `B` everywhere. If every zero of `D₁` is at distance at least `δ` from
every zero of `D₂`, then `‖Dⁱ (1 - s₁)‖ ‖Dʲ (1 - s₂)‖ ≤ K exp (-(c δ))` at every point. -/
theorem exists_norm_iteratedFDeriv_one_sub_sq_norm_sectionValue_mul_norm_iteratedFDeriv_le_mul_exp
    (m₁ m₂ i j : ℕ)
    {c : ℝ} (B : ℝ) (hc₀ : 0 ≤ c) (hc : c < 1 / 2) :
    ∃ K, ∀ (y₁ y₂ : ℂ → EuclideanSpace ℝ (Fin 4)) (D₁ D₂ : Multiset ℂ),
      ContDiff ℝ ∞ y₁ → ContDiff ℝ ∞ y₂ → (∀ z, equation y₁ z = 0) → (∀ z, equation y₂ z = 0) →
      Tendsto (fun z ↦ sectionValue y₁ z * ((z / (‖z‖ : ℂ)) ^ m₁)⁻¹) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₂ z * ((z / (‖z‖ : ℂ)) ^ m₂)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁) →
      IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂) →
      (∀ z, ‖iteratedFDeriv ℝ i (fun w ↦ 1 - ‖sectionValue y₁ w‖ ^ 2) z‖ ≤ B) →
      (∀ z, ‖iteratedFDeriv ℝ j (fun w ↦ 1 - ‖sectionValue y₂ w‖ ^ 2) z‖ ≤ B) →
      ∀ δ, (∀ a ∈ D₁, ∀ a' ∈ D₂, δ ≤ ‖a - a'‖) → ∀ z,
        ‖iteratedFDeriv ℝ i (fun w ↦ 1 - ‖sectionValue y₁ w‖ ^ 2) z‖ *
          ‖iteratedFDeriv ℝ j (fun w ↦ 1 - ‖sectionValue y₂ w‖ ^ 2) z‖ ≤
            K * Real.exp (-(c * δ)) := by
  -- A rate `c < b < 1 / 2` at which both derivatives decay.
  set b : ℝ := (2 * c + 1) / 4
  have hcb : c < b := by simp only [b]; linarith
  have hb : b < 1 / 2 := by simp only [b]; linarith
  obtain ⟨L₁, hL₁⟩ :=
    exists_norm_iteratedFDeriv_one_sub_sq_norm_sectionValue_le_mul_exp m₁ i (hc₀.trans hcb.le) hb B
  obtain ⟨L₂, hL₂⟩ :=
    exists_norm_iteratedFDeriv_one_sub_sq_norm_sectionValue_le_mul_exp m₂ j (hc₀.trans hcb.le) hb B
  refine ⟨L₁ * L₂ * m₁,
    fun y₁ y₂ D₁ D₂ hy₁ hy₂ hy₁sol hy₂sol hframe₁ hframe₂ hD₁ hD₂ hB₁ hB₂ δ hδ z ↦ ?_⟩
  have h := mul_le_mul_mul_card_mul_exp_of_forall_le_norm_sub hc₀ hcb (fun _ ↦ norm_nonneg _)
    (fun _ ↦ norm_nonneg _) (hL₁ y₁ D₁ hy₁ hy₁sol hframe₁ hD₁ hB₁)
    (hL₂ y₂ D₂ hy₂ hy₂sol hframe₂ hD₂ hB₂) hδ z
  rwa [hD₁.card_eq_of_tendsto_mul_inv_pow hframe₁] at h

/-- **Overlap of a gradient with a defect.** For all degrees `m₁` and `m₂`, every rate
`0 ≤ c < 1 / 2` and every bound `B` there is a constant `K` with the following property. Let `y₁`
and `y₂` be smooth plane vortices with the degree-`m₁` and degree-`m₂` end framings and zero
divisors `D₁` and `D₂`, with `|∇ |α_{y₁}|²| ≤ B` everywhere. If every zero of `D₁` is at distance
at least `δ` from every zero of `D₂`, then `|∇ |α_{y₁}|²| (1 - |α_{y₂}|²) ≤ K exp (-(c δ))` at
every point. -/
private theorem exists_norm_fderiv_mul_one_sub_sq_norm_sectionValue_le_mul_exp (m₁ m₂ : ℕ)
    {c : ℝ} (B : ℝ) (hc₀ : 0 ≤ c) (hc : c < 1 / 2) :
    ∃ K, ∀ (y₁ y₂ : ℂ → EuclideanSpace ℝ (Fin 4)) (D₁ D₂ : Multiset ℂ),
      ContDiff ℝ ∞ y₁ → ContDiff ℝ ∞ y₂ → (∀ z, equation y₁ z = 0) → (∀ z, equation y₂ z = 0) →
      Tendsto (fun z ↦ sectionValue y₁ z * ((z / (‖z‖ : ℂ)) ^ m₁)⁻¹) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₂ z * ((z / (‖z‖ : ℂ)) ^ m₂)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁) →
      IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂) →
      (∀ z, ‖fderiv ℝ (fun w ↦ ‖sectionValue y₁ w‖ ^ 2) z‖ ≤ B) →
      ∀ δ, (∀ a ∈ D₁, ∀ a' ∈ D₂, δ ≤ ‖a - a'‖) → ∀ z,
        ‖fderiv ℝ (fun w ↦ ‖sectionValue y₁ w‖ ^ 2) z‖ * (1 - ‖sectionValue y₂ z‖ ^ 2) ≤
          K * Real.exp (-(c * δ)) := by
  obtain ⟨K, hK⟩ :=
    exists_norm_iteratedFDeriv_one_sub_sq_norm_sectionValue_mul_norm_iteratedFDeriv_le_mul_exp
      m₁ m₂ 1 0 (max B 1) hc₀ hc
  refine ⟨K, fun y₁ y₂ D₁ D₂ hy₁ hy₂ hy₁sol hy₂sol hframe₁ hframe₂ hD₁ hD₂ hB δ hδ z ↦ ?_⟩
  -- The derivative of `1 - |α_{y₁}|²` is that of `|α_{y₁}|²` up to sign, and
  -- `0 ≤ 1 - |α_{y₂}|² ≤ 1`.
  have h₁ (w : ℂ) : ‖iteratedFDeriv ℝ 1 (fun w ↦ 1 - ‖sectionValue y₁ w‖ ^ 2) w‖ =
      ‖fderiv ℝ (fun w ↦ ‖sectionValue y₁ w‖ ^ 2) w‖ := by
    rw [norm_iteratedFDeriv_one, fderiv_const_sub, norm_neg]
  have h₀ (w : ℂ) : ‖iteratedFDeriv ℝ 0 (fun w ↦ 1 - ‖sectionValue y₂ w‖ ^ 2) w‖ =
      1 - ‖sectionValue y₂ w‖ ^ 2 := by
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2
      (sq_norm_sectionValue_le_one (hy₂.of_le (by simp)) hy₂sol
        (tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe₂) w))]
  have h := hK y₁ y₂ D₁ D₂ hy₁ hy₂ hy₁sol hy₂sol hframe₁ hframe₂ hD₁ hD₂
    (fun w ↦ (h₁ w).trans_le ((hB w).trans (le_max_left _ _)))
    (fun w ↦ (h₀ w).trans_le ((sub_le_self _ (sq_nonneg _)).trans (le_max_right _ _))) δ hδ z
  rwa [h₁, h₀] at h

/-- **The product rule for the right side of the scalar equation.** At a point where
`0 ≤ s₁, s₂ ≤ 1`, the derivative of
`(g s₁ s₂ - s₁ - s₂ + 1) / 4 = ((g - 1) s₁ s₂ + (1 - s₁) (1 - s₂)) / 4` is at most a quarter of
`|g - 1| (‖D s₁‖ + ‖D s₂‖) + ‖D g‖ + (1 - s₁) ‖D s₂‖ + (1 - s₂) ‖D s₁‖`. -/
private theorem norm_fderiv_mul_mul_sub_sub_add_one_div_four_le {g s₁ s₂ : ℂ → ℝ} {z : ℂ}
    (hg : DifferentiableAt ℝ g z) (hs₁ : DifferentiableAt ℝ s₁ z) (hs₂ : DifferentiableAt ℝ s₂ z)
    (hs₁₀ : 0 ≤ s₁ z) (hs₂₀ : 0 ≤ s₂ z) (hs₁₁ : s₁ z ≤ 1) (hs₂₁ : s₂ z ≤ 1) :
    ‖fderiv ℝ (fun w ↦ (g w * (s₁ w * s₂ w) - s₁ w - s₂ w + 1) / 4) z‖ ≤
      4⁻¹ * (|g z - 1| * (‖fderiv ℝ s₁ z‖ + ‖fderiv ℝ s₂ z‖) + ‖fderiv ℝ g z‖ +
        ((1 - s₁ z) * ‖fderiv ℝ s₂ z‖ + (1 - s₂ z) * ‖fderiv ℝ s₁ z‖)) := by
  have hg₁ : DifferentiableAt ℝ (fun w ↦ g w - 1) z := hg.sub_const 1
  have hs : DifferentiableAt ℝ (fun w ↦ s₁ w * s₂ w) z := hs₁.mul hs₂
  have h₁ : DifferentiableAt ℝ (fun w ↦ 1 - s₁ w) z := hs₁.const_sub 1
  have h₂ : DifferentiableAt ℝ (fun w ↦ 1 - s₂ w) z := hs₂.const_sub 1
  have hp : DifferentiableAt ℝ (fun w ↦ (g w - 1) * (s₁ w * s₂ w)) z := hg₁.mul hs
  have hq : DifferentiableAt ℝ (fun w ↦ (1 - s₁ w) * (1 - s₂ w)) z := h₁.mul h₂
  have hpq : DifferentiableAt ℝ
      (fun w ↦ (g w - 1) * (s₁ w * s₂ w) + (1 - s₁ w) * (1 - s₂ w)) z := hp.add hq
  rw [show (fun w ↦ (g w * (s₁ w * s₂ w) - s₁ w - s₂ w + 1) / 4) =
      fun w ↦ 4⁻¹ * ((g w - 1) * (s₁ w * s₂ w) + (1 - s₁ w) * (1 - s₂ w)) from
    funext fun w ↦ by ring, fderiv_const_mul hpq, fderiv_fun_add hp hq, norm_smul,
    Real.norm_of_nonneg (by norm_num)]
  gcongr
  -- The product rule for both products, then `0 ≤ s₁, s₂ ≤ 1`.
  refine (norm_add_le _ _).trans (add_le_add ((norm_fderiv_mul_le hg₁ hs).trans ?_)
    ((norm_fderiv_mul_le h₁ h₂).trans_eq ?_))
  · rw [fderiv_sub_const, Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg hs₁₀ hs₂₀)]
    gcongr
    · refine (norm_fderiv_mul_le hs₁ hs₂).trans ?_
      rw [Real.norm_of_nonneg hs₁₀, Real.norm_of_nonneg hs₂₀, add_comm ‖fderiv ℝ s₁ z‖]
      gcongr
      · exact mul_le_of_le_one_left (norm_nonneg _) hs₁₁
      · exact mul_le_of_le_one_right (norm_nonneg _) hs₂₁
    · exact mul_le_of_le_one_right (norm_nonneg _)
        ((mul_le_mul hs₁₁ hs₂₁ hs₂₀ zero_le_one).trans_eq (one_mul 1))
  · rw [fderiv_const_sub, fderiv_const_sub, norm_neg, norm_neg, Real.norm_of_nonneg (by linarith),
      Real.norm_of_nonneg (by linarith), mul_comm ‖fderiv ℝ s₁ z‖]

/-- **The derivative of the Laplacian of the ratio.** For all degrees `m₁` and `m₂`, every rate
`0 < c < 1 / 2` and every bound `B` there are constants `K` and `δ₀` with the following property,
in the setting of `exists_norm_fderiv_log_norm_sq_le_mul_exp`, when moreover
`|∇ |α_{y₁}|²| ≤ B` and `|∇ |α_{y₂}|²| ≤ B` everywhere: at every point
`‖D (Δ log |h|²)‖ ≤ K exp (-(c δ))`. -/
private theorem exists_norm_fderiv_laplacian_log_norm_sq_le_mul_exp (m₁ m₂ : ℕ) {c : ℝ} (B : ℝ)
    (hc₀ : 0 < c) (hc : c < 1 / 2) :
    ∃ K δ₀, ∀ (x y₁ y₂ : ℂ → EuclideanSpace ℝ (Fin 4)) (D₁ D₂ : Multiset ℂ) (h : ℂ → ℂ),
      ContDiff ℝ 2 x → ContDiff ℝ ∞ y₁ → ContDiff ℝ ∞ y₂ → (∀ z, equation x z = 0) →
      (∀ z, equation y₁ z = 0) → (∀ z, equation y₂ z = 0) →
      Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₁ z * ((z / (‖z‖ : ℂ)) ^ m₁)⁻¹) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₂ z * ((z / (‖z‖ : ℂ)) ^ m₂)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁) →
      IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂) →
      (∀ z, ‖fderiv ℝ (fun w ↦ ‖sectionValue y₁ w‖ ^ 2) z‖ ≤ B) →
      (∀ z, ‖fderiv ℝ (fun w ↦ ‖sectionValue y₂ w‖ ^ 2) z‖ ≤ B) →
      ContDiff ℝ 4 h → (∀ z, h z ≠ 0) →
      (∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z)) →
      ∀ δ, δ₀ ≤ δ → (∀ a ∈ D₁, ∀ a' ∈ D₂, δ ≤ ‖a - a'‖) → ∀ z,
        ‖fderiv ℝ (Δ fun w ↦ Real.log (‖h w‖ ^ 2)) z‖ ≤ K * Real.exp (-(c * δ)) := by
  obtain ⟨KD, δD, hKD⟩ := exists_norm_fderiv_log_norm_sq_le_mul_exp m₁ m₂ hc₀ hc
  obtain ⟨K₁, δ₁, hK₁₀, hK₁⟩ :=
    exists_mul_exp_le_half_and_one_sub_mul_exp_le_sq_norm_le_one m₁ m₂ hc₀ hc
  obtain ⟨Ko₁, hKo₁⟩ :=
    exists_norm_fderiv_mul_one_sub_sq_norm_sectionValue_le_mul_exp m₁ m₂ B hc₀.le hc
  obtain ⟨Ko₂, hKo₂⟩ :=
    exists_norm_fderiv_mul_one_sub_sq_norm_sectionValue_le_mul_exp m₂ m₁ B hc₀.le hc
  refine ⟨(2 * max B 0 * K₁ + max KD 0 + max Ko₁ 0 + max Ko₂ 0) / 4, max δD δ₁,
    fun x y₁ y₂ D₁ D₂ h hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂ hD₁ hD₂ hB₁ hB₂ hh
      hh₀ hα δ hδ₀δ hδ z ↦ ?_⟩
  have hy₁' : ContDiff ℝ 2 y₁ := hy₁.of_le (by simp)
  have hy₂' : ContDiff ℝ 2 y₂ := hy₂.of_le (by simp)
  have hh' : ContDiff ℝ 2 h := hh.of_le (by norm_num)
  set ε := Real.exp (-(c * δ))
  have hε : 0 ≤ ε := (Real.exp_pos _).le
  obtain ⟨hglow, hgup⟩ := (hK₁ x y₁ y₂ D₁ D₂ h hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁
    hframe₂ hD₁ hD₂ hh' hh₀ hα δ (le_of_max_le_right hδ₀δ) hδ).2 z
  set g := fun w ↦ ‖h w‖ ^ 2
  set s₁ := fun w ↦ ‖sectionValue y₁ w‖ ^ 2
  set s₂ := fun w ↦ ‖sectionValue y₂ w‖ ^ 2
  have hdg : DifferentiableAt ℝ g z := (hh.differentiable (by norm_num) z).norm_sq ℝ
  -- By the scalar equation, `4 Δ log |h|² = (|h|² - 1) s₁ s₂ + (1 - s₁) (1 - s₂)`.
  rw [laplacian_log_norm_sq_eq_of_sectionValue_eq_mul hx hy₁' hy₂' hxsol hy₁sol hy₂sol hh' hh₀ hα
    (dense_setOf_sectionValue_mul_ne_zero hD₁ hD₂)]
  refine (norm_fderiv_mul_mul_sub_sub_add_one_div_four_le hdg
    ((differentiableAt_sectionValue_of_differentiableAt (hy₁.differentiable (by simp) z)).norm_sq ℝ)
    ((differentiableAt_sectionValue_of_differentiableAt (hy₂.differentiable (by simp) z)).norm_sq ℝ)
    (by positivity) (by positivity)
    (sq_norm_sectionValue_le_one hy₁' hy₁sol (tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow
      hframe₁) z) (sq_norm_sectionValue_le_one hy₂' hy₂sol
        (tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe₂) z)).trans ?_
  -- `|D |h|²| ≤ |D log |h|²|`, as `|h|² ≤ 1`.
  have hDg : ‖fderiv ℝ g z‖ ≤ max KD 0 * ε :=
    (norm_fderiv_le_norm_fderiv_log hdg (pow_pos (norm_pos_iff.2 (hh₀ z)) 2) hgup).trans <|
      (hKD x y₁ y₂ D₁ D₂ h hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂ hD₁ hD₂ hh hh₀ hα
        δ (le_of_max_le_left hδ₀δ) hδ z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hε)
  -- The two overlap terms, the second with the roles of the clusters exchanged.
  have ho₁ : ‖fderiv ℝ s₁ z‖ * (1 - s₂ z) ≤ max Ko₁ 0 * ε :=
    (hKo₁ y₁ y₂ D₁ D₂ hy₁ hy₂ hy₁sol hy₂sol hframe₁ hframe₂ hD₁ hD₂ hB₁ δ hδ z).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hε)
  have ho₂ : ‖fderiv ℝ s₂ z‖ * (1 - s₁ z) ≤ max Ko₂ 0 * ε :=
    (hKo₂ y₂ y₁ D₂ D₁ hy₂ hy₁ hy₂sol hy₁sol hframe₂ hframe₁ hD₂ hD₁ hB₂ δ
      (fun a ha a' ha' ↦ by rw [norm_sub_rev]; exact hδ a' ha' a ha) z).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hε)
  -- `|g - 1| ≤ K₁ ε` and `‖D s₁‖ + ‖D s₂‖ ≤ 2 B`.
  have hg₁ : |g z - 1| * (‖fderiv ℝ s₁ z‖ + ‖fderiv ℝ s₂ z‖) ≤ K₁ * ε * (2 * max B 0) := by
    rw [abs_of_nonpos (by linarith)]
    exact mul_le_mul (by linarith) (by linarith [hB₁ z, hB₂ z, le_max_left B 0])
      (by positivity) (by positivity)
  calc _ ≤ 4⁻¹ * (K₁ * ε * (2 * max B 0) + max KD 0 * ε + (max Ko₂ 0 * ε + max Ko₁ 0 * ε)) := by
        gcongr 4⁻¹ * (?_ + ?_ + (?_ + ?_))
        · linarith
        · linarith
    _ = _ := by ring

/-- **Uniform pointwise bound on the second derivative of the ratio.** For all degrees `m₁` and
`m₂`, every rate `0 < c < 1 / 2` and every bound `B` there are constants `K` and `δ₀` with the
following property. Let `y₁` and `y₂` be smooth plane vortices with the degree-`m₁` and
degree-`m₂` end framings and zero divisors `D₁` and `D₂`, with `|∇ |α_{y₁}|²| ≤ B` and
`|∇ |α_{y₂}|²| ≤ B` everywhere, let `x` be a `C²` vortex with `|α| → 1` at infinity, and let
`α_x = h α_{y₁} α_{y₂}` for a nowhere-vanishing `C⁵` factor `h`. If every zero of `D₁` is at
distance at least `δ ≥ δ₀` from every zero of `D₂`, then at every point

`‖D² (log |h|²)‖ ≤ K exp (-(c δ))`.

The constants depend only on `m₁`, `m₂`, `c` and `B`. The gradient `|∇ |α|²|` of a smooth plane
vortex with an end framing is continuous and decays away from its zeros
(`TauCeti.Vortex.exists_norm_fderiv_normSq_le_mul_exp_of_forall_le_norm_sub`), hence bounded, so
the estimate applies to every pair of clusters, with a constant uniform over every family of
cluster vortices sharing a bound `B`. -/
theorem exists_norm_iteratedFDeriv_two_log_norm_sq_le_mul_exp (m₁ m₂ : ℕ) {c : ℝ} (B : ℝ)
    (hc₀ : 0 < c) (hc : c < 1 / 2) :
    ∃ K δ₀, ∀ (x y₁ y₂ : ℂ → EuclideanSpace ℝ (Fin 4)) (D₁ D₂ : Multiset ℂ) (h : ℂ → ℂ),
      ContDiff ℝ 2 x → ContDiff ℝ ∞ y₁ → ContDiff ℝ ∞ y₂ → (∀ z, equation x z = 0) →
      (∀ z, equation y₁ z = 0) → (∀ z, equation y₂ z = 0) →
      Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₁ z * ((z / (‖z‖ : ℂ)) ^ m₁)⁻¹) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₂ z * ((z / (‖z‖ : ℂ)) ^ m₂)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁) →
      IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂) →
      (∀ z, ‖fderiv ℝ (fun w ↦ ‖sectionValue y₁ w‖ ^ 2) z‖ ≤ B) →
      (∀ z, ‖fderiv ℝ (fun w ↦ ‖sectionValue y₂ w‖ ^ 2) z‖ ≤ B) →
      ContDiff ℝ 5 h → (∀ z, h z ≠ 0) →
      (∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z)) →
      ∀ δ, δ₀ ≤ δ → (∀ a ∈ D₁, ∀ a' ∈ D₂, δ ≤ ‖a - a'‖) → ∀ z,
        ‖iteratedFDeriv ℝ 2 (fun w ↦ Real.log (‖h w‖ ^ 2)) z‖ ≤ K * Real.exp (-(c * δ)) := by
  obtain ⟨KD, δD, hKD⟩ := exists_norm_fderiv_log_norm_sq_le_mul_exp m₁ m₂ hc₀ hc
  obtain ⟨KL, δL, hKL⟩ := exists_norm_fderiv_laplacian_log_norm_sq_le_mul_exp m₁ m₂ B hc₀ hc
  refine ⟨8 * max KD 0 + 340 * max KL 0, max δD δL, fun x y₁ y₂ D₁ D₂ h hx hy₁ hy₂ hxsol hy₁sol
    hy₂sol hxlim hframe₁ hframe₂ hD₁ hD₂ hB₁ hB₂ hh hh₀ hα δ hδ₀δ hδ z ↦ ?_⟩
  have hh₄ : ContDiff ℝ 4 h := hh.of_le (by norm_num)
  set ε := Real.exp (-(c * δ))
  have hε : 0 ≤ ε := (Real.exp_pos _).le
  have hw : ContDiff ℝ 5 fun w ↦ Real.log (‖h w‖ ^ 2) :=
    (hh.norm_sq ℝ).log fun w ↦ pow_ne_zero 2 (norm_ne_zero_iff.2 (hh₀ w))
  -- The interior estimate for `D log |h|²`, whose Laplacian is `D (Δ log |h|²)`.
  calc ‖iteratedFDeriv ℝ (1 + 1) (fun w ↦ Real.log (‖h w‖ ^ 2)) z‖
      ≤ 8 * (max KD 0 * ε) / 1 + 340 * (max KL 0 * ε) * 1 :=
        norm_iteratedFDeriv_succ_le_of_norm_iteratedFDeriv_laplacian_le
          (fun y _ ↦ hw.contDiffAt.of_le (by norm_num)) one_pos
          (fun y _ ↦ by
            rw [norm_iteratedFDeriv_one]
            exact (hKD x y₁ y₂ D₁ D₂ h hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂ hD₁
              hD₂ hh₄ hh₀ hα δ (le_of_max_le_left hδ₀δ) hδ y).trans
                (mul_le_mul_of_nonneg_right (le_max_left _ _) hε))
          (fun y _ ↦ by
            rw [norm_iteratedFDeriv_one]
            exact (hKL x y₁ y₂ D₁ D₂ h hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂ hD₁
              hD₂ hB₁ hB₂ hh₄ hh₀ hα δ (le_of_max_le_right hδ₀δ) hδ y).trans
                (mul_le_mul_of_nonneg_right (le_max_left _ _) hε))
    _ = (8 * max KD 0 + 340 * max KL 0) * ε := by ring

/-- **The connection in the unitary gauge, through `log |h|²`.** In the setting of
`norm_smul_connectionDifferenceCLM_gaugeTransform_mulField_eq`, the connection difference of
`u · x` and the product field `mulField y₁ y₂` is `a - a' = i ⋆d log |h|`, that is

`(b₁ - b₁') ds + (b₂ - b₂') dt = (∂₁ log |h|² dt - ∂₂ log |h|² ds) / 2`

at every point. -/
theorem connectionDifferenceCLM_gaugeTransform_mulField_eq {D₁ D₂ : Multiset ℂ}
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
    connectionDifferenceCLM (gaugeTransform u x z, mulField y₁ y₂ z) =
      (2⁻¹ : ℝ) • (fderiv ℝ (fun w ↦ Real.log (‖h w‖ ^ 2)) z 1 • imCLM -
        fderiv ℝ (fun w ↦ Real.log (‖h w‖ ^ 2)) z I • reCLM) := by
  have hcl := norm_smul_connectionDifferenceCLM_gaugeTransform_mulField_eq hx hy₁ hy₂ hxhol
    hy₁hol hy₂hol hD₁ hD₂ hh hh₀ hα hu z
  have hr : 0 < ‖h z‖ := norm_pos_iff.2 (hh₀ z)
  have hdr : HasFDerivAt (fun w ↦ ‖h w‖) (fderiv ℝ (fun w ↦ ‖h w‖) z) z :=
    ((hh.norm ℝ hh₀).differentiable (by norm_num) z).hasFDerivAt
  rw [((hdr.pow 2).log (pow_ne_zero 2 hr.ne')).fderiv,
    ← inv_smul_smul₀ hr.ne' (connectionDifferenceCLM _), hcl]
  ext v
  simp only [smul_apply, sub_apply, imCLM_apply, smul_eq_mul, reCLM_apply, Nat.add_one_sub_one,
    pow_one, nsmul_eq_mul, Nat.cast_ofNat]
  field_simp

/-- **Derivatives of the connection difference through `log |h|²`.** In the setting of
`connectionDifferenceCLM_gaugeTransform_mulField_eq`, with a `Cⁿ⁺²` factor `h`, the derivative of
order `n` of the connection difference of `u · x` and the product field `mulField y₁ y₂` is at most
the derivative of order `n + 1` of `log |h|²` in norm, at every point: the connection difference is
the image of `D log |h|²` under a fixed linear map of norm at most one. -/
theorem norm_iteratedFDeriv_connectionDifferenceCLM_gaugeTransform_mulField_le
    {D₁ D₂ : Multiset ℂ} {h : ℂ → ℂ} {u : ℂ → Circle} {n : ℕ}
    (hx : ContDiff ℝ 1 x) (hy₁ : ContDiff ℝ 1 y₁) (hy₂ : ContDiff ℝ 1 y₂)
    (hxhol : ∀ z, equation x z 1 = 0 ∧ equation x z 2 = 0)
    (hy₁hol : ∀ z, equation y₁ z 1 = 0 ∧ equation y₁ z 2 = 0)
    (hy₂hol : ∀ z, equation y₂ z 1 = 0 ∧ equation y₂ z 2 = 0)
    (hD₁ : IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁))
    (hD₂ : IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂))
    (hh : ContDiff ℝ (n + 2) h) (hh₀ : ∀ z, h z ≠ 0)
    (hα : ∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z))
    (hu : ∀ z, (u z : ℂ) * h z = ‖h z‖) (z : ℂ) :
    ‖iteratedFDeriv ℝ n
        (fun w ↦ connectionDifferenceCLM (gaugeTransform u x w, mulField y₁ y₂ w)) z‖ ≤
      ‖iteratedFDeriv ℝ (n + 1) (fun w ↦ Real.log (‖h w‖ ^ 2)) z‖ := by
  set f := fun w ↦ Real.log (‖h w‖ ^ 2)
  set L : (ℂ →L[ℝ] ℝ) →L[ℝ] (ℂ →L[ℝ] ℝ) := (2⁻¹ : ℝ) •
    ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).smulRight imCLM -
      (ContinuousLinearMap.apply ℝ ℝ I).smulRight reCLM)
  have hfun : (fun w ↦ connectionDifferenceCLM (gaugeTransform u x w, mulField y₁ y₂ w)) =
      fun w ↦ L (fderiv ℝ f w) := funext fun w ↦ by
    rw [connectionDifferenceCLM_gaugeTransform_mulField_eq hx hy₁ hy₂ hxhol hy₁hol hy₂hol hD₁ hD₂
      (hh.of_le (by norm_cast; omega)) hh₀ hα hu w]
    simp [L, f]
  have hL : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun φ ↦ ?_
    have h₁ : ‖φ 1‖ ≤ ‖φ‖ := by simpa using φ.le_opNorm 1
    have hI : ‖φ I‖ ≤ ‖φ‖ := by simpa using φ.le_opNorm I
    calc ‖L φ‖ = ‖(2⁻¹ : ℝ) • (φ 1 • imCLM - φ I • reCLM)‖ := by simp [L]
      _ ≤ 2⁻¹ * (‖φ 1‖ * ‖imCLM‖ + ‖φ I‖ * ‖reCLM‖) := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        gcongr
        -- The triangle inequality, then `‖r • ψ‖ = ‖r‖ * ‖ψ‖` for both terms.
        exact (norm_sub_le _ _).trans_eq (by rw [norm_smul, norm_smul])
      _ ≤ 1 * ‖φ‖ := by
        rw [imCLM_norm, reCLM_norm]
        linarith
  have hf : ContDiff ℝ (n + 2) f :=
    (hh.norm_sq ℝ).log fun w ↦ pow_ne_zero 2 (norm_ne_zero_iff.2 (hh₀ w))
  have hdf : ContDiff ℝ n (fderiv ℝ f) := hf.fderiv_right (by norm_cast; omega)
  rw [hfun, ← norm_iteratedFDeriv_fderiv]
  exact (L.norm_iteratedFDeriv_comp_left hdf.contDiffAt le_rfl).trans
    (mul_le_of_le_one_left (norm_nonneg _) hL)

/-- **Uniform pointwise bound on the derivative of the connection difference.** For all degrees
`m₁` and `m₂`, every rate `0 < c < 1 / 2` and every bound `B` there are constants `K` and `δ₀` with
the following property. In the setting of `exists_norm_iteratedFDeriv_two_log_norm_sq_le_mul_exp`,
let `u h = |h|`. Then the connection difference `a - a'` of `u · x` and the product field
`mulField y₁ y₂` (`TauCeti.Vortex.connectionDifferenceCLM`) has derivative

`‖D (a - a')‖ ≤ K exp (-(c δ))`

at every point. Together with `exists_norm_gaugeTransform_sub_mulField_le_mul_exp`, the
connections of `u · x` and of the product field are exponentially close in the separation in
`C¹`. The constants depend only on `m₁`, `m₂`, `c` and `B`. -/
theorem exists_norm_fderiv_connectionDifferenceCLM_gaugeTransform_mulField_le_mul_exp
    (m₁ m₂ : ℕ) {c : ℝ} (B : ℝ) (hc₀ : 0 < c) (hc : c < 1 / 2) :
    ∃ K δ₀, ∀ (x y₁ y₂ : ℂ → EuclideanSpace ℝ (Fin 4)) (D₁ D₂ : Multiset ℂ) (h : ℂ → ℂ)
      (u : ℂ → Circle),
      ContDiff ℝ 2 x → ContDiff ℝ ∞ y₁ → ContDiff ℝ ∞ y₂ → (∀ z, equation x z = 0) →
      (∀ z, equation y₁ z = 0) → (∀ z, equation y₂ z = 0) →
      Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₁ z * ((z / (‖z‖ : ℂ)) ^ m₁)⁻¹) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₂ z * ((z / (‖z‖ : ℂ)) ^ m₂)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁) →
      IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂) →
      (∀ z, ‖fderiv ℝ (fun w ↦ ‖sectionValue y₁ w‖ ^ 2) z‖ ≤ B) →
      (∀ z, ‖fderiv ℝ (fun w ↦ ‖sectionValue y₂ w‖ ^ 2) z‖ ≤ B) →
      ContDiff ℝ 5 h → (∀ z, h z ≠ 0) →
      (∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z)) →
      (∀ z, (u z : ℂ) * h z = ‖h z‖) →
      ∀ δ, δ₀ ≤ δ → (∀ a ∈ D₁, ∀ a' ∈ D₂, δ ≤ ‖a - a'‖) → ∀ z,
        ‖fderiv ℝ (fun w ↦ connectionDifferenceCLM (gaugeTransform u x w, mulField y₁ y₂ w)) z‖ ≤
          K * Real.exp (-(c * δ)) := by
  obtain ⟨K, δ₀, hK⟩ := exists_norm_iteratedFDeriv_two_log_norm_sq_le_mul_exp m₁ m₂ B hc₀ hc
  refine ⟨K, δ₀, fun x y₁ y₂ D₁ D₂ h u hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂ hD₁
    hD₂ hB₁ hB₂ hh hh₀ hα hu δ hδ₀δ hδ z ↦ ?_⟩
  rw [← norm_iteratedFDeriv_one]
  exact (norm_iteratedFDeriv_connectionDifferenceCLM_gaugeTransform_mulField_le (n := 1)
    (hx.of_le (by norm_num)) (hy₁.of_le (by simp)) (hy₂.of_le (by simp))
    (fun w ↦ by simp [hxsol w]) (fun w ↦ by simp [hy₁sol w]) (fun w ↦ by simp [hy₂sol w]) hD₁ hD₂
    (hh.of_le (by norm_num)) hh₀ hα hu z).trans
      (hK x y₁ y₂ D₁ D₂ h hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂ hD₁ hD₂ hB₁ hB₂ hh
        hh₀ hα δ hδ₀δ hδ z)

/-! ### First derivatives of the section and of the whole field -/

/-- **The derivative of the section difference at a point.** Let `α_x = h α_{y₁} α_{y₂}` for a
nowhere-vanishing `C¹` factor `h`, and let `u h = |h|`. At a point where the cluster sections are
differentiable with `|α_{y_i}| ≤ 1` and `|D α_{y_i}| ≤ B`, and where `1 - ε ≤ |h|² ≤ 1`,

`‖D (α_{u · x} - α_{y₁} α_{y₂})‖ ≤ 2 B ε + ‖D log |h|²‖ / 2`.

The section difference is `(|h| - 1) α_{y₁} α_{y₂}`, `||h| - 1| ≤ 1 - |h|² ≤ ε`, and
`‖D|h|‖ ≤ ‖D log |h|‖ = ‖D log |h|²‖ / 2` since `|h| ≤ 1`. -/
private theorem norm_fderiv_sectionValue_gaugeTransform_sub_mulField_le {h : ℂ → ℂ}
    {u : ℂ → Circle} {B ε : ℝ} {z : ℂ} (hd₁ : DifferentiableAt ℝ (sectionValue y₁) z)
    (hd₂ : DifferentiableAt ℝ (sectionValue y₂) z) (hn₁ : ‖sectionValue y₁ z‖ ≤ 1)
    (hn₂ : ‖sectionValue y₂ z‖ ≤ 1) (hB₁ : ‖fderiv ℝ (sectionValue y₁) z‖ ≤ B)
    (hB₂ : ‖fderiv ℝ (sectionValue y₂) z‖ ≤ B) (hh : ContDiff ℝ 1 h) (hh₀ : ∀ z, h z ≠ 0)
    (hα : ∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z))
    (hu : ∀ z, (u z : ℂ) * h z = ‖h z‖) (hlow : 1 - ε ≤ ‖h z‖ ^ 2) (hup : ‖h z‖ ^ 2 ≤ 1) :
    ‖fderiv ℝ (sectionValue (gaugeTransform u x - mulField y₁ y₂)) z‖ ≤
      2 * B * ε + ‖fderiv ℝ (fun w ↦ Real.log (‖h w‖ ^ 2)) z‖ / 2 := by
  have hr : 0 < ‖h z‖ := norm_pos_iff.2 (hh₀ z)
  have hr₁ : ‖h z‖ ≤ 1 := by nlinarith
  set P : ℂ → ℂ := fun w ↦ sectionValue y₁ w * sectionValue y₂ w
  have hfun : sectionValue (gaugeTransform u x - mulField y₁ y₂) =
      fun w ↦ ((‖h w‖ : ℂ) - 1) * P w := by
    funext w
    rw [sectionValue_sub, sectionValue_gaugeTransform_eq_norm_mul_sectionValue_mulField hα hu w,
      sectionValue_mulField]
    ring
  have hdn : DifferentiableAt ℝ (fun w ↦ ‖h w‖) z :=
    (hh.norm ℝ hh₀).differentiable one_ne_zero z
  have hdg : HasFDerivAt (fun w ↦ (‖h w‖ : ℂ) - 1) (ofRealCLM.comp (fderiv ℝ (fun w ↦ ‖h w‖) z))
      z :=
    (ofRealCLM.hasFDerivAt.comp z hdn.hasFDerivAt).sub_const 1
  -- `‖D |h|‖ ≤ ‖D log |h|‖ = ‖D log |h|²‖ / 2`, since `|h| ≤ 1`.
  have hlog : (fun w ↦ Real.log (‖h w‖ ^ 2)) = fun w ↦ 2 * Real.log ‖h w‖ := by
    funext w
    rw [Real.log_pow, Nat.cast_ofNat]
  have hDg : ‖ofRealCLM.comp (fderiv ℝ (fun w ↦ ‖h w‖) z)‖ ≤
      ‖fderiv ℝ (fun w ↦ Real.log (‖h w‖ ^ 2)) z‖ / 2 := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [ofRealCLM_norm, one_mul, hlog, fderiv_const_mul (hdn.log hr.ne'), norm_smul,
      Real.norm_two]
    linarith [norm_fderiv_le_norm_fderiv_log hdn hr hr₁]
  -- `|1 - |h|| ≤ 1 - |h|² ≤ ε`.
  have hg : ‖(‖h z‖ : ℂ) - 1‖ ≤ ε := by
    rw [← ofReal_one, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.2 hr₁)]
    nlinarith
  have hP : ‖P z‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_mul hn₁ hn₂ (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hDP : ‖fderiv ℝ P z‖ ≤ 2 * B :=
    (norm_fderiv_mul_le hd₁ hd₂).trans (by
      nlinarith [norm_nonneg (sectionValue y₁ z), norm_nonneg (sectionValue y₂ z),
        norm_nonneg (fderiv ℝ (sectionValue y₁) z)])
  rw [hfun]
  refine (norm_fderiv_mul_le hdg.differentiableAt (hd₁.mul hd₂)).trans ?_
  rw [hdg.fderiv]
  have hε : 0 ≤ ε := by linarith
  calc ‖(‖h z‖ : ℂ) - 1‖ * ‖fderiv ℝ P z‖ + ‖ofRealCLM.comp (fderiv ℝ (fun w ↦ ‖h w‖) z)‖ * ‖P z‖
      ≤ ε * (2 * B) + ‖fderiv ℝ (fun w ↦ Real.log (‖h w‖ ^ 2)) z‖ / 2 * 1 := by
        gcongr
    _ = 2 * B * ε + ‖fderiv ℝ (fun w ↦ Real.log (‖h w‖ ^ 2)) z‖ / 2 := by ring

/-- **Uniform pointwise bound on the derivative of the section difference.** For all degrees `m₁`
and `m₂`, every rate `0 < c < 1 / 2` and every bound `B` there are constants `K` and `δ₀` with the
following property. Let `y₁` and `y₂` be smooth plane vortices with the degree-`m₁` and
degree-`m₂` end framings and zero divisors `D₁` and `D₂`, with `|D α_{y₁}| ≤ B` and
`|D α_{y₂}| ≤ B` everywhere, let `x` be a `C²` vortex with `|α| → 1` at infinity, let
`α_x = h α_{y₁} α_{y₂}` for a nowhere-vanishing `C⁴` factor `h`, and let `u h = |h|`. If every
zero of `D₁` is at distance at least `δ ≥ δ₀` from every zero of `D₂`, then at every point

`‖D (α_{u · x} - α_{y₁} α_{y₂})‖ ≤ K exp (-(c δ))`.

The section difference is `(|h| - 1) α_{y₁} α_{y₂}`
(`TauCeti.Vortex.sectionValue_gaugeTransform_eq_norm_mul_sectionValue_mulField`). Its derivative
is `D|h| α_{y₁} α_{y₂} + (|h| - 1) D (α_{y₁} α_{y₂})`: the first term is at most
`‖D log |h|²‖ / 2`, since `|h| ≤ 1` and `|α_{y₁} α_{y₂}| ≤ 1`, and the second at most
`2 B (1 - |h|²)`. The bound `B` is on the derivatives of the cluster sections in the gauge in
which they are given, which are the derivatives that enter the difference. The constants depend
only on `m₁`, `m₂`, `c` and `B`. -/
theorem exists_norm_fderiv_sectionValue_gaugeTransform_sub_mulField_le_mul_exp (m₁ m₂ : ℕ)
    {c : ℝ} (B : ℝ) (hc₀ : 0 < c) (hc : c < 1 / 2) :
    ∃ K δ₀, ∀ (x y₁ y₂ : ℂ → EuclideanSpace ℝ (Fin 4)) (D₁ D₂ : Multiset ℂ) (h : ℂ → ℂ)
      (u : ℂ → Circle),
      ContDiff ℝ 2 x → ContDiff ℝ ∞ y₁ → ContDiff ℝ ∞ y₂ → (∀ z, equation x z = 0) →
      (∀ z, equation y₁ z = 0) → (∀ z, equation y₂ z = 0) →
      Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₁ z * ((z / (‖z‖ : ℂ)) ^ m₁)⁻¹) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₂ z * ((z / (‖z‖ : ℂ)) ^ m₂)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁) →
      IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂) →
      (∀ z, ‖fderiv ℝ (sectionValue y₁) z‖ ≤ B) → (∀ z, ‖fderiv ℝ (sectionValue y₂) z‖ ≤ B) →
      ContDiff ℝ 4 h → (∀ z, h z ≠ 0) →
      (∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z)) →
      (∀ z, (u z : ℂ) * h z = ‖h z‖) →
      ∀ δ, δ₀ ≤ δ → (∀ a ∈ D₁, ∀ a' ∈ D₂, δ ≤ ‖a - a'‖) → ∀ z,
        ‖fderiv ℝ (sectionValue (gaugeTransform u x - mulField y₁ y₂)) z‖ ≤
          K * Real.exp (-(c * δ)) := by
  obtain ⟨KD, δD, hKD⟩ := exists_norm_fderiv_log_norm_sq_le_mul_exp m₁ m₂ hc₀ hc
  obtain ⟨K₁, δ₁, -, hK₁⟩ :=
    exists_mul_exp_le_half_and_one_sub_mul_exp_le_sq_norm_le_one m₁ m₂ hc₀ hc
  refine ⟨2 * max B 0 * K₁ + max KD 0, max δD δ₁, fun x y₁ y₂ D₁ D₂ h u hx hy₁ hy₂ hxsol hy₁sol
    hy₂sol hxlim hframe₁ hframe₂ hD₁ hD₂ hB₁ hB₂ hh hh₀ hα hu δ hδ₀δ hδ z ↦ ?_⟩
  set ε := Real.exp (-(c * δ))
  have hε : 0 ≤ ε := (Real.exp_pos _).le
  obtain ⟨-, hbd⟩ := hK₁ x y₁ y₂ D₁ D₂ h hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂
    hD₁ hD₂ (hh.of_le (by norm_num)) hh₀ hα δ (le_of_max_le_right hδ₀δ) hδ
  obtain ⟨hlow, hup⟩ := hbd z
  -- The cluster sections are differentiable, of modulus at most one.
  have hdy {y : ℂ → EuclideanSpace ℝ (Fin 4)} (hy : ContDiff ℝ ∞ y) :
      DifferentiableAt ℝ (sectionValue y) z :=
    differentiableAt_sectionValue_of_differentiableAt (hy.differentiable (by simp) z)
  have hpt := norm_fderiv_sectionValue_gaugeTransform_sub_mulField_le (hdy hy₁) (hdy hy₂)
    (norm_sectionValue_le_one (hy₁.of_le (by simp)) hy₁sol
      (tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe₁) z)
    (norm_sectionValue_le_one (hy₂.of_le (by simp)) hy₂sol
      (tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe₂) z)
    ((hB₁ z).trans (le_max_left B 0)) ((hB₂ z).trans (le_max_left B 0))
    (hh.of_le (by norm_num)) hh₀ hα hu hlow hup
  have hKDz := (hKD x y₁ y₂ D₁ D₂ h hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂ hD₁ hD₂ hh
    hh₀ hα δ (le_of_max_le_left hδ₀δ) hδ z).trans
      (mul_le_mul_of_nonneg_right (le_max_left KD 0) hε)
  have hKDε : 0 ≤ max KD 0 * ε := mul_nonneg (le_max_right KD 0) hε
  linarith

/-- A smooth vortex with `|α| → 1` at infinity and `|D α| ≤ B` has `|∇ |α|²| ≤ 2 B`, since
`|α| ≤ 1`. -/
theorem norm_fderiv_sq_norm_sectionValue_le {m : ℕ} {B : ℝ} (hy : ContDiff ℝ ∞ y)
    (hysol : ∀ z, equation y z = 0)
    (hframe : Tendsto (fun z ↦ sectionValue y z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1))
    (hB : ∀ z, ‖fderiv ℝ (sectionValue y) z‖ ≤ B) (z : ℂ) :
    ‖fderiv ℝ (fun w ↦ ‖sectionValue y w‖ ^ 2) z‖ ≤ 2 * B := by
  have h₁ := norm_sectionValue_le_one (hy.of_le (by simp)) hysol
    (tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe) z
  refine (norm_fderiv_norm_sq_le
    (differentiableAt_sectionValue_of_differentiableAt (hy.differentiable (by simp) z))).trans ?_
  nlinarith [norm_nonneg (sectionValue y z), norm_nonneg (fderiv ℝ (sectionValue y) z), hB z]

/-- **Uniform pointwise bound on the derivative of the field difference.** For all degrees `m₁`
and `m₂`, every rate `0 < c < 1 / 2` and every bound `B` there are constants `K` and `δ₀` with the
following property. In the setting of
`exists_norm_fderiv_sectionValue_gaugeTransform_sub_mulField_le_mul_exp`, with a `C⁵` factor `h`,
the whole fields, connections and sections together, satisfy

`‖D (u · x - mulField y₁ y₂)‖ ≤ K exp (-(c δ))`

at every point. The connection rows are bounded by
`exists_norm_fderiv_connectionDifferenceCLM_gaugeTransform_mulField_le_mul_exp`, whose bound on
`|∇ |α_{y_i}|²|` follows from `|D α_{y_i}| ≤ B` and `|α_{y_i}| ≤ 1`
(`norm_fderiv_sq_norm_sectionValue_le`), and the section rows by
`exists_norm_fderiv_sectionValue_gaugeTransform_sub_mulField_le_mul_exp`. With
`exists_norm_gaugeTransform_sub_mulField_le_mul_exp`, the split vortex in the unitary gauge of its
clusters is exponentially close in the separation to the product field in `C¹`. The constants
depend only on `m₁`, `m₂`, `c` and `B`. -/
theorem exists_norm_fderiv_gaugeTransform_sub_mulField_le_mul_exp (m₁ m₂ : ℕ) {c : ℝ} (B : ℝ)
    (hc₀ : 0 < c) (hc : c < 1 / 2) :
    ∃ K δ₀, ∀ (x y₁ y₂ : ℂ → EuclideanSpace ℝ (Fin 4)) (D₁ D₂ : Multiset ℂ) (h : ℂ → ℂ)
      (u : ℂ → Circle),
      ContDiff ℝ 2 x → ContDiff ℝ ∞ y₁ → ContDiff ℝ ∞ y₂ → (∀ z, equation x z = 0) →
      (∀ z, equation y₁ z = 0) → (∀ z, equation y₂ z = 0) →
      Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₁ z * ((z / (‖z‖ : ℂ)) ^ m₁)⁻¹) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₂ z * ((z / (‖z‖ : ℂ)) ^ m₂)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁) →
      IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂) →
      (∀ z, ‖fderiv ℝ (sectionValue y₁) z‖ ≤ B) → (∀ z, ‖fderiv ℝ (sectionValue y₂) z‖ ≤ B) →
      ContDiff ℝ 5 h → (∀ z, h z ≠ 0) →
      (∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z)) →
      (∀ z, (u z : ℂ) * h z = ‖h z‖) →
      ∀ δ, δ₀ ≤ δ → (∀ a ∈ D₁, ∀ a' ∈ D₂, δ ≤ ‖a - a'‖) → ∀ z,
        ‖fderiv ℝ (gaugeTransform u x - mulField y₁ y₂) z‖ ≤ K * Real.exp (-(c * δ)) := by
  obtain ⟨KS, δS, hKS⟩ :=
    exists_norm_fderiv_sectionValue_gaugeTransform_sub_mulField_le_mul_exp m₁ m₂ B hc₀ hc
  obtain ⟨KC, δC, hKC⟩ :=
    exists_norm_fderiv_connectionDifferenceCLM_gaugeTransform_mulField_le_mul_exp m₁ m₂ (2 * B)
      hc₀ hc
  refine ⟨2 * KC + KS / 2, max δS δC, fun x y₁ y₂ D₁ D₂ h u hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim
    hframe₁ hframe₂ hD₁ hD₂ hB₁ hB₂ hh hh₀ hα hu δ hδ₀δ hδ z ↦ ?_⟩
  have hC := hKC x y₁ y₂ D₁ D₂ h u hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂ hD₁ hD₂
    (norm_fderiv_sq_norm_sectionValue_le hy₁ hy₁sol hframe₁ hB₁)
    (norm_fderiv_sq_norm_sectionValue_le hy₂ hy₂sol hframe₂ hB₂) hh hh₀ hα hu δ
    (le_of_max_le_right hδ₀δ) hδ z
  have hS := hKS x y₁ y₂ D₁ D₂ h u hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂ hD₁ hD₂
    hB₁ hB₂ (hh.of_le (by norm_num)) hh₀ hα hu δ (le_of_max_le_left hδ₀δ) hδ z
  -- The connection rows of the difference are the values of the connection difference on `1`
  -- and `I`.
  set G := fun w ↦ connectionDifferenceCLM (gaugeTransform u x w, mulField y₁ y₂ w)
  have huc : ContDiff ℝ 2 fun w ↦ (u w : ℂ) :=
    Circle.contDiff_coe_of_mul_eq_norm (hh.of_le (by norm_num)) hh₀ hu
  have hx' : ContDiff ℝ 1 (gaugeTransform u x) :=
    contDiff_gaugeTransform (n := 1) huc (hx.of_le (by norm_num))
  have hm : ContDiff ℝ 1 (mulField y₁ y₂) :=
    contDiff_mulField (hy₁.of_le (by simp)) (hy₂.of_le (by simp))
  have hG : DifferentiableAt ℝ G z :=
    connectionDifferenceCLM.differentiableAt.comp z
      ((hx'.differentiable one_ne_zero z).prodMk (hm.differentiable one_ne_zero z))
  have h0 : (fun w ↦ (gaugeTransform u x - mulField y₁ y₂) w 0) = fun w ↦ G w 1 := by
    funext w
    simp [G]
  have h1 : (fun w ↦ (gaugeTransform u x - mulField y₁ y₂) w 1) = fun w ↦ G w I := by
    funext w
    simp [G]
  refine (norm_fderiv_le_add_norm_fderiv_sectionValue _ z).trans ?_
  rw [h0, h1]
  have hG1 := norm_fderiv_clm_apply_const_le hG 1
  have hGI := norm_fderiv_clm_apply_const_le hG I
  rw [norm_one, mul_one] at hG1
  rw [norm_I, mul_one] at hGI
  linarith

end TauCeti.Vortex
