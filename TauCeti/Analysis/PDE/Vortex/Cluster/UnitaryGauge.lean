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
  since `|α_x - α_{y₁} α_{y₂}| = (1 - |h|) |α_{y₁} α_{y₂}|`;
* for `c > 0` and `δ` beyond a threshold, the whole fields, connections included, differ by at most
  `K exp (-(c δ))` in squared `L²` norm
  (`TauCeti.Vortex.exists_integrable_and_integral_norm_gaugeTransform_sub_mulField_sq_le_mul_exp`).
  The connection difference has norm `|∇|h|| / |h|`, which is controlled by the energy
  `∫ ‖∇ |h|²‖² / |h|²` of `TauCeti.Analysis.PDE.Vortex.Cluster` once `|h|² ≥ 1 / 2`.

Pointwise bounds on the connection difference and on higher derivatives are not proved here.

## References

* C. H. Taubes, *Arbitrary N-vortex solutions to the first order Ginzburg–Landau equations*,
  Comm. Math. Phys. 72 (1980), 277–292.
* A. Jaffe and C. H. Taubes, *Vortices and Monopoles*, Progress in Physics 2, Birkhäuser, 1980,
  Chapter III.
-/

public section

noncomputable section

open Complex Filter Topology MeasureTheory
open scoped ContDiff Gradient

namespace TauCeti.Vortex

variable {x y y₁ y₂ : ℂ → EuclideanSpace ℝ (Fin 4)}

/-! ### Fields whose sections differ by a real factor -/

/-- Component form of `smul_connectionDifferenceCLM_eq_of_sectionValue_eq_ofReal_mul`. -/
private theorem mul_sub_eq_fderiv_of_sectionValue_eq_ofReal_mul {g : ℂ → ℝ} {z : ℂ}
    (hxp : DifferentiableAt ℝ (fun w ↦ x w 2) z) (hxq : DifferentiableAt ℝ (fun w ↦ x w 3) z)
    (hyp : DifferentiableAt ℝ (fun w ↦ y w 2) z) (hyq : DifferentiableAt ℝ (fun w ↦ y w 3) z)
    (hg : DifferentiableAt ℝ g z)
    (hx : equation x z 1 = 0 ∧ equation x z 2 = 0) (hy : equation y z 1 = 0 ∧ equation y z 2 = 0)
    (hα : sectionValue x =ᶠ[𝓝 z] fun w ↦ (g w : ℂ) * sectionValue y w)
    (hy₀ : sectionValue y z ≠ 0) :
    g z * (x z 0 - y z 0) = -fderiv ℝ g z I ∧ g z * (x z 1 - y z 1) = fderiv ℝ g z 1 := by
  have hg' : DifferentiableAt ℝ (fun w ↦ (g w : ℂ)) z := ofRealCLM.differentiableAt.comp z hg
  have hD := congrArg (fun L ↦ L 1) hα.conjWirtingerDeriv_eq
  rw [conjWirtingerDeriv_fun_mul hg' (differentiableAt_sectionValue hyp hyq), add_apply,
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    conjWirtingerDeriv_apply_one_section_eq_mul hxp hxq hx.1 hx.2,
    conjWirtingerDeriv_apply_one_section_eq_mul hyp hyq hy.1 hy.2,
    conjWirtingerDeriv_ofReal_comp_apply_eq_lineDeriv hg, hg.lineDeriv_eq_fderiv,
    hg.lineDeriv_eq_fderiv, hα.eq_of_nhds, smul_eq_mul, mul_one] at hD
  -- Dividing by `α_y(z) ≠ 0` leaves `g (c_x - c_y) = \bar∂ g`, with `c = (b₂ - i b₁) / 2`.
  have hc : ((x z 1 : ℂ) - I * x z 0) / 2 * g z =
      g z * (((y z 1 : ℂ) - I * y z 0) / 2) +
        (2 : ℂ)⁻¹ * ((fderiv ℝ g z 1 : ℂ) + I * (fderiv ℝ g z I : ℂ)) :=
    mul_right_cancel₀ hy₀ (by linear_combination hD)
  have hre := congrArg Complex.re hc
  have him := congrArg Complex.im hc
  simp at hre him
  constructor <;> linarith

/-- **The connections of two holomorphic fields whose sections differ by a real factor.** Let `x`
and `y` satisfy the holomorphicity rows `∂bar_a α = 0` of the vortex equation at `z`, with
`α_x = g α_y` near `z` for a real function `g` differentiable at `z`, and `α_y(z) ≠ 0`. Then their
connection difference `(b₁ - b₁') ds + (b₂ - b₂') dt` satisfies

`g (z) ((b₁ - b₁') ds + (b₂ - b₂') dt) = ∂₁g (z) dt - ∂₂g (z) ds`.

Where `g > 0` this is `a_x - a_y = i ⋆d log g`: two holomorphic structures with the same phase
differ in their connections only through the modulus ratio. -/
theorem smul_connectionDifferenceCLM_eq_of_sectionValue_eq_ofReal_mul {g : ℂ → ℝ} {z : ℂ}
    (hxp : DifferentiableAt ℝ (fun w ↦ x w 2) z) (hxq : DifferentiableAt ℝ (fun w ↦ x w 3) z)
    (hyp : DifferentiableAt ℝ (fun w ↦ y w 2) z) (hyq : DifferentiableAt ℝ (fun w ↦ y w 3) z)
    (hg : DifferentiableAt ℝ g z)
    (hx : equation x z 1 = 0 ∧ equation x z 2 = 0) (hy : equation y z 1 = 0 ∧ equation y z 2 = 0)
    (hα : sectionValue x =ᶠ[𝓝 z] fun w ↦ (g w : ℂ) * sectionValue y w)
    (hy₀ : sectionValue y z ≠ 0) :
    g z • connectionDifferenceCLM (x z, y z) =
      fderiv ℝ g z 1 • imCLM - fderiv ℝ g z I • reCLM := by
  obtain ⟨h₀, h₁⟩ := mul_sub_eq_fderiv_of_sectionValue_eq_ofReal_mul hxp hxq hyp hyq hg hx hy hα hy₀
  ext v
  simp [connectionDifferenceCLM_apply]
  linear_combination v.re * h₀ + v.im * h₁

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

/-- **The connection in the unitary gauge.** Let `x`, `y₁`, `y₂` be `C¹` vortices, the zeros of
`y₁` and `y₂` given by divisors `D₁` and `D₂`, let `α_x = h α_{y₁} α_{y₂}` for a nowhere-vanishing
`C²` factor `h`, and let `u h = |h|`. Then the connection difference of `u · x` and the product
field `mulField y₁ y₂` is determined by `|h|`:

`|h| ((b₁ - b₁') ds + (b₂ - b₂') dt) = ∂₁|h| dt - ∂₂|h| ds`

at every point, zeros of the sections included. -/
theorem norm_smul_connectionDifferenceCLM_gaugeTransform_mulField_eq {D₁ D₂ : Multiset ℂ}
    {h : ℂ → ℂ} {u : ℂ → Circle}
    (hx : ContDiff ℝ 1 x) (hy₁ : ContDiff ℝ 1 y₁) (hy₂ : ContDiff ℝ 1 y₂)
    (hxsol : ∀ z, equation x z = 0) (hy₁sol : ∀ z, equation y₁ z = 0)
    (hy₂sol : ∀ z, equation y₂ z = 0)
    (hD₁ : IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁))
    (hD₂ : IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂))
    (hh : ContDiff ℝ 2 h) (hh₀ : ∀ z, h z ≠ 0)
    (hα : ∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z))
    (hu : ∀ z, (u z : ℂ) * h z = ‖h z‖) (z : ℂ) :
    ‖h z‖ • connectionDifferenceCLM (gaugeTransform u x z, mulField y₁ y₂ z) =
      fderiv ℝ (fun w ↦ ‖h w‖) z 1 • imCLM - fderiv ℝ (fun w ↦ ‖h w‖) z I • reCLM := by
  have hg : ContDiff ℝ 2 fun w ↦ ‖h w‖ := hh.norm ℝ hh₀
  have huc : ContDiff ℝ 2 fun w ↦ (u w : ℂ) := contDiff_coe_of_mul_eq_norm hh hh₀ hu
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
  · have := (equation_gaugeTransform_eq_zero_iff huc.contDiffAt fun i ↦ hcomp hx i w).2
      (hxsol w)
    simp [this]
  · exact equation_mulField_apply_one_eq_zero_and_apply_two_eq_zero
      (hcomp hy₁ 2 w) (hcomp hy₁ 3 w) (hcomp hy₂ 2 w) (hcomp hy₂ 3 w)
      (by simp [hy₁sol w]) (by simp [hy₂sol w])

/-- **The unitary gauge of a split vortex.** Let `x`, `y₁`, `y₂` be smooth plane vortices with the
end framings of degrees `m₁ + m₂`, `m₁` and `m₂` and zero divisors `D₁ + D₂`, `D₁` and `D₂`. Then
`α_x = h α_{y₁} α_{y₂}` for a smooth nowhere-vanishing `h`, and the gauge
`exp (-i arg h) = |h| / h`, with `exp (-i arg h) h = |h|` (`Circle.exp_neg_arg_mul_self`), is a
smooth framed gauge. -/
theorem exists_sectionValue_eq_mul_mul_and_exp_neg_arg_mem_framedGaugeGroup {m₁ m₂ : ℕ}
    {D₁ D₂ : Multiset ℂ} (hx : ContDiff ℝ ∞ x) (hy₁ : ContDiff ℝ ∞ y₁) (hy₂ : ContDiff ℝ ∞ y₂)
    (hxsol : ∀ z, equation x z = 0) (hy₁sol : ∀ z, equation y₁ z = 0)
    (hy₂sol : ∀ z, equation y₂ z = 0)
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
  have hhol {v : ℂ → EuclideanSpace ℝ (Fin 4)} (hsol : ∀ z, equation v z = 0) (w : ℂ) :
      equation v w 1 = 0 ∧ equation v w 2 = 0 := by
    simp [hsol w]
  have hcount : (Multiset.count · (D₁ + D₂)) = (Multiset.count · D₁) + (Multiset.count · D₂) :=
    funext fun z ↦ Multiset.count_add z D₁ D₂
  obtain ⟨h, hh, hh₀, hα⟩ := exists_contDiff_sectionValue_eq_mul_mul_of_add (k := ⊤) le_top
    (hc hx 0) (hc hx 1) (hd hx 2) (hd hx 3) (hhol hxsol) (hc hy₁ 0) (hc hy₁ 1) (hd hy₁ 2)
    (hd hy₁ 3) (hhol hy₁sol) (hc hy₂ 0) (hc hy₂ 1) (hd hy₂ 2) (hd hy₂ 3) (hhol hy₂sol)
    (hcount ▸ hD) hD₁ hD₂
  exact ⟨h, hh, hh₀, hα, exp_neg_arg_mem_framedGaugeGroup hh hh₀
    (tendsto_of_sectionValue_eq_mul_mul hxframe hframe₁ hframe₂ hα)⟩

/-! ### Uniform estimates for separated clusters -/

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
  rw [hα z, norm_mul, norm_mul] at hlow hup
  -- `|h| ≤ 1` and `1 - K ε ≤ |h|²`, so `|1 - |h|| ≤ 1 - |h|² ≤ K ε`.
  have hh₁ : ‖h z‖ ≤ 1 := by nlinarith
  have hh₂ : 1 - max K 0 * ε ≤ ‖h z‖ ^ 2 := by
    have : 1 - K * ε ≤ ‖h z‖ ^ 2 := by
      have hs2 : 0 < (‖sectionValue y₁ z‖ * ‖sectionValue y₂ z‖) ^ 2 := by positivity
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_right (le_max_left K 0) (Real.exp_pos (-(c * δ))).le]
  have hs₁ := sq_norm_sectionValue_le_one hy₁' hy₁sol hy₁lim z
  have hs₂ := sq_norm_sectionValue_le_one hy₂' hy₂sol hy₂lim z
  have hn₁ : ‖sectionValue y₁ z‖ ≤ 1 := by nlinarith [norm_nonneg (sectionValue y₁ z)]
  have hn₂ : ‖sectionValue y₂ z‖ ≤ 1 := by nlinarith [norm_nonneg (sectionValue y₂ z)]
  have hprod : ‖sectionValue y₁ z‖ * ‖sectionValue y₂ z‖ ≤ 1 :=
    (mul_le_mul hn₁ hn₂ (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  rw [show (‖h z‖ : ℂ) - 1 = ((‖h z‖ - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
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
  rw [sectionValue_apply, sectionValue_apply, norm_mul, mul_pow, norm_mul, mul_pow,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.sq_norm, Complex.normSq_apply] at hsec
  simp only [mul_re, mul_im, add_re, add_im, sub_re, sub_im, ofReal_re, ofReal_im, I_re, I_im,
    re_ofNat, im_ofNat] at hsec
  linear_combination hsec

/-- The pointwise bound behind the `L²` comparison: where `|h|² ≥ 1 / 2`, the squared distance of
`u · x` from the product field is at most `4 ‖∇ |h|²‖² / |h|² + (1 - |h|²)² |α_{y₁}|² |α_{y₂}|²`. -/
private theorem norm_sq_gaugeTransform_sub_mulField_le {D₁ D₂ : Multiset ℂ} {h : ℂ → ℂ}
    {u : ℂ → Circle} (hx : ContDiff ℝ 1 x) (hy₁ : ContDiff ℝ 1 y₁) (hy₂ : ContDiff ℝ 1 y₂)
    (hxsol : ∀ z, equation x z = 0) (hy₁sol : ∀ z, equation y₁ z = 0)
    (hy₂sol : ∀ z, equation y₂ z = 0)
    (hD₁ : IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁))
    (hD₂ : IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂))
    (hh : ContDiff ℝ 2 h) (hh₀ : ∀ z, h z ≠ 0)
    (hα : ∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z))
    (hu : ∀ z, (u z : ℂ) * h z = ‖h z‖) {w : ℂ} (hw : 1 / 2 ≤ ‖h w‖ ^ 2) :
    ‖gaugeTransform u x w - mulField y₁ y₂ w‖ ^ 2 ≤
      4 * (‖∇ (fun w ↦ ‖h w‖ ^ 2) w‖ ^ 2 / ‖h w‖ ^ 2) +
        (1 - ‖h w‖ ^ 2) ^ 2 * (‖sectionValue y₁ w‖ ^ 2 * ‖sectionValue y₂ w‖ ^ 2) := by
  have hg : ContDiff ℝ 2 fun w ↦ ‖h w‖ := hh.norm ℝ hh₀
  have hcl := norm_smul_connectionDifferenceCLM_gaugeTransform_mulField_eq hx hy₁ hy₂ hxsol
    hy₁sol hy₂sol hD₁ hD₂ hh hh₀ hα hu w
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
    simp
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
  rw [show 4 * r ^ 2 * (a ^ 2 + b ^ 2) / r ^ 2 = 4 * (a ^ 2 + b ^ 2) by field_simp]
  -- The connection part is `(a² + b²) / r² ≤ 2 (a² + b²)`, as `r² ≥ 1 / 2`, and the section
  -- part is `(1 - r)² S / 4 ≤ (1 - r²)² S`.
  have h₁' : Δ₀ ^ 2 + Δ₁ ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
    nlinarith [hw, sq_nonneg Δ₀, sq_nonneg Δ₁]
  have h₂' : (r - 1) ^ 2 * S ≤ 4 * ((1 - r ^ 2) ^ 2 * S) := by
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (r - 1)) hS₀)
      (show 0 ≤ 4 * (1 + r) ^ 2 - 1 by nlinarith)]
  linarith [sq_nonneg a, sq_nonneg b, hsec']

/-- The section part `(1 - |h|²)² |α_{y₁}|² |α_{y₂}|²` of the bound is integrable: it is at most
`| |α_x|² - |α_{y₁}|² |α_{y₂}|² |`, since `|h| ≤ 1`. -/
private theorem integrable_one_sub_sq_norm_sq_mul {h : ℂ → ℂ}
    (hx : ContDiff ℝ 2 x) (hy₁ : ContDiff ℝ 2 y₁) (hy₂ : ContDiff ℝ 2 y₂)
    (hxsol : ∀ z, equation x z = 0) (hy₁sol : ∀ z, equation y₁ z = 0)
    (hy₂sol : ∀ z, equation y₂ z = 0)
    (hxlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hy₁lim : Tendsto (fun z ↦ 4 * (y₁ z 2 ^ 2 + y₁ z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hy₂lim : Tendsto (fun z ↦ 4 * (y₂ z 2 ^ 2 + y₂ z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hh : Continuous h) (hh₁ : ∀ z, ‖h z‖ ≤ 1)
    (hα : ∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z)) :
    Integrable fun w ↦
      (1 - ‖h w‖ ^ 2) ^ 2 * (‖sectionValue y₁ w‖ ^ 2 * ‖sectionValue y₂ w‖ ^ 2) := by
  refine (integrable_sq_norm_sectionValue_sub_mul hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hy₁lim
    hy₂lim).abs.mono' (((continuous_const.sub (hh.norm.pow 2)).pow 2).mul
      (((continuous_sectionValue hy₁.continuous).norm.pow 2).mul
        ((continuous_sectionValue hy₂.continuous).norm.pow 2))).aestronglyMeasurable
    (.of_forall fun w ↦ ?_)
  have hS₀ : 0 ≤ ‖sectionValue y₁ w‖ ^ 2 * ‖sectionValue y₂ w‖ ^ 2 := by positivity
  have e : ‖sectionValue x w‖ ^ 2 - ‖sectionValue y₁ w‖ ^ 2 * ‖sectionValue y₂ w‖ ^ 2 =
      (‖h w‖ ^ 2 - 1) * (‖sectionValue y₁ w‖ ^ 2 * ‖sectionValue y₂ w‖ ^ 2) := by
    rw [hα w, norm_mul, norm_mul]
    ring
  have hr₁ : ‖h w‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (hh₁ w)
  rw [Real.norm_of_nonneg (by positivity), e, abs_mul, abs_of_nonpos (by linarith),
    abs_of_nonneg hS₀]
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hr₁) (sq_nonneg ‖h w‖)) hS₀]

/-- A relative lower bound `(1 - ε) |α_{y₁}|² |α_{y₂}|² ≤ |α_x|²` for `α_x = h α_{y₁} α_{y₂}` gives
`1 - ε ≤ |h|²` where `α_{y₁} α_{y₂} ≠ 0`, hence everywhere when those points are dense. -/
private theorem one_sub_le_sq_norm_of_sectionValue_eq_mul {h : ℂ → ℂ} {ε : ℝ}
    (hS : Dense {z | sectionValue y₁ z * sectionValue y₂ z ≠ 0}) (hh : Continuous h)
    (hα : ∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z))
    (hlow : ∀ z, (1 - ε) * (‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ z‖ ^ 2) ≤
      ‖sectionValue x z‖ ^ 2) (z : ℂ) :
    1 - ε ≤ ‖h z‖ ^ 2 := by
  refine le_on_closure (g := fun w ↦ ‖h w‖ ^ 2) (fun w hw ↦ ?_) continuousOn_const
    (hh.norm.pow 2).continuousOn (hS.closure_eq ▸ Set.mem_univ z)
  have hlw := hlow w
  rw [hα w, norm_mul, norm_mul, mul_pow, mul_pow] at hlw
  have hw' : 0 < ‖sectionValue y₁ w‖ ^ 2 * ‖sectionValue y₂ w‖ ^ 2 := by
    rw [← mul_pow, ← norm_mul]
    exact pow_pos (norm_pos_iff.2 hw) 2
  nlinarith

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
  obtain ⟨K₁, hK₁⟩ := exists_one_sub_mul_exp_mul_le_sq_norm_sectionValue m₁ m₂ hc₀.le hc
  obtain ⟨K₂, hK₂⟩ :=
    exists_four_mul_integral_norm_gradient_sq_div_add_integral_le_mul_exp m₁ m₂ hc₀.le hc
  -- Beyond `δ₀`, `K₁ exp (-(c δ)) ≤ 1 / 2`, so `|h|² ≥ 1 / 2` everywhere.
  have hlim : Tendsto (fun δ : ℝ ↦ K₁ * Real.exp (-(c * δ))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc₀)).const_mul K₁
  obtain ⟨δ₀, hδ₀⟩ :=
    eventually_atTop.1 (hlim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  refine ⟨K₂, δ₀, fun x y₁ y₂ D₁ D₂ h u hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂ hD
    hD₁ hD₂ hh hh₀ hα hu δ hδ₀δ hδ ↦ ?_⟩
  have hy₁' : ContDiff ℝ 2 y₁ := hy₁.of_le (by simp)
  have hy₂' : ContDiff ℝ 2 y₂ := hy₂.of_le (by simp)
  have hy₁lim := tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe₁
  have hy₂lim := tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe₂
  have hS := dense_setOf_sectionValue_mul_ne_zero hD₁ hD₂
  have hh₁ := norm_le_one_of_sectionValue_eq_mul hx hy₁' hy₂' hxsol hy₁sol hy₂sol hxlim hy₁lim
    hy₂lim hh hh₀ hα hS
  have hh₂ (w : ℂ) : 1 / 2 ≤ ‖h w‖ ^ 2 := by
    linarith [hδ₀ δ hδ₀δ, one_sub_le_sq_norm_of_sectionValue_eq_mul hS hh.continuous hα
      (hK₁ x y₁ y₂ D₁ D₂ hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂ hD hD₁ hD₂ δ hδ) w]
  have hbound (w : ℂ) := norm_sq_gaugeTransform_sub_mulField_le (hx.of_le (by norm_num))
    (hy₁.of_le (by simp)) (hy₂.of_le (by simp)) hxsol hy₁sol hy₂sol hD₁ hD₂ hh hh₀ hα hu (hh₂ w)
  have hA := (integrable_norm_gradient_sq_div_of_sectionValue_eq_mul hx hy₁' hy₂' hxsol hy₁sol
    hy₂sol hxlim hy₁lim hy₂lim hD₁ hD₂ hh hh₀ hα).const_mul 4
  have hB := integrable_one_sub_sq_norm_sq_mul hx hy₁' hy₂' hxsol hy₁sol hy₂sol hxlim hy₁lim hy₂lim
    hh.continuous hh₁ hα
  have hFint : Integrable fun w ↦ ‖gaugeTransform u x w - mulField y₁ y₂ w‖ ^ 2 :=
    (hA.add hB).mono' ((((continuous_gaugeTransform
      ((contDiff_coe_of_mul_eq_norm hh hh₀ hu).of_le (by norm_num)) hx.continuous).sub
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

end TauCeti.Vortex
