/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.NumberTheory.Real.GoldenRatio
public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Analysis.SpecialFunctions.Log.Limits
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.ClosedDisc
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Conj
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Continuity
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Holomorphy
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Inversion
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Reflection
import TauCeti.NumberTheory.Real.GoldenRatio

/-!
# The Rogers dilogarithm

The Rogers dilogarithm is the real function

`R(x) = Li₂(x) + (1/2) log x · log (1 - x)`

on the closed unit interval, where `Li₂` is the principal dilogarithm
`TauCeti.Polylog.polylog 2`, real on `(-∞, 1]`. It is defined here
(`TauCeti.Polylog.rogers`) as `Re Li₂(x) + log x · log (1 - x) / 2` at every real `x`. Since
Mathlib's `Real.log 0 = 0`, the endpoint values `R(0) = 0` and `R(1) = ζ(2) = π² / 6` are
theorems rather than separate cases of the definition: at `0` every term vanishes, and at `1` the
logarithmic correction vanishes and `Li₂(1) = ζ(2)`. The restriction to `[0, 1]` is the classical
object. Off `[0, 1]` the formula gives the standard extension by reflection and inversion. Calegari,
Garoufalidis and Zagier use this extension in the decreasing normalisation
`L(x) = π² / 6 - R(x) = R(1 - x)`.

On `[0, 1]` the Rogers function is continuous and strictly increasing, with derivative
`R'(x) = -(log (1 - x) / x + log x / (1 - x)) / 2 > 0` on `(0, 1)`, where it is real analytic.
The logarithmic correction turns Euler's reflection formula for `Li₂` into the exact reflection
`R(x) + R(1 - x) = π² / 6`, and the Rogers form of Abel's five-term identity is the exact
pentagon relation

`R(x) + R(y) = R(xy) + R(x(1 - y)/(1 - xy)) + R(y(1 - x)/(1 - xy))` for `x, y ∈ (0, 1)`,

an equality of real numbers, not a congruence modulo a multiple of `π²`. The pentagon is proved
by differentiating in `x`: the derivative of the defect vanishes by identities among the
logarithms of `x`, `y`, `1 - x`, `1 - y` and `1 - xy`, and the defect tends to `0` as `x → 0⁺`.

Inversion is `R(x) + R(1 / x) = π² / 3` for `x > 0` and `R(x) + R(1 / x) = -π² / 6` for `x < 0`.
With reflection it reduces every five-term relation on the real line to the pentagon. In the form
used for Bloch groups, the relation is

`R(x) - R(y) + R(y / x) - R((1 - x⁻¹) / (1 - y⁻¹)) + R((1 - x) / (1 - y)) = π² / 6`.

It holds as an equality of real numbers for `y < x` and `x, y ≠ 0`. Exchanging `x` and `y` inverts
the last three arguments, so for `x < y` the relation holds in general only modulo
`π²`.

At `x = y = ρ = φ⁻¹ = (√5 - 1) / 2`, where `ρ² = 1 - ρ`, the three arguments on the right of the
pentagon coincide with `ρ²`. With reflection this gives `R(ρ) = π² / 10` and
`R(ρ²) = π² / 15`, and translating back, `Li₂(ρ) = π² / 10 - log² φ` and
`Li₂(ρ²) = π² / 15 - log² φ`.

## Main definitions

* `TauCeti.Polylog.rogers`: the Rogers dilogarithm `R : ℝ → ℝ`.

## Main results

* `TauCeti.Polylog.rogers_zero`, `TauCeti.Polylog.rogers_one`: `R(0) = 0` and `R(1) = π² / 6`.
* `TauCeti.Polylog.ofReal_rogers`: for `x ≤ 1`, `R(x) = Li₂(x) + log x · log (1 - x) / 2` in `ℂ`.
* `TauCeti.Polylog.hasDerivAt_rogers`: the derivative of `R` on `(0, 1)`.
* `TauCeti.Polylog.analyticOnNhd_rogers`: `R` is real analytic on `(0, 1)`.
* `TauCeti.Polylog.continuousOn_rogers`: `R` is continuous on `[0, 1]`.
* `TauCeti.Polylog.strictMonoOn_rogers`: `R` is strictly increasing on `[0, 1]`, and by
  `TauCeti.Polylog.mapsTo_rogers` it maps `[0, 1]` into `[0, π² / 6]`.
* `TauCeti.Polylog.rogers_add_rogers_one_sub`: `R(x) + R(1 - x) = π² / 6` for every real `x`.
* `TauCeti.Polylog.rogers_pentagon`: the exact pentagon relation on `(0, 1)²`.
* `TauCeti.Polylog.rogers_add_rogers_inv_of_pos`, `TauCeti.Polylog.rogers_add_rogers_inv_of_neg`:
  `R(x) + R(x⁻¹)` is `π² / 3` for `x > 0` and `-π² / 6` for `x < 0`.
* `TauCeti.Polylog.rogers_fiveTerm_of_lt`: the exact five-term relation for `y < x`.
* `TauCeti.Polylog.exists_rogers_fiveTerm_eq`: the five-term relation modulo `π²`.
* `TauCeti.Polylog.rogers_half`: `R(1/2) = π² / 12`.
* `TauCeti.Polylog.rogers_inv_goldenRatio`, `TauCeti.Polylog.rogers_inv_goldenRatio_sq`:
  `R(φ⁻¹) = π² / 10` and `R(φ⁻²) = π² / 15`.
* `TauCeti.Polylog.polylog_two_inv_goldenRatio`,
  `TauCeti.Polylog.polylog_two_inv_goldenRatio_sq`: `Li₂(φ⁻¹) = π² / 10 - log² φ` and
  `Li₂(φ⁻²) = π² / 15 - log² φ`.

## References

* Don Zagier, *The dilogarithm function*, in *Frontiers in Number Theory, Physics, and
  Geometry II*, Springer (2007), Part I §1, p. 7, and Part II §1.A, pp. 23–24.
* Joseph Oesterlé, *Polylogarithmes*, Séminaire Bourbaki, exposé 762, Astérisque 216 (1993),
  §4.1, (29)–(30), p. 59.
* F. Calegari, S. Garoufalidis, D. Zagier, *Bloch groups, algebraic K-theory, units, and Nahm's
  Conjecture*, Ann. Sci. Éc. Norm. Supér. 56 (2023), §7.1, equation (42).
-/

public section

open Filter Real Set
open scoped Topology goldenRatio

namespace TauCeti.Polylog

/-- **The Rogers dilogarithm** `R(x) = Re Li₂(x) + log x · log (1 - x) / 2`. On `[0, 1]` the
principal dilogarithm is real, and the endpoint values are `R(0) = 0` (`rogers_zero`) and
`R(1) = π² / 6` (`rogers_one`), because Mathlib's `Real.log 0` is `0`. The classical object is
the restriction to `[0, 1]`. The values elsewhere are determined by reflection
(`rogers_add_rogers_one_sub`) and inversion (`rogers_add_rogers_inv_of_pos`). -/
noncomputable def rogers (x : ℝ) : ℝ :=
  (polylog 2 x).re + Real.log x * Real.log (1 - x) / 2

/-- The defining formula of `rogers`, at every real `x`. -/
theorem rogers_def (x : ℝ) :
    rogers x = (polylog 2 x).re + Real.log x * Real.log (1 - x) / 2 :=
  (rfl)

/-- `R(0) = 0`. -/
@[simp]
theorem rogers_zero : rogers 0 = 0 := by
  simp [rogers_def]

/-- `R(1) = ζ(2) = π² / 6`. -/
@[simp]
theorem rogers_one : rogers 1 = π ^ 2 / 6 := by
  rw [rogers_def, Complex.ofReal_one, polylog_two_one]
  norm_cast
  simp

/-- For `x ≤ 1`, where the principal dilogarithm is real,
`R(x) = Li₂(x) + log x · log (1 - x) / 2` as complex numbers. -/
theorem ofReal_rogers {x : ℝ} (hx : x ≤ 1) :
    (rogers x : ℂ) = polylog 2 x + (Real.log x : ℂ) * (Real.log (1 - x) : ℂ) / 2 := by
  rw [rogers_def, Complex.ofReal_add, ofReal_polylog_ofReal_re 2 (Or.inr hx), Complex.ofReal_div,
    Complex.ofReal_mul, Complex.ofReal_ofNat]

/-- **The derivative of the Rogers dilogarithm.** On `(0, 1)`, and more generally at every
`x ≠ 0` left of `1`, `R'(x) = -(log (1 - x) / x + log x / (1 - x)) / 2`. -/
theorem hasDerivAt_rogers {x : ℝ} (hx0 : x ≠ 0) (hx1 : x < 1) :
    HasDerivAt rogers (-(Real.log (1 - x) / x + Real.log x / (1 - x)) / 2) x := by
  have hLi := hasDerivAt_polylog_two_ofReal_re hx1 hx0
  have hlog := Real.hasDerivAt_log hx0
  have hlog1 := (Real.hasDerivAt_log (sub_ne_zero.2 hx1.ne')).comp x ((hasDerivAt_id x).const_sub 1)
  refine ((hLi.add ((hlog.mul hlog1).div_const 2)).congr_of_eventuallyEq
    (.of_forall fun y ↦ ?_)).congr_deriv ?_
  · simp only [rogers_def, Pi.add_apply, Pi.mul_apply, Function.comp_apply]
  · simp only [Function.comp_apply]
    field_simp
    ring

/-- The Rogers dilogarithm is real analytic on `(0, 1)`. -/
theorem analyticOnNhd_rogers : AnalyticOnNhd ℝ rogers (Ioo 0 1) := by
  intro x hx
  have hslit : 1 - (x : ℂ) ∈ Complex.slitPlane := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact Complex.ofReal_mem_slitPlane.2 (by linarith [hx.2])
  have hLi : AnalyticAt ℝ (fun y : ℝ ↦ (polylog 2 y).re) x :=
    (analyticAt_polylog 2 hslit).re_ofReal
  have hlog1 : AnalyticAt ℝ (fun y : ℝ ↦ Real.log (1 - y)) x :=
    (analyticAt_log (by linarith [hx.2])).comp (analyticAt_const.sub analyticAt_id)
  exact hLi.add (((analyticAt_log hx.1).mul hlog1).div_const)

/-- **Rogers reflection.** For every real `x`, `R(x) + R(1 - x) = π² / 6`. On `(0, 1)` this is
Euler's reflection formula, whose product of logarithms is cancelled exactly by the two
logarithmic corrections; it holds on all of `ℝ` because `x` and `1 - x` are never both negative,
so the product of the principal logarithms has real part `log |x| · log |1 - x|`. -/
theorem rogers_add_rogers_one_sub (x : ℝ) : rogers x + rogers (1 - x) = π ^ 2 / 6 := by
  have h := congrArg Complex.re (polylog_reflection (x : ℂ))
  have harg : Complex.arg x * Complex.arg ((1 - x : ℝ) : ℂ) = 0 := by
    rcases le_total 0 x with hx | hx
    · rw [Complex.arg_ofReal_of_nonneg hx, zero_mul]
    · rw [Complex.arg_ofReal_of_nonneg (x := 1 - x) (by linarith), mul_zero]
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub] at h
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.log_ofReal_re,
    Complex.log_im, harg, Complex.div_ofNat_re, ← Complex.ofReal_pow, Complex.ofReal_re] at h
  rw [rogers_def, rogers_def, sub_sub_cancel]
  linarith

/-- The Rogers dilogarithm is continuous on `[0, 1]`. -/
theorem continuousOn_rogers : ContinuousOn rogers (Icc 0 1) := by
  have hLi : Continuous fun y : ℝ ↦ (polylog 2 y).re :=
    Complex.continuous_re.comp (continuous_polylog_ofReal le_rfl)
  -- At `0`, the logarithmic correction tends to `0` from the right.
  have h0 : ContinuousWithinAt rogers (Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici]
    have h : Tendsto (fun y : ℝ ↦ (polylog 2 y).re + Real.log y * Real.log (1 - y) / 2)
        (𝓝[>] 0) (𝓝 0) := by
      simpa using (hLi.continuousAt.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto.add
        (Real.tendsto_log_mul_log_one_sub_nhdsGT_zero.div_const 2)
    rw [ContinuousWithinAt, rogers_zero]
    exact h.congr fun y ↦ (rogers_def y).symm
  intro x hx
  rcases hx.1.eq_or_lt with rfl | hx0
  · exact h0.mono Icc_subset_Ici_self
  rcases hx.2.eq_or_lt with rfl | hx1
  -- At `1`, use reflection `R(x) = π² / 6 - R(1 - x)` and the continuity at `0`.
  · have hR : rogers = fun y ↦ π ^ 2 / 6 - rogers (1 - y) := by
      funext y
      linarith [rogers_add_rogers_one_sub y]
    have hmaps : MapsTo (fun y : ℝ ↦ 1 - y) (Icc 0 1) (Ici 0) := fun y hy ↦ by
      simp only [mem_Ici]
      linarith [hy.2]
    have h0' : ContinuousWithinAt rogers (Ici 0) ((fun y : ℝ ↦ 1 - y) 1) := by simpa using h0
    rw [hR]
    exact continuousWithinAt_const.sub
      (h0'.comp (continuous_sub_left 1).continuousWithinAt hmaps)
  exact (hasDerivAt_rogers hx0.ne' hx1).continuousAt.continuousWithinAt

/-- **Monotonicity of the Rogers dilogarithm.** `R` is strictly increasing on `[0, 1]`: on
`(0, 1)` both logarithms in `R'(x) = -(log (1 - x) / x + log x / (1 - x)) / 2` are negative. -/
theorem strictMonoOn_rogers : StrictMonoOn rogers (Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) continuousOn_rogers fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [(hasDerivAt_rogers hx.1.ne' hx.2).deriv]
  have h1 : Real.log (1 - x) / x < 0 :=
    div_neg_of_neg_of_pos (Real.log_neg (by linarith [hx.2]) (by linarith [hx.1])) hx.1
  have h2 : Real.log x / (1 - x) < 0 :=
    div_neg_of_neg_of_pos (Real.log_neg hx.1 hx.2) (by linarith [hx.2])
  linarith

/-- The Rogers dilogarithm maps `[0, 1]` into `[0, π² / 6]`. -/
theorem mapsTo_rogers : MapsTo rogers (Icc 0 1) (Icc 0 (π ^ 2 / 6)) := by
  simpa using strictMonoOn_rogers.monotoneOn.mapsTo_Icc

/-- **The Rogers dilogarithm at `1/2`.** `R(1/2) = π² / 12`. -/
theorem rogers_half : rogers (1 / 2) = π ^ 2 / 12 := by
  have h := rogers_add_rogers_one_sub (1 / 2)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
  linarith

/-- The derivative of the defect of the pentagon relation in its first variable vanishes. -/
private theorem hasDerivAt_rogers_pentagon_defect {x y : ℝ} (hx : x ∈ Ioo 0 1)
    (hy : y ∈ Ioo 0 1) :
    HasDerivAt (fun t ↦ rogers t + rogers y - rogers (t * y) -
      rogers (t * (1 - y) / (1 - t * y)) - rogers (y * (1 - t) / (1 - t * y))) 0 x := by
  obtain ⟨hx0, hx1⟩ := hx
  obtain ⟨hy0, hy1⟩ := hy
  have hxy : x * y < 1 := (mul_lt_of_lt_one_right hx0 hy1).trans hx1
  have hE : 1 - x * y ≠ 0 := by linarith
  have hu : x * y ∈ Ioo 0 1 := ⟨mul_pos hx0 hy0, hxy⟩
  have hv := mul_one_sub_div_one_sub_mul_mem_Ioo ⟨hx0, hx1⟩ hy1
  have hw : y * (1 - x) / (1 - x * y) ∈ Ioo 0 1 := by
    simpa [mul_comm] using mul_one_sub_div_one_sub_mul_mem_Ioo ⟨hy0, hy1⟩ hx1
  have hden : HasDerivAt (fun t : ℝ ↦ 1 - t * y) (-y) x := by
    simpa using ((hasDerivAt_id x).mul_const y).const_sub 1
  have hdu := (hasDerivAt_rogers hu.1.ne' hu.2).comp x ((hasDerivAt_id x).mul_const y)
  have hdv := (hasDerivAt_rogers hv.1.ne' hv.2).comp x
    (((hasDerivAt_id x).mul_const (1 - y)).div hden hE)
  have hdw := (hasDerivAt_rogers hw.1.ne' hw.2).comp x
    (((hasDerivAt_id x).const_sub 1 |>.const_mul y).div hden hE)
  have h := (((hasDerivAt_rogers hx0.ne' hx1).add_const (rogers y)).sub hdu).sub hdv |>.sub hdw
  refine (h.congr_of_eventuallyEq (.of_forall fun t ↦ ?_)).congr_deriv ?_
  · simp only [Pi.sub_apply, Pi.div_apply, Function.comp_apply, id]
  -- Express every logarithm through `log x`, `log y`, `log (1 - x)`, `log (1 - y)` and
  -- `log (1 - x y)`; the derivative is then a vanishing rational combination of these.
  have hx' : 1 - x ≠ 0 := by linarith
  have hy' : 1 - y ≠ 0 := by linarith
  have h1v : 1 - x * (1 - y) / (1 - x * y) = (1 - x) / (1 - x * y) := by
    rw [eq_div_iff hE, sub_mul, div_mul_cancel₀ _ hE]
    ring
  have h1w : 1 - y * (1 - x) / (1 - x * y) = (1 - y) / (1 - x * y) := by
    rw [eq_div_iff hE, sub_mul, div_mul_cancel₀ _ hE]
    ring
  simp only [id, h1v, h1w]
  rw [Real.log_div (mul_ne_zero hx0.ne' hy') hE, Real.log_div (mul_ne_zero hy0.ne' hx') hE,
    Real.log_div hx' hE, Real.log_div hy' hE, Real.log_mul hx0.ne' hy0.ne',
    Real.log_mul hx0.ne' hy', Real.log_mul hy0.ne' hx']
  field_simp
  ring

/-- **The exact pentagon relation for the Rogers dilogarithm.** For `x, y ∈ (0, 1)`,
`R(x) + R(y) = R(xy) + R(x(1 - y)/(1 - xy)) + R(y(1 - x)/(1 - xy))`, an equality of real numbers
with no reduction modulo a multiple of `π²`. All three arguments on the right lie in `(0, 1)`. -/
theorem rogers_pentagon {x y : ℝ} (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1) :
    rogers x + rogers y = rogers (x * y) + rogers (x * (1 - y) / (1 - x * y)) +
      rogers (y * (1 - x) / (1 - x * y)) := by
  set F : ℝ → ℝ := fun t ↦ rogers t + rogers y - rogers (t * y) -
    rogers (t * (1 - y) / (1 - t * y)) - rogers (y * (1 - t) / (1 - t * y)) with hF
  -- The defect `F` has derivative zero on `(0, 1)`, hence is constant there.
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt F 0 t := fun t ht ↦
    hasDerivAt_rogers_pentagon_defect ht hy
  obtain ⟨c, hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hderiv t ht).deriv)
  -- As `t → 0⁺`, the arguments tend to `0, 0, 0` and `y`, so `F t → R(0) + R(y) - 3 R(0) - R(y)`.
  have hR0 : Tendsto rogers (𝓝[Icc 0 1] 0) (𝓝 0) := by
    have h := continuousOn_rogers 0 (left_mem_Icc.2 zero_le_one)
    rwa [ContinuousWithinAt, rogers_zero] at h
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  have harg : ∀ g : ℝ → ℝ, Tendsto g (𝓝 0) (𝓝 0) → (∀ t ∈ Ioo (0 : ℝ) 1, g t ∈ Ioo 0 1) →
      Tendsto (fun t ↦ rogers (g t)) (𝓝[>] 0) (𝓝 0) := fun g hg hgI ↦
    hR0.comp <| tendsto_nhdsWithin_iff.2
      ⟨hg.mono_left nhdsWithin_le_nhds, hev.mono fun t ht ↦ Ioo_subset_Icc_self (hgI t ht)⟩
  have h1 := harg id tendsto_id fun t ht ↦ ht
  have h2 := harg (· * y) (by simpa using (by fun_prop : ContinuousAt (· * y) 0).tendsto)
    fun t ht ↦ ⟨mul_pos ht.1 hy.1, (mul_lt_of_lt_one_right ht.1 hy.2).trans ht.2⟩
  have h3 := harg (fun t ↦ t * (1 - y) / (1 - t * y))
    (by simpa using (by fun_prop (disch := simp) :
      ContinuousAt (fun t ↦ t * (1 - y) / (1 - t * y)) 0).tendsto)
    fun t ht ↦ mul_one_sub_div_one_sub_mul_mem_Ioo ht hy.2
  have h4 : Tendsto (fun t ↦ rogers (y * (1 - t) / (1 - t * y))) (𝓝[>] 0) (𝓝 (rogers y)) := by
    refine (hasDerivAt_rogers hy.1.ne' hy.2).continuousAt.tendsto.comp
      (Tendsto.mono_left ?_ nhdsWithin_le_nhds)
    simpa using (by fun_prop (disch := simp) :
      ContinuousAt (fun t ↦ y * (1 - t) / (1 - t * y)) 0).tendsto
  have hlim : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    simpa using (((h1.add_const (rogers y)).sub h2).sub h3).sub h4
  have hc0 : c = 0 := tendsto_nhds_unique
    (tendsto_const_nhds.congr' (hev.mono fun t ht ↦ (hc t ht).symm)) hlim
  have hFx := hc x hx
  rw [hc0, hF] at hFx
  linarith

/-! ### Inversion -/

/-- The sum `R(x) + R(x⁻¹)` in terms of the argument of `-x`. The products of logarithms cancel
against the square of `log |x|` in the inversion formula of `Li₂`. -/
private theorem rogers_add_rogers_inv {x : ℝ} (hx0 : x ≠ 0) :
    rogers x + rogers x⁻¹ = -(π ^ 2 / 6) + Complex.arg (-x : ℝ) ^ 2 / 2 := by
  -- The inversion formula of `Li₂` needs `x ∉ [0, 1]`. Replace `x ∈ (0, 1)` by `x⁻¹`.
  wlog hx : ¬(0 ≤ x ∧ x ≤ 1) generalizing x
  · obtain ⟨h0, h1⟩ := not_not.1 hx
    replace h0 : 0 < x := h0.lt_of_ne' hx0
    rw [Complex.arg_ofReal_of_neg (neg_lt_zero.2 h0)]
    rcases h1.eq_or_lt with rfl | h1
    · rw [inv_one, rogers_one]
      ring
    · have h := this (inv_ne_zero hx0) fun h ↦ h.2.not_gt ((one_lt_inv₀ h0).2 h1)
      rwa [inv_inv, add_comm, Complex.arg_ofReal_of_neg (neg_lt_zero.2 (inv_pos.2 h0))] at h
  have h1 : x - 1 ≠ 0 := sub_ne_zero.2 fun h ↦ hx (by simp [h])
  have h := congrArg Complex.re (polylog_two_add_polylog_two_inv (z := x) (by simpa using hx))
  rw [← Complex.ofReal_neg, ← Complex.ofReal_inv] at h
  simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, sq, Complex.mul_re,
    Complex.log_ofReal_re, Complex.log_im, Complex.div_ofNat_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, Real.log_neg_eq_log] at h
  have hlog : Real.log (1 - x⁻¹) = Real.log (1 - x) - Real.log x := by
    rw [show 1 - x⁻¹ = (x - 1) / x by field_simp, Real.log_div h1 hx0, ← Real.log_neg_eq_log,
      neg_sub]
  rw [rogers_def, rogers_def, hlog, Real.log_inv]
  linarith

/-- **Inversion for positive arguments.** `R(x) + R(x⁻¹) = π² / 3` for `x > 0`. -/
theorem rogers_add_rogers_inv_of_pos {x : ℝ} (hx : 0 < x) :
    rogers x + rogers x⁻¹ = π ^ 2 / 3 := by
  rw [rogers_add_rogers_inv hx.ne', Complex.arg_ofReal_of_neg (neg_lt_zero.2 hx)]
  ring

/-- **Inversion for negative arguments.** `R(x) + R(x⁻¹) = -π² / 6` for `x < 0`. -/
theorem rogers_add_rogers_inv_of_neg {x : ℝ} (hx : x < 0) :
    rogers x + rogers x⁻¹ = -(π ^ 2 / 6) := by
  rw [rogers_add_rogers_inv hx.ne, Complex.arg_ofReal_of_nonneg (neg_pos.2 hx).le]
  ring

/-! ### The five-term relation on the real line -/

section FiveTerm

variable {x y : ℝ}

/-- For `x < 1`, `R(x) = R((1 - x)⁻¹) - π² / 6`. This expresses the values of `R` at negative
arguments by values on `(0, 1)`. -/
private theorem rogers_eq_sub_of_lt_one (hx : x < 1) :
    rogers x = rogers (1 - x)⁻¹ - π ^ 2 / 6 := by
  linarith [rogers_add_rogers_one_sub x, rogers_add_rogers_inv_of_pos (sub_pos.2 hx)]

/-- The five-term combination of `R`. -/
private noncomputable def fiveTerm (x y : ℝ) : ℝ :=
  rogers x - rogers y + rogers (y / x) -
    rogers ((1 - x⁻¹) / (1 - y⁻¹)) + rogers ((1 - x) / (1 - y))

/-- The five-term relation for `0 < y < x < 1`. It is the pentagon relation of `R` at `x` and
`y / x`. -/
private theorem fiveTerm_eq_of_lt_one (hy : 0 < y) (hyx : y < x) (hx1 : x < 1) :
    fiveTerm x y = π ^ 2 / 6 := by
  have hx : 0 < x := hy.trans hyx
  have h1y : 0 < 1 - y := by linarith
  have hyx' : y / x < 1 := (div_lt_one hx).2 hyx
  have hp := rogers_pentagon ⟨hx, hx1⟩ ⟨div_pos hy hx, hyx'⟩
  rw [mul_div_cancel₀ y hx.ne'] at hp
  have hu : (1 - x⁻¹) / (1 - y⁻¹) = y / x * (1 - x) / (1 - y) := by
    have : y - 1 ≠ 0 := by linarith
    field_simp
    ring
  have hw : x * (1 - y / x) / (1 - y) = 1 - (1 - x) / (1 - y) := by
    field_simp
    ring
  rw [hw] at hp
  rw [fiveTerm, hu]
  linarith [rogers_add_rogers_one_sub ((1 - x) / (1 - y))]

/-- The five-term relation for `0 < y < 1 < x` is the pentagon relation of `R` at `x⁻¹` and `y`. -/
private theorem fiveTerm_eq_of_lt_one_of_one_lt (hy : 0 < y) (hy1 : y < 1) (hx : 1 < x) :
    fiveTerm x y = π ^ 2 / 6 := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have h1y : 0 < 1 - y := sub_pos.2 hy1
  have hyx : 0 < x - y := by linarith
  have hp := rogers_pentagon ⟨inv_pos.2 hx0, inv_lt_one_of_one_lt₀ hx⟩ ⟨hy, hy1⟩
  have hu : (1 - (1 - x⁻¹) / (1 - y⁻¹))⁻¹ = 1 - y * (1 - x⁻¹) / (1 - x⁻¹ * y) := by
    have h1 : y - 1 ≠ 0 := by linarith
    have h2 : 1 - (1 - x⁻¹) / (1 - y⁻¹) = (x - y) / (x * (1 - y)) := by
      field_simp
      ring
    rw [h2]
    field_simp
    ring
  have hw : (1 - (1 - x) / (1 - y))⁻¹ = x⁻¹ * (1 - y) / (1 - x⁻¹ * y) := by
    have h2 : 1 - (1 - x) / (1 - y) = (x - y) / (1 - y) := by
      field_simp
      ring
    rw [h2]
    field_simp
  have hu0 : (1 - x⁻¹) / (1 - y⁻¹) ≤ 0 := div_nonpos_of_nonneg_of_nonpos
    (sub_nonneg.2 (inv_le_one_of_one_le₀ hx.le)) (sub_nonpos.2 ((one_le_inv₀ hy).2 hy1.le))
  have hw0 : (1 - x) / (1 - y) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) h1y.le
  rw [fiveTerm, rogers_eq_sub_of_lt_one (hu0.trans_lt one_pos),
    rogers_eq_sub_of_lt_one (hw0.trans_lt one_pos), hu, hw, div_eq_inv_mul y x]
  linarith [rogers_add_rogers_inv_of_pos hx0,
    rogers_add_rogers_one_sub (y * (1 - x⁻¹) / (1 - x⁻¹ * y))]

/-- The five-term relation for `y < 0` and `1 < x` is the pentagon relation of `R` at `1 - x⁻¹` and
`1 - (1 - y)⁻¹`. -/
private theorem fiveTerm_eq_of_neg_of_one_lt (hy : y < 0) (hx : 1 < x) :
    fiveTerm x y = π ^ 2 / 6 := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have h1y : 0 < 1 - y := by linarith
  have hyx : 0 < x - y := by linarith
  have hX : 1 - x⁻¹ ∈ Ioo 0 1 :=
    ⟨sub_pos.2 (inv_lt_one_of_one_lt₀ hx), sub_lt_self _ (inv_pos.2 hx0)⟩
  have hY : 1 - (1 - y)⁻¹ ∈ Ioo 0 1 :=
    ⟨sub_pos.2 (inv_lt_one_of_one_lt₀ (by linarith)), sub_lt_self _ (inv_pos.2 h1y)⟩
  have hp := rogers_pentagon hX hY
  have hD : 1 - (1 - x⁻¹) * (1 - (1 - y)⁻¹) = (x - y) / (x * (1 - y)) := by
    field_simp
    ring
  have hu : (1 - x⁻¹) / (1 - y⁻¹) = (1 - x⁻¹) * (1 - (1 - y)⁻¹) := by
    have h1 : y - 1 ≠ 0 := by linarith
    field_simp [hy.ne]
    ring
  have hv : (1 - y / x)⁻¹ =
      1 - (1 - (1 - y)⁻¹) * (1 - (1 - x⁻¹)) / (1 - (1 - x⁻¹) * (1 - (1 - y)⁻¹)) := by
    rw [hD, one_sub_div hx0.ne', inv_div]
    field_simp
    ring
  have hw : (1 - (1 - x) / (1 - y))⁻¹ =
      1 - (1 - x⁻¹) * (1 - (1 - (1 - y)⁻¹)) / (1 - (1 - x⁻¹) * (1 - (1 - y)⁻¹)) := by
    have h1 : x - y ≠ 0 := hyx.ne'
    rw [hD, one_sub_div h1y.ne', inv_div, show 1 - y - (1 - x) = x - y by ring]
    field_simp
    ring
  have hw0 : (1 - x) / (1 - y) < 0 := div_neg_of_neg_of_pos (by linarith) h1y
  rw [fiveTerm, rogers_eq_sub_of_lt_one (hy.trans one_pos),
    rogers_eq_sub_of_lt_one ((div_neg_of_neg_of_pos hy hx0).trans one_pos), hu,
    rogers_eq_sub_of_lt_one (hw0.trans one_pos), hv, hw]
  linarith [rogers_add_rogers_inv_of_pos hx0, rogers_add_rogers_one_sub x⁻¹,
    rogers_add_rogers_one_sub (1 - y)⁻¹, rogers_add_rogers_one_sub
      ((1 - x⁻¹) * (1 - (1 - (1 - y)⁻¹)) / (1 - (1 - x⁻¹) * (1 - (1 - y)⁻¹))),
    rogers_add_rogers_one_sub
      ((1 - (1 - y)⁻¹) * (1 - (1 - x⁻¹)) / (1 - (1 - x⁻¹) * (1 - (1 - y)⁻¹)))]

/-- The five-term combination is invariant under `(x, y) ↦ (1 - y, 1 - x)`. -/
private theorem fiveTerm_one_sub (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hy0 : y ≠ 0) (hy1 : y ≠ 1) :
    fiveTerm (1 - y) (1 - x) = fiveTerm x y := by
  have hx1' : 1 - x ≠ 0 := sub_ne_zero.2 hx1.symm
  have hy1' : 1 - y ≠ 0 := sub_ne_zero.2 hy1.symm
  have hu : (1 - (1 - y)⁻¹) / (1 - (1 - x)⁻¹) = (1 - x⁻¹) / (1 - y⁻¹) := by
    have h1 : y - 1 ≠ 0 := sub_ne_zero.2 hy1
    have h2 : 1 - x - 1 ≠ 0 := by simpa using hx0
    field_simp
    ring
  rw [fiveTerm, fiveTerm, hu, sub_sub_cancel, sub_sub_cancel]
  linarith [rogers_add_rogers_one_sub x, rogers_add_rogers_one_sub y]

/-- The five-term combination is invariant under `(x, y) ↦ (y⁻¹, x⁻¹)` if `x, y > 1`. -/
private theorem fiveTerm_inv (hx : 1 < x) (hy : 1 < y) : fiveTerm y⁻¹ x⁻¹ = fiveTerm x y := by
  have hu : 0 < (1 - x⁻¹) / (1 - y⁻¹) := div_pos (sub_pos.2 (inv_lt_one_of_one_lt₀ hx))
    (sub_pos.2 (inv_lt_one_of_one_lt₀ hy))
  have hw : 0 < (1 - x) / (1 - y) := div_pos_of_neg_of_neg (by linarith) (by linarith)
  have hu' := rogers_add_rogers_inv_of_pos hu
  have hw' := rogers_add_rogers_inv_of_pos hw
  rw [inv_div] at hu' hw'
  rw [fiveTerm, fiveTerm, inv_inv, inv_inv, inv_div_inv]
  linarith [rogers_add_rogers_inv_of_pos (zero_lt_one.trans hx),
    rogers_add_rogers_inv_of_pos (zero_lt_one.trans hy)]

/-- **The exact five-term relation.** If `y < x` and both are nonzero, then
`R(x) - R(y) + R(y / x) - R((1 - x⁻¹) / (1 - y⁻¹)) + R((1 - x) / (1 - y)) = π² / 6` in `ℝ`. For
`y = 1` the last two arguments are `0` by the convention for division by zero. -/
theorem rogers_fiveTerm_of_lt (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hyx : y < x) :
    rogers x - rogers y + rogers (y / x) -
      rogers ((1 - x⁻¹) / (1 - y⁻¹)) + rogers ((1 - x) / (1 - y)) = π ^ 2 / 6 := by
  have h1y {x y : ℝ} (hy : 1 < y) (hyx : y < x) : fiveTerm x y = π ^ 2 / 6 := by
    rw [← fiveTerm_inv (hy.trans hyx) hy]
    exact fiveTerm_eq_of_lt_one (inv_pos.2 (by linarith))
      (inv_strictAnti₀ (by linarith) hyx) (inv_lt_one_of_one_lt₀ hy)
  rcases eq_or_ne x 1 with rfl | hx1
  · simp
  rcases eq_or_ne y 1 with rfl | hy1
  · simp
    linarith [rogers_add_rogers_inv_of_pos (zero_lt_one.trans hyx)]
  have key : fiveTerm x y = π ^ 2 / 6 := by
    rcases hy0.lt_or_gt with hy | hy
    · rcases hx1.lt_or_gt with hx | hx
      · rw [← fiveTerm_one_sub hx0 hx1 hy0 hy1]
        rcases hx0.lt_or_gt with hx' | hx'
        · exact h1y (by linarith) (by linarith)
        · exact fiveTerm_eq_of_lt_one_of_one_lt (by linarith) (by linarith) (by linarith)
      · exact fiveTerm_eq_of_neg_of_one_lt hy hx
    · rcases hy1.lt_or_gt with hy' | hy'
      · rcases hx1.lt_or_gt with hx | hx
        · exact fiveTerm_eq_of_lt_one hy hyx hx
        · exact fiveTerm_eq_of_lt_one_of_one_lt hy hy' hx
      · exact h1y hy' hyx
  rwa [fiveTerm] at key

/-- **The five-term relation modulo `π²`.** For `x ≠ 0` and `y ∉ {0, 1}` the five-term combination
of `R` is congruent to `π² / 6` modulo `π²`. It is equal to `π² / 6` for `y < x`
(`TauCeti.Polylog.rogers_fiveTerm_of_lt`). -/
theorem exists_rogers_fiveTerm_eq (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hy1 : y ≠ 1) :
    ∃ n : ℤ, rogers x - rogers y + rogers (y / x) -
      rogers ((1 - x⁻¹) / (1 - y⁻¹)) + rogers ((1 - x) / (1 - y)) =
        π ^ 2 / 6 + n * π ^ 2 := by
  rcases eq_or_ne x 1 with rfl | hx1
  · exact ⟨0, by simp⟩
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · -- Exchanging `x` and `y` inverts the last three arguments `a`, `b` and `c`, and `b = c * a`.
    have hx1' : 1 - x ≠ 0 := sub_ne_zero.2 hx1.symm
    have hy1' : 1 - y ≠ 0 := sub_ne_zero.2 hy1.symm
    have hb : (1 - x⁻¹) / (1 - y⁻¹) = (1 - x) / (1 - y) * (y / x) := by
      have h1 : y - 1 ≠ 0 := sub_ne_zero.2 hy1
      field_simp
      ring
    have ha0 : y / x ≠ 0 := div_ne_zero hy0 hx0
    have hc0 : (1 - x) / (1 - y) ≠ 0 := div_ne_zero hx1' hy1'
    have h := rogers_fiveTerm_of_lt hy0 hx0 hxy
    rw [← inv_div y x, ← inv_div (1 - x⁻¹), ← inv_div (1 - x), hb] at h
    rw [hb]
    rcases ha0.lt_or_gt with ha | ha <;> rcases hc0.lt_or_gt with hc | hc
    · exact ⟨-1, by push_cast; linarith [rogers_add_rogers_inv_of_neg ha,
        rogers_add_rogers_inv_of_neg hc,
        rogers_add_rogers_inv_of_pos (mul_pos_of_neg_of_neg hc ha)]⟩
    · exact ⟨0, by linarith [rogers_add_rogers_inv_of_neg ha,
        rogers_add_rogers_inv_of_pos hc,
        rogers_add_rogers_inv_of_neg (mul_neg_of_pos_of_neg hc ha)]⟩
    · exact ⟨0, by linarith [rogers_add_rogers_inv_of_pos ha,
        rogers_add_rogers_inv_of_neg hc,
        rogers_add_rogers_inv_of_neg (mul_neg_of_neg_of_pos hc ha)]⟩
    · exact ⟨0, by linarith [rogers_add_rogers_inv_of_pos ha,
        rogers_add_rogers_inv_of_pos hc,
        rogers_add_rogers_inv_of_pos (mul_pos hc ha)]⟩
  · have h1 : 1 - x ≠ 0 := sub_ne_zero.2 hx1.symm
    have h2 : 1 - x⁻¹ ≠ 0 := sub_ne_zero.2 (inv_ne_one.2 hx1).symm
    exact ⟨0, by simp [hx0, h1, h2]⟩
  · exact ⟨0, by simpa using rogers_fiveTerm_of_lt hx0 hy0 hyx⟩

end FiveTerm

/-! ### The golden-ratio values -/

/-- At `x = y = ρ = φ⁻¹` the pentagon relation reads `2 R(ρ) = 3 R(ρ²)`, and reflection reads
`R(ρ) + R(ρ²) = π² / 6`. -/
private theorem rogers_inv_goldenRatio_and_sq :
    rogers φ⁻¹ = π ^ 2 / 10 ∧ rogers (φ⁻¹ ^ 2) = π ^ 2 / 15 := by
  have hP := rogers_pentagon TauCeti.inv_goldenRatio_mem_Ioo TauCeti.inv_goldenRatio_mem_Ioo
  have hq : φ⁻¹ * (1 - φ⁻¹) / (1 - φ⁻¹ * φ⁻¹) = φ⁻¹ ^ 2 := by
    rw [← sq, TauCeti.inv_goldenRatio_sq, sub_sub_cancel,
      mul_div_cancel_left₀ _ (inv_ne_zero goldenRatio_ne_zero)]
  rw [hq, ← sq] at hP
  have hR := rogers_add_rogers_one_sub φ⁻¹
  rw [← TauCeti.inv_goldenRatio_sq] at hR
  constructor <;> linarith

/-- **The Rogers dilogarithm at the inverse golden ratio.** For `ρ = φ⁻¹ = (√5 - 1) / 2`,
`R(ρ) = π² / 10`. -/
theorem rogers_inv_goldenRatio : rogers φ⁻¹ = π ^ 2 / 10 :=
  rogers_inv_goldenRatio_and_sq.1

/-- **The Rogers dilogarithm at the square of the inverse golden ratio.** For
`ρ = φ⁻¹ = (√5 - 1) / 2`, `R(ρ²) = π² / 15`; here `ρ² = (3 - √5) / 2 = 1 - ρ`. -/
theorem rogers_inv_goldenRatio_sq : rogers (φ⁻¹ ^ 2) = π ^ 2 / 15 :=
  rogers_inv_goldenRatio_and_sq.2

/-- **The dilogarithm at the inverse golden ratio.** `Li₂(φ⁻¹) = π² / 10 - log² φ`. -/
theorem polylog_two_inv_goldenRatio :
    polylog 2 (φ : ℂ)⁻¹ = (π : ℂ) ^ 2 / 10 - (Real.log φ : ℂ) ^ 2 := by
  have h := ofReal_rogers (TauCeti.inv_goldenRatio_mem_Ioo.2.le)
  rw [rogers_inv_goldenRatio, ← TauCeti.inv_goldenRatio_sq, Real.log_pow, Real.log_inv,
    Complex.ofReal_inv] at h
  push_cast at h ⊢
  linear_combination -h

/-- **The dilogarithm at the square of the inverse golden ratio.**
`Li₂(φ⁻²) = π² / 15 - log² φ`. -/
theorem polylog_two_inv_goldenRatio_sq :
    polylog 2 ((φ : ℂ)⁻¹ ^ 2) = (π : ℂ) ^ 2 / 15 - (Real.log φ : ℂ) ^ 2 := by
  have h := ofReal_rogers (x := φ⁻¹ ^ 2) (by nlinarith [TauCeti.inv_goldenRatio_mem_Ioo.1,
    TauCeti.inv_goldenRatio_mem_Ioo.2])
  rw [rogers_inv_goldenRatio_sq,
    (by rw [TauCeti.inv_goldenRatio_sq, sub_sub_cancel] : (1 : ℝ) - φ⁻¹ ^ 2 = φ⁻¹),
    Real.log_pow, Real.log_inv,
    Complex.ofReal_pow, Complex.ofReal_inv] at h
  push_cast at h ⊢
  linear_combination -h

end TauCeti.Polylog
