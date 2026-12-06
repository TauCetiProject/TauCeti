/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Normed.Module.DoubleDual
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.MeasureTheory.Function.LpSeminorm.PowSign
import TauCeti.MeasureTheory.Function.Lp.Operator.Extension
import TauCeti.MeasureTheory.Function.SimpleFunc.Basic
import TauCeti.MeasureTheory.Function.SimpleFunc.Dense
import TauCeti.MeasureTheory.Function.StronglyMeasurable.OperatorField

/-!
# The Riesz–Thorin interpolation theorem

Let `X` and `Y` be complex normed spaces, and let `T` be a complex-linear operator from
`X`-valued simple functions on `(α, μ)` to almost everywhere classes of `Y`-valued functions on
`(β, ν)`, bounded from `L^{p₀}` to `L^{q₀}` with norm `M₀` and from `L^{p₁}` to `L^{q₁}` with
norm `M₁`. For `0 < θ < 1` define the intermediate exponents by

`1 / p = (1 - θ) / p₀ + θ / p₁` and `1 / q = (1 - θ) / q₀ + θ / q₁`.

Then `‖T f‖_q ≤ M₀ ^ (1 - θ) M₁ ^ θ ‖f‖_p` for every simple `f`
(`TauCeti.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm`). The exponents are arbitrary in `(0, ∞]` on
the source side (an exponent `0` makes the statement trivial) and in `[1, ∞]` on the target
side, and the constant is the weighted geometric mean of the two endpoint norms. The scalars
are complex: for real scalars the bound holds in general only up to a factor `2`. The target
measure is σ-finite, an assumption only needed for an infinite target exponent `q`; for `q < ∞`
the theorem holds on an arbitrary measure space
(`TauCeti.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_of_ne_top`).

Between the endpoints `(p, q) = (1, ∞)` and `(2, 2)`, the shape of the Hausdorff–Young
inequalities, the intermediate exponents are conjugate, `θ = 2 / q`, and the bound reads
`‖T f‖_q ≤ M₀ ^ (1 - 2 / q) M₁ ^ (2 / q) ‖f‖_p` for conjugate `p, q` with `2 ≤ q ≤ ∞`
(`TauCeti.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_of_two_le`).

Compared with Marcinkiewicz interpolation, the theorem asks for strong-type bounds at both
endpoints, but it loses nothing in the constant and lets the source and target exponents move
independently. Its standard consequences, the Hausdorff–Young inequality and Young's convolution
inequality, both use an endpoint `∞`, which is why the exponents are not restricted to be finite.

## Operators between Bochner spaces

Let `T₀ : L^{p₀}(μ; X) → L^{q₀}(ν; Y)` and `T₁ : L^{p₁}(μ; X) → L^{q₁}(ν; Y)` be bounded operators,
`1 ≤ p₀, p₁, q₀, q₁ ≤ ∞`, that agree on common elements: `T₀ f₀ = T₁ f₁` almost everywhere
whenever `f₀ = f₁` almost everywhere. Then `T (f₀ + f₁) = T₀ f₀ + T₁ f₁` is well defined on the sum
`L^{p₀} + L^{p₁}`, which contains `Lᵖ`, and

`‖T₀ f₀ + T₁ f₁‖_q ≤ M₀ ^ (1 - θ) M₁ ^ θ ‖f₀ + f₁‖_p`

(`ContinuousLinearMap.eLpNorm_add_le_rpow_mul_rpow_mul_eLpNorm`), for all exponents, with `ν`
σ-finite when `q = ∞`. The restriction of `T` to `Lᵖ` is therefore a bounded operator
`ContinuousLinearMap.rieszThorin : Lᵖ(μ; X) → L^q(ν; Y)` of norm at most
`‖T₀‖ ^ (1 - θ) ‖T₁‖ ^ θ` (`ContinuousLinearMap.opNorm_rieszThorin_le`), characterized by
`ContinuousLinearMap.coeFn_rieszThorin_of_ae_eq_add`. The operators at two parameters agree where
both are defined (`ContinuousLinearMap.coeFn_rieszThorin_ae_eq_rieszThorin`), and for `p < ∞` the
operator is the only bounded one that agrees with `T₀` on `Lᵖ ∩ L^{p₀}`
(`ContinuousLinearMap.eq_rieszThorin_of_fst`), or with `T₁` on `Lᵖ ∩ L^{p₁}`.

## Operators on `L²`

A bounded operator `T` on `L²` with `‖T‖ ≤ M₁` that also satisfies `‖T f‖_∞ ≤ M₀ ‖f‖₁` for
integrable `f ∈ L²`, such as a unitary group with a dispersive estimate, satisfies
`‖T f‖_q ≤ M₀ ^ (1 - θ) M₁ ^ θ ‖f‖_p`
for conjugate exponents `p, q` with `2 ≤ q ≤ ∞`, `θ = 2 / q`, and every `f ∈ L²`
(`ContinuousLinearMap.eLpNorm_apply_le_rpow_mul_rpow_mul_eLpNorm`). On simple functions this is
`TauCeti.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_of_two_le`, applied to a linear extension of `T`
from the simple functions in `L²` to all simple functions; it passes to `L²` by approximating
`f` in `L²` with simple functions whose `Lᵖ` norms converge to `‖f‖_p` and applying Fatou's
lemma.

## The proof

This is Thorin's complex method. By duality against simple functions
(`MeasureTheory.MemLp.eLpNorm_le_of_forall_enorm_integral_mul_le`), it suffices to bound
`|∫ T f · g|` for simple `f` with `‖f‖_p ≤ 1` and simple `g` with `‖g‖_{q'} ≤ 1`, where `q'` is
the conjugate exponent. Embed `f` and `g` in the analytic families

`f_z = sgn(f) |f| ^ {P(z)}`, `g_z = sgn(g) |g| ^ {Q(z)}`,

with affine exponents `P`, `Q` normalized so that `P(θ) = Q(θ) = 1`. Because `f` and `g` take
finitely many values and `T` is linear, `Φ(z) = ∫ T f_z · g_z` is a finite sum of exponentials in
`z`; it is entire and bounded on the strip `0 ≤ Re z ≤ 1`. On the line `Re z = 0` the functions
`f_z` and `g_z` have norm at most one in `L^{p₀}` and `L^{q₀'}`, so `|Φ| ≤ M₀` there by Hölder's
inequality, and likewise `|Φ| ≤ M₁` on `Re z = 1`. Hadamard's three-lines theorem
(`Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'`) gives
`|∫ T f · g| = |Φ(θ)| ≤ M₀ ^ (1 - θ) M₁ ^ θ`.

The vector-valued theorem reduces to the scalar one for each fixed simple `f`. Multiplication by
the direction `f / ‖f‖` is a linear map from scalar simple functions that does not increase
pointwise norms and sends `‖f‖` to `f`. For `c < 1`, a strongly measurable field of functionals of
norm at most one that reads `c ‖T f‖` almost everywhere
(`MeasureTheory.AEStronglyMeasurable.exists_stronglyMeasurable_almost_norming`, applied in the
bidual) turns `Y`-valued functions into scalar ones without increasing any `Lʳ` norm. Composing `T`
with these two maps gives a scalar operator with the endpoint bounds of `T`, whose value at `‖f‖`
has `L^q` norm at least `c ‖T f‖_q`.

For the operators between Bochner spaces with `p < ∞`, take simple `gₙ → f` in `Lᵖ` with
`‖gₙ‖_p → ‖f‖_p`. Simple functions in `Lᵖ` lie in `L^{p₀} ∩ L^{p₁}`, and the theorem on simple
functions applies to `T₀` restricted to the finite-measure support of `gₙ`. Splitting each error
`gₙ - f` at its `Lᵖ` norm into parts in `L^{p₀}` and `L^{p₁}` of norms at most `‖gₙ - f‖_p`
(`MeasureTheory.MemLp.exists_add_ae_eq_of_le_of_le`) shows that `T₀ gₙ → T₀ f₀ + T₁ f₁` in measure,
so almost everywhere along a subsequence, and Fatou's lemma gives the bound. For `p = ∞`, where
`p₀ = p₁ = ∞`, the `L^q` norm of the common output `T₀ (f₀ + f₁) = T₁ (f₀ + f₁)` is at most the
geometric mean of its `L^{q₀}` and `L^{q₁}` norms.

## References

* M. Riesz, *Sur les maxima des formes bilinéaires et sur les fonctionnelles linéaires*,
  Acta Math. 49 (1927).
* G. O. Thorin, *An extension of a convexity theorem due to M. Riesz*, Kungl. Fysiogr. Sällsk.
  i Lund Förh. 8 (1939).
* L. Grafakos, *Classical Fourier Analysis*, Theorem 1.3.4.
* E. M. Stein, G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*, Chapter V,
  Theorem 1.3.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  §2.2.a, 2.2.1–2.2.2, for operators between Bochner spaces.
-/

public section

open MeasureTheory Filter Complex
open scoped ENNReal NNReal

namespace TauCeti

variable {α β γ ι : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  {mγ : MeasurableSpace γ} {μ : Measure α} {ν : Measure β} {ρ : Measure γ}

namespace RieszThorin

/-- The exponent of the analytic family, `1 + (z - θ) κ`. It equals `1` at `z = θ`; for the slope
`κ` of `TauCeti.exists_slope_of_inv_eq`, its real part moves the interpolated exponent to the
endpoint exponents on the lines `Re z = 0` and `Re z = 1`. -/
private noncomputable def expo (θ κ : ℝ) (z : ℂ) : ℂ := 1 + (z - θ) * (κ : ℂ)

private theorem re_expo (θ κ : ℝ) (z : ℂ) : (expo θ κ z).re = 1 + (z.re - θ) * κ := by
  simp [expo]

private theorem expo_self (θ κ : ℝ) : expo θ κ θ = 1 := by simp [expo]

private theorem abs_re_expo_le {θ κ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) {z : ℂ}
    (hz : z.re ∈ Set.Icc (0 : ℝ) 1) :
    |(expo θ κ z).re| ≤ 1 + |κ| := by
  rw [re_expo]
  have h1 : |z.re - θ| ≤ 1 := abs_le.2 ⟨by linarith [hz.1, hθ.2], by linarith [hz.2, hθ.1]⟩
  calc _ ≤ |(1 : ℝ)| + |(z.re - θ) * κ| := abs_add_le _ _
    _ ≤ 1 + 1 * |κ| := by
        rw [abs_one, abs_mul]; gcongr
    _ = _ := by ring

/-- On the closed strip `0 ≤ Re z ≤ 1` the members of the analytic family are bounded uniformly
in `z`. -/
private theorem norm_powSign_expo_le {θ κ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) {z : ℂ}
    (hz : z.re ∈ Set.Icc (0 : ℝ) 1) (c : ℂ) :
    ‖powSign (expo θ κ z) c‖ ≤ Real.exp ((1 + |κ|) * |Real.log ‖c‖|) :=
  (norm_powSign_le_exp _ _).trans (Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_right (abs_re_expo_le hθ hz) (abs_nonneg _)))

/-- The indicator of the fibre `u ⁻¹' {c}` of a simple function. -/
private noncomputable def fiberInd (u : SimpleFunc γ ℂ) (c : ℂ) : SimpleFunc γ ℂ :=
  (SimpleFunc.const γ (1 : ℂ)).restrict (u ⁻¹' {c})

private theorem fiberInd_apply (u : SimpleFunc γ ℂ) (c : ℂ) (x : γ) :
    fiberInd u c x = if u x = c then 1 else 0 := by
  simp only [fiberInd, SimpleFunc.restrict_apply _ (u.measurableSet_fiber c), SimpleFunc.coe_const]
  by_cases h : u x = c <;> simp [h]

private theorem smul_fiberInd (u : SimpleFunc γ ℂ) (a c : ℂ) :
    a • fiberInd u c = (SimpleFunc.const γ a).restrict (u ⁻¹' {c}) := by
  ext x
  simp [fiberInd_apply, SimpleFunc.restrict_apply _ (u.measurableSet_fiber c), Set.indicator]

private theorem map_eq_sum (u : SimpleFunc γ ℂ) (ψ : ℂ → ℂ) :
    u.map ψ = ∑ c ∈ u.range, ψ c • fiberInd u c := by
  simp_rw [smul_fiberInd]
  exact u.map_eq_sum_restrict_const ψ

private theorem map_apply_eq_sum (u : SimpleFunc γ ℂ) (ψ : ℂ → ℂ) (x : γ) :
    u.map ψ x = ∑ c ∈ u.range, ψ c * fiberInd u c x := by
  rw [u.map_apply_eq_sum_restrict_const]
  simp_rw [← smul_fiberInd, _root_.smul_apply, smul_eq_mul]

private theorem integral_map_powSign_eq_sum (T : SimpleFunc α ℂ →ₗ[ℂ] (β →ₘ[ν] ℂ))
    (f : SimpleFunc α ℂ) (g : SimpleFunc β ℂ) (w w' : ℂ)
    (hint : ∀ c ∈ f.range, c ≠ 0 → ∀ d ∈ g.range, d ≠ 0 →
      Integrable (fun y => T (fiberInd f c) y * fiberInd g d y) ν) :
    ∫ y, T (f.map (powSign w)) y * g.map (powSign w') y ∂ν =
      ∑ c ∈ f.range, ∑ d ∈ g.range,
        powSign w c * powSign w' d * ∫ y, T (fiberInd f c) y * fiberInd g d y ∂ν := by
  have hT : ⇑(T (f.map (powSign w))) =ᵐ[ν]
      fun y => ∑ c ∈ f.range, powSign w c * T (fiberInd f c) y := by
    rw [map_eq_sum, map_sum]
    simp_rw [map_smul]
    filter_upwards [(AEEqFun.coeFn_finsetSum _ _).trans
      (eventuallyEq_sum fun c _ => AEEqFun.coeFn_smul (powSign w c) (T (fiberInd f c)))]
      with y hy
    rw [hy, Finset.sum_apply]
    simp_rw [Pi.smul_apply, smul_eq_mul]
  -- Each term is integrable: it vanishes unless `c ≠ 0` and `d ≠ 0`.
  have hterm : ∀ c ∈ f.range, ∀ d ∈ g.range, Integrable (fun y =>
      powSign w c * powSign w' d * (T (fiberInd f c) y * fiberInd g d y)) ν := by
    intro c hc d hd
    rcases eq_or_ne c 0 with rfl | hc0
    · simp [powSign_zero_right]
    rcases eq_or_ne d 0 with rfl | hd0
    · simp [powSign_zero_right]
    exact (hint c hc hc0 d hd hd0).const_mul _
  calc ∫ y, T (f.map (powSign w)) y * g.map (powSign w') y ∂ν
      = ∫ y, ∑ c ∈ f.range, ∑ d ∈ g.range,
          powSign w c * powSign w' d * (T (fiberInd f c) y * fiberInd g d y) ∂ν := by
        refine integral_congr_ae ?_
        filter_upwards [hT] with y hy
        rw [hy, map_apply_eq_sum g, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
    _ = ∑ c ∈ f.range, ∑ d ∈ g.range,
          powSign w c * powSign w' d * ∫ y, T (fiberInd f c) y * fiberInd g d y ∂ν := by
        rw [integral_finsetSum _ fun c hc => integrable_finsetSum _ fun d hd => hterm c hc d hd]
        refine Finset.sum_congr rfl fun c hc => ?_
        rw [integral_finsetSum _ fun d hd => hterm c hc d hd]
        exact Finset.sum_congr rfl fun d _ => integral_const_mul _ _

/-- A fibre indicator of a simple function is in `Lᵗ` as soon as some member `u_w` of the
analytic family through `u` is. -/
private theorem memLp_fiberInd (u : SimpleFunc γ ℂ) {t : ℝ≥0∞} {w c : ℂ} (hc : c ≠ 0)
    (hu : MemLp (u.map (powSign w)) t ρ) : MemLp (fiberInd u c) t ρ := by
  have hne : powSign w c ≠ 0 := powSign_ne_zero w hc
  refine hu.of_le_mul (fiberInd u c).aestronglyMeasurable (c := ‖powSign w c‖⁻¹)
    (ae_of_all _ fun x => ?_)
  rw [fiberInd_apply, SimpleFunc.map_apply]
  split_ifs with h
  · rw [h, norm_one, inv_mul_cancel₀ (norm_ne_zero_iff.2 hne)]
  · simp only [norm_zero]
    positivity

/-- On the line `Re z = 0` the analytic family through `u` lies in the unit ball of `L^{s₀}`,
for a slope `κ` as in `TauCeti.exists_slope_of_inv_eq`. -/
private theorem eLpNorm_map_powSign_expo_le_one_of_re_eq_zero (u : SimpleFunc γ ℂ)
    {s₀ s₁ s : ℝ≥0∞} {θ κ : ℝ}
    (hκ : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ 1 + (t - θ) * κ ∧
      ENNReal.ofReal (1 + (t - θ) * κ) * s⁻¹ =
        ENNReal.ofReal (1 - t) * s₀⁻¹ + ENNReal.ofReal t * s₁⁻¹)
    (hu : eLpNorm u s ρ ≤ 1) {z : ℂ} (hz : z.re = 0) :
    eLpNorm (u.map (powSign (expo θ κ z))) s₀ ρ ≤ 1 := by
  obtain ⟨hβ, hs⟩ := hκ 0 ⟨le_rfl, zero_le_one⟩
  refine u.eLpNorm_map_powSign_le_one (by rwa [re_expo, hz]) ?_ hu
  rw [re_expo, hz, hs]
  simp

/-- On the line `Re z = 1` the analytic family through `u` lies in the unit ball of `L^{s₁}`,
for a slope `κ` as in `TauCeti.exists_slope_of_inv_eq`. -/
private theorem eLpNorm_map_powSign_expo_le_one_of_re_eq_one (u : SimpleFunc γ ℂ)
    {s₀ s₁ s : ℝ≥0∞} {θ κ : ℝ}
    (hκ : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ 1 + (t - θ) * κ ∧
      ENNReal.ofReal (1 + (t - θ) * κ) * s⁻¹ =
        ENNReal.ofReal (1 - t) * s₀⁻¹ + ENNReal.ofReal t * s₁⁻¹)
    (hu : eLpNorm u s ρ ≤ 1) {z : ℂ} (hz : z.re = 1) :
    eLpNorm (u.map (powSign (expo θ κ z))) s₁ ρ ≤ 1 := by
  obtain ⟨hβ, hs⟩ := hκ 1 ⟨zero_le_one, le_rfl⟩
  refine u.eLpNorm_map_powSign_le_one (by rwa [re_expo, hz]) ?_ hu
  rw [re_expo, hz, hs]
  simp

private theorem map_powSign_one (u : SimpleFunc γ ℂ) : u.map (powSign 1) = u :=
  SimpleFunc.ext fun x => powSign_one (u x)

/-- One boundary line of the strip: if `T` is bounded from `L^{s}` to `L^{t}` with norm `M`, and
`u`, `v` have norm at most one in `L^{s}` and in the dual exponent `L^{t'}`, the pairing
`∫ T u · v` is at most `M`. -/
private theorem norm_integral_mul_le_of_eLpNorm_le_one (T : SimpleFunc α ℂ →ₗ[ℂ] (β →ₘ[ν] ℂ))
    {s t t' : ℝ≥0∞} [t.HolderConjugate t'] {M : ℝ≥0}
    (hT : ∀ f, eLpNorm (T f) t ν ≤ M * eLpNorm f s μ) {u : SimpleFunc α ℂ}
    {v : SimpleFunc β ℂ} (hu : eLpNorm u s μ ≤ 1) (hv : eLpNorm v t' ν ≤ 1) :
    ‖∫ y, T u y * v y ∂ν‖ ≤ M := by
  have h : ‖∫ y, T u y * v y ∂ν‖ₑ ≤ M := by
    calc ‖∫ y, T u y * v y ∂ν‖ₑ ≤ eLpNorm (T u) t ν * eLpNorm v t' ν :=
          enorm_integral_mul_le
      _ ≤ (M * eLpNorm u s μ) * 1 := by gcongr; exact hT u
      _ ≤ M * 1 * 1 := by gcongr
      _ = M := by simp
  exact_mod_cast eNorm_le_coe.1 h

/-- The pairing of the image of a fibre indicator of `f` with a fibre indicator of `g` is
integrable, when `f` and `g` have norm at most one in the interpolation spaces. -/
private theorem integrable_mul_fiberInd (T : SimpleFunc α ℂ →ₗ[ℂ] (β →ₘ[ν] ℂ))
    {p₀ p₁ p q₀ q₀' q₁' q' : ℝ≥0∞} [q₀.HolderConjugate q₀'] (hp₀ : p₀ ≠ 0) (hp₁ : p₁ ≠ 0)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hq₀' : q₀' ≠ 0)
    (hq₁' : q₁' ≠ 0)
    (hq' : q'⁻¹ = ENNReal.ofReal (1 - θ) * q₀'⁻¹ + ENNReal.ofReal θ * q₁'⁻¹) {M₀ : ℝ≥0}
    (h₀ : ∀ f, eLpNorm (T f) q₀ ν ≤ M₀ * eLpNorm f p₀ μ) {f : SimpleFunc α ℂ}
    {g : SimpleFunc β ℂ} (hf : eLpNorm f p μ ≤ 1) (hg : eLpNorm g q' ν ≤ 1) :
    ∀ c ∈ f.range, c ≠ 0 → ∀ d ∈ g.range, d ≠ 0 →
      Integrable (fun y => T (fiberInd f c) y * fiberInd g d y) ν := by
  intro c _ hc d _ hd
  obtain ⟨κ, hκ⟩ := exists_slope_of_inv_eq hp₀ hp₁ hθ hp
  obtain ⟨κ', hκ'⟩ := exists_slope_of_inv_eq hq₀' hq₁' hθ hq'
  have hχ : MemLp (fiberInd f c) p₀ μ :=
    memLp_fiberInd f (w := expo θ κ 0) hc <| memLp_iff.2 <|
      (eLpNorm_map_powSign_expo_le_one_of_re_eq_zero f hκ hf (by simp)).trans_lt
        ENNReal.one_lt_top
  have hTχ : MemLp (T (fiberInd f c)) q₀ ν :=
    memLp_iff.2 ((h₀ _).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hχ.eLpNorm_lt_top))
  have hχ' : MemLp (fiberInd g d) q₀' ν :=
    memLp_fiberInd g (w := expo θ κ' 0) hd <| memLp_iff.2 <|
      (eLpNorm_map_powSign_expo_le_one_of_re_eq_zero g hκ' hg (by simp)).trans_lt
        ENNReal.one_lt_top
  exact hTχ.integrable_mul hχ'

/-- **The three-lines estimate.** For simple `f`, `g` of norm at most one in `Lᵖ` and in the dual
exponent `L^{q'}`, the pairing `∫ T f · g` is at most `M₀ ^ (1 - θ) M₁ ^ θ`. -/
private theorem norm_integral_mul_le_of_le_one (T : SimpleFunc α ℂ →ₗ[ℂ] (β →ₘ[ν] ℂ))
    {p₀ p₁ p q₀ q₁ q₀' q₁' q' : ℝ≥0∞} [hq₀ : q₀.HolderConjugate q₀']
    [hq₁ : q₁.HolderConjugate q₁'] (hp₀ : p₀ ≠ 0) (hp₁ : p₁ ≠ 0) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq' : q'⁻¹ = ENNReal.ofReal (1 - θ) * q₀'⁻¹ + ENNReal.ofReal θ * q₁'⁻¹) {M₀ M₁ : ℝ≥0}
    (h₀ : ∀ f, eLpNorm (T f) q₀ ν ≤ M₀ * eLpNorm f p₀ μ)
    (h₁ : ∀ f, eLpNorm (T f) q₁ ν ≤ M₁ * eLpNorm f p₁ μ) {f : SimpleFunc α ℂ}
    {g : SimpleFunc β ℂ} (hf : eLpNorm f p μ ≤ 1) (hg : eLpNorm g q' ν ≤ 1) :
    ‖∫ y, T f y * g y ∂ν‖ ≤ (M₀ : ℝ) ^ (1 - θ) * (M₁ : ℝ) ^ θ := by
  have hq₀' : q₀' ≠ 0 := hq₀.symm.ne_zero
  have hq₁' : q₁' ≠ 0 := hq₁.symm.ne_zero
  obtain ⟨κ, hκ⟩ := exists_slope_of_inv_eq hp₀ hp₁ hθ hp
  obtain ⟨κ', hκ'⟩ := exists_slope_of_inv_eq hq₀' hq₁' hθ hq'
  set P := expo θ κ with hP
  set Q := expo θ κ' with hQ
  -- The fibre indicators of `f` and `g` lie in the endpoint spaces, so the pairing of the two
  -- analytic families expands into a finite exponential sum `Φ`.
  have hint := integrable_mul_fiberInd T hp₀ hp₁ hθ hp hq₀' hq₁' hq' h₀ hf hg
  set I : ℂ → ℂ → ℂ := fun c d => ∫ y, T (fiberInd f c) y * fiberInd g d y ∂ν
  set Φ : ℂ → ℂ := fun z =>
    ∑ c ∈ f.range, ∑ d ∈ g.range, powSign (P z) c * powSign (Q z) d * I c d with hΦ_def
  have hΦ : ∀ z, Φ z = ∫ y, T (f.map (powSign (P z))) y * g.map (powSign (Q z)) y ∂ν :=
    fun z => (integral_map_powSign_eq_sum T f g _ _ hint).symm
  have hdiff : Differentiable ℂ Φ := by
    simp only [hΦ_def, hP, hQ, expo, powSign_def]
    fun_prop
  have hbdd : BddAbove ((norm ∘ Φ) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
    refine ⟨∑ c ∈ f.range, ∑ d ∈ g.range,
      Real.exp ((1 + |κ|) * |Real.log ‖c‖|) * Real.exp ((1 + |κ'|) * |Real.log ‖d‖|) * ‖I c d‖,
      ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hz : z.re ∈ Set.Icc (0 : ℝ) 1 := hz
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun d _ => ?_))
    rw [norm_mul, norm_mul]
    gcongr
    · exact norm_powSign_expo_le hθ hz c
    · exact norm_powSign_expo_le hθ hz d
  -- On the two boundary lines, the endpoint bounds control `Φ`.
  have hb₀ : ∀ z ∈ re ⁻¹' {(0 : ℝ)}, ‖Φ z‖ ≤ (M₀ : ℝ) := by
    intro z hz
    rw [hΦ]
    exact norm_integral_mul_le_of_eLpNorm_le_one T h₀
      (eLpNorm_map_powSign_expo_le_one_of_re_eq_zero f hκ hf hz)
      (eLpNorm_map_powSign_expo_le_one_of_re_eq_zero g hκ' hg hz)
  have hb₁ : ∀ z ∈ re ⁻¹' {(1 : ℝ)}, ‖Φ z‖ ≤ (M₁ : ℝ) := by
    intro z hz
    rw [hΦ]
    exact norm_integral_mul_le_of_eLpNorm_le_one T h₁
      (eLpNorm_map_powSign_expo_le_one_of_re_eq_one f hκ hf hz)
      (eLpNorm_map_powSign_expo_le_one_of_re_eq_one g hκ' hg hz)
  have key := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
    (z := (θ : ℂ)) zero_lt_one (by simp [Complex.HadamardThreeLines.verticalClosedStrip,
      hθ.1.le, hθ.2.le]) hdiff.diffContOnCl hbdd hb₀ hb₁
  rw [hΦ, hP, hQ, expo_self, expo_self, map_powSign_one, map_powSign_one] at key
  simpa using key

/-- The bilinear form of the three-lines estimate, for simple functions of arbitrary finite
norm. -/
private theorem enorm_integral_mul_le_mul (T : SimpleFunc α ℂ →ₗ[ℂ] (β →ₘ[ν] ℂ))
    {p₀ p₁ p q₀ q₁ q₀' q₁' q' : ℝ≥0∞} [hq₀ : q₀.HolderConjugate q₀']
    [hq₁ : q₁.HolderConjugate q₁'] (hp₀ : p₀ ≠ 0) (hp₁ : p₁ ≠ 0) (hp : p ≠ 0) (hq'0 : q' ≠ 0)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hpθ : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq' : q'⁻¹ = ENNReal.ofReal (1 - θ) * q₀'⁻¹ + ENNReal.ofReal θ * q₁'⁻¹) {M₀ M₁ : ℝ≥0}
    (h₀ : ∀ f, eLpNorm (T f) q₀ ν ≤ M₀ * eLpNorm f p₀ μ)
    (h₁ : ∀ f, eLpNorm (T f) q₁ ν ≤ M₁ * eLpNorm f p₁ μ) {f : SimpleFunc α ℂ}
    {g : SimpleFunc β ℂ} (hf : eLpNorm f p μ ≠ ∞) (hg : eLpNorm g q' ν ≠ ∞) :
    ‖∫ y, T f y * g y ∂ν‖ₑ ≤ ↑(M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm f p μ * eLpNorm g q' ν := by
  rcases eq_or_ne (eLpNorm f p μ) 0 with hf0 | hf0
  · -- `f = 0` almost everywhere, hence so is `T f`.
    have hf0' : f =ᵐ[μ] 0 := (eLpNorm_eq_zero_iff hp).1 hf0
    have hT0 : eLpNorm (T f) q₀ ν = 0 :=
      nonpos_iff_eq_zero.1 ((h₀ f).trans_eq (by rw [eLpNorm_congr_ae hf0']; simp))
    have hT0' : ⇑(T f) =ᵐ[ν] 0 := (eLpNorm_eq_zero_iff hq₀.ne_zero).1 hT0
    rw [integral_eq_zero_of_ae (hT0'.mono fun y hy => by simp [hy])]
    simp
  rcases eq_or_ne (eLpNorm g q' ν) 0 with hg0 | hg0
  · have hg0' : g =ᵐ[ν] 0 := (eLpNorm_eq_zero_iff hq'0).1 hg0
    rw [integral_eq_zero_of_ae (hg0'.mono fun y hy => by simp [hy])]
    simp
  -- Normalize `f` and `g`.
  set a := (eLpNorm f p μ).toReal
  set b := (eLpNorm g q' ν).toReal
  have ha : 0 < a := ENNReal.toReal_pos hf0 hf
  have hb : 0 < b := ENNReal.toReal_pos hg0 hg
  have hfa : eLpNorm (((a⁻¹ : ℝ) : ℂ) • f) p μ ≤ 1 := by
    rw [FunLike.coe_smul, eLpNorm_const_smul, ← ofReal_norm, norm_real,
      Real.norm_of_nonneg (inv_nonneg.2 ha.le), ENNReal.ofReal_inv_of_pos ha,
      ENNReal.ofReal_toReal hf, ENNReal.inv_mul_cancel hf0 hf]
  have hgb : eLpNorm (((b⁻¹ : ℝ) : ℂ) • g) q' ν ≤ 1 := by
    rw [FunLike.coe_smul, eLpNorm_const_smul, ← ofReal_norm, norm_real,
      Real.norm_of_nonneg (inv_nonneg.2 hb.le), ENNReal.ofReal_inv_of_pos hb,
      ENNReal.ofReal_toReal hg, ENNReal.inv_mul_cancel hg0 hg]
  have key := norm_integral_mul_le_of_le_one T hp₀ hp₁ hθ hpθ hq' h₀ h₁ hfa hgb
  have hscale : ∫ y, T (((a⁻¹ : ℝ) : ℂ) • f) y * ((((b⁻¹ : ℝ) : ℂ) • g) y) ∂ν =
      ((a⁻¹ * b⁻¹ : ℝ) : ℂ) * ∫ y, T f y * g y ∂ν := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [show ⇑(T (((a⁻¹ : ℝ) : ℂ) • f)) =ᵐ[ν] ((a⁻¹ : ℝ) : ℂ) • ⇑(T f) by
      rw [map_smul]; exact AEEqFun.coeFn_smul _ _] with y hy
    rw [hy, _root_.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    push_cast
    ring
  rw [hscale, norm_mul, norm_real, Real.norm_of_nonneg (by positivity)] at key
  have hle : ‖∫ y, T f y * g y ∂ν‖ ≤ (M₀ : ℝ) ^ (1 - θ) * (M₁ : ℝ) ^ θ * a * b := by
    refine ((le_div_iff₀' (by positivity)).2 key).trans_eq ?_
    rw [div_eq_mul_inv, mul_inv, inv_inv, inv_inv]
    ring
  calc ‖∫ y, T f y * g y ∂ν‖ₑ = ENNReal.ofReal ‖∫ y, T f y * g y ∂ν‖ := (ofReal_norm _).symm
    _ ≤ ENNReal.ofReal ((M₀ : ℝ) ^ (1 - θ) * (M₁ : ℝ) ^ θ * a * b) := ENNReal.ofReal_le_ofReal hle
    _ = ↑(M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm f p μ * eLpNorm g q' ν := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_toReal hf, ENNReal.ofReal_toReal hg]
        congr
        rw [← NNReal.coe_rpow, ← NNReal.coe_rpow, ← NNReal.coe_mul, ENNReal.ofReal_coe_nnreal]

/-- An endpoint bound whose right side vanishes forces `g = 0` almost everywhere, so every
bound on any `eLpNorm` of `g` holds. -/
private theorem eLpNorm_le_of_le_mul_eq_zero {g : β →ₘ[ν] ℂ} {f : SimpleFunc α ℂ}
    {r q p' : ℝ≥0∞} (hr : r ≠ 0) {M : ℝ≥0} (h : eLpNorm g r ν ≤ M * eLpNorm f p' μ)
    (h0 : (M : ℝ≥0∞) * eLpNorm f p' μ = 0) (C : ℝ≥0∞) : eLpNorm g q ν ≤ C := by
  rw [eLpNorm_congr_ae ((eLpNorm_eq_zero_iff hr).1 (nonpos_iff_eq_zero.1 (h.trans_eq h0)))]
  simp

/-- The Riesz–Thorin bound, assuming `ν` σ-finite only when the target exponent `q` is infinite,
which is where the duality against simple functions needs it. -/
private theorem eLpNorm_le_of_ne_top_or_sigmaFinite
    {T : SimpleFunc α ℂ →ₗ[ℂ] (β →ₘ[ν] ℂ)} {p₀ p₁ p q₀ q₁ q : ℝ≥0∞} (hq₀ : 1 ≤ q₀)
    (hq₁ : 1 ≤ q₁) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    (hν : q ≠ ∞ ∨ SigmaFinite ν) {M₀ M₁ : ℝ≥0}
    (h₀ : ∀ f, eLpNorm (T f) q₀ ν ≤ M₀ * eLpNorm f p₀ μ)
    (h₁ : ∀ f, eLpNorm (T f) q₁ ν ≤ M₁ * eLpNorm f p₁ μ) (f : SimpleFunc α ℂ) :
    eLpNorm (T f) q ν ≤ ↑(M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm f p μ := by
  have hθ' := Set.Ioo_subset_Icc_self hθ
  have hq1 := one_le_of_inv_eq hq₀ hq₁ hθ' hq
  have hq' := inv_conjExponent_eq_of_inv_eq hq₀ hq₁ hθ' hq
  have := ENNReal.HolderConjugate.conjExponent hq₀
  have := ENNReal.HolderConjugate.conjExponent hq₁
  have := ENNReal.HolderConjugate.conjExponent hq1
  have hq₀0 : q₀ ≠ 0 := (zero_lt_one.trans_le hq₀).ne'
  have hq₁0 : q₁ ≠ 0 := (zero_lt_one.trans_le hq₁).ne'
  -- A source exponent `0`, or a vanishing constant `M₀ ^ (1 - θ) M₁ ^ θ`, makes an endpoint
  -- bound vanish.
  rcases eq_or_ne p₀ 0 with rfl | hp₀
  · exact eLpNorm_le_of_le_mul_eq_zero hq₀0 (h₀ f)
      (by rw [eLpNorm_exponent_zero f.aestronglyMeasurable, mul_zero]) _
  rcases eq_or_ne p₁ 0 with rfl | hp₁
  · exact eLpNorm_le_of_le_mul_eq_zero hq₁0 (h₁ f)
      (by rw [eLpNorm_exponent_zero f.aestronglyMeasurable, mul_zero]) _
  by_cases hM : M₀ ^ (1 - θ) * M₁ ^ θ = 0
  · rcases mul_eq_zero.1 hM with h | h
    · exact eLpNorm_le_of_le_mul_eq_zero hq₀0 (h₀ f) (by simp [(NNReal.rpow_eq_zero_iff.1 h).1]) _
    · exact eLpNorm_le_of_le_mul_eq_zero hq₁0 (h₁ f) (by simp [(NNReal.rpow_eq_zero_iff.1 h).1]) _
  rcases eq_or_ne (eLpNorm f p μ) ∞ with hf | hf
  · rw [hf, ENNReal.mul_top (by exact_mod_cast hM)]
    exact le_top
  have hp0 : p ≠ 0 := by
    rw [← ENNReal.inv_ne_top, inv_eq_ofReal_of_inv_eq hp₀ hp₁ hθ' hp]
    exact ENNReal.ofReal_ne_top
  -- The simple function `f` lies in both source spaces: its fibres have finite measure when
  -- `p < ∞`, and `p = ∞` forces `p₀ = p₁ = ∞`.
  obtain ⟨hf₀, hf₁⟩ : MemLp f p₀ μ ∧ MemLp f p₁ μ := by
    rcases eq_or_ne p ∞ with hptop | hptop
    · obtain ⟨rfl, rfl⟩ := (eq_top_iff_of_inv_eq hθ hp).1 hptop
      exact ⟨f.memLp_top μ, f.memLp_top μ⟩
    · have hfib := SimpleFunc.measure_preimage_lt_top_of_memLp hp0 hptop f (memLp_iff.2 hf.lt_top)
      exact ⟨SimpleFunc.memLp_of_finite_measure_preimage p₀ hfib,
        SimpleFunc.memLp_of_finite_measure_preimage p₁ hfib⟩
  -- `T f` lies in both target spaces, hence in the intermediate one.
  have hT₀ : MemLp (T f) q₀ ν :=
    memLp_iff.2 ((h₀ f).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf₀.eLpNorm_lt_top))
  have hT₁ : MemLp (T f) q₁ ν :=
    memLp_iff.2 ((h₁ f).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf₁.eLpNorm_lt_top))
  have hTq : MemLp (T f) q ν := by
    rcases Set.mem_uIcc.1 (mem_uIcc_of_inv_eq hθ' hq) with ⟨h₁', h₂'⟩ | ⟨h₁', h₂'⟩
    · exact hT₀.of_le_of_le hT₁ hq₀0 h₁' h₂'
    · exact hT₁.of_le_of_le hT₀ hq₁0 h₁' h₂'
  -- Duality reduces the bound to the bilinear estimate.
  have key : ∀ g : SimpleFunc β ℂ, MemLp g q.conjExponent ν →
      ‖∫ y, T f y * g y ∂ν‖ₑ ≤ ↑(M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm f p μ *
        eLpNorm g q.conjExponent ν := fun g hg =>
    enorm_integral_mul_le_mul T hp₀ hp₁ hp0 (ENNReal.HolderConjugate.ne_zero _ q) hθ hp hq'
      h₀ h₁ hf hg.eLpNorm_lt_top.ne
  rcases hν with hqtop | hν
  · exact hTq.eLpNorm_le_of_forall_enorm_integral_mul_le_of_ne_top hqtop key
  · exact hTq.eLpNorm_le_of_forall_enorm_integral_mul_le key

/-! ### Vector-valued operators

The vector-valued theorem reduces to the scalar one for each fixed simple `f`. On the source side,
multiplication by the direction `f / ‖f‖` is a linear map from scalar simple functions that does not
increase pointwise norms and sends `‖f‖` to `f`. On the target side, pairing with a measurable field
of functionals of norm at most one that almost norms `T f` is a linear contraction to scalar
functions. Composing `T` with these two maps gives a scalar operator with the same endpoint
bounds. -/

section Vector

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y]
  [NormedSpace ℂ Y]

/-- A simple function `f` is the image of the scalar simple function `‖f‖` under multiplication by
its direction `f / ‖f‖`, a linear map from scalar simple functions that does not increase pointwise
norms. -/
private theorem exists_linearMap_norm_apply_le (f : SimpleFunc α X) :
    ∃ Ψ : SimpleFunc α ℂ →ₗ[ℂ] SimpleFunc α X, (∀ φ x, ‖Ψ φ x‖ ≤ ‖φ x‖) ∧
      Ψ (f.map fun v ↦ (‖v‖ : ℂ)) = f := by
  let u : SimpleFunc α X := f.map fun v ↦ (‖v‖ : ℂ)⁻¹ • v
  refine ⟨{ toFun φ := (φ.pair u).map fun z ↦ z.1 • z.2
            map_add' φ ψ := by ext x; simp [add_smul]
            map_smul' a φ := by ext x; simp [smul_smul] }, fun φ x ↦ ?_, ?_⟩
  · -- The direction `f / ‖f‖` has norm at most one.
    have hu : ‖u x‖ ≤ 1 := by
      rcases eq_or_ne (f x) 0 with h | h
      · simp [u, h]
      · simp [u, norm_smul, h]
    simpa [norm_smul] using mul_le_of_le_one_right (norm_nonneg (φ x)) hu
  · ext x
    rcases eq_or_ne (f x) 0 with h | h
    · simp [u, h]
    · simp [u, smul_inv_smul₀ (ofReal_ne_zero.2 (norm_ne_zero_iff.2 h))]

/-- Up to a factor `c < 1`, the norm of a vector-valued function `k` is read by a strongly
measurable field of functionals of norm at most one, and pairing with this field is a linear map to
scalar functions that does not increase any `Lʳ` norm. -/
private theorem exists_linearMap_eLpNorm_le (k : β →ₘ[ν] Y) {c : ℝ} (hc : c < 1) :
    ∃ Γ : (β →ₘ[ν] Y) →ₗ[ℂ] (β →ₘ[ν] ℂ), (∀ g r, eLpNorm (Γ g) r ν ≤ eLpNorm g r ν) ∧
      ∀ᵐ t ∂ν, c * ‖k t‖ ≤ ‖Γ k t‖ := by
  obtain ⟨y, hy, -, hy1, hyk⟩ := AEStronglyMeasurable.exists_stronglyMeasurable_almost_norming
    ((NormedSpace.inclusionInDoubleDualLi ℂ).continuous.comp_aestronglyMeasurable
      k.aestronglyMeasurable) hc
  have hm (g : β →ₘ[ν] Y) : AEStronglyMeasurable (fun t ↦ y t (g t)) ν :=
    (ContinuousLinearMap.id ℂ (StrongDual ℂ Y)).aestronglyMeasurable_comp₂ hy.aestronglyMeasurable
      g.aestronglyMeasurable
  refine ⟨{ toFun g := AEEqFun.mk _ (hm g)
            map_add' g₁ g₂ := AEEqFun.ext ?_
            map_smul' a g := AEEqFun.ext ?_ }, fun g r ↦ ?_, ?_⟩
  · filter_upwards [AEEqFun.coeFn_mk _ (hm (g₁ + g₂)), AEEqFun.coeFn_add g₁ g₂,
      AEEqFun.coeFn_add (AEEqFun.mk _ (hm g₁)) (AEEqFun.mk _ (hm g₂)),
      AEEqFun.coeFn_mk _ (hm g₁), AEEqFun.coeFn_mk _ (hm g₂)] with t h h₁₂ h' h₁ h₂
    rw [h, h', Pi.add_apply, h₁, h₂, h₁₂, Pi.add_apply, map_add]
  · filter_upwards [AEEqFun.coeFn_mk _ (hm (a • g)), AEEqFun.coeFn_smul a g,
      AEEqFun.coeFn_smul a (AEEqFun.mk _ (hm g)), AEEqFun.coeFn_mk _ (hm g)] with t h ha h' hg
    rw [RingHom.id_apply, h, h', Pi.smul_apply, hg, ha, Pi.smul_apply, map_smul]
  · rw [LinearMap.coe_mk, AddHom.coe_mk, eLpNorm_congr_ae (AEEqFun.coeFn_mk _ (hm g))]
    exact eLpNorm_mono (hm g) fun t ↦ ((y t).le_of_opNorm_le (hy1 t) (g t)).trans_eq (one_mul _)
  · filter_upwards [hyk, AEEqFun.coeFn_mk _ (hm k)] with t ht hk
    rw [LinearMap.coe_mk, AddHom.coe_mk, hk, ← NormedSpace.dual_def ℂ Y,
      ← (NormedSpace.inclusionInDoubleDualLi ℂ).norm_map (k t)]
    exact ht

/-- The Riesz–Thorin bound for vector-valued operators, assuming `ν` σ-finite only when the target
exponent `q` is infinite. -/
private theorem eLpNorm_le_of_ne_top_or_sigmaFinite_of_normedSpace
    {T : SimpleFunc α X →ₗ[ℂ] (β →ₘ[ν] Y)} {p₀ p₁ p q₀ q₁ q : ℝ≥0∞} (hq₀ : 1 ≤ q₀)
    (hq₁ : 1 ≤ q₁) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    (hν : q ≠ ∞ ∨ SigmaFinite ν) {M₀ M₁ : ℝ≥0}
    (h₀ : ∀ f, eLpNorm (T f) q₀ ν ≤ M₀ * eLpNorm f p₀ μ)
    (h₁ : ∀ f, eLpNorm (T f) q₁ ν ≤ M₁ * eLpNorm f p₁ μ) (f : SimpleFunc α X) :
    eLpNorm (T f) q ν ≤ ↑(M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm f p μ := by
  obtain ⟨Ψ, hΨ, hΨf⟩ := exists_linearMap_norm_apply_le f
  have hΨr (φ : SimpleFunc α ℂ) (r : ℝ≥0∞) : eLpNorm (Ψ φ) r μ ≤ eLpNorm φ r μ :=
    eLpNorm_mono (Ψ φ).aestronglyMeasurable (hΨ φ)
  have hf : eLpNorm (f.map fun v ↦ (‖v‖ : ℂ)) p μ = eLpNorm f p μ :=
    eLpNorm_congr_norm_ae (SimpleFunc.aestronglyMeasurable _) f.aestronglyMeasurable
      (.of_forall fun x ↦ by simp)
  refine ENNReal.le_of_forall_lt_one_mul_le fun a ha ↦ ?_
  have ha' : a ≠ ∞ := (ha.trans ENNReal.one_lt_top).ne
  obtain ⟨Γ, hΓ, hΓk⟩ := exists_linearMap_eLpNorm_le (T f) (c := a.toReal)
    (by simpa using (ENNReal.toReal_lt_toReal ha' ENNReal.one_ne_top).2 ha)
  -- The scalar operator `Γ ∘ T ∘ Ψ` has the endpoint bounds of `T`.
  have hS := eLpNorm_le_of_ne_top_or_sigmaFinite (T := Γ ∘ₗ T ∘ₗ Ψ) hq₀ hq₁ hθ hp hq hν
    (fun φ ↦ (hΓ _ _).trans ((h₀ _).trans (by gcongr; exact hΨr φ p₀)))
    (fun φ ↦ (hΓ _ _).trans ((h₁ _).trans (by gcongr; exact hΨr φ p₁)))
    (f.map fun v ↦ (‖v‖ : ℂ))
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hΨf, hf] at hS
  calc a * eLpNorm (T f) q ν = eLpNorm (a.toReal • ⇑(T f)) q ν := by
        rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal ha']
    _ ≤ eLpNorm (Γ (T f)) q ν :=
        eLpNorm_mono_ae ((T f).aestronglyMeasurable.const_smul _) (hΓk.mono fun t ht ↦ by
          rwa [Pi.smul_apply, norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg])
    _ ≤ _ := hS

end Vector

end RieszThorin

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y]
  [NormedSpace ℂ Y]

open RieszThorin in
/-- **The Riesz–Thorin interpolation theorem.** Let `T` be a complex-linear map from `X`-valued
simple functions on `(α, μ)` to almost-everywhere classes of `Y`-valued functions on a σ-finite
`(β, ν)`, for complex normed spaces `X` and `Y`, with
`‖T f‖_{q₀} ≤ M₀ ‖f‖_{p₀}` and `‖T f‖_{q₁} ≤ M₁ ‖f‖_{p₁}` for all simple `f`, where
`p₀, p₁ ∈ [0, ∞]` and `1 ≤ q₀, q₁ ≤ ∞`. For `0 < θ < 1` and the intermediate exponents
`1 / p = (1 - θ) / p₀ + θ / p₁`, `1 / q = (1 - θ) / q₀ + θ / q₁`,

`‖T f‖_q ≤ M₀ ^ (1 - θ) M₁ ^ θ ‖f‖_p`

for every simple `f`. σ-finiteness of `ν` is only used when `q = ∞`; for `q < ∞` see
`TauCeti.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_of_ne_top`. -/
theorem eLpNorm_le_rpow_mul_rpow_mul_eLpNorm [SigmaFinite ν]
    {T : SimpleFunc α X →ₗ[ℂ] (β →ₘ[ν] Y)} {p₀ p₁ p q₀ q₁ q : ℝ≥0∞} (hq₀ : 1 ≤ q₀)
    (hq₁ : 1 ≤ q₁) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹) {M₀ M₁ : ℝ≥0}
    (h₀ : ∀ f, eLpNorm (T f) q₀ ν ≤ M₀ * eLpNorm f p₀ μ)
    (h₁ : ∀ f, eLpNorm (T f) q₁ ν ≤ M₁ * eLpNorm f p₁ μ) (f : SimpleFunc α X) :
    eLpNorm (T f) q ν ≤ ↑(M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm f p μ :=
  eLpNorm_le_of_ne_top_or_sigmaFinite_of_normedSpace hq₀ hq₁ hθ hp hq (Or.inr ‹_›) h₀ h₁ f

open RieszThorin in
/-- **The Riesz–Thorin interpolation theorem** for a finite target exponent, on an arbitrary
measure space `(β, ν)`: under the hypotheses of `TauCeti.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm`,
if the intermediate exponent `q` is finite then `‖T f‖_q ≤ M₀ ^ (1 - θ) M₁ ^ θ ‖f‖_p` for every
simple `f`, without assuming `ν` σ-finite. -/
theorem eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_of_ne_top
    {T : SimpleFunc α X →ₗ[ℂ] (β →ₘ[ν] Y)} {p₀ p₁ p q₀ q₁ q : ℝ≥0∞} (hq₀ : 1 ≤ q₀)
    (hq₁ : 1 ≤ q₁) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹) (hqtop : q ≠ ∞)
    {M₀ M₁ : ℝ≥0} (h₀ : ∀ f, eLpNorm (T f) q₀ ν ≤ M₀ * eLpNorm f p₀ μ)
    (h₁ : ∀ f, eLpNorm (T f) q₁ ν ≤ M₁ * eLpNorm f p₁ μ) (f : SimpleFunc α X) :
    eLpNorm (T f) q ν ≤ ↑(M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm f p μ :=
  eLpNorm_le_of_ne_top_or_sigmaFinite_of_normedSpace hq₀ hq₁ hθ hp hq (Or.inl hqtop) h₀ h₁ f

/-- **Interpolation between the `L¹ → L^∞` and `L² → L²` bounds** for a linear map on simple
functions with values in complex normed spaces. Let `T` satisfy `‖T f‖_∞ ≤ M₀ ‖f‖₁` and
`‖T f‖₂ ≤ M₁ ‖f‖₂` for every simple `f`. For conjugate exponents `p` and `q` with `2 ≤ q ≤ ∞`,
and `θ = 2 / q`,

`‖T f‖_q ≤ M₀ ^ (1 - θ) M₁ ^ θ ‖f‖_p`

for every simple `f`. This is the Riesz–Thorin theorem between the endpoints `(p, q) = (1, ∞)`
and `(2, 2)`, the shape of the Hausdorff–Young inequalities. -/
theorem eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_of_two_le {T : SimpleFunc α X →ₗ[ℂ] (β →ₘ[ν] Y)}
    {M₀ M₁ : ℝ≥0} (h₀ : ∀ f, eLpNorm (T f) ∞ ν ≤ M₀ * eLpNorm f 1 μ)
    (h₁ : ∀ f, eLpNorm (T f) 2 ν ≤ M₁ * eLpNorm f 2 μ) {p q : ℝ≥0∞} [p.HolderConjugate q]
    (hq : 2 ≤ q) (f : SimpleFunc α X) :
    eLpNorm (T f) q ν ≤
      ↑(M₀ ^ (1 - 2 * (q⁻¹).toReal) * M₁ ^ (2 * (q⁻¹).toReal)) * eLpNorm f p μ := by
  rcases hq.eq_or_lt with rfl | hq2
  · -- The endpoint `q = 2` is the `L²` bound.
    obtain rfl : p = 2 := ENNReal.HolderTriple.unique_of_ne_zero 2 p 2 one_ne_zero
    have hθ : 2 * ((2 : ℝ≥0∞)⁻¹).toReal = 1 := by norm_num [ENNReal.toReal_inv]
    rw [hθ, sub_self, NNReal.rpow_zero, NNReal.rpow_one, one_mul]
    exact h₁ f
  rcases eq_or_ne q ∞ with rfl | hqtop
  · -- The endpoint `q = ∞` is the `L¹ → L^∞` bound.
    have : ENNReal.HolderConjugate ∞ 1 := .top_one
    obtain rfl : p = 1 := ENNReal.HolderTriple.unique_of_ne_zero ∞ p 1 one_ne_zero
    simp only [ENNReal.inv_top, ENNReal.toReal_zero, mul_zero, sub_zero, NNReal.rpow_zero,
      NNReal.rpow_one, mul_one]
    exact h₀ f
  -- In between, interpolate with `θ = 2 / q ∈ (0, 1)`.
  set t := (q⁻¹).toReal
  have hq0 : q ≠ 0 := (two_pos.trans hq2).ne'
  have ht : q⁻¹ = ENNReal.ofReal t := (ENNReal.ofReal_toReal (ENNReal.inv_ne_top.2 hq0)).symm
  have ht0 : 0 < t := ENNReal.toReal_pos (ENNReal.inv_ne_zero.2 hqtop) (ENNReal.inv_ne_top.2 hq0)
  have ht2 : t < 2⁻¹ := by
    have := ENNReal.toReal_strict_mono (by simp) (ENNReal.inv_lt_inv.2 hq2)
    simpa [t, ENNReal.toReal_inv] using this
  have hθ : 2 * t ∈ Set.Ioo (0 : ℝ) 1 := ⟨by positivity, by linarith⟩
  have hq' : q⁻¹ = ENNReal.ofReal (1 - 2 * t) * ∞⁻¹ + ENNReal.ofReal (2 * t) * 2⁻¹ := by
    rw [ht, ENNReal.ofReal_mul zero_le_two]
    simp [mul_right_comm _ (ENNReal.ofReal t), ENNReal.mul_inv_cancel]
  have hp' : p⁻¹ = ENNReal.ofReal (1 - 2 * t) * 1⁻¹ + ENNReal.ofReal (2 * t) * 2⁻¹ := by
    have h := inv_conjExponent_eq_of_inv_eq le_top one_le_two (Set.Ioo_subset_Icc_self hθ) hq'
    rwa [(ENNReal.HolderConjugate.top_one).conjExponent_eq,
      ENNReal.HolderConjugate.conjExponent_eq (p := 2) (q := 2),
      ENNReal.HolderConjugate.conjExponent_eq (p := q) (q := p)] at h
  exact eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_of_ne_top le_top one_le_two hθ hp' hq' hqtop h₀ h₁ f

end TauCeti

/-! ### Operators on `L²` bounded from `L¹` to `L^∞` -/

namespace ContinuousLinearMap

open TauCeti

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {μ : Measure α}
  {ν : Measure β}

/-- The restriction of `T` to the simple functions in `L²` extends to a linear map on all simple
functions, as the Riesz–Thorin theorem requires. -/
private theorem exists_linearMap_eq_toLp (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν) :
    ∃ U : SimpleFunc α ℂ →ₗ[ℂ] (β →ₘ[ν] ℂ),
      ∀ (s : SimpleFunc α ℂ) (hs : MemLp s 2 μ), U s = T (hs.toLp s) := by
  let S : Submodule ℂ (SimpleFunc α ℂ) :=
    { carrier := {s | MemLp s 2 μ}
      add_mem' := fun ha hb ↦ ha.add hb
      zero_mem' := MemLp.zero
      smul_mem' := fun c _ hs ↦ hs.const_smul c }
  let T₀ : S →ₗ[ℂ] (β →ₘ[ν] ℂ) :=
    { toFun := fun s ↦ (T (s.property.toLp s) : β →ₘ[ν] ℂ)
      map_add' := fun a b ↦ by
        have h : T ((a + b).property.toLp (↑(a + b) : SimpleFunc α ℂ)) =
            T (a.property.toLp a) + T (b.property.toLp b) := by
          rw [← map_add, ← MemLp.toLp_add]
          exact congrArg T (MemLp.toLp_congr _ _ (by simp))
        exact congrArg (fun u : Lp ℂ 2 ν ↦ (u : β →ₘ[ν] ℂ)) h
      map_smul' := fun c a ↦ by
        have h : T ((c • a).property.toLp (↑(c • a) : SimpleFunc α ℂ)) = c • T (a.property.toLp a)
            := by
          rw [← map_smul, ← MemLp.toLp_const_smul]
          exact congrArg T (MemLp.toLp_congr _ _ (by simp))
        exact congrArg (fun u : Lp ℂ 2 ν ↦ (u : β →ₘ[ν] ℂ)) h }
  obtain ⟨U, hU⟩ := LinearMap.exists_extend T₀
  exact ⟨U, fun s hs ↦ LinearMap.congr_fun hU ⟨s, hs⟩⟩

/-- The interpolated bound on simple functions in `L²`, by the Riesz–Thorin theorem. -/
private theorem eLpNorm_apply_toLp_le (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν) {M₀ M₁ : ℝ≥0}
    (h₀ : ∀ f : Lp ℂ 2 μ, Integrable f μ → eLpNorm (T f) ∞ ν ≤ M₀ * eLpNorm f 1 μ)
    (h₁ : ‖T‖ ≤ M₁) {p q : ℝ≥0∞} [p.HolderConjugate q] (hq : 2 ≤ q) (s : SimpleFunc α ℂ)
    (hs : MemLp s 2 μ) :
    eLpNorm (T (hs.toLp s)) q ν ≤
      ↑(M₀ ^ (1 - 2 * (q⁻¹).toReal) * M₁ ^ (2 * (q⁻¹).toReal)) * eLpNorm s p μ := by
  -- If either endpoint constant vanishes, so does `T` on the simple functions in `L²`.
  have hzero : ∀ {r : ℝ≥0∞}, r ≠ 0 → eLpNorm (T (hs.toLp s)) r ν = 0 →
      eLpNorm (T (hs.toLp s)) q ν ≤
        ↑(M₀ ^ (1 - 2 * (q⁻¹).toReal) * M₁ ^ (2 * (q⁻¹).toReal)) * eLpNorm s p μ :=
    fun hr h ↦ by
      rw [eLpNorm_congr_ae ((eLpNorm_eq_zero_iff hr).1 h)]
      simp
  rcases eq_or_ne M₀ 0 with rfl | hM₀
  · exact hzero ENNReal.top_ne_zero (nonpos_iff_eq_zero.1
      ((h₀ _ (SimpleFunc.integrable_toLp two_ne_zero ENNReal.ofNat_ne_top hs)).trans_eq
        (by simp)))
  rcases eq_or_ne M₁ 0 with rfl | hM₁
  · exact hzero two_ne_zero (nonpos_iff_eq_zero.1
      ((eLpNorm_apply_le_of_norm_le T h₁ _).trans_eq (by simp)))
  obtain ⟨U, hU⟩ := exists_linearMap_eq_toLp (μ := μ) T
  -- A simple function outside `L²` has infinite `L¹` and `L²` norms, so the endpoint bounds hold
  -- trivially there.
  have key := eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_of_two_le (T := U) (μ := μ) (p := p) (q := q)
    (M₀ := M₀) (M₁ := M₁) (fun g ↦ ?_) (fun g ↦ ?_) hq s
  · rwa [hU s hs] at key
  · by_cases hg : MemLp g 2 μ
    · rw [hU g hg]
      exact (h₀ _ (SimpleFunc.integrable_toLp two_ne_zero ENNReal.ofNat_ne_top hg)).trans_eq
        (by rw [eLpNorm_congr_ae hg.coeFn_toLp])
    · rw [SimpleFunc.eLpNorm_eq_top_of_not_memLp one_ne_zero ENNReal.one_ne_top hg,
        ENNReal.mul_top (by exact_mod_cast hM₀)]
      exact le_top
  · by_cases hg : MemLp g 2 μ
    · rw [hU g hg]
      exact (eLpNorm_apply_le_of_norm_le T h₁ _).trans_eq (by rw [eLpNorm_congr_ae hg.coeFn_toLp])
    · rw [SimpleFunc.eLpNorm_eq_top_of_not_memLp two_ne_zero ENNReal.ofNat_ne_top hg,
        ENNReal.mul_top (by exact_mod_cast hM₁)]
      exact le_top

/-- **Interpolation between the `L¹ → L^∞` and `L² → L²` bounds.** Let `T` be a bounded operator
on `L²` with `‖T‖ ≤ M₁`, such that `‖T f‖_∞ ≤ M₀ ‖f‖₁` for every integrable `f ∈ L²`. For
conjugate exponents `p` and `q` with `2 ≤ q ≤ ∞`, and `θ = 2 / q`,

`‖T f‖_q ≤ M₀ ^ (1 - θ) M₁ ^ θ ‖f‖_p`

for every `f ∈ L²`; the bound is informative for `f ∈ Lᵖ`. This is the Riesz–Thorin theorem
between the endpoints `(p, q) = (1, ∞)` and `(2, 2)`. It turns the dispersive estimate of a
unitary group into its `Lᵖ → L^q` decay estimates. -/
theorem eLpNorm_apply_le_rpow_mul_rpow_mul_eLpNorm (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν)
    {M₀ M₁ : ℝ≥0}
    (h₀ : ∀ f : Lp ℂ 2 μ, Integrable f μ → eLpNorm (T f) ∞ ν ≤ M₀ * eLpNorm f 1 μ)
    (h₁ : ‖T‖ ≤ M₁) {p q : ℝ≥0∞} [p.HolderConjugate q] (hq : 2 ≤ q) (f : Lp ℂ 2 μ) :
    eLpNorm (T f) q ν ≤
      ↑(M₀ ^ (1 - 2 * (q⁻¹).toReal) * M₁ ^ (2 * (q⁻¹).toReal)) * eLpNorm f p μ :=
  -- The bound on simple functions extends to `L²`.
  T.continuous.eLpNorm_apply_le_of_forall_simpleFunc ENNReal.ofNat_ne_top
    (eLpNorm_apply_toLp_le T h₀ h₁ hq) f

end ContinuousLinearMap

/-! ### The Riesz–Thorin operator between Bochner spaces -/

namespace ContinuousLinearMap

open TauCeti Filter
open scoped Topology

variable {α β X Y : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {μ : Measure α}
  {ν : Measure β} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y]
  [NormedSpace ℂ Y] {p₀ p₁ p q₀ q₁ q : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] [Fact (1 ≤ p)]
  [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)]
  (T₀ : Lp X p₀ μ →L[ℂ] Lp Y q₀ ν) (T₁ : Lp X p₁ μ →L[ℂ] Lp Y q₁ ν)
  (h : ∀ (f₀ : Lp X p₀ μ) (f₁ : Lp X p₁ μ), ⇑f₀ =ᵐ[μ] ⇑f₁ → ⇑(T₀ f₀) =ᵐ[ν] ⇑(T₁ f₁))
  {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
  (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
  (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
  (hν : q ≠ ∞ ∨ SigmaFinite ν)

include h in
/-- The sum `T₀ f₀ + T₁ f₁` depends only on the sum `f₀ + f₁`. -/
private theorem coeFn_add_ae_eq_of_ae_eq_add {f₀ g₀ : Lp X p₀ μ} {f₁ g₁ : Lp X p₁ μ}
    (hfg : ⇑f₀ + ⇑f₁ =ᵐ[μ] ⇑g₀ + ⇑g₁) :
    ⇑(T₀ f₀) + ⇑(T₁ f₁) =ᵐ[ν] ⇑(T₀ g₀) + ⇑(T₁ g₁) := by
  -- `f₀ - g₀ = g₁ - f₁` lies in both source spaces.
  have hd := h (f₀ - g₀) (g₁ - f₁) (by
    filter_upwards [Lp.coeFn_sub f₀ g₀, Lp.coeFn_sub g₁ f₁, hfg] with x h₀ h₁ hx
    rw [h₀, h₁, Pi.sub_apply, Pi.sub_apply]
    exact sub_eq_sub_iff_add_eq_add.2 (hx.trans (add_comm _ _)))
  rw [map_sub, map_sub] at hd
  filter_upwards [hd, Lp.coeFn_sub (T₀ f₀) (T₀ g₀), Lp.coeFn_sub (T₁ g₁) (T₁ f₁)] with x hx h₀ h₁
  rw [h₀, h₁, Pi.sub_apply, Pi.sub_apply] at hx
  exact (sub_eq_sub_iff_add_eq_add.1 hx).trans (add_comm _ _)

omit [NormedSpace ℂ X] [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] [Fact (1 ≤ p)] in
include hθ hp in
/-- Every `f ∈ Lᵖ` is a sum `f₀ + f₁` with `fⱼ ∈ L^{pⱼ}` and `‖fⱼ‖_{pⱼ} ≤ ‖f‖_p`. -/
private theorem exists_ae_eq_add (f : Lp X p μ) :
    ∃ (f₀ : Lp X p₀ μ) (f₁ : Lp X p₁ μ), ⇑f =ᵐ[μ] ⇑f₀ + ⇑f₁ ∧
      eLpNorm f₀ p₀ μ ≤ eLpNorm f p μ ∧ eLpNorm f₁ p₁ μ ≤ eLpNorm f p μ := by
  rcases Set.mem_uIcc.1 (mem_uIcc_of_inv_eq (Set.Ioo_subset_Icc_self hθ) hp) with
    ⟨h₀, h₁⟩ | ⟨h₁, h₀⟩
  · obtain ⟨g, k, hg, hgf, hk, hkf, hgk⟩ := (Lp.memLp f).exists_add_ae_eq_of_le_of_le h₀ h₁
    refine ⟨hg.toLp g, hk.toLp k, ?_, by rwa [eLpNorm_congr_ae hg.coeFn_toLp],
      by rwa [eLpNorm_congr_ae hk.coeFn_toLp]⟩
    filter_upwards [hg.coeFn_toLp, hk.coeFn_toLp, hgk] with x hgx hkx hx
    rw [Pi.add_apply, hgx, hkx, ← hx, Pi.add_apply]
  · obtain ⟨g, k, hg, hgf, hk, hkf, hgk⟩ := (Lp.memLp f).exists_add_ae_eq_of_le_of_le h₁ h₀
    refine ⟨hk.toLp k, hg.toLp g, ?_, by rwa [eLpNorm_congr_ae hk.coeFn_toLp],
      by rwa [eLpNorm_congr_ae hg.coeFn_toLp]⟩
    filter_upwards [hg.coeFn_toLp, hk.coeFn_toLp, hgk] with x hgx hkx hx
    rw [Pi.add_apply, hgx, hkx, ← hx, Pi.add_apply, add_comm]

include h hθ hp hq hν in
/-- The Riesz–Thorin bound for `T₀` on the simple functions in `Lᵖ`, `p < ∞`: these lie in every
`Lʳ`. -/
private theorem eLpNorm_apply_simpleFunc_toLp_le (hp_top : p ≠ ∞) {M₀ M₁ : ℝ≥0}
    (h₀ : ∀ f, eLpNorm (T₀ f) q₀ ν ≤ M₀ * eLpNorm f p₀ μ)
    (h₁ : ∀ f, eLpNorm (T₁ f) q₁ ν ≤ M₁ * eLpNorm f p₁ μ) (g : SimpleFunc α X)
    (hg : MemLp g p μ) (hg₀ : MemLp g p₀ μ) :
    eLpNorm (T₀ (hg₀.toLp g)) q ν ≤ ↑(M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm g p μ := by
  -- Restricted to the support `s` of `g`, which has finite measure, simple functions lie in both
  -- source spaces.
  set s := Function.support g
  have hs : MeasurableSet s := g.measurableSet_support
  have hμs : μ s < ∞ := g.measure_support_lt_top_of_memLp hg
    (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp_top
  have hr (φ : SimpleFunc α X) (r : ℝ≥0∞) : MemLp (φ.restrict s) r μ := by
    have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hμs.ne
    rw [SimpleFunc.coe_restrict _ hs, memLp_indicator_iff_restrict hs.nullMeasurableSet]
    exact φ.memLp_of_isFiniteMeasure r _
  have hle (φ : SimpleFunc α X) (r : ℝ≥0∞) : eLpNorm (φ.restrict s) r μ ≤ eLpNorm φ r μ := by
    rw [SimpleFunc.coe_restrict _ hs]
    exact eLpNorm_indicator_le _ hs.nullMeasurableSet
  -- The operator `φ ↦ T₀ (φ|_s)` on all simple functions has the endpoint bounds of `T₀` and `T₁`.
  let U : SimpleFunc α X →ₗ[ℂ] (β →ₘ[ν] Y) :=
    { toFun φ := (T₀ ((hr φ p₀).toLp _) : β →ₘ[ν] Y)
      map_add' φ ψ := by
        have : (hr (φ + ψ) p₀).toLp _ = (hr φ p₀).toLp _ + (hr ψ p₀).toLp _ := by
          rw [← MemLp.toLp_add]
          exact MemLp.toLp_congr _ _
            (.of_forall fun x ↦ by
              by_cases hx : x ∈ s <;> simp [SimpleFunc.restrict_apply _ hs, hx])
        rw [this, map_add]
        exact AddSubgroup.coe_add _ _ _
      map_smul' a φ := by
        have : (hr (a • φ) p₀).toLp _ = a • (hr φ p₀).toLp _ := by
          rw [← MemLp.toLp_const_smul]
          exact MemLp.toLp_congr _ _
            (.of_forall fun x ↦ by
              by_cases hx : x ∈ s <;> simp [SimpleFunc.restrict_apply _ hs, hx])
        rw [this, map_smul]
        -- The scalar action on `Lp` is the one of almost everywhere classes on the subgroup.
        rfl }
  have hU₀ (φ : SimpleFunc α X) : eLpNorm (U φ) q₀ ν ≤ M₀ * eLpNorm φ p₀ μ :=
    (h₀ _).trans (by rw [eLpNorm_congr_ae (hr φ p₀).coeFn_toLp]; gcongr; exact hle φ p₀)
  have hU₁ (φ : SimpleFunc α X) : eLpNorm (U φ) q₁ ν ≤ M₁ * eLpNorm φ p₁ μ := by
    refine (eLpNorm_congr_ae (h _ ((hr φ p₁).toLp _)
      ((hr φ p₀).coeFn_toLp.trans (hr φ p₁).coeFn_toLp.symm))).trans_le ((h₁ _).trans ?_)
    rw [eLpNorm_congr_ae (hr φ p₁).coeFn_toLp]
    gcongr
    exact hle φ p₁
  have hUg : U g = (T₀ (hg₀.toLp g) : β →ₘ[ν] Y) := by
    have : (hr g p₀).toLp (g.restrict s) = hg₀.toLp g :=
      MemLp.toLp_congr _ _ (.of_forall fun x ↦ by
        rw [SimpleFunc.coe_restrict _ hs, Set.indicator_support])
    simp only [U, LinearMap.coe_mk, AddHom.coe_mk, this]
  have key := RieszThorin.eLpNorm_le_of_ne_top_or_sigmaFinite_of_normedSpace (T := U) Fact.out
    Fact.out hθ hp hq hν hU₀ hU₁ g
  rwa [hUg] at key

include h hθ hp hq in
/-- The Riesz–Thorin bound on the sum space for `p = ∞`, where `p₀ = p₁ = ∞`: both operators act
on `L^∞`, and the `L^q` norm of a common output is at most the geometric mean of its endpoint
norms. -/
private theorem eLpNorm_add_le_of_eq_top (hp_top : p = ∞) {M₀ M₁ : ℝ≥0}
    (h₀ : ∀ f, eLpNorm (T₀ f) q₀ ν ≤ M₀ * eLpNorm f p₀ μ)
    (h₁ : ∀ f, eLpNorm (T₁ f) q₁ ν ≤ M₁ * eLpNorm f p₁ μ) {f : Lp X p μ} {f₀ : Lp X p₀ μ}
    {f₁ : Lp X p₁ μ} (hf : ⇑f =ᵐ[μ] ⇑f₀ + ⇑f₁) :
    eLpNorm (⇑(T₀ f₀) + ⇑(T₁ f₁)) q ν ≤ ↑(M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm f p μ := by
  obtain ⟨rfl, rfl⟩ := (eq_top_iff_of_inv_eq hθ hp).1 hp_top
  subst hp_top
  have hθ₀ : 0 ≤ 1 - θ := by linarith [hθ.2]
  -- Both operators send `F = f₀ + f₁` to `T₀ f₀ + T₁ f₁`.
  have hT : ⇑(T₀ f₀) + ⇑(T₁ f₁) =ᵐ[ν] ⇑(T₀ (f₀ + f₁)) := by
    refine (coeFn_add_ae_eq_of_ae_eq_add T₀ T₁ h (g₀ := f₀ + f₁) (g₁ := 0) ?_).trans ?_
    · filter_upwards [Lp.coeFn_add f₀ f₁, Lp.coeFn_zero X ∞ μ] with x h₀ h₁
      rw [Pi.add_apply, Pi.add_apply, h₀, h₁, Pi.add_apply, Pi.zero_apply, add_zero]
    · filter_upwards [Lp.coeFn_zero Y q₁ ν] with x hx
      rw [Pi.add_apply, map_zero, hx, Pi.zero_apply, add_zero]
  have hF : eLpNorm (f₀ + f₁ : Lp X ∞ μ) ∞ μ = eLpNorm f ∞ μ :=
    eLpNorm_congr_ae ((Lp.coeFn_add f₀ f₁).trans hf.symm)
  rw [eLpNorm_congr_ae hT]
  calc eLpNorm (T₀ (f₀ + f₁)) q ν
      ≤ eLpNorm (T₀ (f₀ + f₁)) q₀ ν ^ (1 - θ) * eLpNorm (T₁ (f₀ + f₁)) q₁ ν ^ θ := by
        rw [← eLpNorm_congr_ae (h _ _ .rfl)]
        exact eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow (Set.Ioo_subset_Icc_self hθ) hq
    _ ≤ (M₀ * eLpNorm f ∞ μ) ^ (1 - θ) * (M₁ * eLpNorm f ∞ μ) ^ θ := by
        rw [← hF]
        exact mul_le_mul' (ENNReal.rpow_le_rpow (h₀ _) hθ₀) (ENNReal.rpow_le_rpow (h₁ _) hθ.1.le)
    _ = ↑(M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm f ∞ μ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hθ₀, ENNReal.mul_rpow_of_nonneg _ _ hθ.1.le,
          mul_mul_mul_comm, ← ENNReal.rpow_add_of_nonneg _ _ hθ₀ hθ.1.le, sub_add_cancel,
          ENNReal.rpow_one, ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ hθ₀,
          ENNReal.coe_rpow_of_nonneg _ hθ.1.le]

include h in
/-- If `g = (f₀ + f₁) + (a + b)`, then `T₀ g = (T₀ f₀ + T₁ f₁) + (T₀ a + T₁ b)`. -/
private theorem coeFn_apply_ae_eq_add_add {g f₀ a : Lp X p₀ μ} {f₁ b : Lp X p₁ μ}
    (hg : ⇑g =ᵐ[μ] (⇑f₀ + ⇑f₁) + (⇑a + ⇑b)) :
    ⇑(T₀ g) =ᵐ[ν] (⇑(T₀ f₀) + ⇑(T₁ f₁)) + (⇑(T₀ a) + ⇑(T₁ b)) := by
  have key := coeFn_add_ae_eq_of_ae_eq_add T₀ T₁ h (f₀ := g) (f₁ := 0) (g₀ := f₀ + a)
    (g₁ := f₁ + b) (by
      filter_upwards [hg, Lp.coeFn_zero X p₁ μ, Lp.coeFn_add f₀ a, Lp.coeFn_add f₁ b] with
        x hx h₀ h₁ h₂
      rw [Pi.add_apply, Pi.add_apply, hx, h₀, h₁, h₂]
      simp only [Pi.add_apply, Pi.zero_apply]
      abel)
  filter_upwards [key, Lp.coeFn_zero Y q₁ ν, Lp.coeFn_add (T₀ f₀) (T₀ a),
    Lp.coeFn_add (T₁ f₁) (T₁ b)] with x hx h₀ h₁ h₂
  rw [map_zero, map_add, map_add] at hx
  rw [Pi.add_apply, h₀, Pi.zero_apply, add_zero, Pi.add_apply, h₁, h₂] at hx
  simp only [Pi.add_apply] at hx ⊢
  rw [hx]
  abel

include h hθ hp hq hν in
/-- The Riesz–Thorin bound on the sum space for `p < ∞`. Simple `gₙ → f` in `Lᵖ` satisfy the bound
for `T₀`. Splitting `gₙ - f` between `L^{p₀}` and `L^{p₁}` shows that `T₀ gₙ → T₀ f₀ + T₁ f₁` in
measure, so almost everywhere along a subsequence, and Fatou's lemma passes the bound to the
limit. -/
private theorem eLpNorm_add_le_of_ne_top (hp_top : p ≠ ∞) {M₀ M₁ : ℝ≥0}
    (h₀ : ∀ f, eLpNorm (T₀ f) q₀ ν ≤ M₀ * eLpNorm f p₀ μ)
    (h₁ : ∀ f, eLpNorm (T₁ f) q₁ ν ≤ M₁ * eLpNorm f p₁ μ) {f : Lp X p μ} {f₀ : Lp X p₀ μ}
    {f₁ : Lp X p₁ μ} (hf : ⇑f =ᵐ[μ] ⇑f₀ + ⇑f₁) :
    eLpNorm (⇑(T₀ f₀) + ⇑(T₁ f₁)) q ν ≤ ↑(M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm f p μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  obtain ⟨g, hgp, hgf, hgn⟩ := (Lp.memLp f).exists_simpleFunc_tendsto_eLpNorm_sub_and_eLpNorm hp_top
  have hg₀ (n : ℕ) : MemLp (g n) p₀ μ := SimpleFunc.memLp_of_finite_measure_preimage p₀
    (SimpleFunc.measure_preimage_lt_top_of_memLp hp0 hp_top _ (hgp n))
  -- Split the errors `gₙ - f = aₙ + bₙ` with `‖aₙ‖_{p₀}, ‖bₙ‖_{p₁} ≤ ‖gₙ - f‖_p`.
  choose a b hab ha hb using fun n ↦ exists_ae_eq_add hθ hp ((hgp n).toLp (g n) - f)
  have he (n : ℕ) : eLpNorm ((hgp n).toLp (g n) - f) p μ = eLpNorm (⇑(g n) - ⇑f) p μ :=
    eLpNorm_congr_ae ((Lp.coeFn_sub _ _).trans ((hgp n).coeFn_toLp.sub .rfl))
  have hT (n : ℕ) : ⇑(T₀ ((hg₀ n).toLp (g n))) =ᵐ[ν]
      (⇑(T₀ f₀) + ⇑(T₁ f₁)) + (⇑(T₀ (a n)) + ⇑(T₁ (b n))) := by
    refine coeFn_apply_ae_eq_add_add T₀ T₁ h ?_
    filter_upwards [(hg₀ n).coeFn_toLp, (hgp n).coeFn_toLp, hab n,
      Lp.coeFn_sub ((hgp n).toLp (g n)) f, hf] with x h₁ h₂ h₃ h₄ h₅
    rw [h₄, Pi.sub_apply, h₂, h₅] at h₃
    simp only [Pi.add_apply] at h₃ ⊢
    rw [h₁, ← h₃]
    abel
  -- The corrections `T₀ aₙ + T₁ bₙ` tend to zero in measure.
  have hlim (M : ℝ≥0) {r s : ℝ≥0∞} {u : ℕ → α → X} {v : ℕ → β → Y}
      (huv : ∀ n, eLpNorm (v n) s ν ≤ M * eLpNorm (u n) r μ)
      (hu : ∀ n, eLpNorm (u n) r μ ≤ eLpNorm (⇑(g n) - ⇑f) p μ) :
      Tendsto (fun n ↦ eLpNorm (v n - 0) s ν) atTop (𝓝 0) := by
    simp_rw [sub_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ENNReal.Tendsto.const_mul (a := (M : ℝ≥0∞)) hgf (Or.inr ENNReal.coe_ne_top))
      (fun _ ↦ zero_le) fun n ↦ (huv n).trans ?_
    gcongr
    exact hu n
  have hmeas := (tendstoInMeasure_of_tendsto_eLpNorm (zero_lt_one.trans_le Fact.out).ne'
    (hlim M₀ (fun n ↦ h₀ (a n)) fun n ↦ (ha n).trans_eq (he n))).add
    (tendstoInMeasure_of_tendsto_eLpNorm (zero_lt_one.trans_le Fact.out).ne'
    (hlim M₁ (fun n ↦ h₁ (b n)) fun n ↦ (hb n).trans_eq (he n)))
  obtain ⟨ns, hns, hae⟩ := hmeas.exists_seq_tendsto_ae
  -- Along the subsequence, `T₀ gₙ → T₀ f₀ + T₁ f₁` almost everywhere; apply Fatou's lemma.
  have hae' : ∀ᵐ x ∂ν, Tendsto (fun k ↦ T₀ ((hg₀ (ns k)).toLp (g (ns k))) x) atTop
      (𝓝 ((⇑(T₀ f₀) + ⇑(T₁ f₁)) x)) := by
    filter_upwards [hae, ae_all_iff.2 fun k ↦ hT (ns k)] with x hx hTx
    simpa [hTx] using tendsto_const_nhds.add hx
  calc eLpNorm (⇑(T₀ f₀) + ⇑(T₁ f₁)) q ν
      ≤ atTop.liminf fun k ↦ eLpNorm (T₀ ((hg₀ (ns k)).toLp (g (ns k)))) q ν :=
        Lp.eLpNorm_lim_le_liminf_eLpNorm (fun _ ↦ Lp.aestronglyMeasurable _) _
          ((Lp.aestronglyMeasurable _).add (Lp.aestronglyMeasurable _)) hae'
    _ ≤ atTop.liminf fun k ↦ ↑(M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm (g (ns k)) p μ :=
        liminf_le_liminf (.of_forall fun k ↦
          eLpNorm_apply_simpleFunc_toLp_le T₀ T₁ h hθ hp hq hν hp_top h₀ h₁ _ (hgp _) (hg₀ _))
    _ = ↑(M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm f p μ :=
        (ENNReal.Tendsto.const_mul ((hgn p).comp hns.tendsto_atTop)
          (Or.inr ENNReal.coe_ne_top)).liminf_eq


include h hθ hp hq hν in
/-- **The Riesz–Thorin theorem for Bochner spaces**, on the sum `L^{p₀} + L^{p₁}`. Let
`T₀ : L^{p₀}(μ; X) → L^{q₀}(ν; Y)` and `T₁ : L^{p₁}(μ; X) → L^{q₁}(ν; Y)` agree on functions that
agree almost everywhere, with `‖T₀ f‖_{q₀} ≤ M₀ ‖f‖_{p₀}` and `‖T₁ f‖_{q₁} ≤ M₁ ‖f‖_{p₁}`. If
`f ∈ Lᵖ` is almost everywhere `f₀ + f₁` with `fⱼ ∈ L^{pⱼ}`, then

`‖T₀ f₀ + T₁ f₁‖_q ≤ M₀ ^ (1 - θ) M₁ ^ θ ‖f‖_p`.

The measure `ν` is assumed σ-finite only when `q = ∞`. -/
theorem eLpNorm_add_le_rpow_mul_rpow_mul_eLpNorm {M₀ M₁ : ℝ≥0}
    (h₀ : ∀ f, eLpNorm (T₀ f) q₀ ν ≤ M₀ * eLpNorm f p₀ μ)
    (h₁ : ∀ f, eLpNorm (T₁ f) q₁ ν ≤ M₁ * eLpNorm f p₁ μ) {f : Lp X p μ} {f₀ : Lp X p₀ μ}
    {f₁ : Lp X p₁ μ} (hf : ⇑f =ᵐ[μ] ⇑f₀ + ⇑f₁) :
    eLpNorm (⇑(T₀ f₀) + ⇑(T₁ f₁)) q ν ≤ ↑(M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm f p μ := by
  rcases eq_or_ne p ∞ with hp_top | hp_top
  · exact eLpNorm_add_le_of_eq_top T₀ T₁ h hθ hp hq hp_top h₀ h₁ hf
  · exact eLpNorm_add_le_of_ne_top T₀ T₁ h hθ hp hq hν hp_top h₀ h₁ hf

include h hθ hp hq hν in
private theorem memLp_add {f : Lp X p μ} {f₀ : Lp X p₀ μ} {f₁ : Lp X p₁ μ}
    (hf : ⇑f =ᵐ[μ] ⇑f₀ + ⇑f₁) : MemLp (⇑(T₀ f₀) + ⇑(T₁ f₁)) q ν :=
  memLp_iff.2 ((eLpNorm_add_le_rpow_mul_rpow_mul_eLpNorm T₀ T₁ h hθ hp hq hν
    (eLpNorm_apply_le_of_norm_le T₀ (coe_nnNorm T₀).ge)
    (eLpNorm_apply_le_of_norm_le T₁ (coe_nnNorm T₁).ge) hf).trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top (Lp.eLpNorm_lt_top f)))

/-- `T₀ f₀ + T₁ f₁` in `L^q` for the decomposition `f = f₀ + f₁` chosen by `exists_ae_eq_add`. -/
private noncomputable def rieszThorinFun (f : Lp X p μ) : Lp Y q ν :=
  (memLp_add T₀ T₁ h hθ hp hq hν (exists_ae_eq_add hθ hp f).choose_spec.choose_spec.1).toLp _

private theorem coeFn_rieszThorinFun {f : Lp X p μ} {f₀ : Lp X p₀ μ} {f₁ : Lp X p₁ μ}
    (hf : ⇑f =ᵐ[μ] ⇑f₀ + ⇑f₁) :
    ⇑(rieszThorinFun T₀ T₁ h hθ hp hq hν f) =ᵐ[ν] ⇑(T₀ f₀) + ⇑(T₁ f₁) :=
  (MemLp.coeFn_toLp _).trans (coeFn_add_ae_eq_of_ae_eq_add T₀ T₁ h
    ((exists_ae_eq_add hθ hp f).choose_spec.choose_spec.1.symm.trans hf))

private theorem rieszThorinFun_add (f g : Lp X p μ) :
    rieszThorinFun T₀ T₁ h hθ hp hq hν (f + g) =
      rieszThorinFun T₀ T₁ h hθ hp hq hν f + rieszThorinFun T₀ T₁ h hθ hp hq hν g := by
  obtain ⟨f₀, f₁, hf, -⟩ := exists_ae_eq_add hθ hp f
  obtain ⟨g₀, g₁, hg, -⟩ := exists_ae_eq_add hθ hp g
  have hfg : ⇑(f + g) =ᵐ[μ] ⇑(f₀ + g₀) + ⇑(f₁ + g₁) := by
    filter_upwards [Lp.coeFn_add f g, Lp.coeFn_add f₀ g₀, Lp.coeFn_add f₁ g₁, hf, hg] with
      x h₁ h₂ h₃ h₄ h₅
    simp only [h₁, h₂, h₃, Pi.add_apply] at h₄ h₅ ⊢
    rw [h₄, h₅]
    abel
  refine Lp.ext ?_
  filter_upwards [coeFn_rieszThorinFun T₀ T₁ h hθ hp hq hν hfg,
    Lp.coeFn_add (rieszThorinFun T₀ T₁ h hθ hp hq hν f) (rieszThorinFun T₀ T₁ h hθ hp hq hν g),
    coeFn_rieszThorinFun T₀ T₁ h hθ hp hq hν hf, coeFn_rieszThorinFun T₀ T₁ h hθ hp hq hν hg,
    Lp.coeFn_add (T₀ f₀) (T₀ g₀), Lp.coeFn_add (T₁ f₁) (T₁ g₁)] with x h₁ h₂ h₃ h₄ h₅ h₆
  rw [map_add, map_add] at h₁
  simp only [h₁, h₂, h₃, h₄, h₅, h₆, Pi.add_apply]
  abel

private theorem rieszThorinFun_smul (a : ℂ) (f : Lp X p μ) :
    rieszThorinFun T₀ T₁ h hθ hp hq hν (a • f) = a • rieszThorinFun T₀ T₁ h hθ hp hq hν f := by
  obtain ⟨f₀, f₁, hf, -⟩ := exists_ae_eq_add hθ hp f
  have haf : ⇑(a • f) =ᵐ[μ] ⇑(a • f₀) + ⇑(a • f₁) := by
    filter_upwards [Lp.coeFn_smul a f, Lp.coeFn_smul a f₀, Lp.coeFn_smul a f₁, hf] with
      x h₁ h₂ h₃ h₄
    simp only [h₁, h₂, h₃, Pi.smul_apply, Pi.add_apply] at h₄ ⊢
    rw [h₄, smul_add]
  refine Lp.ext ?_
  filter_upwards [coeFn_rieszThorinFun T₀ T₁ h hθ hp hq hν haf,
    Lp.coeFn_smul a (rieszThorinFun T₀ T₁ h hθ hp hq hν f),
    coeFn_rieszThorinFun T₀ T₁ h hθ hp hq hν hf, Lp.coeFn_smul a (T₀ f₀),
    Lp.coeFn_smul a (T₁ f₁)] with x h₁ h₂ h₃ h₄ h₅
  rw [map_smul, map_smul] at h₁
  simp only [h₁, h₂, h₃, h₄, h₅, Pi.add_apply, Pi.smul_apply, smul_add]

private theorem norm_rieszThorinFun_le {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (h₀ : ∀ f, ‖T₀ f‖ ≤ M₀ * ‖f‖) (h₁ : ∀ f, ‖T₁ f‖ ≤ M₁ * ‖f‖) (f : Lp X p μ) :
    ‖rieszThorinFun T₀ T₁ h hθ hp hq hν f‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ * ‖f‖ := by
  obtain ⟨f₀, f₁, hf, -⟩ := exists_ae_eq_add hθ hp f
  lift M₀ to ℝ≥0 using hM₀
  lift M₁ to ℝ≥0 using hM₁
  have key := eLpNorm_add_le_rpow_mul_rpow_mul_eLpNorm T₀ T₁ h hθ hp hq hν
    (eLpNorm_apply_le_of_norm_le T₀ (T₀.opNorm_le_bound M₀.property h₀))
    (eLpNorm_apply_le_of_norm_le T₁ (T₁.opNorm_le_bound M₁.property h₁)) hf
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (coeFn_rieszThorinFun T₀ T₁ h hθ hp hq hν hf)]
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.eLpNorm_ne_top f))
    key).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_rpow]

variable [Fact (1 ≤ q)]

/-- **The Riesz–Thorin operator.** Let `T₀ : L^{p₀}(μ; X) → L^{q₀}(ν; Y)` and
`T₁ : L^{p₁}(μ; X) → L^{q₁}(ν; Y)` be bounded operators between Bochner spaces with complex normed
fibres that agree almost everywhere on functions agreeing almost everywhere, and let `0 < θ < 1`,
`1 / p = (1 - θ) / p₀ + θ / p₁` and `1 / q = (1 - θ) / q₀ + θ / q₁`, with `ν` σ-finite if `q = ∞`.
This is the bounded operator `Lᵖ → L^q` that sends `f = f₀ + f₁`, `fⱼ ∈ L^{pⱼ}`, to
`T₀ f₀ + T₁ f₁` (`ContinuousLinearMap.coeFn_rieszThorin_of_ae_eq_add`). Its norm is at most
`‖T₀‖ ^ (1 - θ) ‖T₁‖ ^ θ` (`ContinuousLinearMap.opNorm_rieszThorin_le`). -/
noncomputable def rieszThorin : Lp X p μ →L[ℂ] Lp Y q ν :=
  LinearMap.mkContinuous
    { toFun := rieszThorinFun T₀ T₁ h hθ hp hq hν
      map_add' := rieszThorinFun_add T₀ T₁ h hθ hp hq hν
      map_smul' := rieszThorinFun_smul T₀ T₁ h hθ hp hq hν }
    (‖T₀‖ ^ (1 - θ) * ‖T₁‖ ^ θ)
    (norm_rieszThorinFun_le T₀ T₁ h hθ hp hq hν (norm_nonneg _) (norm_nonneg _) T₀.le_opNorm
      T₁.le_opNorm)

private theorem rieszThorin_apply (f : Lp X p μ) :
    rieszThorin T₀ T₁ h hθ hp hq hν f = rieszThorinFun T₀ T₁ h hθ hp hq hν f :=
  (rfl)

/-- **The Riesz–Thorin operator is the restriction of `T₀ + T₁`.** If `f ∈ Lᵖ` agrees almost
everywhere with `f₀ + f₁` for `f₀ ∈ L^{p₀}` and `f₁ ∈ L^{p₁}`, then `T f = T₀ f₀ + T₁ f₁` almost
everywhere. -/
theorem coeFn_rieszThorin_of_ae_eq_add {f : Lp X p μ} {f₀ : Lp X p₀ μ} {f₁ : Lp X p₁ μ}
    (hf : ⇑f =ᵐ[μ] ⇑f₀ + ⇑f₁) :
    ⇑(rieszThorin T₀ T₁ h hθ hp hq hν f) =ᵐ[ν] ⇑(T₀ f₀) + ⇑(T₁ f₁) := by
  rw [rieszThorin_apply]
  exact coeFn_rieszThorinFun T₀ T₁ h hθ hp hq hν hf

/-- The Riesz–Thorin operator agrees with `T₀` on `Lᵖ ∩ L^{p₀}`. -/
theorem coeFn_rieszThorin_of_ae_eq_fst {f : Lp X p μ} {f₀ : Lp X p₀ μ} (hf : ⇑f =ᵐ[μ] ⇑f₀) :
    ⇑(rieszThorin T₀ T₁ h hθ hp hq hν f) =ᵐ[ν] ⇑(T₀ f₀) := by
  have hf' : ⇑f =ᵐ[μ] ⇑f₀ + ⇑(0 : Lp X p₁ μ) := by
    filter_upwards [hf, Lp.coeFn_zero X p₁ μ] with x hx h0
    rw [Pi.add_apply, hx, h0, Pi.zero_apply, add_zero]
  filter_upwards [coeFn_rieszThorin_of_ae_eq_add T₀ T₁ h hθ hp hq hν hf',
    Lp.coeFn_zero Y q₁ ν] with x hx h0
  rw [hx, Pi.add_apply, map_zero, h0, Pi.zero_apply, add_zero]

/-- The Riesz–Thorin operator agrees with `T₁` on `Lᵖ ∩ L^{p₁}`. -/
theorem coeFn_rieszThorin_of_ae_eq_snd {f : Lp X p μ} {f₁ : Lp X p₁ μ} (hf : ⇑f =ᵐ[μ] ⇑f₁) :
    ⇑(rieszThorin T₀ T₁ h hθ hp hq hν f) =ᵐ[ν] ⇑(T₁ f₁) := by
  have hf' : ⇑f =ᵐ[μ] ⇑(0 : Lp X p₀ μ) + ⇑f₁ := by
    filter_upwards [hf, Lp.coeFn_zero X p₀ μ] with x hx h0
    rw [Pi.add_apply, hx, h0, Pi.zero_apply, zero_add]
  filter_upwards [coeFn_rieszThorin_of_ae_eq_add T₀ T₁ h hθ hp hq hν hf',
    Lp.coeFn_zero Y q₀ ν] with x hx h0
  rw [hx, Pi.add_apply, map_zero, h0, Pi.zero_apply, zero_add]

/-- **The Riesz–Thorin theorem.** If `‖T₀ f‖_{q₀} ≤ M₀ ‖f‖_{p₀}` and `‖T₁ f‖_{q₁} ≤ M₁ ‖f‖_{p₁}`,
then `‖T f‖_q ≤ M₀ ^ (1 - θ) M₁ ^ θ ‖f‖_p` on `Lᵖ`. -/
theorem norm_rieszThorin_apply_le {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (h₀ : ∀ f, ‖T₀ f‖ ≤ M₀ * ‖f‖) (h₁ : ∀ f, ‖T₁ f‖ ≤ M₁ * ‖f‖) (f : Lp X p μ) :
    ‖rieszThorin T₀ T₁ h hθ hp hq hν f‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ * ‖f‖ := by
  rw [rieszThorin_apply]
  exact norm_rieszThorinFun_le T₀ T₁ h hθ hp hq hν hM₀ hM₁ h₀ h₁ f

/-- **The Riesz–Thorin theorem**, in terms of operator norms:
`‖T‖_{Lᵖ → L^q} ≤ ‖T₀‖ ^ (1 - θ) ‖T₁‖ ^ θ`. -/
theorem opNorm_rieszThorin_le :
    ‖rieszThorin T₀ T₁ h hθ hp hq hν‖ ≤ ‖T₀‖ ^ (1 - θ) * ‖T₁‖ ^ θ :=
  opNorm_le_bound _ (by positivity)
    (norm_rieszThorin_apply_le T₀ T₁ h hθ hp hq hν (norm_nonneg T₀) (norm_nonneg T₁)
      T₀.le_opNorm T₁.le_opNorm)

/-- **Consistency of the Riesz–Thorin operators.** The operators obtained at two parameters `θ`
and `θ'` agree on `L^{p_θ} ∩ L^{p_θ'}`: both send a function to `T₀ f₀ + T₁ f₁` for any
decomposition `f₀ + f₁` of it. -/
theorem coeFn_rieszThorin_ae_eq_rieszThorin {p' q' : ℝ≥0∞} [Fact (1 ≤ p')] [Fact (1 ≤ q')]
    {θ' : ℝ} (hθ' : θ' ∈ Set.Ioo (0 : ℝ) 1)
    (hp' : p'⁻¹ = ENNReal.ofReal (1 - θ') * p₀⁻¹ + ENNReal.ofReal θ' * p₁⁻¹)
    (hq' : q'⁻¹ = ENNReal.ofReal (1 - θ') * q₀⁻¹ + ENNReal.ofReal θ' * q₁⁻¹)
    (hν' : q' ≠ ∞ ∨ SigmaFinite ν) {f : Lp X p μ} {g : Lp X p' μ} (hfg : ⇑f =ᵐ[μ] ⇑g) :
    ⇑(rieszThorin T₀ T₁ h hθ hp hq hν f) =ᵐ[ν] ⇑(rieszThorin T₀ T₁ h hθ' hp' hq' hν' g) := by
  obtain ⟨f₀, f₁, hf, -⟩ := exists_ae_eq_add hθ hp f
  exact (coeFn_rieszThorin_of_ae_eq_add T₀ T₁ h hθ hp hq hν hf).trans
    (coeFn_rieszThorin_of_ae_eq_add T₀ T₁ h hθ' hp' hq' hν' (hfg.symm.trans hf)).symm

/-- **Uniqueness of the Riesz–Thorin operator.** For `p < ∞`, a bounded operator `S : Lᵖ → L^q`
that agrees with `T₀` on `Lᵖ ∩ L^{p₀}` is the Riesz–Thorin operator. -/
theorem eq_rieszThorin_of_fst (hp_top : p ≠ ∞) {S : Lp X p μ →L[ℂ] Lp Y q ν}
    (hS : ∀ (f : Lp X p μ) (f₀ : Lp X p₀ μ), ⇑f =ᵐ[μ] ⇑f₀ → ⇑(S f) =ᵐ[ν] ⇑(T₀ f₀)) :
    S = rieszThorin T₀ T₁ h hθ hp hq hν :=
  Lp.continuousLinearMap_ext_of_memLp hp_top fun _ hf =>
    Lp.ext ((hS _ _ hf.coeFn_toLp.symm).trans
      (coeFn_rieszThorin_of_ae_eq_fst T₀ T₁ h hθ hp hq hν hf.coeFn_toLp.symm).symm)

/-- **Uniqueness of the Riesz–Thorin operator.** For `p < ∞`, a bounded operator `S : Lᵖ → L^q`
that agrees with `T₁` on `Lᵖ ∩ L^{p₁}` is the Riesz–Thorin operator. -/
theorem eq_rieszThorin_of_snd (hp_top : p ≠ ∞) {S : Lp X p μ →L[ℂ] Lp Y q ν}
    (hS : ∀ (f : Lp X p μ) (f₁ : Lp X p₁ μ), ⇑f =ᵐ[μ] ⇑f₁ → ⇑(S f) =ᵐ[ν] ⇑(T₁ f₁)) :
    S = rieszThorin T₀ T₁ h hθ hp hq hν :=
  Lp.continuousLinearMap_ext_of_memLp hp_top fun _ hf =>
    Lp.ext ((hS _ _ hf.coeFn_toLp.symm).trans
      (coeFn_rieszThorin_of_ae_eq_snd T₀ T₁ h hθ hp hq hν hf.coeFn_toLp.symm).symm)

end ContinuousLinearMap
