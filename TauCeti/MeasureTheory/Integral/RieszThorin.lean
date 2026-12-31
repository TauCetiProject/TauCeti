/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.MeasureTheory.Function.LpSeminorm.Count
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.Lp.Duality.Norming
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.MeasureTheory.Function.LpSeminorm.OperatorField.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.PowSign
import TauCeti.MeasureTheory.Function.Lp.Operator.Extension
import TauCeti.MeasureTheory.Function.SimpleFunc.Basic
import TauCeti.MeasureTheory.Function.SimpleFunc.Dense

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
are complex: for real scalars the bound holds in general only up to a factor `2`. Both measures
are arbitrary; in particular `ν` need not be σ-finite, also when `q = ∞`.

Between the endpoints `(p, q) = (1, ∞)` and `(2, 2)`, the shape of the Hausdorff–Young
inequalities, the intermediate exponents are conjugate, `θ = 2 / q`, and the bound reads
`‖T f‖_q ≤ M₀ ^ (1 - 2 / q) M₁ ^ (2 / q) ‖f‖_p` for conjugate `p, q` with `2 ≤ q ≤ ∞`
(`TauCeti.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_of_two_le`).

Compared with Marcinkiewicz interpolation, the theorem asks for strong-type bounds at both
endpoints, but it loses nothing in the constant and lets the source and target exponents move
independently. Its standard consequences, the Hausdorff–Young inequality and Young's convolution
inequality, both use an endpoint `∞`, which is why the exponents are not restricted to be finite.

## Operators between Bochner spaces

The bound passes from simple functions to bounded operators between Bochner spaces that agree on
common elements: see `ContinuousLinearMap.rieszThorin` in
`TauCeti.MeasureTheory.Integral.RieszThorin.Bochner`.

An operator given only on `L^{p₀} ∩ L^{p₁}` satisfies the same bound there and, if `p ≥ 1` and the
target space `Y` is complete, extends to a bounded operator on `Lᵖ`: see
`LinearMap.eLpNorm_apply_le_rpow_mul_rpow_mul_eLpNorm` and `LinearMap.rieszThorinExtension` in
`TauCeti.MeasureTheory.Integral.RieszThorin.Intersection`.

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
pointwise norms and sends `‖f‖` to `f` (`MeasureTheory.SimpleFunc.exists_linearMap_norm_apply_le`).
For `c < 1`, a strongly measurable field of functionals of norm at most one that reads `c ‖T f‖`
almost everywhere turns `Y`-valued functions into scalar ones without increasing any `Lʳ` norm
(`MeasureTheory.AEEqFun.exists_linearMap_eLpNorm_le`). Composing `T`
with these two maps gives a scalar operator with the endpoint bounds of `T`, whose value at `‖f‖`
has `L^q` norm at least `c ‖T f‖_q`.

Duality against simple functions computes the `L^∞` norm only when `ν` has enough sets of finite
measure. For `q = ∞`, where `q₀ = q₁ = ∞`, the theorem is therefore applied to a different target.
The simple functions `f` for which `T f` is essentially bounded form a subspace, and the restriction
of `T` to it extends to a linear map from all simple functions into the normed space
`F = L^∞(ν; Y)`. As `F` is the space `L^∞` of `F`-valued functions on a single point of mass one,
this gives the bound for every `f` in the subspace. For the other `f` the right-hand side is
infinite.

## References

* M. Riesz, *Sur les maxima des formes bilinéaires et sur les fonctionnelles linéaires*,
  Acta Math. 49 (1927).
* G. O. Thorin, *An extension of a convexity theorem due to M. Riesz*, Kungl. Fysiogr. Sällsk.
  i Lund Förh. 8 (1939).
* L. Grafakos, *Classical Fourier Analysis*, Theorem 1.3.4.
* E. M. Stein, G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*, Chapter V,
  Theorem 1.3.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  §2.2.a, 2.2.1–2.2.2, for vector-valued operators.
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
    memLp_fiberInd f (w := expo θ κ 0) hc <| (memLp_iff_eLpNorm_of_ne_zero hp₀).2 <|
      (eLpNorm_map_powSign_expo_le_one_of_re_eq_zero f hκ hf (by simp)).trans_lt
        ENNReal.one_lt_top
  have hTχ : MemLp (T (fiberInd f c)) q₀ ν :=
    (memLp_iff_eLpNorm_of_ne_zero (ENNReal.HolderConjugate.ne_zero q₀ q₀')).2
      ((h₀ _).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hχ.eLpNorm_lt_top))
  have hχ' : MemLp (fiberInd g d) q₀' ν :=
    memLp_fiberInd g (w := expo θ κ' 0) hd <| (memLp_iff_eLpNorm_of_ne_zero hq₀').2 <|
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
  have hq' := inv_conjExponent_eq_of_inv_eq hq₀ hq₁ hθ' hq
  have := ENNReal.HolderConjugate.conjExponent hq₀
  have := ENNReal.HolderConjugate.conjExponent hq₁
  have := ENNReal.HolderConjugate.conjExponent (one_le_of_inv_eq hq₀ hq₁ hθ' hq)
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
    · have hfib := SimpleFunc.measure_preimage_lt_top_of_memLp hptop f
        ((memLp_iff_eLpNorm_of_ne_zero hp0).2 hf.lt_top)
      exact ⟨SimpleFunc.memLp_of_finite_measure_preimage p₀ hfib,
        SimpleFunc.memLp_of_finite_measure_preimage p₁ hfib⟩
  -- `T f` lies in both target spaces, hence in the intermediate one.
  have hT₀ : MemLp (T f) q₀ ν := (memLp_iff_eLpNorm_of_ne_zero hq₀0).2
    ((h₀ f).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf₀.eLpNorm_lt_top))
  have hT₁ : MemLp (T f) q₁ ν := (memLp_iff_eLpNorm_of_ne_zero hq₁0).2
    ((h₁ f).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf₁.eLpNorm_lt_top))
  have hTq : MemLp (T f) q ν := hT₀.of_inv_eq hT₁ hθ' hq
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
  obtain ⟨Ψ, hΨ, hΨf : Ψ (f.map fun v ↦ (‖v‖ : ℂ)) = f⟩ :=
    SimpleFunc.exists_linearMap_norm_apply_le ℂ f
  have hΨr (φ : SimpleFunc α ℂ) (r : ℝ≥0∞) : eLpNorm (Ψ φ) r μ ≤ eLpNorm φ r μ :=
    eLpNorm_mono (Ψ φ).aestronglyMeasurable (hΨ φ)
  have hf : eLpNorm (f.map fun v ↦ (‖v‖ : ℂ)) p μ = eLpNorm f p μ :=
    eLpNorm_congr_norm_ae (SimpleFunc.aestronglyMeasurable _) f.aestronglyMeasurable
      (.of_forall fun x ↦ by simp)
  refine ENNReal.le_of_forall_lt_one_mul_le fun a ha ↦ ?_
  have ha' : a ≠ ∞ := (ha.trans ENNReal.one_lt_top).ne
  obtain ⟨Γ, hΓ, hΓk⟩ := AEEqFun.exists_linearMap_eLpNorm_le ℂ (T f) (c := a.toReal)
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

/-- The Riesz–Thorin bound into `L^∞` on an arbitrary measure space. The restriction of `T` to the
simple functions `f` with `T f` essentially bounded extends to a linear map from all simple
functions into the normed space `F = L^∞(ν; Y)`, that is, into the `F`-valued functions on a point
of mass one. For the other `f` the right-hand side is infinite. -/
private theorem eLpNorm_top_le {T : SimpleFunc α X →ₗ[ℂ] (β →ₘ[ν] Y)} {p₀ p₁ p : ℝ≥0∞} {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) {M₀ M₁ : ℝ≥0}
    (h₀ : ∀ f, eLpNorm (T f) ∞ ν ≤ M₀ * eLpNorm f p₀ μ)
    (h₁ : ∀ f, eLpNorm (T f) ∞ ν ≤ M₁ * eLpNorm f p₁ μ) (f : SimpleFunc α X) :
    eLpNorm (T f) ∞ ν ≤ ↑(M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm f p μ := by
  have htop {g : SimpleFunc α X} (hg : ¬MemLp (T g) ∞ ν) : eLpNorm (T g) ∞ ν = ∞ :=
    not_lt_top_iff.1 (mt (memLp_iff_eLpNorm_of_ne_zero ENNReal.top_ne_zero).2 hg)
  by_cases hf : MemLp (T f) ∞ ν
  · obtain ⟨U', hU'⟩ := (T.submoduleComap (Lp.LpSubmodule ℂ Y ∞ ν)).exists_extend
    have hU'T (g : SimpleFunc α X) (hg : MemLp (T g) ∞ ν) : (U' g : β →ₘ[ν] Y) = T g := by
      have h := LinearMap.congr_fun hU' ⟨g, Submodule.mem_comap.2 (Lp.mem_Lp_iff_memLp.2 hg)⟩
      rw [LinearMap.comp_apply, Submodule.subtype_apply] at h
      rw [h, LinearMap.submoduleComap_apply_coe]
    -- `Lp` is by definition the additive group of `Lp.LpSubmodule` (`Lp.coe_LpSubmodule`).
    let U : SimpleFunc α X →ₗ[ℂ] Lp Y ∞ ν := U'
    have hU (g : SimpleFunc α X) (hg : MemLp (T g) ∞ ν) : (U g : β →ₘ[ν] Y) = T g := hU'T g hg
    let ι : Lp (Lp Y ∞ ν) ∞ (Measure.dirac ()) →ₗ[ℂ] (Unit →ₘ[Measure.dirac ()] Lp Y ∞ ν) :=
      (Lp.LpSubmodule ℂ (Lp Y ∞ ν) ∞ (Measure.dirac ())).subtype
    have hι (u : Lp (Lp Y ∞ ν) ∞ (Measure.dirac ())) : ι u = u.val :=
      Submodule.subtype_apply (p := Lp.LpSubmodule ℂ (Lp Y ∞ ν) ∞ (Measure.dirac ())) u
    let V : SimpleFunc α X →ₗ[ℂ] (Unit →ₘ[Measure.dirac ()] Lp Y ∞ ν) :=
      ι ∘ₗ Lp.constₗ ∞ (Measure.dirac ()) ℂ ∘ₗ U
    have hV (g : SimpleFunc α X) : eLpNorm (V g) ∞ (Measure.dirac ()) = ‖U g‖ₑ := by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hι, Lp.constₗ_apply, Lp.const_val,
        eLpNorm_congr_ae (AEEqFun.coeFn_const _ _), eLpNorm_dirac _ _ ENNReal.top_ne_zero,
        Function.const_apply]
    have hVT (g : SimpleFunc α X) :
        eLpNorm (V g) ∞ (Measure.dirac ()) ≤ eLpNorm (T g) ∞ ν := by
      by_cases hg : MemLp (T g) ∞ ν
      · rw [hV, Lp.eNorm_def, hU g hg]
      · exact le_top.trans_eq (htop hg).symm
    have key := eLpNorm_le_of_ne_top_or_sigmaFinite_of_normedSpace (T := V) (q := ∞) le_top le_top
      hθ hp (by simp) (.inr inferInstance) (fun g ↦ (hVT g).trans (h₀ g))
      (fun g ↦ (hVT g).trans (h₁ g)) f
    rwa [hV, Lp.eNorm_def, hU f hf] at key
  · -- If `T f` is not in `L^∞`, then `f` has infinite norm at both endpoints, hence in between.
    have hend {M : ℝ≥0} {r : ℝ≥0∞} (h : eLpNorm (T f) ∞ ν ≤ M * eLpNorm f r μ) :
        M ≠ 0 ∧ r ≠ 0 ∧ ¬MemLp f r μ := by
      rw [htop hf, top_le_iff] at h
      refine ⟨?_, ?_, fun hfr ↦ ENNReal.mul_ne_top ENNReal.coe_ne_top hfr.eLpNorm_ne_top h⟩ <;>
        rintro rfl <;> simp [eLpNorm_exponent_zero f.aestronglyMeasurable] at h
    obtain ⟨hM₀, hp₀, hf₀⟩ := hend (h₀ f)
    obtain ⟨hM₁, hp₁, -⟩ := hend (h₁ f)
    have hp_top : p ≠ ∞ := ne_top_of_inv_eq (s₀ := p₀) hθ (fun h ↦ hf₀ (h ▸ f.memLp_top μ)) hp
    have hp_zero : p ≠ 0 := by
      rw [← ENNReal.inv_ne_top, inv_eq_ofReal_of_inv_eq hp₀ hp₁ (Set.Ioo_subset_Icc_self hθ) hp]
      exact ENNReal.ofReal_ne_top
    rw [SimpleFunc.eLpNorm_eq_top_of_not_memLp hp_zero hp_top hf₀, ENNReal.mul_top]
    · exact le_top
    · simp [NNReal.rpow_eq_zero_iff, hM₀, hM₁]

end Vector

end RieszThorin

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y]
  [NormedSpace ℂ Y]

open RieszThorin in
/-- **The Riesz–Thorin interpolation theorem.** Let `T` be a complex-linear map from `X`-valued
simple functions on `(α, μ)` to almost-everywhere classes of `Y`-valued functions on `(β, ν)`, for
complex normed spaces `X` and `Y` and arbitrary measures `μ` and `ν`, with
`‖T f‖_{q₀} ≤ M₀ ‖f‖_{p₀}` and `‖T f‖_{q₁} ≤ M₁ ‖f‖_{p₁}` for all simple `f`, where
`p₀, p₁ ∈ [0, ∞]` and `1 ≤ q₀, q₁ ≤ ∞`. For `0 < θ < 1` and the intermediate exponents
`1 / p = (1 - θ) / p₀ + θ / p₁`, `1 / q = (1 - θ) / q₀ + θ / q₁`,

`‖T f‖_q ≤ M₀ ^ (1 - θ) M₁ ^ θ ‖f‖_p`

for every simple `f`. -/
theorem eLpNorm_le_rpow_mul_rpow_mul_eLpNorm
    {T : SimpleFunc α X →ₗ[ℂ] (β →ₘ[ν] Y)} {p₀ p₁ p q₀ q₁ q : ℝ≥0∞} (hq₀ : 1 ≤ q₀)
    (hq₁ : 1 ≤ q₁) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹) {M₀ M₁ : ℝ≥0}
    (h₀ : ∀ f, eLpNorm (T f) q₀ ν ≤ M₀ * eLpNorm f p₀ μ)
    (h₁ : ∀ f, eLpNorm (T f) q₁ ν ≤ M₁ * eLpNorm f p₁ μ) (f : SimpleFunc α X) :
    eLpNorm (T f) q ν ≤ ↑(M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm f p μ := by
  rcases eq_or_ne q ∞ with rfl | hq_top
  · obtain ⟨rfl, rfl⟩ := (eq_top_iff_of_inv_eq hθ hq).1 rfl
    exact eLpNorm_top_le hθ hp h₀ h₁ f
  · exact eLpNorm_le_of_ne_top_or_sigmaFinite_of_normedSpace hq₀ hq₁ hθ hp hq (.inl hq_top) h₀ h₁ f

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
  exact eLpNorm_le_rpow_mul_rpow_mul_eLpNorm le_top one_le_two hθ hp' hq' h₀ h₁ f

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
      ((h₀ _ (SimpleFunc.integrable_toLp ENNReal.ofNat_ne_top hs)).trans_eq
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
      exact (h₀ _ (SimpleFunc.integrable_toLp ENNReal.ofNat_ne_top hg)).trans_eq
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
