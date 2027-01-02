/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.CalderonZygmund.WeakType
public import TauCeti.MeasureTheory.Integral.DistRpow
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Standard Calderón–Zygmund kernels satisfy Hörmander's condition

The Calderón–Zygmund theorem (`ContinuousLinearMap.mul_volume_lt_enorm_le_of_hormander`) asks of
the kernel `K` of a singular integral operator only **Hörmander's condition**

`∫_{dist x y' > 2 dist y y'} ‖K x y - K x y'‖ dx ≤ B` for all `y`, `y'`.

The kernels met in practice (the Hilbert and Riesz transforms, the second derivatives of the
Newtonian kernel) are instead known to satisfy the pointwise **standard smoothness estimate**

`‖K x y - K x y'‖ ≤ C dist y y' ^ δ / dist x y' ^ (n + δ)` whenever `dist x y' > 2 dist y y'`,

for some `δ > 0`. This file defines the standalone predicate `TauCeti.IsStandardKernel` bundling
the size estimate `‖K x y‖ ≤ C / dist x y ^ n` and the two-variable smoothness estimate over any
pseudometric space with growth exponent `n : ℝ` and any seminormed additive group codomain, proves
its algebra (`zero`, `mono`, `mono_exponent`, `swap`, `star_swap`, `add`, `smul`, `neg`, `sub`),
off-diagonal continuity on a metric space with a seminormed additive commutative group codomain
(`continuousOn_uncurry`, `continuousOn_of_notMem`), and, on a finite-dimensional real normed space
with an additive Haar measure and `n` its dimension, integrability of `y ↦ K x y • f y` over the
whole space for `x` in an open set where `f ∈ L²` vanishes (`integrable_smul_of_isOpen`), together
with the difference-kernel smoothness helper
(`TauCeti.norm_sub_add_norm_sub_le_of_norm_sub_le`), and shows that the
pointwise estimate implies Hörmander's condition with `B = C A 2ⁿ / (2^δ - 1)` in any metric
measure space whose balls satisfy the growth bound `μ (closedBall y r) ≤ A rⁿ`
(`TauCeti.setLIntegral_enorm_sub_le_of_norm_sub_le_mul_rpow`,
`TauCeti.IsStandardKernel.setLIntegral_enorm_sub_le`,
`TauCeti.IsStandardKernel.setLIntegral_enorm_sub_left_le`). The exponent `n` need not be an
integer. On `ℝⁿ = ι → ℝ` with Lebesgue measure, where closed balls are cubes of volume `(2r)ⁿ`,
this gives `B = 4ⁿ C / (2^δ - 1)` (`TauCeti.setLIntegral_enorm_sub_le_of_norm_sub_le_mul_rpow_pi`),
and so the Calderón–Zygmund theorem for operators with a standard kernel: they are of weak type
`(1, 1)` as soon as they are bounded on `L²`
(`ContinuousLinearMap.mul_volume_lt_enorm_le_of_norm_sub_le_mul_rpow`). The same bound is the
hypothesis of the strong type `(p, p)` theorem for `1 < p < 2`
(`ContinuousLinearMap.eLpNorm_le_of_hormander`).

The weight `dist x y' ^ α`, `α < δ`, may be inserted in the integral of Hörmander's condition, at
the cost of the factor `dist y y' ^ α` in the bound
(`TauCeti.setLIntegral_enorm_sub_mul_dist_rpow_le_of_norm_sub_le_mul_rpow`).

The proof integrates the pointwise estimate against the tail bound
`∫_{dist x y' > R} dist x y' ^ (-s) dx ≤ A 2ⁿ R ^ (n - s) / (1 - 2 ^ (n - s))` for `s > n`
(`TauCeti.setLIntegral_ofReal_dist_rpow_neg_le`). Taking `R = 2 dist y y'` and `s = n + δ` gives
Hörmander's condition, with a bound independent of `y` and `y'`; with the weight, `s = n + δ - α`.

The smoothness estimate is sometimes only available when `dist x y' > c dist y y'` for some
`c > 2`, for instance after comparing two equivalent distances. Together with the **size
estimate** `‖K x y‖ ≤ C₀ dist x y ^ (-n)` it then holds with the factor `2` and a larger constant
(`TauCeti.norm_sub_le_mul_rpow_of_norm_le_mul_rpow`), since for
`2 dist y y' < dist x y' ≤ c dist y y'` both terms are bounded by the size estimate.

## Main declarations

* `TauCeti.IsStandardKernel`: standalone predicate for a Calderón–Zygmund standard kernel with
  growth exponent `n : ℝ`, constant `C : ℝ≥0`, and smoothness exponent `δ > 0`, together with its
  algebra (`zero`, `mono`, `mono_exponent`, `swap`, `star_swap`, `add`, `smul`, `neg`, `sub`),
  off-diagonal continuity on a metric space with a seminormed additive commutative group codomain
  (`continuousOn_uncurry`, `continuousOn_of_notMem`), integrability of `y ↦ K x y • f y` over the
  whole space for `x` in an open set where `f ∈ L²` vanishes on a finite-dimensional real normed
  space with an additive Haar measure and `n` its dimension (`integrable_smul_of_isOpen`), and
  Hörmander estimates
  (`setLIntegral_enorm_sub_le`, `setLIntegral_enorm_sub_left_le`, and with the weight
  `setLIntegral_enorm_sub_mul_dist_rpow_le`, `setLIntegral_enorm_sub_left_mul_dist_rpow_le`).
* `TauCeti.IsStandardKernel.norm_sub_add_norm_sub_le_of_le`: in a real normed space the
  smoothness bound extends to the sphere of radius half the distance between the arguments.
* `TauCeti.norm_sub_add_norm_sub_le_of_norm_sub_le`: a one-variable smoothness estimate for `k`
  gives the two-variable smoothness estimate for the difference kernel `(x, y) ↦ k (x - y)`.
* `TauCeti.setLIntegral_enorm_sub_le_of_norm_sub_le_mul_rpow`: the standard smoothness estimate
  implies Hörmander's condition.
* `TauCeti.setLIntegral_enorm_sub_le_of_norm_sub_le_mul_rpow_pi`: the same on `ℝⁿ`.
* `TauCeti.setLIntegral_enorm_sub_mul_dist_rpow_le_of_norm_sub_le_mul_rpow`: Hörmander's
  condition with the weight `dist x y' ^ α`, `α < δ`.
* `TauCeti.norm_sub_le_mul_rpow_of_norm_le_mul_rpow`: the size estimate lowers the factor in the
  smoothness estimate to `2`.
* `ContinuousLinearMap.mul_volume_lt_enorm_le_of_norm_sub_le_mul_rpow`: an operator bounded on
  `L²(ℝⁿ)` with a kernel satisfying the standard smoothness estimate is of weak type `(1, 1)`.

## References

* E. Stein, *Harmonic Analysis*, Chapter I, §6.
* L. Grafakos, *Classical Fourier Analysis*, Section 5.3.
-/

public section

namespace TauCeti

open MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

section Size

variable {X G : Type*} [PseudoMetricSpace X] [SeminormedAddGroup G]

/-- **The size estimate lowers the factor in the smoothness estimate.** Let `K` satisfy the size
estimate `‖K x y‖ ≤ C₀ dist x y ^ (-n)` with `0 ≤ n` and, for some `c ≥ 2` and some `δ` with
`0 ≤ n + δ`, the smoothness estimate

`‖K x y - K x y'‖ ≤ C dist y y' ^ δ dist x y' ^ (-(n + δ))` whenever `dist x y' > c dist y y'`.

Then the smoothness estimate holds whenever `dist x y' > 2 dist y y'`, with the constant
`C + 2 C₀ c ^ (n + δ)`. -/
theorem norm_sub_le_mul_rpow_of_norm_le_mul_rpow {K : X → X → G} {n δ : ℝ} (hn : 0 ≤ n)
    (hnδ : 0 ≤ n + δ) {c C₀ C : ℝ≥0} (hc : 2 ≤ c)
    (hsize : ∀ x y, 0 < dist x y → ‖K x y‖ ≤ C₀ * dist x y ^ (-n))
    (hK : ∀ x y y', c * dist y y' < dist x y' →
      ‖K x y - K x y'‖ ≤ C * (dist y y' ^ δ * dist x y' ^ (-(n + δ))))
    {x y y' : X} (h : 2 * dist y y' < dist x y') :
    ‖K x y - K x y'‖ ≤
      (C + 2 * C₀ * c ^ (n + δ) : ℝ≥0) * (dist y y' ^ δ * dist x y' ^ (-(n + δ))) := by
  set d := dist y y'
  set t := dist x y'
  have ht : 0 < t := lt_of_le_of_lt (by positivity) h
  have hR : 0 ≤ d ^ δ * t ^ (-(n + δ)) := by positivity
  push_cast
  rcases lt_or_ge (c * d) t with hct | htc
  · calc ‖K x y - K x y'‖ ≤ C * (d ^ δ * t ^ (-(n + δ))) := hK x y y' hct
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
  -- For `2 d < t ≤ c d` both terms are bounded by the size estimate at distance at least `d`.
  have hc0 : (0 : ℝ) < c := lt_of_lt_of_le two_pos (by exact_mod_cast hc)
  have hd : 0 < d := by
    by_contra! hd
    have : c * d ≤ 0 := mul_nonpos_of_nonneg_of_nonpos c.coe_nonneg hd
    linarith
  have hxy : d < dist x y := by linarith [dist_triangle x y y']
  have hsize' : ∀ z, d ≤ dist x z → ‖K x z‖ ≤ C₀ * d ^ (-n) := fun z hz =>
    (hsize x z (hd.trans_le hz)).trans <|
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hd hz (by linarith)) C₀.coe_nonneg
  have hdn : d ^ (-n) ≤ (c : ℝ) ^ (n + δ) * (d ^ δ * t ^ (-(n + δ))) := by
    have htd : t / c ≤ d := div_le_of_le_mul₀ hc0.le hd.le (by linarith)
    have h₁ : d ^ (-(n + δ)) ≤ (t / c) ^ (-(n + δ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) htd (by linarith)
    calc d ^ (-n) = d ^ δ * d ^ (-(n + δ)) := by
          rw [← Real.rpow_add hd]
          ring_nf
      _ ≤ d ^ δ * (t / c) ^ (-(n + δ)) := by gcongr
      _ = (c : ℝ) ^ (n + δ) * (d ^ δ * t ^ (-(n + δ))) := by
          rw [Real.div_rpow ht.le hc0.le, Real.rpow_neg hc0.le]
          field_simp
  calc ‖K x y - K x y'‖ ≤ ‖K x y‖ + ‖K x y'‖ := norm_sub_le _ _
    _ ≤ C₀ * d ^ (-n) + C₀ * d ^ (-n) := add_le_add (hsize' y hxy.le) (hsize' y' (by linarith))
    _ ≤ 2 * C₀ * ((c : ℝ) ^ (n + δ) * (d ^ δ * t ^ (-(n + δ)))) := by
        rw [← two_mul, mul_assoc]
        gcongr
    _ ≤ _ := by
        rw [add_mul]
        nlinarith [mul_nonneg C.coe_nonneg hR]

end Size

section Metric

variable {X G : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} [SeminormedAddGroup G]

/-- **The standard smoothness estimate implies a weighted Hörmander condition.** Let the closed
balls about `y'` satisfy the growth bound `μ (closedBall y' r) ≤ A rⁿ`, and let `K` satisfy
the standard smoothness estimate with exponent `δ ≠ 0`,

`‖K x y - K x y'‖ ≤ C dist y y' ^ δ dist x y' ^ (-(n + δ))` whenever `dist x y' > 2 dist y y'`.

Then, for every `α < δ`, the integral of `‖K x y - K x y'‖ * dist x y' ^ α` over
`dist x y' > 2 dist y y'` is at most `C A 2ⁿ / (2^(δ - α) - 1) * dist y y' ^ α`. -/
theorem setLIntegral_enorm_sub_mul_dist_rpow_le_of_norm_sub_le_mul_rpow {K : X → X → G} {y y' : X}
    {A : ℝ≥0∞} {n : ℝ} (hμ : ∀ r, 0 < r → μ (closedBall y' r) ≤ A * ENNReal.ofReal (r ^ n))
    {C : ℝ≥0} {δ α : ℝ} (hδ : δ ≠ 0) (hα : α < δ)
    (hK : ∀ x, 2 * dist y y' < dist x y' →
      ‖K x y - K x y'‖ ≤ C * (dist y y' ^ δ * dist x y' ^ (-(n + δ)))) :
    ∫⁻ x in {x | 2 * dist y y' < dist x y'},
        ‖K x y - K x y'‖ₑ * ENNReal.ofReal (dist x y' ^ α) ∂μ ≤
      C * A * ENNReal.ofReal (2 ^ n / (2 ^ (δ - α) - 1) * dist y y' ^ α) := by
  set t := dist y y'
  have hmeas : MeasurableSet {x | 2 * t < dist x y'} :=
    measurableSet_lt measurable_const (continuous_id.dist continuous_const).measurable
  have hpt : ∀ x ∈ {x | 2 * t < dist x y'},
      ‖K x y - K x y'‖ₑ * ENNReal.ofReal (dist x y' ^ α) ≤
        ENNReal.ofReal (C * t ^ δ) * ENNReal.ofReal (dist x y' ^ (-(n + (δ - α)))) := fun x hx => by
    have hx0 : 0 < dist x y' := lt_of_le_of_lt (by positivity) hx
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ‖K x y - K x y'‖ * dist x y' ^ α
        ≤ C * (t ^ δ * dist x y' ^ (-(n + δ))) * dist x y' ^ α := by gcongr; exact hK x hx
      _ = C * t ^ δ * dist x y' ^ (-(n + (δ - α))) := by
          rw [show -(n + (δ - α)) = -(n + δ) + α by ring, Real.rpow_add hx0]; ring
  calc ∫⁻ x in {x | 2 * t < dist x y'}, ‖K x y - K x y'‖ₑ * ENNReal.ofReal (dist x y' ^ α) ∂μ
      ≤ ∫⁻ x in {x | 2 * t < dist x y'},
          ENNReal.ofReal (C * t ^ δ) * ENNReal.ofReal (dist x y' ^ (-(n + (δ - α)))) ∂μ :=
        setLIntegral_mono' hmeas hpt
    _ = ENNReal.ofReal (C * t ^ δ) *
          ∫⁻ x in {x | 2 * t < dist x y'}, ENNReal.ofReal (dist x y' ^ (-(n + (δ - α)))) ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ C * A * ENNReal.ofReal (2 ^ n / (2 ^ (δ - α) - 1) * t ^ α) := by
        rcases eq_or_lt_of_le (show 0 ≤ t from dist_nonneg) with ht | ht
        · rw [← ht, Real.zero_rpow hδ, mul_zero, ENNReal.ofReal_zero, zero_mul]
          exact bot_le
        -- With `β = δ - α` this is `C tᵟ · 2ⁿ (2t)^(-β) / (1 - 2^(-β)) = C 2ⁿ / (2^β - 1) tᵅ`.
        have hr : (C : ℝ) * t ^ δ *
            (2 ^ n / (1 - 2 ^ (n - (n + (δ - α)))) * (2 * t) ^ (n - (n + (δ - α)))) =
              C * (2 ^ n / (2 ^ (δ - α) - 1) * t ^ α) := by
          have hδα : t ^ δ = t ^ (δ - α) * t ^ α := by rw [← Real.rpow_add ht, sub_add_cancel]
          have h2 : (1 : ℝ) < 2 ^ (δ - α) := Real.one_lt_rpow one_lt_two (sub_pos.2 hα)
          have : (2 : ℝ) ^ (δ - α) - 1 ≠ 0 := by linarith
          have : t ^ (δ - α) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
          rw [hδα, show n - (n + (δ - α)) = -(δ - α) by ring, Real.rpow_neg zero_le_two,
            Real.rpow_neg (by positivity : 0 ≤ 2 * t), Real.mul_rpow zero_le_two ht.le]
          field_simp
        calc ENNReal.ofReal (C * t ^ δ) *
              ∫⁻ x in {x | 2 * t < dist x y'}, ENNReal.ofReal (dist x y' ^ (-(n + (δ - α)))) ∂μ
            ≤ ENNReal.ofReal (C * t ^ δ) * (A * ENNReal.ofReal
                (2 ^ n / (1 - 2 ^ (n - (n + (δ - α)))) * (2 * t) ^ (n - (n + (δ - α))))) := by
              gcongr
              exact setLIntegral_ofReal_dist_rpow_neg_le (fun r hr ↦ (measure_mono
                ball_subset_closedBall).trans (hμ r (by linarith))) (by linarith) (by positivity)
          _ = A * ENNReal.ofReal (C * (2 ^ n / (2 ^ (δ - α) - 1) * t ^ α)) := by
              rw [mul_left_comm, ← ENNReal.ofReal_mul (by positivity), hr]
          _ = C * A * ENNReal.ofReal (2 ^ n / (2 ^ (δ - α) - 1) * t ^ α) := by
              rw [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal]; ring

/-- **The standard smoothness estimate implies Hörmander's condition.** This is
`TauCeti.setLIntegral_enorm_sub_mul_dist_rpow_le_of_norm_sub_le_mul_rpow` with `α = 0`: under its
hypotheses, `∫_{dist x y' > 2 dist y y'} ‖K x y - K x y'‖ dx ≤ C A 2ⁿ / (2^δ - 1)`. -/
theorem setLIntegral_enorm_sub_le_of_norm_sub_le_mul_rpow {K : X → X → G} {y y' : X}
    {A : ℝ≥0∞} {n : ℝ} (hμ : ∀ r, 0 < r → μ (closedBall y' r) ≤ A * ENNReal.ofReal (r ^ n))
    {C : ℝ≥0} {δ : ℝ} (hδ : 0 < δ)
    (hK : ∀ x, 2 * dist y y' < dist x y' →
      ‖K x y - K x y'‖ ≤ C * (dist y y' ^ δ * dist x y' ^ (-(n + δ)))) :
    ∫⁻ x in {x | 2 * dist y y' < dist x y'}, ‖K x y - K x y'‖ₑ ∂μ ≤
      C * A * ENNReal.ofReal (2 ^ n / (2 ^ δ - 1)) := by
  simpa only [Real.rpow_zero, ENNReal.ofReal_one, mul_one, sub_zero] using
    setLIntegral_enorm_sub_mul_dist_rpow_le_of_norm_sub_le_mul_rpow hμ hδ.ne' hδ hK

end Metric

section IsStandardKernel

/-- A **standard Calderón–Zygmund kernel** on a pseudometric space `X` with growth exponent
`n : ℝ`, constant `C : ℝ≥0`, and smoothness exponent `δ > 0`:

* size: `‖K x y‖ ≤ C / dist x y ^ n` for `x ≠ y`;
* smoothness in both variables:
  `‖K x y - K x y'‖ + ‖K y x - K y' x‖ ≤ C * dist y y' ^ δ / dist x y ^ (n + δ)`
  whenever `2 * dist y y' < dist x y`.

On a finite-dimensional real normed space `V`, `n` is taken to be `Module.finrank ℝ V`. -/
structure IsStandardKernel {X G : Type*} [PseudoMetricSpace X] [SeminormedAddGroup G]
    (K : X → X → G) (n : ℝ) (C : ℝ≥0) (δ : ℝ) : Prop where
  /-- The smoothness exponent is positive. -/
  exponent_pos : 0 < δ
  /-- The size estimate off the diagonal. -/
  norm_le : ∀ x y, x ≠ y → ‖K x y‖ ≤ C / dist x y ^ n
  /-- The Hölder smoothness estimate in both variables. -/
  norm_sub_add_norm_sub_le : ∀ x y y', 2 * dist y y' < dist x y →
    ‖K x y - K x y'‖ + ‖K y x - K y' x‖ ≤ C * dist y y' ^ δ / dist x y ^ (n + δ)

namespace IsStandardKernel

section Basic

variable {X G : Type*} [PseudoMetricSpace X] [SeminormedAddGroup G]
  {K : X → X → G} {n : ℝ} {C : ℝ≥0} {δ : ℝ}

/-- The zero kernel is a standard kernel for every growth exponent, nonnegative constant, and
positive smoothness exponent. -/
theorem zero (n : ℝ) (C : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    IsStandardKernel (0 : X → X → G) n C δ where
  exponent_pos := hδ
  norm_le _ _ _ := by simp only [Pi.zero_apply, norm_zero]; positivity
  norm_sub_add_norm_sub_le _ _ _ _ := by
    simp only [Pi.zero_apply, sub_self, norm_zero, add_zero]; positivity

/-- The estimates of a standard kernel persist under a larger constant. -/
theorem mono (h : IsStandardKernel K n C δ) {C' : ℝ≥0} (hC : C ≤ C') :
    IsStandardKernel K n C' δ where
  exponent_pos := h.exponent_pos
  norm_le x y hxy := (h.norm_le x y hxy).trans (by gcongr)
  norm_sub_add_norm_sub_le x y y' hy := (h.norm_sub_add_norm_sub_le x y y' hy).trans (by gcongr)

/-- The estimates of a standard kernel persist under a smaller positive smoothness exponent: the
smoothness estimate is only asked where `dist y y' / dist x y < 1 / 2`. -/
theorem mono_exponent (h : IsStandardKernel K n C δ) {δ' : ℝ} (hδ' : 0 < δ') (hδ : δ' ≤ δ) :
    IsStandardKernel K n C δ' where
  exponent_pos := hδ'
  norm_le := h.norm_le
  norm_sub_add_norm_sub_le x y y' hy := by
    refine (h.norm_sub_add_norm_sub_le x y y' hy).trans ?_
    have hd : 0 < dist x y := (mul_nonneg zero_le_two dist_nonneg).trans_lt hy
    -- Both sides are `C (dist y y' / dist x y) ^ e / dist x y ^ n`, and the ratio is below `1`.
    have key (e : ℝ) : C * dist y y' ^ e / dist x y ^ (n + e) =
        C * (dist y y' / dist x y) ^ e / dist x y ^ n := by
      have := (Real.rpow_pos_of_pos hd e).ne'
      rw [Real.rpow_add hd, Real.div_rpow dist_nonneg hd.le]
      field_simp
    rw [key, key]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ C.val_nonneg) (by positivity)
    exact Real.rpow_le_rpow_of_exponent_ge' (div_nonneg dist_nonneg hd.le)
      ((div_le_one hd).2 (by linarith [dist_nonneg (x := y) (y := y')])) hδ'.le hδ

/-- Transposing the variables preserves a standard kernel with the same constant and exponent. -/
theorem swap (h : IsStandardKernel K n C δ) : IsStandardKernel (fun x y ↦ K y x) n C δ where
  exponent_pos := h.exponent_pos
  norm_le x y hxy := by simpa only [dist_comm] using h.norm_le y x hxy.symm
  norm_sub_add_norm_sub_le x y y' hy := by
    rw [add_comm]
    exact h.norm_sub_add_norm_sub_le x y y' hy

/-- The smoothness estimate in the second and in the first variable, in the form taken by
Hörmander's condition. -/
theorem norm_sub_le_mul_rpow (h : IsStandardKernel K n C δ) {x y y' : X}
    (hy : 2 * dist y y' < dist x y') :
    ‖K x y - K x y'‖ ≤ C * (dist y y' ^ δ * dist x y' ^ (-(n + δ))) ∧
      ‖K y x - K y' x‖ ≤ C * (dist y y' ^ δ * dist x y' ^ (-(n + δ))) := by
  have hle := h.norm_sub_add_norm_sub_le x y' y (by rwa [dist_comm y' y])
  rw [Real.rpow_neg dist_nonneg, ← mul_assoc, ← div_eq_mul_inv, dist_comm y y', norm_sub_rev,
    norm_sub_rev (K y x)]
  exact ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans hle,
    (le_add_of_nonneg_left (norm_nonneg _)).trans hle⟩

/-- Pointwise kernel difference bound in the far off-diagonal regime: when `0 ≤ n + δ`,
`0 < dist x y`, `s ≤ r`, `4 * r ≤ dist x y`, `dist u x ≤ r`, and `dist v y ≤ s`, we have
`‖K u v - K u y‖ ≤ (5 / 3) ^ (n + δ) * C * s ^ δ / (r + dist x y) ^ (n + δ)`. -/
theorem norm_sub_le_of_dist_le (h : IsStandardKernel K n C δ) (hn : 0 ≤ n + δ)
    {r s : ℝ} {x y u v : X} (hxy : 0 < dist x y) (hsr : s ≤ r) (hfar : 4 * r ≤ dist x y)
    (hux : dist u x ≤ r) (hvy : dist v y ≤ s) :
    ‖K u v - K u y‖ ≤ (5 / 3 : ℝ) ^ (n + δ) * (C : ℝ) * s ^ δ /
      (r + dist x y) ^ (n + δ) := by
  have hs0 : 0 ≤ s := dist_nonneg.trans hvy
  have hr0 : 0 ≤ r := hs0.trans hsr
  have huy : 3 / 4 * dist x y ≤ dist u y := by linarith [dist_triangle_left x y u]
  have hden : r + dist x y ≤ 5 / 3 * dist u y := by linarith
  have huy_pos : 0 < dist u y := by linarith
  have h2 : 2 * dist v y < dist u y := by linarith
  have hKv : ‖K u v - K u y‖ ≤ (C : ℝ) * dist v y ^ δ / dist u y ^ (n + δ) := by
    have h' := (h.norm_sub_le_mul_rpow h2).1
    rwa [Real.rpow_neg dist_nonneg, ← mul_assoc, ← div_eq_mul_inv] at h'
  have h1 : dist v y ^ δ ≤ s ^ δ := Real.rpow_le_rpow dist_nonneg hvy h.exponent_pos.le
  have h3 : (r + dist x y) ^ (n + δ) ≤ (5 / 3 : ℝ) ^ (n + δ) * dist u y ^ (n + δ) := by
    rw [← Real.mul_rpow (by positivity) huy_pos.le]
    exact Real.rpow_le_rpow (by positivity) hden hn
  refine hKv.trans ?_
  rw [div_le_div_iff₀ (Real.rpow_pos_of_pos huy_pos _) (Real.rpow_pos_of_pos (by positivity) _)]
  calc (C : ℝ) * dist v y ^ δ * (r + dist x y) ^ (n + δ)
      ≤ (C : ℝ) * s ^ δ * ((5 / 3 : ℝ) ^ (n + δ) * dist u y ^ (n + δ)) := by gcongr
    _ = _ := by ring

/-- First-variable counterpart of `norm_sub_le_of_dist_le`: under the same hypotheses,
`‖K v u - K y u‖ ≤ (5 / 3) ^ (n + δ) * C * s ^ δ / (r + dist x y) ^ (n + δ)`. -/
theorem norm_sub_left_le_of_dist_le (h : IsStandardKernel K n C δ) (hn : 0 ≤ n + δ)
    {r s : ℝ} {x y u v : X} (hxy : 0 < dist x y) (hsr : s ≤ r) (hfar : 4 * r ≤ dist x y)
    (hux : dist u x ≤ r) (hvy : dist v y ≤ s) :
    ‖K v u - K y u‖ ≤ (5 / 3 : ℝ) ^ (n + δ) * (C : ℝ) * s ^ δ /
      (r + dist x y) ^ (n + δ) := by
  simpa using h.swap.norm_sub_le_of_dist_le hn hxy hsr hfar hux hvy

/-- **Hörmander's condition for a standard kernel.** On a pseudometric measure space whose closed
balls about `y'` satisfy `μ (closedBall y' r) ≤ A rⁿ`, a standard kernel satisfies Hörmander's
integral condition in its second variable. -/
theorem setLIntegral_enorm_sub_le [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} {A : ℝ≥0∞} (h : IsStandardKernel K n C δ) {y y' : X}
    (hμ : ∀ r, 0 < r → μ (closedBall y' r) ≤ A * ENNReal.ofReal (r ^ n)) :
    ∫⁻ x in {x | 2 * dist y y' < dist x y'}, ‖K x y - K x y'‖ₑ ∂μ ≤
      C * A * ENNReal.ofReal (2 ^ n / (2 ^ δ - 1)) :=
  setLIntegral_enorm_sub_le_of_norm_sub_le_mul_rpow hμ h.exponent_pos
    fun _ hx ↦ (h.norm_sub_le_mul_rpow hx).1

/-- **Hörmander's condition in the first variable for a standard kernel.** On a pseudometric measure
space whose closed balls about `x'` satisfy `μ (closedBall x' r) ≤ A rⁿ`, a standard kernel
satisfies Hörmander's integral condition in its first variable. -/
theorem setLIntegral_enorm_sub_left_le [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} {A : ℝ≥0∞} (h : IsStandardKernel K n C δ) {x x' : X}
    (hμ : ∀ r, 0 < r → μ (closedBall x' r) ≤ A * ENNReal.ofReal (r ^ n)) :
    ∫⁻ y in {y | 2 * dist x x' < dist y x'}, ‖K x y - K x' y‖ₑ ∂μ ≤
      C * A * ENNReal.ofReal (2 ^ n / (2 ^ δ - 1)) :=
  h.swap.setLIntegral_enorm_sub_le hμ

/-- **Weighted Hörmander condition for a standard kernel.** On a pseudometric measure space whose
closed balls about `y'` satisfy `μ (closedBall y' r) ≤ A rⁿ`, and for `α < δ`, the integral of
`‖K x y - K x y'‖ * dist x y' ^ α` over `dist x y' > 2 dist y y'` is at most
`C A 2ⁿ / (2^(δ - α) - 1) * dist y y' ^ α`. -/
theorem setLIntegral_enorm_sub_mul_dist_rpow_le [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} {A : ℝ≥0∞} {α : ℝ} (h : IsStandardKernel K n C δ) (hα : α < δ) {y y' : X}
    (hμ : ∀ r, 0 < r → μ (closedBall y' r) ≤ A * ENNReal.ofReal (r ^ n)) :
    ∫⁻ x in {x | 2 * dist y y' < dist x y'},
        ‖K x y - K x y'‖ₑ * ENNReal.ofReal (dist x y' ^ α) ∂μ ≤
      C * A * ENNReal.ofReal (2 ^ n / (2 ^ (δ - α) - 1) * dist y y' ^ α) :=
  setLIntegral_enorm_sub_mul_dist_rpow_le_of_norm_sub_le_mul_rpow hμ h.exponent_pos.ne' hα
    fun _ hx ↦ (h.norm_sub_le_mul_rpow hx).1

/-- First-variable counterpart of `setLIntegral_enorm_sub_mul_dist_rpow_le`: under the same
hypotheses, the integral of `‖K x y - K x' y‖ * dist y x' ^ α` over `dist y x' > 2 dist x x'` is at
most `C A 2ⁿ / (2^(δ - α) - 1) * dist x x' ^ α`. -/
theorem setLIntegral_enorm_sub_left_mul_dist_rpow_le [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} {A : ℝ≥0∞} {α : ℝ} (h : IsStandardKernel K n C δ) (hα : α < δ) {x x' : X}
    (hμ : ∀ r, 0 < r → μ (closedBall x' r) ≤ A * ENNReal.ofReal (r ^ n)) :
    ∫⁻ y in {y | 2 * dist x x' < dist y x'},
        ‖K x y - K x' y‖ₑ * ENNReal.ofReal (dist y x' ^ α) ∂μ ≤
      C * A * ENNReal.ofReal (2 ^ n / (2 ^ (δ - α) - 1) * dist x x' ^ α) :=
  h.swap.setLIntegral_enorm_sub_mul_dist_rpow_le hα hμ

end Basic

section Continuity

variable {X G : Type*} [MetricSpace X] [SeminormedAddCommGroup G]
  {K : X → X → G} {n : ℝ} {C : ℝ≥0} {δ : ℝ}

/-- A standard kernel is continuous off the diagonal. -/
theorem continuousOn_uncurry (h : IsStandardKernel K n C δ) :
    ContinuousOn (Function.uncurry K) {p : X × X | p.1 ≠ p.2} := by
  rintro ⟨x₀, y₀⟩ (hxy : x₀ ≠ y₀)
  refine ContinuousAt.continuousWithinAt ?_
  have hd : 0 < dist x₀ y₀ := dist_pos.2 hxy
  -- The two smoothness estimates bound the oscillation of `K` near `(x₀, y₀)` by `b`.
  set b : X × X → ℝ := fun p ↦ C * dist p.2 y₀ ^ δ / dist p.1 p.2 ^ (n + δ) +
    C * dist p.1 x₀ ^ δ / dist y₀ p.1 ^ (n + δ)
  have hδ := h.exponent_pos
  have hb : ContinuousAt b (x₀, y₀) := by
    refine ContinuousAt.add (ContinuousAt.div ?_ ?_ ?_) (ContinuousAt.div ?_ ?_ ?_)
    · exact continuousAt_const.mul
        ((continuous_snd.dist continuous_const).continuousAt.rpow_const (Or.inr hδ.le))
    · exact (continuous_fst.dist continuous_snd).continuousAt.rpow_const (Or.inl hd.ne')
    · exact (Real.rpow_pos_of_pos hd _).ne'
    · exact continuousAt_const.mul
        ((continuous_fst.dist continuous_const).continuousAt.rpow_const (Or.inr hδ.le))
    · exact (continuous_const.dist continuous_fst).continuousAt.rpow_const
        (Or.inl (dist_comm x₀ y₀ ▸ hd).ne')
    · exact (Real.rpow_pos_of_pos (dist_comm x₀ y₀ ▸ hd) _).ne'
  have hb0 : b (x₀, y₀) = 0 := by simp [b, Real.zero_rpow hδ.ne']
  have h₁ : ∀ᶠ p : X × X in 𝓝 (x₀, y₀), 2 * dist p.2 y₀ < dist p.1 p.2 :=
    ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa using hd)
  have h₂ : ∀ᶠ p : X × X in 𝓝 (x₀, y₀), 2 * dist p.1 x₀ < dist y₀ p.1 :=
    ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa [dist_comm] using hd)
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ (hb0 ▸ hb.tendsto)
  filter_upwards [h₁, h₂] with ⟨x, y⟩ hp₁ hp₂
  calc ‖K x y - K x₀ y₀‖ ≤ ‖K x y - K x y₀‖ + ‖K x y₀ - K x₀ y₀‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ b (x, y) := add_le_add
        ((le_add_of_nonneg_right (norm_nonneg _)).trans (h.norm_sub_add_norm_sub_le x y y₀ hp₁))
        ((le_add_of_nonneg_left (norm_nonneg _)).trans (h.norm_sub_add_norm_sub_le y₀ x x₀ hp₂))

/-- For fixed `x`, the kernel `y ↦ K x y` is continuous on every set avoiding `x`. -/
theorem continuousOn_of_notMem (h : IsStandardKernel K n C δ) {x : X} {s : Set X} (hx : x ∉ s) :
    ContinuousOn (K x) s :=
  -- Membership of `(x, y)` in the off-diagonal `{p | p.1 ≠ p.2}` is `x ≠ y` by definition.
  h.continuousOn_uncurry.comp (Continuous.prodMk_right x).continuousOn
    fun y hy ↦ show x ≠ y from fun hxy ↦ hx (hxy ▸ hy)

/-- In a real normed space the smoothness estimate holds also at half the distance
between the arguments, with no loss in the constant. -/
theorem norm_sub_add_norm_sub_le_of_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K : V → V → G} (h : IsStandardKernel K n C δ)
    {x y y' : V} (hy : 2 * dist y y' ≤ dist x y) :
    ‖K x y - K x y'‖ + ‖K y x - K y' x‖ ≤ C * dist y y' ^ δ / dist x y ^ (n + δ) := by
  by_cases hxy : x = y
  · have he : y = y' := dist_eq_zero.mp (le_antisymm (by rw [hxy, dist_self] at hy; linarith)
      dist_nonneg)
    subst y'
    simp only [sub_self, norm_zero, add_zero]
    positivity
  let s := ball y (dist x y / 2)
  have hs : closure s = closedBall y (dist x y / 2) :=
    closure_ball y (half_pos (dist_pos.2 hxy)).ne'
  have hx : x ∉ closure s := by
    rw [hs, mem_closedBall, not_le]
    exact half_lt_self (dist_pos.2 hxy)
  have hy' : y' ∈ closure s := by
    rw [hs, mem_closedBall, dist_comm]
    linarith
  refine le_on_closure (s := s) (f := fun z ↦ ‖K x y - K x z‖ + ‖K y x - K z x‖)
    (g := fun z ↦ C * dist y z ^ δ / dist x y ^ (n + δ)) ?_ ?_ ?_ hy'
  · intro z hz
    exact h.norm_sub_add_norm_sub_le x y z (by linarith [mem_ball'.1 hz])
  · exact (continuousOn_const.sub (h.continuousOn_of_notMem hx)).norm.add
      (continuousOn_const.sub (h.swap.continuousOn_of_notMem hx)).norm
  · exact (continuous_const.mul ((continuous_const.dist continuous_id).rpow_const
      (fun _ ↦ Or.inr h.exponent_pos.le))).div_const _ |>.continuousOn

/-- **The kernel integral converges on an open set where `f` vanishes.** If `f ∈ L²` vanishes almost
everywhere on an open set `U` and `x ∈ U`, then `y ↦ K x y • f y` is integrable. -/
theorem integrable_smul_of_isOpen
    {V 𝕜 F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]
    [SeminormedAddCommGroup 𝕜] [NormedAddCommGroup F] [SMulZeroClass 𝕜 F] [IsBoundedSMul 𝕜 F]
    {K : V → V → 𝕜} {C : ℝ≥0} {δ : ℝ} (h : IsStandardKernel K (Module.finrank ℝ V) C δ)
    {f : Lp F 2 μ} {U : Set V} (hU : IsOpen U) (hf : ∀ᵐ y ∂μ, y ∈ U → f y = 0)
    {x : V} (hx : x ∈ U) :
    Integrable (fun y ↦ K x y • f y) μ := by
  -- In dimension zero `U` is the whole space, so the integrand vanishes almost everywhere.
  rcases subsingleton_or_nontrivial V with hV | hV
  · refine (integrable_zero V F μ).congr ?_
    filter_upwards [hf] with y hy
    rw [hy (Subsingleton.elim y x ▸ hx), smul_zero, Pi.zero_apply]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x hx
  set n : ℝ := (Module.finrank ℝ V : ℝ)
  have hn : 0 < n := Nat.cast_pos.2 Module.finrank_pos
  -- Off `B(x, ε / 2)`, `y ↦ dist y x ^ (-n)` is square integrable.
  set S : Set V := (closedBall x (ε / 2))ᶜ
  have hg : MemLp (fun y ↦ dist y x ^ (-n)) 2 (μ.restrict S) := by
    -- Translate the bound for `‖y‖ ^ (-n)` off `closedBall 0 (ε / 2)` by `x`.
    have h0 := (memLp_norm_rpow_compl_closedBall_iff (mu := μ) (s := -n)
      (half_pos hε) (p := 2) ENNReal.ofNat_ne_top).2 (by rw [ENNReal.toReal_ofNat]; linarith)
    have hS : (fun y ↦ y - x) ⁻¹' (closedBall (0 : V) (ε / 2))ᶜ = S := by
      ext y
      simp [S, dist_eq_norm]
    simpa only [hS, dist_eq_norm, Function.comp_def] using h0.comp_measurePreserving
      ((measurePreserving_sub_right μ x).restrict_preimage measurableSet_closedBall.compl)
  -- On `Uᶜ ⊆ S` the size estimate bounds the integrand by `C dist y x ^ (-n) ‖f y‖`.
  have hUc : MeasurableSet Uᶜ := hU.isClosed_compl.measurableSet
  have hUS : Uᶜ ⊆ S :=
    compl_subset_compl.2 ((closedBall_subset_ball (half_lt_self hε)).trans hball)
  have hprod : IntegrableOn (fun y ↦ C * dist y x ^ (-n) * ‖f y‖) S μ :=
    (hg.const_mul (C : ℝ)).integrable_mul ((Lp.memLp f).restrict S).norm
  refine IntegrableOn.integrable_of_ae_notMem_eq_zero (s := Uᶜ) ?_ ?_
  · refine (hprod.mono_set hUS).mono' (((h.continuousOn_of_notMem
      (notMem_compl_iff.2 hx)).aestronglyMeasurable hUc).smul
        (Lp.aestronglyMeasurable f).restrict) ?_
    filter_upwards [ae_restrict_mem hUc] with y hy
    have hxy : x ≠ y := fun hxy ↦ hy (hxy ▸ hx)
    refine (norm_smul_le _ _).trans ?_
    gcongr
    rw [Real.rpow_neg dist_nonneg, ← div_eq_mul_inv, dist_comm]
    exact h.norm_le x y hxy
  · filter_upwards [hf] with y hy hyU
    rw [hy (not_not.1 hyU), smul_zero]

end Continuity

section Algebra

variable {X G : Type*} [PseudoMetricSpace X] {K K₁ K₂ : X → X → G} {n : ℝ} {C C₁ C₂ : ℝ≥0} {δ : ℝ}

/-- The sum of two standard kernels with the same exponents is a standard kernel. -/
theorem add [SeminormedAddCommGroup G]
    (h₁ : IsStandardKernel K₁ n C₁ δ) (h₂ : IsStandardKernel K₂ n C₂ δ) :
    IsStandardKernel (K₁ + K₂) n (C₁ + C₂) δ where
  exponent_pos := h₁.exponent_pos
  norm_le x y hxy := by
    rw [Pi.add_apply, Pi.add_apply, NNReal.coe_add, add_div]
    exact norm_add_le_of_le (h₁.norm_le x y hxy) (h₂.norm_le x y hxy)
  norm_sub_add_norm_sub_le x y y' hy := by
    simp only [Pi.add_apply, add_sub_add_comm, NNReal.coe_add, add_mul, add_div]
    linarith [norm_add_le (K₁ x y - K₁ x y') (K₂ x y - K₂ x y'),
      norm_add_le (K₁ y x - K₁ y' x) (K₂ y x - K₂ y' x), h₁.norm_sub_add_norm_sub_le x y y' hy,
      h₂.norm_sub_add_norm_sub_le x y y' hy]

/-- Negating a standard kernel preserves its constant and exponents. -/
theorem neg [SeminormedAddCommGroup G] (h : IsStandardKernel K n C δ) :
    IsStandardKernel (-K) n C δ where
  exponent_pos := h.exponent_pos
  norm_le x y hxy := by simpa only [Pi.neg_apply, norm_neg] using h.norm_le x y hxy
  norm_sub_add_norm_sub_le x y y' hy := by
    simpa only [Pi.neg_apply, neg_sub_neg, norm_sub_rev] using h.norm_sub_add_norm_sub_le x y y' hy

/-- The difference of two standard kernels with the same exponents is a standard kernel. -/
theorem sub [SeminormedAddCommGroup G]
    (h₁ : IsStandardKernel K₁ n C₁ δ) (h₂ : IsStandardKernel K₂ n C₂ δ) :
    IsStandardKernel (K₁ - K₂) n (C₁ + C₂) δ := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-- Scaling a standard kernel multiplies its constant by `‖c‖₊`. -/
theorem smul {𝕜 : Type*} [SeminormedAddGroup 𝕜] [SeminormedAddGroup G]
    [DistribSMul 𝕜 G] [IsBoundedSMul 𝕜 G]
    (h : IsStandardKernel K n C δ) (c : 𝕜) :
    IsStandardKernel (c • K) n (‖c‖₊ * C) δ where
  exponent_pos := h.exponent_pos
  norm_le x y hxy := by
    rw [Pi.smul_apply, Pi.smul_apply, NNReal.coe_mul, coe_nnNorm, mul_div_assoc]
    exact (norm_smul_le c _).trans (mul_le_mul_of_nonneg_left (h.norm_le x y hxy) (norm_nonneg c))
  norm_sub_add_norm_sub_le x y y' hy := by
    simp only [Pi.smul_apply, ← smul_sub, NNReal.coe_mul, coe_nnNorm, mul_assoc, mul_div_assoc]
    calc ‖c • (K x y - K x y')‖ + ‖c • (K y x - K y' x)‖
        ≤ ‖c‖ * ‖K x y - K x y'‖ + ‖c‖ * ‖K y x - K y' x‖ :=
          add_le_add (norm_smul_le c _) (norm_smul_le c _)
      _ = ‖c‖ * (‖K x y - K x y'‖ + ‖K y x - K y' x‖) := (mul_add _ _ _).symm
      _ ≤ ‖c‖ * (C * (dist y y' ^ δ / dist x y ^ (n + δ))) :=
          mul_le_mul_of_nonneg_left
            (by simpa only [mul_div_assoc] using h.norm_sub_add_norm_sub_le x y y' hy)
            (norm_nonneg c)

/-- Taking the adjoint transpose `(x, y) ↦ star (K y x)` preserves a standard kernel. -/
theorem star_swap [SeminormedAddCommGroup G] [StarAddMonoid G] [NormedStarGroup G]
    (h : IsStandardKernel K n C δ) :
    IsStandardKernel (fun x y ↦ star (K y x)) n C δ where
  exponent_pos := h.exponent_pos
  norm_le x y hxy := by simpa only [norm_star] using h.swap.norm_le x y hxy
  norm_sub_add_norm_sub_le x y y' hy := by
    simpa only [← star_sub, norm_star] using h.swap.norm_sub_add_norm_sub_le x y y' hy

end Algebra

end IsStandardKernel

/-- **The smoothness estimate for a difference kernel.** If `k` satisfies the one-variable estimate
`‖k a - k b‖ ≤ c ‖a - b‖ ^ δ / ‖b‖ ^ e` whenever `2 ‖a - b‖ < ‖b‖`, then the kernel
`(x, y) ↦ k (x - y)` satisfies the smoothness estimate in both variables with the constant `2 c`,
as in the field `TauCeti.IsStandardKernel.norm_sub_add_norm_sub_le`. -/
theorem norm_sub_add_norm_sub_le_of_norm_sub_le {X E : Type*} [SeminormedAddCommGroup X]
    [SeminormedAddGroup E] {k : X → E} {c δ e : ℝ}
    (hk : ∀ a b, 2 * ‖a - b‖ < ‖b‖ → ‖k a - k b‖ ≤ c * ‖a - b‖ ^ δ / ‖b‖ ^ e) {x y y' : X}
    (hy : 2 * dist y y' < dist x y) :
    ‖k (x - y) - k (x - y')‖ + ‖k (y - x) - k (y' - x)‖ ≤
      2 * c * dist y y' ^ δ / dist x y ^ e := by
  have b₁ := hk (x - y') (x - y) (by rwa [sub_sub_sub_cancel_left, ← dist_eq_norm, ← dist_eq_norm])
  have b₂ := hk (y' - x) (y - x) (by
    rwa [sub_sub_sub_cancel_right, ← dist_eq_norm, ← dist_eq_norm, dist_comm y' y, dist_comm y x])
  rw [sub_sub_sub_cancel_left, norm_sub_rev (k _), ← dist_eq_norm y, ← dist_eq_norm x] at b₁
  rw [sub_sub_sub_cancel_right, norm_sub_rev (k _), ← dist_eq_norm y', ← dist_eq_norm y,
    dist_comm y' y, dist_comm y x] at b₂
  exact (add_le_add b₁ b₂).trans_eq (by ring)

end IsStandardKernel

section Pi

variable {ι G : Type*} [Fintype ι] [SeminormedAddGroup G]

/-- **The standard smoothness estimate implies Hörmander's condition** on `ℝⁿ = ι → ℝ`, with the
sup norm and Lebesgue measure. If `δ > 0` and

`‖K x y - K x y'‖ ≤ C dist y y' ^ δ dist x y' ^ (-(n + δ))` whenever `dist x y' > 2 dist y y'`,

then `∫_{dist x y' > 2 dist y y'} ‖K x y - K x y'‖ dx ≤ 4ⁿ C / (2^δ - 1)`. -/
theorem setLIntegral_enorm_sub_le_of_norm_sub_le_mul_rpow_pi {K : (ι → ℝ) → (ι → ℝ) → G}
    {y y' : ι → ℝ} {C : ℝ≥0} {δ : ℝ} (hδ : 0 < δ)
    (hK : ∀ x, 2 * dist y y' < dist x y' →
      ‖K x y - K x y'‖ ≤ C * (dist y y' ^ δ * dist x y' ^ (-(Fintype.card ι + δ)))) :
    ∫⁻ x in {x | 2 * dist y y' < dist x y'}, ‖K x y - K x y'‖ₑ ≤
      C * ENNReal.ofReal (4 ^ Fintype.card ι / (2 ^ δ - 1)) := by
  -- Closed balls in the sup norm are cubes, of volume `(2r)ⁿ = 2ⁿ rⁿ`.
  have hμ (r : ℝ) (hr : 0 < r) : volume (closedBall y' r) ≤
      ENNReal.ofReal (2 ^ Fintype.card ι) * ENNReal.ofReal (r ^ (Fintype.card ι : ℝ)) := by
    rw [Real.volume_pi_closedBall y' hr.le, ← ENNReal.ofReal_mul (by positivity),
      Real.rpow_natCast, mul_pow]
  have h4 : (2 : ℝ) ^ Fintype.card ι * (2 ^ (Fintype.card ι : ℝ) / (2 ^ δ - 1)) =
      4 ^ Fintype.card ι / (2 ^ δ - 1) := by
    rw [Real.rpow_natCast, ← mul_div_assoc, ← mul_pow]
    norm_num
  refine (setLIntegral_enorm_sub_le_of_norm_sub_le_mul_rpow hμ hδ hK).trans
    (le_of_eq ?_)
  rw [mul_assoc, ← ENNReal.ofReal_mul (by positivity), h4]

end Pi

end TauCeti

namespace ContinuousLinearMap

open MeasureTheory Metric Set TauCeti
open scoped ENNReal NNReal

variable {ι : Type*} [Fintype ι] {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The Calderón–Zygmund theorem** for an operator with a standard kernel. Let `T` be a bounded
linear operator on `L²(ℝⁿ)` such that `T b x = ∫ K x y (b y) dy` for almost every `x` off any
closed ball outside which `b` vanishes, where for some `δ > 0` the kernel `K` satisfies the
standard smoothness estimate

`‖K x y - K x y'‖ ≤ C dist y y' ^ δ dist x y' ^ (-(n + δ))` whenever `dist x y' > 2 dist y y'`.

Then for every `f ∈ L²` and every `t`,

`t · |{‖T f‖ > t}| ≤ (2ⁿ (4 ‖T‖² + 1) + 4 · 4ⁿ C / (2^δ - 1)) ‖f‖₁`. -/
theorem mul_volume_lt_enorm_le_of_norm_sub_le_mul_rpow
    (T : Lp E 2 (volume : Measure (ι → ℝ)) →L[ℝ] Lp F 2 (volume : Measure (ι → ℝ)))
    {K : (ι → ℝ) → (ι → ℝ) → E →L[ℝ] F} (hKm : StronglyMeasurable (Function.uncurry K))
    {C : ℝ≥0} {δ : ℝ} (hδ : 0 < δ)
    (hK : ∀ x y y', 2 * dist y y' < dist x y' →
      ‖K x y - K x y'‖ ≤ C * (dist y y' ^ δ * dist x y' ^ (-(Fintype.card ι + δ))))
    (hrep : ∀ (b : Lp E 2 (volume : Measure (ι → ℝ))) (y : ι → ℝ) (r : ℝ),
      (∀ᵐ x, x ∉ closedBall y r → b x = 0) →
        ∀ᵐ x, x ∉ closedBall y r → T b x = ∫ z, K x z (b z))
    (f : Lp E 2 (volume : Measure (ι → ℝ))) (t : ℝ≥0∞) :
    t * volume {x | t < ‖T f x‖ₑ} ≤
      (2 ^ Fintype.card ι * (4 * ‖T‖ₑ ^ 2 + 1) +
        4 * (C * ENNReal.ofReal (4 ^ Fintype.card ι / (2 ^ δ - 1)))) * ∫⁻ x, ‖f x‖ₑ := by
  exact mul_volume_lt_enorm_le_of_hormander T hKm
    (fun _ _ => setLIntegral_enorm_sub_le_of_norm_sub_le_mul_rpow_pi hδ fun x => hK x _ _)
    hrep f t

end ContinuousLinearMap
