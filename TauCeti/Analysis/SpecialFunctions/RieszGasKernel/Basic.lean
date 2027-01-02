/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Operations
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import TauCeti.Analysis.MeanInequalities.Pow
import TauCeti.Analysis.PositiveDefinite.Kernel.NormRpow.Integral

/-!
# The interaction kernel of Coulomb and Riesz gases

The interaction kernel of a Riesz gas with exponent `s` is `g(x) = ‖x‖ ^ (-s) / s` for `s ≠ 0`
and `g(x) = -log ‖x‖` for `s = 0`. It takes values in `EReal`, with `g(0) = ⊤` for `0 ≤ s`. The
Coulomb case is `s = d - 2` in dimension `d`. For `s < 0` the kernel is real-valued and bounded
above, and for `s = 0` it is the logarithmic kernel.

For `-2 < s < 0` the kernel is conditionally strictly positive definite: against the difference
`μ - ν` of two finite measures of equal mass with moments of order `-s`, its double integral is
nonnegative, and it vanishes only when `μ = ν`. This is the strict convexity of the energy behind
the uniqueness of equilibrium measures. Since `g(x) = ‖x‖ ^ (-s) / s` with `s < 0`, it is the
conditional strict negative definiteness of `‖x - y‖ ^ α`, `0 < α < 2`, from
`TauCeti.Analysis.PositiveDefinite.Kernel.NormRpow.Integral`.

## Main definitions

* `TauCeti.gasKernel s x`: the kernel `g(x)`, in `EReal`.
* `TauCeti.gasKernel.kappa s`: the constant `κ_s = max 1 (2 ^ (-s - 1))`, which is `1` for
  `-1 ≤ s` and `2 ^ (-s - 1)` for `s ≤ -1`.

## Main statements

* `TauCeti.toReal_gasKernel_smul`: for `s ≠ 0`, the real representative of the kernel is
  homogeneous, `g(c • x) = ‖c‖ ^ (-s) * g(x)`.
* `TauCeti.kappa_mul_gasKernel_add_le_gasKernel_sub`: for `s < 0`,
  `κ_s (g(x) + g(y)) ≤ g(x - y)`.
* `TauCeti.toENNReal_gasKernel_of_pos`: for `0 < s`, the kernel as an extended nonnegative real is
  `s⁻¹ ‖x‖ₑ ^ (-s)`, including at the pole.
* `TauCeti.min_gasKernel_sub_log_two_le`: for `s = 0`, `min (g(x)) (g(y)) - log 2 ≤ g(x - y)`.
* `TauCeti.integral_gasKernel_sub_nonneg`, `TauCeti.integral_gasKernel_sub_eq_zero_iff`: for
  `-2 < s < 0`, `∫∫ g(x - y) d(μ - ν)(x) d(μ - ν)(y) ≥ 0`, with equality only for
  `μ = ν`.

## References

* S. Serfaty, *Lectures on Coulomb and Riesz gases*, 2024, arXiv:2407.21194. The two lower
  bounds are [Remark 2.3, (2.1.1)], p. 31, and the positive definiteness is [Lemma 2.1], p. 30.
* S. V. Borodachov, D. P. Hardin and E. B. Saff, *Discrete Energy on Rectifiable Sets*, Springer,
  2019, Theorem 4.4.8, p. 158.
-/

public section

noncomputable section

open scoped ENNReal

namespace TauCeti

section Seminormed

variable {E : Type*} [SeminormedAddGroup E]

open Classical in
/-- The interaction kernel `g(x) = ‖x‖ ^ (-s) / s` for `s ≠ 0` and `g(x) = -log ‖x‖` for `s = 0`,
with `g(0) = ⊤` when `0 ≤ s`. -/
def gasKernel (s : ℝ) (x : E) : EReal :=
  if 0 ≤ s ∧ x = 0 then ⊤
  else if s = 0 then ((-Real.log ‖x‖ : ℝ) : EReal)
  else ((‖x‖ ^ (-s) / s : ℝ) : EReal)

/-- The gas kernel is measurable, including at the pole. -/
@[fun_prop] theorem measurable_gasKernel [MeasurableSpace E] [OpensMeasurableSpace E]
    [MeasurableSingletonClass E] (s : ℝ) :
    Measurable (gasKernel s : E → EReal) := by
  classical
  unfold gasKernel
  refine Measurable.ite ((MeasurableSet.const _).inter (measurableSet_singleton 0))
    measurable_const ?_
  by_cases hs : s = 0 <;> simp only [hs, ite_true, ite_false] <;> fun_prop

/-- For `0 ≤ s`, the kernel is `⊤` at `0`. -/
@[simp]
theorem gasKernel_apply_zero_of_nonneg {s : ℝ} (hs : 0 ≤ s) : gasKernel s (0 : E) = ⊤ := by
  rw [gasKernel, ite_eq_left ⟨hs, rfl⟩]

/-- For `x ≠ 0`, the logarithmic kernel is `g(x) = -log ‖x‖`. -/
@[simp]
theorem gasKernel_zero_apply_of_ne_zero {x : E} (hx : x ≠ 0) :
    gasKernel 0 x = ((-Real.log ‖x‖ : ℝ) : EReal) := by
  rw [gasKernel, ite_eq_right fun h => hx h.2, ite_eq_left rfl]

/-- For `s < 0`, the kernel is real-valued: `g(x) = ‖x‖ ^ (-s) / s`. -/
@[simp]
theorem gasKernel_of_neg {s : ℝ} (hs : s < 0) (x : E) :
    gasKernel s x = ((‖x‖ ^ (-s) / s : ℝ) : EReal) := by
  rw [gasKernel, ite_eq_right fun h => hs.not_ge h.1, ite_eq_right hs.ne]

/-- For `s ≠ 0` and `x ≠ 0`, the kernel is `g(x) = ‖x‖ ^ (-s) / s`. -/
@[simp]
theorem gasKernel_of_ne_zero {s : ℝ} (hs : s ≠ 0) {x : E} (hx : x ≠ 0) :
    gasKernel s x = ((‖x‖ ^ (-s) / s : ℝ) : EReal) := by
  rw [gasKernel, ite_eq_right fun h => hx h.2, ite_eq_right hs]

/-- The real representative of the logarithmic kernel, including its value at zero. -/
@[simp] theorem toReal_gasKernel_zero (x : E) :
    (gasKernel 0 x).toReal = -Real.log ‖x‖ := by
  by_cases hx : x = 0 <;> simp [hx]

/-- The real representative of the power kernel at every point. -/
@[simp] theorem toReal_gasKernel_of_ne_zero {s : ℝ} (hs : s ≠ 0) (x : E) :
    (gasKernel s x).toReal = ‖x‖ ^ (-s) / s := by
  by_cases hx : x = 0
  · rcases lt_or_ge s 0 with hn | hn
    · simp [gasKernel_of_neg hn]
    · simp [hx, hn, Real.zero_rpow (neg_ne_zero.mpr hs)]
  · simp [gasKernel_of_ne_zero hs hx]

/-- For `s ≠ 0`, the real representative of the kernel is homogeneous of degree `-s`. This
includes `c = 0` and the pole, where both sides vanish. -/
theorem toReal_gasKernel_smul {𝕜 : Type*} [SeminormedAddGroup 𝕜] [SMul 𝕜 E]
    [NormSMulClass 𝕜 E]
    {s : ℝ} (hs : s ≠ 0) (c : 𝕜) (x : E) :
    (gasKernel s (c • x)).toReal = ‖c‖ ^ (-s) * (gasKernel s x).toReal := by
  rw [toReal_gasKernel_of_ne_zero hs, toReal_gasKernel_of_ne_zero hs, norm_smul,
    Real.mul_rpow (norm_nonneg c) (norm_nonneg x), mul_div_assoc]

/-- The real representative vanishes at the pole for every exponent. -/
@[simp] theorem toReal_gasKernel_apply_zero (s : ℝ) :
    (gasKernel s (0 : E)).toReal = 0 := by
  rcases lt_or_ge s 0 with hs | hs
  · simp [gasKernel_of_neg hs, Real.zero_rpow (neg_ne_zero.mpr hs.ne)]
  · simp [hs]

/-- Away from the pole, the real representative recovers the extended kernel. -/
@[simp] theorem coe_toReal_gasKernel (s : ℝ) {x : E} (hx : x ≠ 0) :
    ((gasKernel s x).toReal : EReal) = gasKernel s x := by
  rcases eq_or_ne s 0 with rfl | hs
  · rw [gasKernel_zero_apply_of_ne_zero hx, EReal.toReal_coe]
  · rw [gasKernel_of_ne_zero hs hx, EReal.toReal_coe]

/-- For positive exponents the gas kernel is nonnegative. -/
theorem gasKernel_nonneg {s : ℝ} (hs : 0 < s) (x : E) : 0 ≤ gasKernel s x := by
  by_cases hx : x = 0
  · simp [hx, hs.le]
  rw [gasKernel_of_ne_zero hs.ne' hx]
  exact EReal.coe_nonneg.mpr (div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hs.le)

/-- The gas kernel is even, including at the pole. -/
@[simp] theorem gasKernel_neg (s : ℝ) (x : E) : gasKernel s (-x) = gasKernel s x := by
  by_cases hx : x = 0
  · simp [hx]
  · simp [gasKernel, hx, neg_ne_zero.mpr hx]

/-- For `1 ≤ ‖z‖`, the absolute value of the real kernel is bounded by `C * ‖z‖ ^ β`
for some `C ≥ 0` independent of `z`. Any `β ≥ -s` works, with `β > 0` required when `s = 0`. -/
theorem exists_norm_toReal_gasKernel_le_mul_rpow {s β : ℝ}
    (hβ : -s ≤ β) (hlog : s = 0 → 0 < β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : E, 1 ≤ ‖z‖ → ‖(gasKernel s z).toReal‖ ≤ C * ‖z‖ ^ β := by
  by_cases hs0 : s = 0
  · subst s
    have hpos := hlog rfl
    refine ⟨β⁻¹, by positivity, fun z hz ↦ ?_⟩
    rw [toReal_gasKernel_zero, norm_neg, Real.norm_of_nonneg (Real.log_nonneg hz),
      inv_mul_eq_div]
    exact Real.log_le_rpow_div (norm_nonneg z) hpos
  · refine ⟨|s|⁻¹, by positivity, fun z hz ↦ ?_⟩
    rw [toReal_gasKernel_of_ne_zero hs0, norm_div, Real.norm_eq_abs s,
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _), inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hz hβ) (abs_nonneg _)

namespace gasKernel

/-- The constant `κ_s = max 1 (2 ^ (-s - 1))`: it is `1` for `-1 ≤ s` and `2 ^ (-s - 1)` for
`s ≤ -1`. -/
def kappa (s : ℝ) : ℝ :=
  max 1 ((2 : ℝ) ^ (-s - 1))

/-- The constant `κ_s` is at least `1`. -/
theorem one_le_kappa (s : ℝ) : 1 ≤ kappa s :=
  le_max_left _ _

/-- For `-1 ≤ s`, `κ_s = 1`. -/
@[simp]
theorem kappa_of_neg_one_le {s : ℝ} (hs : -1 ≤ s) : kappa s = 1 :=
  max_eq_left (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith))

/-- For `s ≤ -1`, `κ_s = 2 ^ (-s - 1)`. -/
@[simp]
theorem kappa_of_le_neg_one {s : ℝ} (hs : s ≤ -1) : kappa s = (2 : ℝ) ^ (-s - 1) :=
  max_eq_right (Real.one_le_rpow one_le_two (by linarith))

end gasKernel

open gasKernel in
/-- **Lower bound of the kernel for `s < 0`**: `κ_s (g(x) + g(y)) ≤ g(x - y)`. Equivalently,
`‖x - y‖ ^ (-s) ≤ κ_s (‖x‖ ^ (-s) + ‖y‖ ^ (-s))`. -/
theorem kappa_mul_gasKernel_add_le_gasKernel_sub {s : ℝ} (hs : s < 0) (x y : E) :
    (kappa s : EReal) * (gasKernel s x + gasKernel s y) ≤ gasKernel s (x - y) := by
  simp only [gasKernel_of_neg hs]
  norm_cast
  rw [← add_div, ← mul_div_assoc, div_le_div_right_of_neg hs]
  have hsub : ‖x - y‖ ^ (-s) ≤ (‖x‖ + ‖y‖) ^ (-s) :=
    Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le x y) (by linarith)
  refine hsub.trans ?_
  rcases le_total (-1) s with h | h
  · -- for `-s ≤ 1` the map `t ↦ t ^ (-s)` is subadditive
    exact (Real.rpow_add_le_add_rpow (norm_nonneg x) (norm_nonneg y) (by linarith)
      (by linarith)).trans (le_mul_of_one_le_left (by positivity) (one_le_kappa s))
  · -- for `1 ≤ -s` this is the power mean inequality
    rw [kappa_of_le_neg_one h]
    exact Real.rpow_add_le_mul_rpow_add_rpow (norm_nonneg x) (norm_nonneg y) (by linarith)

end Seminormed

section Normed

variable {E : Type*} [NormedAddGroup E]

/-- For `0 < s`, the kernel as an extended nonnegative real is `s⁻¹ ‖x‖ₑ ^ (-s)` at every point,
including the pole, where both sides are `∞`. -/
theorem toENNReal_gasKernel_of_pos {s : ℝ} (hs : 0 < s) (x : E) :
    (gasKernel s x).toENNReal = ENNReal.ofReal s⁻¹ * ‖x‖ₑ ^ (-s) := by
  by_cases hx : x = 0
  · subst x
    simp [hs.le, hs]
  rw [gasKernel_of_ne_zero hs.ne' hx, EReal.toENNReal_of_ne_top (EReal.coe_ne_top _),
    EReal.toReal_coe, ← ofReal_norm x,
    ENNReal.ofReal_rpow_of_pos (norm_pos_iff.mpr hx), ENNReal.ofReal_div_of_pos hs,
    ENNReal.ofReal_inv_of_pos hs, ENNReal.div_eq_inv_mul]

/-- **Lower bound of the logarithmic kernel**: `min (g(x)) (g(y)) - log 2 ≤ g(x - y)` for
`s = 0`. -/
theorem min_gasKernel_sub_log_two_le (x y : E) :
    min (gasKernel 0 x) (gasKernel 0 y) - (Real.log 2 : ℝ) ≤ gasKernel 0 (x - y) := by
  rcases eq_or_ne (x - y) 0 with hxy | hxy
  · rw [hxy, gasKernel_apply_zero_of_nonneg le_rfl]
    exact le_top
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.2 hxy
  -- if `‖z‖` bounds `‖x‖` and `‖y‖`, then `‖x - y‖ ≤ 2 ‖z‖`, so `g(z) - log 2 ≤ g(x - y)`
  have key : ∀ z : E, ‖x‖ ≤ ‖z‖ → ‖y‖ ≤ ‖z‖ →
      gasKernel 0 z - (Real.log 2 : ℝ) ≤ gasKernel 0 (x - y) := by
    intro z hx hy
    have h2 : ‖x - y‖ ≤ 2 * ‖z‖ := by linarith [norm_sub_le x y]
    have hz : 0 < ‖z‖ := by linarith
    have hlog := Real.log_le_log hpos h2
    rw [Real.log_mul two_ne_zero hz.ne'] at hlog
    rw [gasKernel_zero_apply_of_ne_zero (norm_pos_iff.1 hz),
      gasKernel_zero_apply_of_ne_zero hxy, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    linarith
  rcases le_total ‖x‖ ‖y‖ with h | h
  · exact (EReal.sub_le_sub (min_le_right _ _) le_rfl).trans (key y h le_rfl)
  · exact (EReal.sub_le_sub (min_le_left _ _) le_rfl).trans (key x le_rfl h)

end Normed

section PositiveDefinite

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {s : ℝ}

/-- For `s < 0` and finite measures with moments of order `-s`, the energy combination of the
iterated integrals of `‖x - y‖ ^ (-s) / s` is the combination of the product integrals of
`‖x - y‖ ^ (-s)`, divided by `s`. -/
private theorem integral_gasKernel_sub_eq_div (hs0 : s < 0) {μ ν : Measure E}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμ : Integrable (fun x ↦ ‖x‖ ^ (-s)) μ)
    (hν : Integrable (fun x ↦ ‖x‖ ^ (-s)) ν) :
    (∫ x, ∫ y, ‖x - y‖ ^ (-s) / s ∂μ ∂μ) + (∫ x, ∫ y, ‖x - y‖ ^ (-s) / s ∂ν ∂ν) -
        2 * ∫ x, ∫ y, ‖x - y‖ ^ (-s) / s ∂ν ∂μ =
      ((∫ z, ‖z.1 - z.2‖ ^ (-s) ∂μ.prod μ) + (∫ z, ‖z.1 - z.2‖ ^ (-s) ∂ν.prod ν) -
        2 * ∫ z, ‖z.1 - z.2‖ ^ (-s) ∂μ.prod ν) / s := by
  have hα : 0 ≤ -s := by linarith
  simp only [integral_div]
  rw [← integral_prod _ (integrable_norm_sub_rpow_prod hα hμ hμ),
    ← integral_prod _ (integrable_norm_sub_rpow_prod hα hν hν),
    ← integral_prod _ (integrable_norm_sub_rpow_prod hα hμ hν)]
  ring

/-- **Conditional positive definiteness of the gas kernel for `-2 < s < 0`.** For finite
measures `μ` and `ν` of equal mass with moments of order `-s`, the double integral of the kernel
`g(x - y) = ‖x - y‖ ^ (-s) / s` against `(μ - ν) ⊗ (μ - ν)` is nonnegative. -/
theorem integral_gasKernel_sub_nonneg (hs : -2 < s) (hs0 : s < 0) {μ ν : Measure E}
    [IsFiniteMeasure μ] (hmass : μ Set.univ = ν Set.univ)
    (hμ : Integrable (fun x ↦ ‖x‖ ^ (-s)) μ) (hν : Integrable (fun x ↦ ‖x‖ ^ (-s)) ν) :
    0 ≤ (∫ x, ∫ y, ‖x - y‖ ^ (-s) / s ∂μ ∂μ) + (∫ x, ∫ y, ‖x - y‖ ^ (-s) / s ∂ν ∂ν) -
      2 * ∫ x, ∫ y, ‖x - y‖ ^ (-s) / s ∂ν ∂μ := by
  have : IsFiniteMeasure ν := ⟨hmass ▸ measure_lt_top μ Set.univ⟩
  have h := integral_norm_sub_rpow_add_le hmass (neg_pos.2 hs0) (by linarith) hμ hν
  rw [integral_gasKernel_sub_eq_div hs0 hμ hν]
  exact div_nonneg_of_nonpos (by linarith) hs0.le

/-- **Conditional strict positive definiteness of the gas kernel for `-2 < s < 0`.** For finite
measures `μ` and `ν` of equal mass with moments of order `-s`, the double integral of the kernel
`g(x - y) = ‖x - y‖ ^ (-s) / s` against `(μ - ν) ⊗ (μ - ν)` vanishes only when `μ = ν`. -/
theorem integral_gasKernel_sub_eq_zero_iff (hs : -2 < s) (hs0 : s < 0) {μ ν : Measure E}
    [IsFiniteMeasure μ] (hmass : μ Set.univ = ν Set.univ)
    (hμ : Integrable (fun x ↦ ‖x‖ ^ (-s)) μ) (hν : Integrable (fun x ↦ ‖x‖ ^ (-s)) ν) :
    (∫ x, ∫ y, ‖x - y‖ ^ (-s) / s ∂μ ∂μ) + (∫ x, ∫ y, ‖x - y‖ ^ (-s) / s ∂ν ∂ν) -
      2 * ∫ x, ∫ y, ‖x - y‖ ^ (-s) / s ∂ν ∂μ = 0 ↔ μ = ν := by
  have : IsFiniteMeasure ν := ⟨hmass ▸ measure_lt_top μ Set.univ⟩
  rw [integral_gasKernel_sub_eq_div hs0 hμ hν, div_eq_zero_iff, or_iff_left hs0.ne, sub_eq_zero]
  exact integral_norm_sub_rpow_add_eq_iff hmass (neg_pos.2 hs0) (by linarith) hμ hν

end PositiveDefinite

end TauCeti
