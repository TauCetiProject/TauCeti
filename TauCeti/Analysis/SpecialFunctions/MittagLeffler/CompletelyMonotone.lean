/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CompletelyMonotone.Laplace.Representation
public import TauCeti.Analysis.SpecialFunctions.MittagLeffler.Basic
import Mathlib.MeasureTheory.Group.Convolution
import TauCeti.Analysis.CompletelyMonotone.Bernstein.HausdorffBernsteinWidder
import TauCeti.Analysis.CompletelyMonotone.Bernstein.Power
import TauCeti.Analysis.CompletelyMonotone.Laplace.NegativeMoment
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# Complete monotonicity of the Mittag-Leffler functions

For `0 < α ≤ 1` and `β ≥ α` the function `x ↦ E_{α,β}(-x)` is completely monotone on `[0, ∞)`:
it is the Laplace transform of a finite measure `μ` on `[0, ∞)` with the moments
`∫ p ^ k dμ(p) = k! / Γ(α k + β)`. For `β = 1` the measure is a probability measure and the
complete monotonicity of `x ↦ E_α(-x)` is Pollard's theorem. In particular
`E_{α,β}` is positive on the real line and `E_{α,β}(-x) ≤ 1 / Γ(β)` for `x ≥ 0`, and the relaxation
functions `t ↦ E_{α,β}(-c t ^ α)`, `c ≥ 0`, are continuous and completely monotone.

Both hypotheses on the parameters are needed: `E_{2,1}(-x) = cos √x` and `E_{1,0}(-x) = -x e ^ (-x)`
take negative values on `[0, ∞)`.

## Implementation notes

A measure is characterized here by its moments: a measure with the moments `k! / Γ(α k + β)`
integrates `p ↦ e ^ (z p)` to `E_{α,β}(z)` for every complex `z`. The measure is built from the
one-sided stable law `σ` of index `α`, whose Laplace transform is `s ↦ e ^ (-s ^ α)` and whose
negative moments are `∫ s ^ (-q) dσ(s) = Γ(q / α + 1) / Γ(q + 1)`. The image of
`α s ^ (-α) dσ(s)` under `s ↦ s ^ (-α)` has the moments for `β = α`. For `β > α` they are obtained
by multiplying with an independent variable `T ^ α`, where `T` has the law `Beta(α, β - α)`, since
the moments of `T ^ α` are `Γ(α k + α) Γ(β) / (Γ(α) Γ(α k + β))`.

## Main results

* `TauCeti.mittagLeffler_eq_integral_exp_mul`, `TauCeti.re_mittagLeffler_eq_integral_exp_mul`: a
  measure with the moments `k! / Γ(α k + β)` has the exponential integrals `E_{α,β}(z)`, for complex
  and for real arguments.
* `TauCeti.exists_representsLaplace_mittagLeffler_neg`: the measure with Laplace transform
  `x ↦ E_{α,β}(-x)` and its moments.
* `TauCeti.exists_isProbabilityMeasure_representsLaplace_mittagLeffler_neg`: for `β = 1` it is a
  probability measure.
* `TauCeti.isCompletelyMonotone_mittagLeffler_neg_of_le`,
  `TauCeti.isCompletelyMonotone_mittagLeffler_neg`: complete monotonicity for `β ≥ α`, and
  Pollard's theorem.
* `TauCeti.isContinuousCompletelyMonotoneOnIoi_mittagLeffler_neg_mul_rpow`: complete monotonicity
  of `t ↦ E_{α,β}(-c t ^ α)`.
* `TauCeti.re_mittagLeffler_pos`, `TauCeti.re_mittagLeffler_neg_le_inv_Gamma`: `0 < E_{α,β}(x)` for
  real `x`, and `E_{α,β}(-x) ≤ 1 / Γ(β)` for `x ≥ 0`.

## References

* R. Gorenflo, A. A. Kilbas, F. Mainardi and S. V. Rogosin, *Mittag-Leffler Functions, Related
  Topics and Applications*, Springer Monographs in Mathematics, Springer, Berlin, 2014,
  Proposition 3.23 and (3.7.31)–(3.7.36), pp. 47–48, and §4.10.2, pp. 85–86.
* H. Pollard, *The completely monotonic character of the Mittag-Leffler function `E_a(-x)`*,
  Bull. Amer. Math. Soc. 54 (1948), 1115–1116.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Nat

namespace TauCeti

/-- For `0 < α`, a measure `μ` on `[0, ∞)` with the moments `∫ p ^ k dμ(p) = k! / Γ(α k + β)`
satisfies `∫ e ^ (z p) dμ(p) = E_{α,β}(z)` for every complex `z`. -/
theorem mittagLeffler_eq_integral_exp_mul {α β : ℝ} (hα : 0 < α) {μ : Measure ℝ≥0}
    (hint : ∀ k : ℕ, Integrable (fun p : ℝ≥0 ↦ (p : ℝ) ^ k) μ)
    (hmom : ∀ k : ℕ, ∫ p, (p : ℝ) ^ k ∂μ = k ! / Real.Gamma (α * k + β)) (z : ℂ) :
    mittagLeffler α β z = ∫ p : ℝ≥0, Complex.exp (z * (p : ℝ)) ∂μ := by
  have hF (k : ℕ) : Integrable (fun p : ℝ≥0 ↦ z ^ k / k ! * ((p : ℝ) ^ k : ℝ)) μ :=
    (hint k).ofReal.const_mul _
  have hterm (k : ℕ) : ∫ p : ℝ≥0, z ^ k / k ! * ((p : ℝ) ^ k : ℝ) ∂μ =
      z ^ k / Complex.Gamma (α * k + β) := by
    rw [integral_const_mul, integral_complex_ofReal, hmom, Complex.ofReal_div,
      ← Complex.Gamma_ofReal]
    push_cast
    exact div_mul_div_cancel₀ (by positivity)
  have hsum : Summable fun k : ℕ ↦ ∫ p : ℝ≥0, ‖z ^ k / k ! * ((p : ℝ) ^ k : ℝ)‖ ∂μ := by
    refine (hasSum_re_mittagLeffler hα β ‖z‖).summable.congr fun k ↦ ?_
    simp only [norm_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_real,
      NNReal.norm_eq]
    rw [integral_const_mul, hmom, div_mul_div_cancel₀ (by positivity)]
  have h := hasSum_integral_of_summable_integral_norm hF hsum
  simp_rw [hterm] at h
  rw [(hasSum_mittagLeffler hα β z).unique h]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  simp only [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div, mul_pow, div_mul_eq_mul_div,
    Complex.ofReal_pow]

/-- For `0 < α`, a measure `μ` on `[0, ∞)` with the moments `∫ p ^ k dμ(p) = k! / Γ(α k + β)`
satisfies `∫ e ^ (x p) dμ(p) = E_{α,β}(x)` for every real `x`. -/
theorem re_mittagLeffler_eq_integral_exp_mul {α β : ℝ} (hα : 0 < α) {μ : Measure ℝ≥0}
    (hint : ∀ k : ℕ, Integrable (fun p : ℝ≥0 ↦ (p : ℝ) ^ k) μ)
    (hmom : ∀ k : ℕ, ∫ p, (p : ℝ) ^ k ∂μ = k ! / Real.Gamma (α * k + β)) (x : ℝ) :
    (mittagLeffler α β x).re = ∫ p, Real.exp (x * p) ∂μ := by
  rw [mittagLeffler_eq_integral_exp_mul hα hint hmom]
  simp_rw [← Complex.ofReal_mul, ← Complex.ofReal_exp]
  rw [integral_complex_ofReal, Complex.ofReal_re]

/-- For `0 < α ≤ 1` there is a measure on `[0, ∞)` with the moments `k! / Γ(α k + α)`: the image
of `α s ^ (-α) dσ(s)` under `s ↦ s ^ (-α)`, where `σ` has Laplace transform `s ↦ e ^ (-s ^ α)`. -/
private lemma exists_lintegral_pow_eq_self {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ ν : Measure ℝ≥0, ∀ k : ℕ,
      ∫⁻ p, (p : ℝ≥0∞) ^ k ∂ν = ENNReal.ofReal (k ! / Real.Gamma (α * k + α)) := by
  have hcm := isContinuousCompletelyMonotoneOnIoi_exp_neg_mul_rpow zero_le_one hα.le hα1
  obtain ⟨σ, hσ⟩ := exists_representsLaplace_of_isContinuousCompletelyMonotoneOnIoi hcm
  simp only [neg_mul] at hσ
  have hmom {q : ℝ} (hq : 0 ≤ q) := hσ.lintegral_rpow_neg_of_exp_neg_mul_rpow hα one_pos hq
  simp only [Real.one_rpow, one_mul] at hmom
  -- the moments are finite, so there is no atom at `0`
  have hne : ∀ᵐ p ∂σ, p ≠ 0 := by
    filter_upwards [ae_lt_top (by fun_prop) ((hmom hα.le).trans_ne ENNReal.ofReal_ne_top)]
      with p hp h0
    simp [h0, hα] at hp
  refine ⟨ENNReal.ofReal α • (σ.withDensity fun p ↦ (p : ℝ≥0∞) ^ (-α)).map (· ^ (-α)),
    fun k ↦ ?_⟩
  rw [lintegral_smul_measure, lintegral_map (by fun_prop) (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  have hcongr : ∫⁻ p, ((fun p : ℝ≥0 ↦ (p : ℝ≥0∞) ^ (-α)) *
        fun p ↦ ((p ^ (-α) : ℝ≥0) : ℝ≥0∞) ^ k) p ∂σ =
      ∫⁻ p, (p : ℝ≥0∞) ^ (-(α * (k + 1))) ∂σ := by
    refine lintegral_congr_ae (hne.mono fun p hp ↦ ?_)
    dsimp only [Pi.mul_apply]
    rw [ENNReal.coe_rpow_of_ne_zero hp, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      ← ENNReal.rpow_add _ _ (by simpa using hp) ENNReal.coe_ne_top]
    ring_nf
  rw [hcongr, hmom (by positivity), smul_eq_mul, ← ENNReal.ofReal_mul hα.le]
  congr 1
  have hfac : Real.Gamma ((k : ℝ) + 1 + 1) = (k + 1) * k ! := by
    rw [Real.Gamma_add_one (by positivity), Real.Gamma_nat_eq_factorial]
  rw [mul_div_cancel_left₀ _ hα.ne', hfac, mul_add_one, Real.Gamma_add_one (by positivity)]
  field_simp

/-- The moments `Γ(α k + α) Γ(β) / (Γ(α) Γ(α k + β))` of `T ^ α`, where `T` has the law
`Beta(α, β - α)`. -/
private lemma lintegral_toNNReal_rpow_pow_betaMeasure {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (k : ℕ) :
    ∫⁻ p, (p : ℝ≥0∞) ^ k ∂(betaMeasure α (β - α)).map (fun t ↦ (t.toNNReal ^ α : ℝ≥0)) =
      ENNReal.ofReal (Real.Gamma (α * k + α) * Real.Gamma β /
        (Real.Gamma α * Real.Gamma (α * k + β))) := by
  have hβα : 0 < β - α := sub_pos.2 hαβ
  have hk : 0 < α + α * k := by positivity
  rw [lintegral_map (by fun_prop) (by fun_prop)]
  have hcongr : ∫⁻ t, ((t.toNNReal ^ α : ℝ≥0) : ℝ≥0∞) ^ k ∂betaMeasure α (β - α) =
      ∫⁻ t, ENNReal.ofReal (t ^ (α * k)) ∂betaMeasure α (β - α) := by
    refine lintegral_congr_ae ((Probability.ae_mem_Ioo_betaMeasure _ _).mono fun t ht ↦ ?_)
    dsimp only
    rw [Real.rpow_mul_natCast ht.1.le, ENNReal.ofReal_pow (Real.rpow_nonneg ht.1.le _),
      ← ENNReal.ofReal_rpow_of_pos ht.1, ENNReal.coe_rpow_of_nonneg _ hα.le,
      ENNReal.ofNNReal_toNNReal]
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal
    ((Probability.integrable_rpow_betaMeasure_iff hα hβα).2 hk)
    ((Probability.ae_mem_Ioo_betaMeasure _ _).mono fun t ht ↦ Real.rpow_nonneg ht.1.le _),
    Probability.integral_rpow_betaMeasure hα hβα hk]
  ring_nf

/-- For `0 < α ≤ 1` and `β ≥ α` there is a measure on `[0, ∞)` with the moments
`k! / Γ(α k + β)`. -/
private lemma exists_lintegral_pow_eq {α β : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hαβ : α ≤ β) :
    ∃ μ : Measure ℝ≥0, ∀ k : ℕ,
      ∫⁻ p, (p : ℝ≥0∞) ^ k ∂μ = ENNReal.ofReal (k ! / Real.Gamma (α * k + β)) := by
  obtain ⟨ν, hν⟩ := exists_lintegral_pow_eq_self hα hα1
  rcases hαβ.eq_or_lt with rfl | hαβ
  · exact ⟨ν, hν⟩
  have hβ : 0 < β := hα.trans hαβ
  refine ⟨ENNReal.ofReal (Real.Gamma α / Real.Gamma β) •
    (ν ∗ₘ (betaMeasure α (β - α)).map (fun t ↦ (t.toNNReal ^ α : ℝ≥0))), fun k ↦ ?_⟩
  rw [lintegral_smul_measure, Measure.lintegral_mconv (by fun_prop)]
  simp_rw [ENNReal.coe_mul, mul_pow]
  simp_rw [lintegral_const_mul _ (measurable_coe_nnreal_ennreal.pow_const k),
    lintegral_toNNReal_rpow_pow_betaMeasure hα hαβ]
  rw [lintegral_mul_const _ (by fun_prop), hν, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

/-- For `0 < α ≤ 1` and `β ≥ α`, the function `x ↦ E_{α,β}(-x)` is on `[0, ∞)` the Laplace transform
of a finite measure on `[0, ∞)`, all of whose moments are finite, with `k`-th moment
`k! / Γ(α k + β)`. -/
theorem exists_representsLaplace_mittagLeffler_neg {α β : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hαβ : α ≤ β) :
    ∃ μ : Measure ℝ≥0, RepresentsLaplace μ (fun x : ℝ ↦ (mittagLeffler α β (-(x : ℂ))).re) ∧
      ∀ k : ℕ, Integrable (fun p : ℝ≥0 ↦ (p : ℝ) ^ k) μ ∧
        ∫ p, (p : ℝ) ^ k ∂μ = k ! / Real.Gamma (α * k + β) := by
  obtain ⟨μ, hμ⟩ := exists_lintegral_pow_eq hα hα1 hαβ
  have hofReal (k : ℕ) (p : ℝ≥0) : ENNReal.ofReal ((p : ℝ) ^ k) = (p : ℝ≥0∞) ^ k := by
    rw [ENNReal.ofReal_pow p.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  have hnonneg (k : ℕ) : 0 ≤ᵐ[μ] fun p : ℝ≥0 ↦ (p : ℝ) ^ k := .of_forall fun p ↦ by positivity
  have hint (k : ℕ) : Integrable (fun p : ℝ≥0 ↦ (p : ℝ) ^ k) μ := by
    rw [← lintegral_ofReal_ne_top_iff_integrable (by fun_prop) (hnonneg k)]
    simp_rw [hofReal, hμ]
    exact ENNReal.ofReal_ne_top
  have hmom (k : ℕ) : ∫ p, (p : ℝ) ^ k ∂μ = k ! / Real.Gamma (α * k + β) := by
    have hβ : 0 < β := hα.trans_le hαβ
    rw [integral_eq_lintegral_of_nonneg_ae (hnonneg k) (by fun_prop)]
    simp_rw [hofReal, hμ]
    exact ENNReal.toReal_ofReal (by positivity)
  have hfin : IsFiniteMeasure μ := by simpa [integrable_const_iff] using hint 0
  refine ⟨μ, representsLaplace_iff.2 ⟨hfin, fun x _ ↦ ?_⟩, fun k ↦ ⟨hint k, hmom k⟩⟩
  rw [← Complex.ofReal_neg, re_mittagLeffler_eq_integral_exp_mul hα hint hmom,
    laplaceTransform_apply]
  simp only [neg_mul]

/-- For `0 < α ≤ 1`, the function `x ↦ E_α(-x)` is on `[0, ∞)` the Laplace transform of a
probability measure on `[0, ∞)`, all of whose moments are finite, with `k`-th moment
`k! / Γ(α k + 1)`. -/
theorem exists_isProbabilityMeasure_representsLaplace_mittagLeffler_neg {α : ℝ} (hα : 0 < α)
    (hα1 : α ≤ 1) :
    ∃ μ : Measure ℝ≥0, IsProbabilityMeasure μ ∧
      RepresentsLaplace μ (fun x : ℝ ↦ (mittagLeffler α 1 (-(x : ℂ))).re) ∧
      ∀ k : ℕ, Integrable (fun p : ℝ≥0 ↦ (p : ℝ) ^ k) μ ∧
        ∫ p, (p : ℝ) ^ k ∂μ = k ! / Real.Gamma (α * k + 1) := by
  obtain ⟨μ, hμ, hmom⟩ := exists_representsLaplace_mittagLeffler_neg hα hα1 hα1
  rw [Complex.ofReal_one] at hμ
  have := hμ.isFiniteMeasure
  refine ⟨μ, ⟨?_⟩, hμ, hmom⟩
  have h : μ.real univ = 1 := by simpa using (hmom 0).2
  rw [← ofReal_measureReal, h, ENNReal.ofReal_one]

/-- For `0 < α ≤ 1` and `β ≥ α`, the function `x ↦ E_{α,β}(-x)` is completely monotone on
`[0, ∞)`. -/
theorem isCompletelyMonotone_mittagLeffler_neg_of_le {α β : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hαβ : α ≤ β) :
    IsCompletelyMonotone (fun x : ℝ ↦ (mittagLeffler α β (-(x : ℂ))).re) := by
  obtain ⟨μ, hμ, hmom⟩ := exists_representsLaplace_mittagLeffler_neg hα hα1 hαβ
  exact (isCompletelyMonotone_laplaceTransform_of_moments μ fun k ↦ (hmom k).1).congr
    fun _ hx ↦ hμ.eq_laplaceTransform hx

/-- **Pollard's theorem**: for `0 < α ≤ 1`, the function `x ↦ E_α(-x)` is completely monotone on
`[0, ∞)`. -/
theorem isCompletelyMonotone_mittagLeffler_neg {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    IsCompletelyMonotone (fun x : ℝ ↦ (mittagLeffler α 1 (-(x : ℂ))).re) := by
  simpa using isCompletelyMonotone_mittagLeffler_neg_of_le hα hα1 hα1

/-- For `0 < α ≤ 1` and `β ≥ α`, `E_{α,β}(x)` is positive for every real `x`. -/
theorem re_mittagLeffler_pos {α β : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hαβ : α ≤ β) (x : ℝ) :
    0 < (mittagLeffler α β x).re := by
  have hβ : 0 < β := hα.trans_le hαβ
  rcases le_total 0 x with hx | hx
  · refine lt_of_lt_of_le ?_ (le_hasSum (hasSum_re_mittagLeffler hα β x) 0 fun k _ ↦ by positivity)
    simpa using Real.Gamma_pos_of_pos hβ
  obtain ⟨μ, hμ, hmom⟩ := exists_representsLaplace_mittagLeffler_neg hα hα1 hαβ
  have := hμ.isFiniteMeasure
  have : NeZero μ := ⟨by rintro rfl; simpa [(Real.Gamma_pos_of_pos hβ).ne] using (hmom 0).2⟩
  have h := hμ.eq_laplaceTransform (neg_nonneg.2 hx)
  rw [Complex.ofReal_neg, neg_neg, laplaceTransform_apply] at h
  exact h ▸ integral_exp_pos (integrable_exp_neg_mul μ (neg_nonneg.2 hx))

/-- For `0 < α ≤ 1` and `β ≥ α`, `E_{α,β}(-x)` is at most its value `1 / Γ(β)` at `0`, for
`x ≥ 0`. -/
theorem re_mittagLeffler_neg_le_inv_Gamma {α β x : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hαβ : α ≤ β)
    (hx : 0 ≤ x) : (mittagLeffler α β (-(x : ℂ))).re ≤ (Real.Gamma β)⁻¹ := by
  refine ((isCompletelyMonotone_mittagLeffler_neg_of_le hα hα1 hαβ).antitoneOn
    self_mem_Ici hx hx).trans_eq ?_
  simp [Complex.Gamma_ofReal, ← Complex.ofReal_inv]

/-- For `0 < α ≤ 1`, `β ≥ α` and `c ≥ 0`, the function `t ↦ E_{α,β}(-c t ^ α)` is continuous on
`[0, ∞)` and completely monotone on `(0, ∞)`. -/
theorem isContinuousCompletelyMonotoneOnIoi_mittagLeffler_neg_mul_rpow {α β c : ℝ} (hα : 0 < α)
    (hα1 : α ≤ 1) (hαβ : α ≤ β) (hc : 0 ≤ c) :
    IsContinuousCompletelyMonotoneOnIoi
      (fun t : ℝ ↦ (mittagLeffler α β (-(c * (t ^ α : ℝ) : ℂ))).re) := by
  have h := (IsContinuousCompletelyMonotoneOnIoi.of_isCompletelyMonotone
    (isCompletelyMonotone_mittagLeffler_neg_of_le hα hα1 hαβ)).comp_isBernsteinFunction
      ((isBernsteinFunction_rpow hα.le hα1).smul hc)
  refine h.congr fun t _ ↦ ?_
  simp

/-! ### The hypotheses on the parameters -/

/-- The hypothesis `α ≤ 1` is needed: `E_{2,1}(-π ^ 2) = cos π < 0`. -/
example : ¬ IsCompletelyMonotone (fun x : ℝ ↦ (mittagLeffler 2 1 (-(x : ℂ))).re) := fun h ↦ by
  have h₀ := h.nonneg (sq_nonneg Real.pi)
  norm_num at h₀

/-- The hypothesis `α ≤ β` is needed: `E_{1,0}(-1) = -e ^ (-1) < 0`. -/
example : ¬ IsCompletelyMonotone (fun x : ℝ ↦ (mittagLeffler 1 0 (-(x : ℂ))).re) := fun h ↦ by
  have h₀ := h.nonneg zero_le_one
  rw [mittagLeffler_eq_inv_Gamma_add_mul one_pos] at h₀
  have h₁ : (Complex.exp (-1)).re = Real.exp (-1) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_neg, Complex.exp_ofReal_re]
  simp [h₁] at h₀
  linarith [Real.exp_pos (-1)]

end TauCeti
