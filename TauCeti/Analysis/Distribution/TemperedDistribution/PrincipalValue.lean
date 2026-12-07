/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.TemperedDistribution
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.Order.AtTopBotIxx
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft
import TauCeti.Probability.Distributions.Cauchy.ApproximateIdentity

/-!
# The principal value of `1 / x` and the boundary values `1 / (x ± i0)`

This file constructs the tempered distribution `PV(1/x)` on the real line
(`TemperedDistribution.principalValueInv`) and the two boundary values of `1 / z` on the real
axis,

`1 / (x + i0) = PV(1/x) - iπ δ`,   `1 / (x - i0) = PV(1/x) + iπ δ`

(`TemperedDistribution.invAddI0` and `TemperedDistribution.invSubI0`). These are the elementary
singular distributions behind the Feynman and causal prescriptions of propagators: `1 / (x ± i0)`
is the limit of the smooth functions `1 / (x ± iε)` as `ε → 0⁺`.

The principal value is defined on a Schwartz function `f` by the absolutely convergent integral

`PV(1/x) f = ∫_{x > 0} (f(x) - f(-x)) / x dx`

(`TemperedDistribution.principalValueInv_apply`). The integrand is bounded by
`2 (‖f'‖_∞ + ‖x f‖_∞) / (1 + x²)`, by the mean value theorem near `0` and by the decay of `f` far
away, which makes `PV(1/x)` continuous on Schwartz space. It is the limit of the symmetric
truncations, `∫_{|x| > ε} f(x) / x dx → PV(1/x) f`
(`TemperedDistribution.tendsto_setIntegral_div_principalValueInv`).

The **Sokhotski–Plemelj formula** identifies the limits of `1 / (x ± iε)`. Split

`1 / (x ± iε) = x / (x² + ε²) ∓ i ε / (x² + ε²)`.

The first kernel is odd and bounded by `1 / |x|`, so dominated convergence gives `PV(1/x)` in the
limit. The second is `π` times the Cauchy density of scale `ε`, an approximate identity, so it
gives `π δ`. Hence `∫ f(x) / (x ± iε) dx → (PV(1/x) ∓ iπ δ) f` for each Schwartz function `f`
(`TemperedDistribution.tendsto_integral_mul_inv_add_mul_I` and
`TemperedDistribution.tendsto_integral_mul_inv_sub_mul_I`), which is the convergence of the
tempered distributions of the functions `1 / (x ± iε)` in the topology of pointwise convergence
of `𝓢'(ℝ, ℂ)` (`TemperedDistribution.tendsto_toTemperedDistribution_inv_add_mul_I` and
`TemperedDistribution.tendsto_toTemperedDistribution_inv_sub_mul_I`).

All three distributions solve the division problem `x u = 1`
(`TemperedDistribution.smulLeftCLM_principalValueInv`, `TemperedDistribution.smulLeftCLM_invAddI0`
and `TemperedDistribution.smulLeftCLM_invSubI0`); they differ by multiples of `δ`, the solutions
of `x u = 0`.

## Main declarations

* `TemperedDistribution.principalValueInv`: the tempered distribution `PV(1/x)`.
* `TemperedDistribution.invAddI0`, `TemperedDistribution.invSubI0`: the boundary values
  `1 / (x + i0)` and `1 / (x - i0)`.
* `TemperedDistribution.tendsto_setIntegral_div_principalValueInv`: `PV(1/x)` as the limit of
  symmetric truncations.
* `TemperedDistribution.tendsto_toTemperedDistribution_inv_add_mul_I`,
  `TemperedDistribution.tendsto_toTemperedDistribution_inv_sub_mul_I`: the Sokhotski–Plemelj
  formula `1 / (x ± iε) → PV(1/x) ∓ iπ δ` in `𝓢'(ℝ, ℂ)`.

## References

* I. M. Gel'fand, G. E. Shilov, *Generalized Functions, Volume 1*, Chapter I, §1.3 and §2.3.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, §3.2.
* R. E. Borcherds, A. Barnard, *Lectures on quantum field theory*, §6.
-/

public section

noncomputable section

open Filter MeasureTheory Set Complex Topology
open scoped SchwartzMap Real

/-! ### The odd part of a Schwartz function on the line -/

namespace SchwartzMap

variable (f : 𝓢(ℝ, ℂ))

/-- The mean value theorem bounds the odd difference of a Schwartz function near the origin:
`‖f x - f (-x)‖ ≤ 2 |x| ‖f'‖_∞`. -/
private theorem norm_sub_comp_neg_le_seminorm_zero_one (x : ℝ) :
    ‖f x - f (-x)‖ ≤ 2 * |x| * SchwartzMap.seminorm ℂ 0 1 f := by
  have hderiv : ∀ y ∈ (univ : Set ℝ), ‖deriv f y‖ ≤ SchwartzMap.seminorm ℂ 0 1 f := fun y _ ↦ by
    simpa using SchwartzMap.le_seminorm' ℂ 0 1 f y
  have h := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun y _ ↦ f.differentiableAt) hderiv (mem_univ (-x)) (mem_univ x)
  rw [sub_neg_eq_add, Real.norm_eq_abs, ← two_mul, abs_mul, abs_two] at h
  linarith

/-- The decay of a Schwartz function bounds its odd difference away from the origin:
`‖f x - f (-x)‖ |x| ≤ 2 ‖x f‖_∞`. -/
private theorem norm_sub_comp_neg_mul_abs_le_seminorm_one_zero (x : ℝ) :
    ‖f x - f (-x)‖ * |x| ≤ 2 * SchwartzMap.seminorm ℂ 1 0 f := by
  have h₁ := SchwartzMap.norm_pow_mul_le_seminorm ℂ f 1 x
  have h₂ := SchwartzMap.norm_pow_mul_le_seminorm ℂ f 1 (-x)
  simp only [pow_one, Real.norm_eq_abs, abs_neg] at h₁ h₂
  calc ‖f x - f (-x)‖ * |x| ≤ (‖f x‖ + ‖f (-x)‖) * |x| :=
        mul_le_mul_of_nonneg_right (norm_sub_le _ _) (abs_nonneg x)
    _ ≤ 2 * SchwartzMap.seminorm ℂ 1 0 f := by linarith

/-- The integrand of the principal value is dominated by an integrable function:
`‖(f x - f (-x)) / x‖ ≤ 2 (‖f'‖_∞ + ‖x f‖_∞) / (1 + x²)` for `x ≠ 0`. -/
private theorem norm_sub_comp_neg_div_le (x : ℝ) :
    ‖(f x - f (-x)) / x‖ ≤
      2 * (SchwartzMap.seminorm ℂ 0 1 f + SchwartzMap.seminorm ℂ 1 0 f) * (1 + x ^ 2)⁻¹ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp only [ofReal_zero, div_zero, norm_zero]
    positivity
  have h₁ := norm_sub_comp_neg_le_seminorm_zero_one f x
  have h₂ := norm_sub_comp_neg_mul_abs_le_seminorm_one_zero f x
  have hx' : 0 < |x| := abs_pos.2 hx
  rw [norm_div, norm_real, Real.norm_eq_abs, div_le_iff₀ hx', mul_right_comm, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  have h₃ : ‖f x - f (-x)‖ * x ^ 2 ≤ 2 * SchwartzMap.seminorm ℂ 1 0 f * |x| := by
    rw [← sq_abs x, pow_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h₂ (abs_nonneg x)
  nlinarith

private theorem continuousOn_sub_comp_neg_div :
    ContinuousOn (fun x : ℝ ↦ (f x - f (-x)) / x) (Ioi 0) :=
  ((f.continuous.sub (f.continuous.comp continuous_neg)).continuousOn).div
    continuous_ofReal.continuousOn fun _ hx ↦ ofReal_ne_zero.2 (ne_of_gt hx)

/-- The integrand `(f x - f (-x)) / x` of the principal value is integrable on `(0, ∞)`. -/
theorem integrableOn_sub_comp_neg_div :
    IntegrableOn (fun x : ℝ ↦ (f x - f (-x)) / x) (Ioi 0) := by
  refine Integrable.mono' (integrable_inv_one_add_sq.const_mul
    (2 * (SchwartzMap.seminorm ℂ 0 1 f + SchwartzMap.seminorm ℂ 1 0 f))).integrableOn
    ((continuousOn_sub_comp_neg_div f).aestronglyMeasurable measurableSet_Ioi) ?_
  exact .of_forall (norm_sub_comp_neg_div_le f)

private theorem norm_integral_sub_comp_neg_div_le :
    ‖∫ x in Ioi 0, (f x - f (-x)) / x‖ ≤
      2 * π * (SchwartzMap.seminorm ℂ 0 1 f + SchwartzMap.seminorm ℂ 1 0 f) := by
  set S := SchwartzMap.seminorm ℂ 0 1 f + SchwartzMap.seminorm ℂ 1 0 f
  have hint : Integrable fun x : ℝ ↦ 2 * S * (1 + x ^ 2)⁻¹ := integrable_inv_one_add_sq.const_mul _
  calc ‖∫ x in Ioi 0, (f x - f (-x)) / x‖ ≤ ∫ x in Ioi 0, 2 * S * (1 + x ^ 2)⁻¹ :=
        norm_integral_le_of_norm_le hint.integrableOn (.of_forall (norm_sub_comp_neg_div_le f))
    _ ≤ ∫ x, 2 * S * (1 + x ^ 2)⁻¹ :=
        setIntegral_le_integral hint (.of_forall fun x ↦ by positivity)
    _ = 2 * π * S := by rw [integral_const_mul, integral_univ_inv_one_add_sq]; ring

end SchwartzMap

namespace TemperedDistribution

open SchwartzMap

/-! ### The principal value `PV(1/x)` -/

/-- **The principal value `PV(1/x)`**, the tempered distribution
`f ↦ lim_{ε → 0⁺} ∫_{|x| > ε} f(x) / x dx = ∫_{x > 0} (f(x) - f(-x)) / x dx`. -/
def principalValueInv : 𝓢'(ℝ, ℂ) :=
  ContinuousLinearMap.toPointwiseConvergenceCLM _ _ _ _ <|
    SchwartzMap.mkCLMtoNormedSpace (σ := RingHom.id ℂ)
      (fun f ↦ ∫ x in Ioi 0, (f x - f (-x)) / x)
      (fun f g ↦ by
        rw [← integral_add (integrableOn_sub_comp_neg_div f) (integrableOn_sub_comp_neg_div g)]
        congr 1
        ext x
        simp only [add_apply]
        ring)
      (fun a f ↦ by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        congr 1
        ext x
        simp only [smul_apply, smul_eq_mul]
        ring)
      ⟨{(0, 1), (1, 0)}, 4 * π, by positivity, fun f ↦ by
        have h₁ := Seminorm.le_finset_sup_apply (p := schwartzSeminormFamily ℂ ℝ ℂ) (x := f)
          (Finset.mem_insert_self (0, 1) {(1, 0)})
        have h₂ := Seminorm.le_finset_sup_apply (p := schwartzSeminormFamily ℂ ℝ ℂ) (x := f)
          (Finset.mem_insert_of_mem (s := {(1, 0)}) (b := (0, 1)) (Finset.mem_singleton_self _))
        rw [SchwartzMap.schwartzSeminormFamily_apply] at h₁ h₂
        refine (norm_integral_sub_comp_neg_div_le f).trans ?_
        nlinarith [Real.pi_pos]⟩

/-- The value of `PV(1/x)` on a Schwartz function `f` is `∫_{x > 0} (f(x) - f(-x)) / x dx`. -/
theorem principalValueInv_apply (f : 𝓢(ℝ, ℂ)) :
    principalValueInv f = ∫ x in Ioi 0, (f x - f (-x)) / x :=
  -- `SchwartzMap.mkCLMtoNormedSpace` has no evaluation lemma; it evaluates by definition.
  (rfl)

/-- `PV(1/x)` vanishes on even Schwartz functions. -/
theorem principalValueInv_apply_eq_zero_of_even {f : 𝓢(ℝ, ℂ)} (hf : ∀ x, f (-x) = f x) :
    principalValueInv f = 0 := by
  simp [principalValueInv_apply, hf]

/-- On an odd Schwartz function `f`, `PV(1/x) f = 2 ∫_{x > 0} f(x) / x dx`. -/
theorem principalValueInv_apply_of_odd {f : 𝓢(ℝ, ℂ)} (hf : ∀ x, f (-x) = -f x) :
    principalValueInv f = 2 * ∫ x in Ioi 0, f x / x := by
  rw [principalValueInv_apply, ← integral_const_mul]
  congr 1
  ext x
  rw [hf, sub_neg_eq_add, ← two_mul, mul_div_assoc]

/-! ### Integrals against odd kernels -/

/-- An integral over the line is the integral over `(0, ∞)` of the sum of the values at `x` and
`-x`. -/
private theorem integral_eq_setIntegral_Ioi_add_comp_neg {g : ℝ → ℂ} (hg : Integrable g) :
    ∫ x, g x = ∫ x in Ioi 0, (g x + g (-x)) := by
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := 0) hg.integrableOn hg.integrableOn,
    integral_add hg.integrableOn hg.comp_neg.integrableOn, add_comm]
  congr 1
  simpa only [neg_neg, neg_zero] using integral_comp_neg_Iic 0 fun x ↦ g (-x)

/-- Integrating a Schwartz function against an odd kernel `k` only sees the odd part of the
function: `∫ f k = ∫_{x > 0} (f(x) - f(-x)) k(x) dx`. -/
private theorem integral_mul_eq_setIntegral_Ioi_of_odd (f : 𝓢(ℝ, ℂ)) {k : ℝ → ℂ}
    (hk : ∀ x, k (-x) = -k x) (hint : Integrable fun x ↦ f x * k x) :
    ∫ x, f x * k x = ∫ x in Ioi 0, (f x - f (-x)) * k x := by
  rw [integral_eq_setIntegral_Ioi_add_comp_neg hint]
  congr 1
  ext x
  rw [hk]
  ring

/-- If odd kernels `k ε`, bounded on `(0, ∞)` by `1 / x`, converge to `1 / x` at every `x > 0`,
then `∫_{x > 0} (f(x) - f(-x)) k ε (x) dx` converges to `PV(1/x) f`. -/
private theorem tendsto_setIntegral_Ioi_mul_principalValueInv (f : 𝓢(ℝ, ℂ)) {l : Filter ℝ}
    [l.IsCountablyGenerated] {k : ℝ → ℝ → ℂ}
    (hmeas : ∀ᶠ ε in l, AEStronglyMeasurable (k ε) (volume.restrict (Ioi 0)))
    (hbound : ∀ ε, ∀ x > 0, ‖k ε x‖ ≤ x⁻¹)
    (hlim : ∀ x > 0, Tendsto (fun ε ↦ k ε x) l (𝓝 (x : ℂ)⁻¹)) :
    Tendsto (fun ε ↦ ∫ x in Ioi 0, (f x - f (-x)) * k ε x) l (𝓝 (principalValueInv f)) := by
  rw [principalValueInv_apply]
  have hcont : Continuous fun x : ℝ ↦ f x - f (-x) :=
    f.continuous.sub (f.continuous.comp continuous_neg)
  refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖(f x - f (-x)) / x‖) ?_ ?_
    (integrableOn_sub_comp_neg_div f).norm ?_
  · filter_upwards [hmeas] with ε hε
    exact hcont.aestronglyMeasurable.mul hε
  · refine .of_forall fun ε ↦ (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun x hx ↦ ?_)
    have hx' : (0 : ℝ) < x := hx
    rw [norm_mul, norm_div, norm_real, Real.norm_of_nonneg hx'.le, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (hbound ε x hx') (norm_nonneg _)
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun x hx ↦ ?_)
    rw [div_eq_mul_inv]
    exact (hlim x hx).const_mul _

/-! ### Symmetric truncations -/

/-- **`PV(1/x)` as a limit of symmetric truncations.** For a Schwartz function `f`,
`∫_{|x| > ε} f(x) / x dx → PV(1/x) f` as `ε → 0⁺`. -/
theorem tendsto_setIntegral_div_principalValueInv (f : 𝓢(ℝ, ℂ)) :
    Tendsto (fun ε : ℝ ↦ ∫ x in {x : ℝ | ε < |x|}, f x / x) (𝓝[>] 0)
      (𝓝 (principalValueInv f)) := by
  set k : ℝ → ℝ → ℂ := fun ε ↦ {x : ℝ | ε < |x|}.indicator fun x ↦ (x : ℂ)⁻¹ with hk
  have hmeas : ∀ ε, MeasurableSet {x : ℝ | ε < |x|} := fun ε ↦
    measurableSet_lt measurable_const continuous_abs.measurable
  have hodd : ∀ ε x, k ε (-x) = -k ε x := fun ε x ↦ by
    by_cases h : ε < |x| <;> simp [hk, h]
  have hbound : ∀ ε, ∀ x > 0, ‖k ε x‖ ≤ x⁻¹ := fun ε x hx ↦ by
    by_cases h : ε < |x|
    · simp [hk, indicator_of_mem (s := {x : ℝ | ε < |x|}) h, abs_of_pos hx]
    · simp [hk, indicator_of_notMem (s := {x : ℝ | ε < |x|}) h, hx.le]
  have hlim : ∀ x > 0, Tendsto (fun ε ↦ k ε x) (𝓝[>] 0) (𝓝 (x : ℂ)⁻¹) := fun x hx ↦ by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hx)] with ε hε
    exact (indicator_of_mem (s := {x : ℝ | ε < |x|}) (f := fun x : ℝ ↦ (x : ℂ)⁻¹) (a := x)
      (by simpa [abs_of_pos hx] using hε)).symm
  refine (tendsto_setIntegral_Ioi_mul_principalValueInv f
    (.of_forall fun ε ↦ (measurable_ofReal.inv.indicator (hmeas ε)).aestronglyMeasurable)
    hbound hlim).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hint : Integrable fun x ↦ f x * k ε x := by
    refine f.integrable.mul_bdd (c := ε⁻¹)
      (measurable_ofReal.inv.indicator (hmeas ε)).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    by_cases h : ε < |x|
    · simp only [hk, indicator_of_mem (s := {x : ℝ | ε < |x|}) h, norm_inv, norm_real,
        Real.norm_eq_abs]
      exact inv_anti₀ hε h.le
    · simp [hk, indicator_of_notMem (s := {x : ℝ | ε < |x|}) h, hε.le]
  calc ∫ x in Ioi 0, (f x - f (-x)) * k ε x = ∫ x, f x * k ε x :=
        (integral_mul_eq_setIntegral_Ioi_of_odd f (hodd ε) hint).symm
    _ = ∫ x in {x : ℝ | ε < |x|}, f x / x := by
      rw [← integral_indicator (hmeas ε)]
      congr 1
      ext x
      by_cases h : ε < |x|
      · simp [hk, indicator_of_mem (s := {x : ℝ | ε < |x|}) h, div_eq_mul_inv]
      · simp [hk, indicator_of_notMem (s := {x : ℝ | ε < |x|}) h]

/-! ### The Sokhotski–Plemelj formula -/

/-- The conjugate Poisson kernel `x / (x² + ε²)` is continuous for `ε > 0`. -/
private theorem continuous_conjugatePoisson {ε : ℝ} (hε : 0 < ε) :
    Continuous fun x : ℝ ↦ ((x / (x ^ 2 + ε ^ 2) : ℝ) : ℂ) :=
  continuous_ofReal.comp (continuous_id.div (by fun_prop) fun x ↦ by positivity)

/-- The conjugate Poisson kernel `x / (x² + ε²)` times a Schwartz function is integrable. -/
private theorem integrable_mul_conjugatePoisson (f : 𝓢(ℝ, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    Integrable fun x : ℝ ↦ f x * (x / (x ^ 2 + ε ^ 2) : ℝ) := by
  refine f.integrable.mul_bdd (c := ε⁻¹) (continuous_conjugatePoisson hε).aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  rw [norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < x ^ 2 + ε ^ 2),
    div_le_iff₀ (by positivity), le_inv_mul_iff₀ hε]
  nlinarith [sq_nonneg (|x| - ε), sq_abs x]

/-- The Poisson kernel `ε / (x² + ε²)` times a Schwartz function is integrable. -/
private theorem integrable_mul_poisson (f : 𝓢(ℝ, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    Integrable fun x : ℝ ↦ f x * (ε / (x ^ 2 + ε ^ 2) : ℝ) := by
  refine f.integrable.mul_bdd (c := ε⁻¹) (continuous_ofReal.comp (continuous_const.div
    (by fun_prop) fun x ↦ by positivity)).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hε,
    abs_of_pos (by positivity : 0 < x ^ 2 + ε ^ 2), div_le_iff₀ (by positivity),
    le_inv_mul_iff₀ hε]
  nlinarith [sq_nonneg x]

/-- The conjugate Poisson kernel `x / (x² + ε²)`, the real part of `1 / (x ± iε)`, integrates a
Schwartz function to `PV(1/x) f` in the limit `ε → 0⁺`. -/
private theorem tendsto_integral_mul_conjugatePoisson (f : 𝓢(ℝ, ℂ)) :
    Tendsto (fun ε : ℝ ↦ ∫ x, f x * (x / (x ^ 2 + ε ^ 2) : ℝ)) (𝓝[>] 0)
      (𝓝 (principalValueInv f)) := by
  have hbound : ∀ ε, ∀ x > 0, ‖((x / (x ^ 2 + ε ^ 2) : ℝ) : ℂ)‖ ≤ x⁻¹ := fun ε x hx ↦ by
    rw [norm_real, Real.norm_of_nonneg (by positivity), div_le_iff₀' (by positivity),
      ← div_eq_mul_inv, le_div_iff₀ hx]
    nlinarith [sq_nonneg ε]
  have hlim : ∀ x > 0, Tendsto (fun ε : ℝ ↦ ((x / (x ^ 2 + ε ^ 2) : ℝ) : ℂ)) (𝓝[>] 0)
      (𝓝 (x : ℂ)⁻¹) := fun x hx ↦ by
    have h : Tendsto (fun ε : ℝ ↦ ((x / (x ^ 2 + ε ^ 2) : ℝ) : ℂ)) (𝓝 0)
        (𝓝 ((x / (x ^ 2 + 0 ^ 2) : ℝ) : ℂ)) :=
      (continuous_ofReal.comp (continuous_const.div (by fun_prop) fun ε ↦ by positivity)).tendsto 0
    rw [show ((x / (x ^ 2 + 0 ^ 2) : ℝ) : ℂ) = (x : ℂ)⁻¹ by
      rw [zero_pow two_ne_zero, add_zero, pow_two, div_mul_cancel_left₀ hx.ne', ofReal_inv]] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine (tendsto_setIntegral_Ioi_mul_principalValueInv f
    (eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) ↦
      (continuous_conjugatePoisson hε).aestronglyMeasurable) hbound hlim).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  refine (integral_mul_eq_setIntegral_Ioi_of_odd f (fun x ↦ ?_)
    (integrable_mul_conjugatePoisson f hε)).symm
  simp only [neg_sq, neg_div, ofReal_neg]

/-- The Poisson kernel `ε / (x² + ε²)`, minus the imaginary part of `1 / (x + iε)`, integrates a
Schwartz function to `π f(0)` in the limit `ε → 0⁺`: it is `π` times the Cauchy density of scale
`ε`, an approximate identity. -/
private theorem tendsto_integral_mul_poisson (f : 𝓢(ℝ, ℂ)) :
    Tendsto (fun ε : ℝ ↦ ∫ x, f x * (ε / (x ^ 2 + ε ^ 2) : ℝ)) (𝓝[>] 0) (𝓝 (π * f 0)) := by
  have h := (TauCeti.Probability.tendsto_integral_cauchyPDFReal_smul f.integrable
    (x := 0) f.continuous.continuousAt).const_mul (π : ℂ)
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [← integral_const_mul]
  congr 1
  ext x
  simp only [ProbabilityTheory.cauchyPDFReal_def, Real.coe_toNNReal _ hε.le, sub_zero,
    real_smul, ofReal_mul, ofReal_inv]
  rw [div_eq_mul_inv, ofReal_mul, ofReal_inv]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  field_simp

/-- `1 / (x + iε) = x / (x² + ε²) - i ε / (x² + ε²)` for real `x` and `ε`. -/
private theorem inv_add_mul_I_eq (x ε : ℝ) :
    ((x : ℂ) + ε * I)⁻¹ =
      ((x / (x ^ 2 + ε ^ 2) : ℝ) : ℂ) - ((ε / (x ^ 2 + ε ^ 2) : ℝ) : ℂ) * I := by
  rw [inv_def, normSq_add_mul_I]
  simp only [map_add, conj_ofReal, map_mul, conj_I]
  push_cast
  ring

/-- **The Sokhotski–Plemelj formula, pairing form, for `1 / (x + i0)`.** For a Schwartz function
`f`, `∫ f(x) / (x + iε) dx → PV(1/x) f - iπ f(0)` as `ε → 0⁺`. -/
theorem tendsto_integral_mul_inv_add_mul_I (f : 𝓢(ℝ, ℂ)) :
    Tendsto (fun ε : ℝ ↦ ∫ x : ℝ, f x * ((x : ℂ) + ε * I)⁻¹) (𝓝[>] 0)
      (𝓝 (principalValueInv f - π * I * f 0)) := by
  have h := (tendsto_integral_mul_conjugatePoisson f).sub
    ((tendsto_integral_mul_poisson f).mul_const I)
  rw [show π * I * f 0 = π * f 0 * I by ring]
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [← integral_mul_const, ← integral_sub (integrable_mul_conjugatePoisson f hε)
    ((integrable_mul_poisson f hε).mul_const I)]
  congr 1
  ext x
  rw [inv_add_mul_I_eq]
  ring

/-- **The Sokhotski–Plemelj formula, pairing form, for `1 / (x - i0)`.** For a Schwartz function
`f`, `∫ f(x) / (x - iε) dx → PV(1/x) f + iπ f(0)` as `ε → 0⁺`. -/
theorem tendsto_integral_mul_inv_sub_mul_I (f : 𝓢(ℝ, ℂ)) :
    Tendsto (fun ε : ℝ ↦ ∫ x : ℝ, f x * ((x : ℂ) - ε * I)⁻¹) (𝓝[>] 0)
      (𝓝 (principalValueInv f + π * I * f 0)) := by
  have h := (tendsto_integral_mul_conjugatePoisson f).add
    ((tendsto_integral_mul_poisson f).mul_const I)
  rw [show π * I * f 0 = π * f 0 * I by ring]
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [← integral_mul_const, ← integral_add (integrable_mul_conjugatePoisson f hε)
    ((integrable_mul_poisson f hε).mul_const I)]
  congr 1
  ext x
  have h := inv_add_mul_I_eq x (-ε)
  simp only [neg_sq, ofReal_neg, neg_mul, ← sub_eq_add_neg, neg_div, sub_neg_eq_add] at h
  rw [h]
  ring

end TemperedDistribution

/-! ### The boundary values `1 / (x ± i0)` -/

namespace Function

/-- For `ε ≠ 0`, the function `1 / (x + iε)` on the real line has temperate growth. -/
theorem hasTemperateGrowth_inv_add_mul_I {ε : ℝ} (hε : ε ≠ 0) :
    (fun x : ℝ ↦ ((x : ℂ) + ε * I)⁻¹).HasTemperateGrowth := by
  have h := (_root_.Complex.hasTemperateGrowth_ofReal.sub (.const (ε * I))).mul
    (_root_.Complex.hasTemperateGrowth_ofReal.comp
      (TauCeti.hasTemperateGrowth_mul_norm_sq_add_rpow (H := ℝ) zero_le_one (pow_pos
        (abs_pos.2 hε) 2) (-1)))
  convert h using 1
  ext x
  simp only [Pi.mul_apply, Pi.sub_apply, Function.comp_apply, one_mul, Real.norm_eq_abs, sq_abs,
    Real.rpow_neg_one]
  rw [inv_def, normSq_add_mul_I]
  simp [sub_eq_add_neg]

/-- For `ε ≠ 0`, the function `1 / (x - iε)` on the real line has temperate growth. -/
theorem hasTemperateGrowth_inv_sub_mul_I {ε : ℝ} (hε : ε ≠ 0) :
    (fun x : ℝ ↦ ((x : ℂ) - ε * I)⁻¹).HasTemperateGrowth := by
  simpa [sub_eq_add_neg] using hasTemperateGrowth_inv_add_mul_I (neg_ne_zero.2 hε)

end Function

namespace TemperedDistribution

open Function

/-- **The boundary value `1 / (x + i0) = PV(1/x) - iπ δ`**, the limit of the functions
`1 / (x + iε)` as `ε → 0⁺` (`TemperedDistribution.tendsto_toTemperedDistribution_inv_add_mul_I`).
-/
def invAddI0 : 𝓢'(ℝ, ℂ) :=
  principalValueInv - (π * I) • delta 0

/-- **The boundary value `1 / (x - i0) = PV(1/x) + iπ δ`**, the limit of the functions
`1 / (x - iε)` as `ε → 0⁺` (`TemperedDistribution.tendsto_toTemperedDistribution_inv_sub_mul_I`).
-/
def invSubI0 : 𝓢'(ℝ, ℂ) :=
  principalValueInv + (π * I) • delta 0

/-- The value of `1 / (x + i0)` on a Schwartz function `f` is `PV(1/x) f - iπ f(0)`. -/
@[simp]
theorem invAddI0_apply (f : 𝓢(ℝ, ℂ)) : invAddI0 f = principalValueInv f - π * I * f 0 := by
  simp [invAddI0]

/-- The value of `1 / (x - i0)` on a Schwartz function `f` is `PV(1/x) f + iπ f(0)`. -/
@[simp]
theorem invSubI0_apply (f : 𝓢(ℝ, ℂ)) : invSubI0 f = principalValueInv f + π * I * f 0 := by
  simp [invSubI0]

/-- The jump of the boundary values of `1 / z` across the real axis:
`1 / (x + i0) - 1 / (x - i0) = -2πi δ`. -/
theorem invAddI0_sub_invSubI0 : invAddI0 - invSubI0 = (-2 * π * I) • delta 0 := by
  ext f
  simp
  ring

/-- The average of the boundary values of `1 / z` is the principal value:
`1 / (x + i0) + 1 / (x - i0) = 2 PV(1/x)`. -/
theorem invAddI0_add_invSubI0 : invAddI0 + invSubI0 = (2 : ℂ) • principalValueInv := by
  ext f
  simp
  ring

/-- **The Sokhotski–Plemelj formula for `1 / (x + i0)`.** The tempered distributions of the
functions `1 / (x + iε)` converge to `1 / (x + i0) = PV(1/x) - iπ δ` as `ε → 0⁺` (the filter
`atBot` on `Ioi 0`), in the topology of pointwise convergence of `𝓢'(ℝ, ℂ)`. -/
theorem tendsto_toTemperedDistribution_inv_add_mul_I :
    Tendsto (fun ε : Ioi (0 : ℝ) ↦
        (hasTemperateGrowth_inv_add_mul_I (ne_of_gt ε.property)).toTemperedDistribution volume)
      atBot (𝓝 invAddI0) := by
  refine PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.2 fun f ↦ ?_
  have h := tendsto_integral_mul_inv_add_mul_I f
  rw [← map_coe_Ioi_atBot, tendsto_map'_iff] at h
  rw [invAddI0_apply]
  simpa [Function.comp_def] using h

/-- **The Sokhotski–Plemelj formula for `1 / (x - i0)`.** The tempered distributions of the
functions `1 / (x - iε)` converge to `1 / (x - i0) = PV(1/x) + iπ δ` as `ε → 0⁺` (the filter
`atBot` on `Ioi 0`), in the topology of pointwise convergence of `𝓢'(ℝ, ℂ)`. -/
theorem tendsto_toTemperedDistribution_inv_sub_mul_I :
    Tendsto (fun ε : Ioi (0 : ℝ) ↦
        (hasTemperateGrowth_inv_sub_mul_I (ne_of_gt ε.property)).toTemperedDistribution volume)
      atBot (𝓝 invSubI0) := by
  refine PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.2 fun f ↦ ?_
  have h := tendsto_integral_mul_inv_sub_mul_I f
  rw [← map_coe_Ioi_atBot, tendsto_map'_iff] at h
  rw [invSubI0_apply]
  simpa [Function.comp_def] using h

/-! ### The division problem `x u = 1` -/

/-- `PV(1/x)` solves the division problem: `x · PV(1/x) = 1`. -/
theorem smulLeftCLM_principalValueInv :
    smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ)) principalValueInv = volume.toTemperedDistribution := by
  ext f
  have hg : (fun x : ℝ ↦ (x : ℂ)).HasTemperateGrowth := Complex.hasTemperateGrowth_ofReal
  rw [smulLeftCLM_apply_apply, principalValueInv_apply]
  simp only [Measure.toTemperedDistribution_apply]
  rw [integral_eq_setIntegral_Ioi_add_comp_neg f.integrable]
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  simp only [SchwartzMap.smulLeftCLM_apply_apply hg, smul_eq_mul, ofReal_neg]
  field_simp
  ring

/-- `1 / (x + i0)` solves the division problem: `x · 1 / (x + i0) = 1`. -/
theorem smulLeftCLM_invAddI0 :
    smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ)) invAddI0 = volume.toTemperedDistribution := by
  rw [invAddI0, map_sub, map_smul, smulLeftCLM_principalValueInv,
    smulLeftCLM_delta _root_.Complex.hasTemperateGrowth_ofReal]
  ext f
  simp

/-- `1 / (x - i0)` solves the division problem: `x · 1 / (x - i0) = 1`. -/
theorem smulLeftCLM_invSubI0 :
    smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ)) invSubI0 = volume.toTemperedDistribution := by
  rw [invSubI0, map_add, map_smul, smulLeftCLM_principalValueInv,
    smulLeftCLM_delta _root_.Complex.hasTemperateGrowth_ofReal]
  ext f
  simp

end TemperedDistribution
