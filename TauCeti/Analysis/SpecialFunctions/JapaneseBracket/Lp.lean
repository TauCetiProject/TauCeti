/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import TauCeti.Analysis.Normed.Module.Basic
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Bounds
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Deriv
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.MeasureTheory.Integral.MeanInequalities

/-!
# The Japanese bracket in `Lᵖ` and the `L¹` bound by a weighted `L²` norm

Let `V` be a finite-dimensional real normed space of dimension `d`. For `2s > d` the negative
power `(1 + ‖x‖ ^ 2) ^ (-s / 2)` of the Japanese bracket is square integrable for every additive
Haar measure (`TauCeti.memLp_rpow_neg_one_add_norm_sq`), since its square is the integrable
function `(1 + ‖x‖ ^ 2) ^ (-2s / 2)` (`integrable_rpow_neg_one_add_norm_sq`). For `s = 2` this says
that `(1 + ‖x‖ ^ 2)⁻¹` is square integrable when `d < 4`
(`TauCeti.memLp_inv_one_add_norm_sq`). More generally, on a
nontrivial space and for `0 < p < ∞`, the power lies in `Lᵖ` exactly when `d < p s`
(`TauCeti.memLp_rpow_neg_one_add_norm_sq_iff`), and so does every function dominated by a
multiple of it (`TauCeti.memLp_of_norm_le_mul_rpow_neg_one_add_norm_sq`); in particular, the
`k`-th derivative of `(1 + ‖x‖ ^ 2) ^ r` lies in `Lᵖ` once `d < p (k - 2r)`
(`TauCeti.memLp_iteratedFDeriv_one_add_norm_sq_rpow`). A
function of polynomial growth `C (1 + ‖x‖) ^ k` becomes square integrable after multiplication by
`(1 + ‖x‖ ^ 2) ^ (s / 2)` once `d < -2 (s + k)`
(`TauCeti.memLp_two_one_add_norm_sq_rpow_smul_of_norm_le`), and rescaled weights
`(1 + c * ‖x‖ ^ 2) ^ (-r / 2)` are integrable whenever `0 < c` and `d < r`
(`TauCeti.integrable_rpow_neg_one_add_mul_norm_sq`). For every `s`, the
Cauchy–Schwarz inequality gives

`‖v‖₁ ≤ ‖(1 + ‖·‖ ^ 2) ^ (-s / 2)‖₂ ‖(1 + ‖·‖ ^ 2) ^ (s / 2) v‖₂`

(`TauCeti.eLpNorm_one_le_eLpNorm_rpow_neg_one_add_norm_sq_mul_eLpNorm_one_add_norm_sq_rpow_smul`),
and on the line, with the weight centred at any point `c`, its lower-integral form
`(∫⁻ ‖g‖ₑ)² ≤ (∫⁻ σ, (1 + σ ^ 2) ^ (-b)) * ∫⁻ τ, (1 + (τ - c) ^ 2) ^ b ‖g τ‖ₑ ²`
(`TauCeti.sq_lintegral_enorm_le_lintegral_one_add_sq_rpow_neg_mul_lintegral`).
Together these bound the `L¹` norm of a function by a weighted `L²` norm when `2s > d`. Applied
to the Fourier transform of a function in the Bessel-potential space `H^s`, whose `H^s` norm is
the weighted `L²` norm of its Fourier transform, this is the estimate behind the Sobolev embedding
`H^s ⊆ C₀` and the algebra property of `H^s` for `s > d / 2`.

For the weights `(‖x‖ + c) ^ (-s)` with `c > 0`, which dominate kernels with the parabolic decay
`(‖x‖ + √t) ^ (-s)`, dilation by `c` gives the scaling laws
`∫ (‖x‖ + c) ^ (-s) dx = c ^ (d - s) ∫ (‖x‖ + 1) ^ (-s) dx`
(`TauCeti.integral_rpow_neg_norm_add`) and
`‖(‖·‖ + c) ^ (-s)‖_r = c ^ (d/r - s) ‖(‖·‖ + 1) ^ (-s)‖_r`
(`TauCeti.eLpNorm_rpow_neg_norm_add`), and for `s > d` these `Lʳ` norms are bounded by
`M c ^ (d/r - s)` uniformly in `1 ≤ r ≤ ∞` (`TauCeti.exists_eLpNorm_rpow_neg_norm_add_le`).

## References

* G. B. Folland, *Real Analysis*, 2nd ed., §9.3.
-/

public section

open MeasureTheory Module
open scoped ENNReal

namespace TauCeti

variable {V F : Type*} [NormedAddCommGroup V] [MeasurableSpace V]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- For `2s > dim V` the function `(1 + ‖x‖ ^ 2) ^ (-s / 2)` is square integrable. -/
theorem memLp_rpow_neg_one_add_norm_sq [NormedSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V]
    (μ : Measure V) [μ.IsAddHaarMeasure] {s : ℝ} (hs : (finrank ℝ V : ℝ) < 2 * s) :
    MemLp (fun x : V => (1 + ‖x‖ ^ 2) ^ (-s / 2)) 2 μ := by
  have hc : Continuous fun x : V => (1 + ‖x‖ ^ 2) ^ (-s / 2) :=
    (by fun_prop : Continuous fun x : V => 1 + ‖x‖ ^ 2).rpow_const fun x =>
      Or.inl (by positivity : (0 : ℝ) < 1 + ‖x‖ ^ 2).ne'
  rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero,
    eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
    hc.aestronglyMeasurable]
  convert (integrable_rpow_neg_one_add_norm_sq (μ := μ) hs).lintegral_lt_top using 2
  funext x
  have hpos : 0 < 1 + ‖x‖ ^ 2 := by positivity
  rw [← ofReal_norm, Real.norm_of_nonneg (by positivity), ENNReal.toReal_ofNat,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.rpow_mul hpos.le]
  ring_nf

/-- In dimension less than four `(1 + ‖x‖ ^ 2)⁻¹` is square integrable. -/
theorem memLp_inv_one_add_norm_sq [NormedSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V]
    (μ : Measure V) [μ.IsAddHaarMeasure] (hd : finrank ℝ V < 4) :
    MemLp (fun x : V ↦ (1 + ‖x‖ ^ 2)⁻¹) 2 μ := by
  have hd' : (finrank ℝ V : ℝ) < 2 * 2 := by
    norm_num
    exact_mod_cast hd
  simpa only [neg_div, div_self (two_ne_zero' ℝ), Real.rpow_neg_one] using
    memLp_rpow_neg_one_add_norm_sq μ hd'

/-- **Exact `Lᵖ` integrability of the Japanese bracket.** On a nontrivial finite-dimensional real
normed space of dimension `d`, for `0 < p < ∞`, `x ↦ (1 + ‖x‖ ^ 2) ^ (-s / 2)` lies in `Lᵖ` of an
additive Haar measure exactly when `d < p s`. -/
theorem memLp_rpow_neg_one_add_norm_sq_iff [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [BorelSpace V] [Nontrivial V] (μ : Measure V) [μ.IsAddHaarMeasure] (s : ℝ) {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hp : p ≠ ∞) :
    MemLp (fun x : V ↦ (1 + ‖x‖ ^ 2) ^ (-s / 2)) p μ ↔ (finrank ℝ V : ℝ) < p.toReal * s := by
  have hc : Continuous fun x : V ↦ (1 + ‖x‖ ^ 2) ^ (-s / 2) :=
    (by fun_prop : Continuous fun x : V ↦ 1 + ‖x‖ ^ 2).rpow_const fun x ↦
      Or.inl (by positivity : (0 : ℝ) < 1 + ‖x‖ ^ 2).ne'
  rw [← integrable_norm_rpow_iff hc.aestronglyMeasurable hp0 hp,
    ← integrable_rpow_neg_one_add_norm_sq_iff μ]
  refine integrable_congr (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [Real.norm_of_nonneg (by positivity), ← Real.rpow_mul (by positivity)]
  ring_nf

omit [NormedSpace ℝ F] in
/-- A function dominated by a multiple of `(1 + ‖x‖ ^ 2) ^ (-s / 2)` lies in `Lᵖ` for every
additive Haar measure when `d < p s`, where `d` is the dimension of `V`; this forces
`0 < p < ∞`. -/
theorem memLp_of_norm_le_mul_rpow_neg_one_add_norm_sq [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [BorelSpace V] [Nontrivial V] {μ : Measure V} [μ.IsAddHaarMeasure] {s : ℝ} {p : ℝ≥0∞}
    (hps : (finrank ℝ V : ℝ) < p.toReal * s) {G : V → F}
    (hG : AEStronglyMeasurable G μ) {C : ℝ} (hle : ∀ x, ‖G x‖ ≤ C * (1 + ‖x‖ ^ 2) ^ (-s / 2)) :
    MemLp G p μ := by
  obtain ⟨hp0, hp⟩ := ENNReal.toReal_ne_zero.1 fun h ↦ by
    rw [h, zero_mul] at hps
    exact (Nat.cast_nonneg _).not_gt hps
  exact ((memLp_rpow_neg_one_add_norm_sq_iff μ s hp0 hp).2 hps).of_le_mul hG
    (Filter.Eventually.of_forall fun x ↦
      (hle x).trans_eq (by rw [Real.norm_of_nonneg (by positivity)]))

/-- The `k`-th derivative of `(1 + ‖x‖ ^ 2) ^ r` lies in `Lᵖ` for every additive Haar measure when
`d < p (k - 2r)`, where `d` is the dimension of `V`: it is dominated by a multiple of
`(1 + ‖x‖ ^ 2) ^ (r - k / 2)`. -/
theorem memLp_iteratedFDeriv_one_add_norm_sq_rpow [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [BorelSpace V] [Nontrivial V] (μ : Measure V) [μ.IsAddHaarMeasure] (r : ℝ) (k : ℕ)
    {p : ℝ≥0∞} (hpk : (finrank ℝ V : ℝ) < p.toReal * (k - 2 * r)) :
    MemLp (iteratedFDeriv ℝ k fun x : V ↦ (1 + ‖x‖ ^ 2) ^ r) p μ := by
  obtain ⟨C, hC⟩ := exists_norm_iteratedFDeriv_one_add_norm_sq_rpow_le (E := V) r k
  refine memLp_of_norm_le_mul_rpow_neg_one_add_norm_sq hpk
    ((contDiff_one_add_norm_sq_rpow r (n := k)).continuous_iteratedFDeriv
      le_rfl).aestronglyMeasurable (C := C) fun x ↦ (hC x).trans_eq ?_
  congr 2
  ring

/-- **A negative Japanese bracket weight makes polynomial growth square integrable.** If
`‖f x‖ ≤ C (1 + ‖x‖) ^ k` almost everywhere, then `x ↦ (1 + ‖x‖ ^ 2) ^ (s / 2) • f x` is square
integrable for every additive Haar measure on a finite-dimensional real normed space of dimension
`d < -2 (s + k)`. -/
theorem memLp_two_one_add_norm_sq_rpow_smul_of_norm_le [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure] {f : V → F}
    (hf : AEStronglyMeasurable f μ) {C : ℝ} {k : ℕ} (hfC : ∀ᵐ x ∂μ, ‖f x‖ ≤ C * (1 + ‖x‖) ^ k)
    {s : ℝ} (hs : (finrank ℝ V : ℝ) < -2 * (s + k)) :
    MemLp (fun x ↦ (1 + ‖x‖ ^ 2) ^ (s / 2) • f x) 2 μ := by
  refine ((memLp_rpow_neg_one_add_norm_sq μ (s := -(s + k)) (by linarith)).const_mul
    (C * 2 ^ k)).mono' ((((continuous_const.add (continuous_norm.pow 2)).rpow_const fun x ↦
      Or.inl (by positivity : (0 : ℝ) < 1 + ‖x‖ ^ 2).ne').aestronglyMeasurable).smul hf) ?_
  filter_upwards [hfC] with x hx
  -- `⟨x⟩ ^ s (1 + ‖x‖) ^ k ≤ 2 ^ k ⟨x⟩ ^ (s + k)`.
  have hC0 : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hx) (by positivity)
  have hk : (1 + ‖x‖) ^ k ≤ 2 ^ k * (1 + ‖x‖ ^ 2) ^ ((k : ℝ) / 2) := by
    simpa [one_add_one_eq_two] using Real.one_add_mul_abs_rpow_le ‖x‖ zero_le_one k.cast_nonneg
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  calc (1 + ‖x‖ ^ 2) ^ (s / 2) * ‖f x‖
      ≤ (1 + ‖x‖ ^ 2) ^ (s / 2) * (C * (2 ^ k * (1 + ‖x‖ ^ 2) ^ ((k : ℝ) / 2))) := by
        gcongr
        exact hx.trans (by gcongr)
    _ = C * 2 ^ k * (1 + ‖x‖ ^ 2) ^ (-(-(s + k)) / 2) := by
        rw [neg_neg, one_add_norm_sq_rpow_add]
        ring

/-- **The `L¹` norm is bounded by a weighted `L²` norm.** For every `s` and every function `v`,
`‖v‖₁ ≤ ‖(1 + ‖·‖ ^ 2) ^ (-s / 2)‖₂ ‖(1 + ‖·‖ ^ 2) ^ (s / 2) v‖₂`. The first factor is finite
when `2s > dim V` (`TauCeti.memLp_rpow_neg_one_add_norm_sq`). -/
theorem eLpNorm_one_le_eLpNorm_rpow_neg_one_add_norm_sq_mul_eLpNorm_one_add_norm_sq_rpow_smul
    (μ : Measure V) (s : ℝ) (v : V → F) :
    eLpNorm v 1 μ ≤ eLpNorm (fun x : V => (1 + ‖x‖ ^ 2) ^ (-s / 2)) 2 μ *
      eLpNorm (fun x => (1 + ‖x‖ ^ 2) ^ (s / 2) • v x) 2 μ := by
  have h : v = (fun x : V => (1 + ‖x‖ ^ 2) ^ (-s / 2)) •
      fun x => (1 + ‖x‖ ^ 2) ^ (s / 2) • v x := by
    funext x
    rw [Pi.smul_apply', smul_smul, one_add_norm_sq_rpow_neg_mul_rpow, one_smul]
  conv_lhs => rw [h]
  exact eLpNorm_smul_le_mul_eLpNorm_of_pos one_pos

/-- **The `L¹` norm on the line is bounded by a shifted weighted `L²` norm**, as lower integrals.
For every centre `c`, every exponent `b` and every almost everywhere strongly measurable
function `g : ℝ → E`,
`(∫⁻ ‖g‖ₑ)² ≤ (∫⁻ σ, (1 + σ ^ 2) ^ (-b)) * ∫⁻ τ, (1 + (τ - c) ^ 2) ^ b ‖g τ‖ₑ ²`, by the
Cauchy–Schwarz inequality `MeasureTheory.sq_lintegral_le` for `(1 + (τ - c) ^ 2) ^ (-b)` and
`(1 + (τ - c) ^ 2) ^ b ‖g‖ₑ ²`, whose product is `‖g‖ₑ ²`, and translation invariance. The first
factor is finite when `b > 1 / 2`. -/
theorem sq_lintegral_enorm_le_lintegral_one_add_sq_rpow_neg_mul_lintegral {E : Type*}
    [NormedAddCommGroup E] {g : ℝ → E} (hg : AEStronglyMeasurable g) (c b : ℝ) :
    (∫⁻ τ, ‖g τ‖ₑ) ^ 2 ≤ (∫⁻ σ, ENNReal.ofReal ((1 + σ ^ 2) ^ (-b))) *
      ∫⁻ τ, ENNReal.ofReal ((1 + (τ - c) ^ 2) ^ b) * ‖g τ‖ₑ ^ 2 := by
  -- Cauchy–Schwarz for `⟨τ - c⟩^{-2b}` and `⟨τ - c⟩^{2b} ‖g‖²`, whose product is `‖g‖²`.
  rw [← lintegral_sub_right_eq_self (fun σ => ENNReal.ofReal ((1 + σ ^ 2) ^ (-b))) c]
  refine sq_lintegral_le (by fun_prop)
    ((by fun_prop : AEMeasurable (fun τ : ℝ => ENNReal.ofReal ((1 + (τ - c) ^ 2) ^ b))).mul
      (hg.eNorm.pow_const 2)) (.of_forall fun τ => ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), Real.rpow_neg (by positivity),
    inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]

/-- **Rescaled Japanese-bracket integrability** on a finite-dimensional real normed space: for
`0 < c` and `finrank ℝ E < r`, `v ↦ (1 + c * ‖v‖ ^ 2) ^ (-r / 2)` is `μ`-integrable. -/
theorem integrable_rpow_neg_one_add_mul_norm_sq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {c r : ℝ} (hc : 0 < c) (hr : (finrank ℝ E : ℝ) < r) :
    Integrable (fun v : E ↦ (1 + c * ‖v‖ ^ 2) ^ (-r / 2)) μ := by
  have hbase := integrable_rpow_neg_one_add_norm_sq (μ := μ) hr
  have hsqrt : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  refine (hbase.comp_smul hsqrt).congr (.of_forall fun v ↦ ?_)
  dsimp only
  rw [TauCeti.norm_sqrt_smul_sq hc.le v]

section Weight

variable [NormedSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V] (μ : Measure V)
  [μ.IsAddHaarMeasure]

omit [MeasurableSpace V] [FiniteDimensional ℝ V] [BorelSpace V] in
/-- The weight `(‖x‖ + c) ^ (-s)` is `c ^ (-s)` times the dilate of `(‖x‖ + 1) ^ (-s)` by `c`. -/
private theorem rpow_neg_norm_add_eq {c : ℝ} (hc : 0 < c) (s : ℝ) (x : V) :
    (‖x‖ + c) ^ (-s) = c ^ (-s) * (‖c⁻¹ • x‖ + 1) ^ (-s) := by
  rw [← Real.mul_rpow hc.le (by positivity), norm_smul, norm_inv, Real.norm_of_nonneg hc.le,
    mul_add, mul_one, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]

/-- **Scaling of the integral of the weight `(‖x‖ + c) ^ (-s)`.** For `c > 0`,
`∫ (‖x‖ + c) ^ (-s) dx = c ^ (d - s) ∫ (‖x‖ + 1) ^ (-s) dx`, where `d` is the dimension of `V`. -/
theorem integral_rpow_neg_norm_add {c : ℝ} (hc : 0 < c) (s : ℝ) :
    ∫ x, (‖x‖ + c) ^ (-s) ∂μ = c ^ ((finrank ℝ V : ℝ) - s) * ∫ x, (‖x‖ + 1) ^ (-s) ∂μ := by
  rw [integral_congr_ae (.of_forall (rpow_neg_norm_add_eq hc s)), integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg μ (fun x : V => (‖x‖ + 1) ^ (-s)) hc.le,
    smul_eq_mul, ← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hc, neg_add_eq_sub]

/-- **Scaling of the `Lʳ` norms of the weight `(‖x‖ + c) ^ (-s)`.** For `c > 0`,
`‖(‖·‖ + c) ^ (-s)‖_r = c ^ (d/r - s) ‖(‖·‖ + 1) ^ (-s)‖_r`, where `d` is the dimension of `V`
and `d/r` is `0` at `r = ∞`. -/
theorem eLpNorm_rpow_neg_norm_add {c : ℝ} (hc : 0 < c) (s : ℝ) (r : ℝ≥0∞) :
    eLpNorm (fun x : V => (‖x‖ + c) ^ (-s)) r μ =
      ENNReal.ofReal (c ^ ((finrank ℝ V : ℝ) / r.toReal - s)) *
        eLpNorm (fun x : V => (‖x‖ + 1) ^ (-s)) r μ := by
  rw [funext (rpow_neg_norm_add_eq hc s)]
  exact Measure.eLpNorm_rpow_neg_smul_comp_inv_smul μ (fun x : V => (‖x‖ + 1) ^ (-s)) hc s r

/-- **`Lʳ` bounds on the weight `(‖x‖ + c) ^ (-s)`, uniform in `c` and `r`.** For `s > d`, the
dimension of `V`, there is `M` with `‖(‖·‖ + c) ^ (-s)‖_r ≤ M c ^ (d/r - s)` for all `c > 0` and
`1 ≤ r ≤ ∞`. -/
theorem exists_eLpNorm_rpow_neg_norm_add_le {s : ℝ} (hs : (finrank ℝ V : ℝ) < s) :
    ∃ M, 0 ≤ M ∧ ∀ ⦃c : ℝ⦄, 0 < c → ∀ ⦃r : ℝ≥0∞⦄, 1 ≤ r →
      eLpNorm (fun x : V => (‖x‖ + c) ^ (-s)) r μ ≤
        ENNReal.ofReal (M * c ^ ((finrank ℝ V : ℝ) / r.toReal - s)) := by
  set g : V → ℝ := fun x => (‖x‖ + 1) ^ (-s)
  have hgm : AEStronglyMeasurable g μ := by fun_prop
  have hg1 : eLpNorm g 1 μ ≠ ∞ := by
    refine (memLp_one_iff_integrable.2
      ((integrable_one_add_norm (μ := μ) hs).congr ?_)).eLpNorm_ne_top
    exact .of_forall fun x => by simp only [g, add_comm]
  have hg1' : ∀ x, ‖g x‖ ≤ 1 := fun x => by
    rw [Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg x]) (by linarith)
  have hgtop : eLpNorm g ∞ μ ≠ ∞ :=
    ((eLpNorm_le_of_ae_bound hgm (.of_forall hg1')).trans_lt (by simp)).ne
  -- Every `Lʳ` norm with `1 ≤ r ≤ ∞` is at most the larger of the `L¹` and `L^∞` norms.
  set M := max (eLpNorm g 1 μ) (eLpNorm g ∞ μ)
  have hM : M ≠ ∞ := max_ne_top hg1 hgtop
  refine ⟨M.toReal, by positivity, fun c hc r hr => ?_⟩
  rw [eLpNorm_rpow_neg_norm_add μ hc s r, mul_comm M.toReal, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_toReal hM]
  gcongr
  exact eLpNorm_le_max_of_le_of_le one_ne_zero hr le_top

end Weight

end TauCeti
