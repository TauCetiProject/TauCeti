/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Group.FundamentalDomain.Translation

/-!
# Convolution of lattice-periodic functions with a probability density

Let `b` be a basis of a finite-dimensional real vector space `V`, spanning the lattice `Γ`, let `F`
be its fundamental domain (`ZSpan.fundamentalDomain b`), and let `ρ` be a continuous probability
density on `V` with compact support. Convolution with `ρ` maps continuous `Γ`-periodic functions to
continuous `Γ`-periodic functions, and preserves their integral over `F`. If moreover `ρ ≥ ε > 0` on
the differences of points of `F`, it is a strict contraction, by the factor `1 - ε vol F`, on the
functions whose integral over `F` is zero. This file proves this and deduces the following.

* A continuous periodic function `p` with `ρ ⋆ p = p` is constant.
* The equation `p - ρ ⋆ p = q` has a continuous periodic solution `p` for every continuous periodic
  `q` whose integral over `F` is zero, namely `p = ∑ n, ρ ⋆ ⋯ ⋆ ρ ⋆ q`.

If `ρ` is radial, both apply to functions that are harmonic, or holomorphic, up to periodic
functions, since such a `ρ` reproduces harmonic functions. They replace the Fourier series that are
usually used to solve such equations on the torus `V / Γ`.

## Main results

* `ZSpan.setIntegral_convolution_eq`: convolution with `ρ` preserves the integral over `F`.
* `ZSpan.norm_convolution_le_of_setIntegral_eq_zero`: the contraction estimate.
* `ZSpan.eq_of_convolution_eq_self`: a continuous periodic function reproduced by `ρ` is constant.
* `ZSpan.exists_sub_convolution_eq`: the equation `p - ρ ⋆ p = q`.
-/

public section

open Function MeasureTheory Module Set Submodule
open scoped Convolution

/-- The convolution of any function with a periodic function is periodic. -/
theorem Function.Periodic.convolution_right {𝕜 G E E' F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [AddCommGroup G]
    [MeasurableSpace G] {μ : Measure G} {f : G → E} {g : G → E'} {a : G} (hg : Periodic g a)
    (L : E →L[𝕜] E' →L[𝕜] F) : Periodic (f ⋆[L, μ] g) a := fun x ↦ by
  simp only [convolution_def, add_sub_right_comm, hg _]

namespace ZSpan

variable {ι V W : Type*} [Finite ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] (b : Basis ι ℝ V)

/-- A continuous function on `V`, periodic under the lattice spanned by a basis, is bounded. -/
theorem exists_norm_le_of_periodic {p : V → W} (hp : Continuous p)
    (hper : ∀ a ∈ span ℤ (range b), Periodic p a) : ∃ C, ∀ x, ‖p x‖ ≤ C := by
  have : FiniteDimensional ℝ V := b.finiteDimensional_of_finite
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  obtain ⟨C, hC⟩ := (fundamentalDomain_isBounded b).isCompact_closure.exists_bound_of_continuousOn
    hp.continuousOn
  refine ⟨C, fun x ↦ ?_⟩
  obtain ⟨a, ha, -⟩ := exist_unique_vadd_mem_fundamentalDomain b x
  rw [← hper a a.property x, add_comm]
  exact hC _ (subset_closure ha)

variable [NormedSpace ℝ W] [MeasurableSpace V] [BorelSpace V] {μ : Measure V}
  [μ.IsAddHaarMeasure] {ρ : V → ℝ} {p : V → W}

/-- Convolution with a continuous kernel `ρ` of compact support multiplies the integral of a
continuous periodic function over a fundamental domain by the integral of `ρ`. -/
theorem setIntegral_convolution_eq [CompleteSpace W] (hρ : Continuous ρ)
    (hρs : HasCompactSupport ρ) (hp : Continuous p)
    (hper : ∀ a ∈ span ℤ (range b), Periodic p a) :
    ∫ x in fundamentalDomain b, (ρ ⋆[.lsmul ℝ ℝ, μ] p) x ∂μ =
      (∫ x, ρ x ∂μ) • ∫ x in fundamentalDomain b, p x ∂μ := by
  have : FiniteDimensional ℝ V := b.finiteDimensional_of_finite
  have : Countable (span ℤ (range b)).toAddSubgroup :=
    inferInstanceAs (Countable (span ℤ (range b)))
  obtain ⟨C, hC⟩ := exists_norm_le_of_periodic b hp hper
  have : IsFiniteMeasure (μ.restrict (fundamentalDomain b)) :=
    ⟨by simpa using (fundamentalDomain_isBounded b).measure_lt_top⟩
  have hint : Integrable (uncurry fun x t ↦ ρ t • p (x - t))
      ((μ.restrict (fundamentalDomain b)).prod μ) :=
    ((integrable_const C).mul_prod (hρ.integrable_of_hasCompactSupport hρs).norm).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun y ↦ by
        rw [uncurry, norm_smul, mul_comm]
        gcongr
        exact hC _)
  simp only [convolution_lsmul]
  rw [integral_integral_swap hint, ← integral_smul_const]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  have h := (ZSpan.isAddFundamentalDomain' b μ).setIntegral_comp_add_right (f := p)
    (fun a ↦ .of_forall fun x ↦ by
      simpa only [AddSubgroup.vadd_def, vadd_eq_add, add_comm (a : V)] using
        hper a a.property x) (-t)
  simp only [integral_smul, sub_eq_add_neg, h]

/-- Subtracting its mean value from a continuous function gives a function with integral zero over
the fundamental domain. -/
private theorem setIntegral_sub_mean_eq_zero [CompleteSpace W] (hp : Continuous p) :
    ∫ x in fundamentalDomain b, (p x - (μ.real (fundamentalDomain b))⁻¹ •
      ∫ y in fundamentalDomain b, p y ∂μ) ∂μ = 0 := by
  have : FiniteDimensional ℝ V := b.finiteDimensional_of_finite
  have hFfin : μ (fundamentalDomain b) ≠ ⊤ := (fundamentalDomain_isBounded b).measure_lt_top.ne
  have hi : IntegrableOn p (fundamentalDomain b) μ := (hp.continuousOn.integrableOn_compact
    (fundamentalDomain_isBounded b).isCompact_closure).mono_set subset_closure
  rw [integral_sub hi (integrableOn_const hFfin), setIntegral_const, smul_smul,
    mul_inv_cancel₀, one_smul, sub_self]
  exact (measureReal_ne_zero_iff hFfin).2 (measure_fundamentalDomain_ne_zero b)

omit [NormedSpace ℝ V] in
/-- The integrand of the convolution of a continuous kernel of compact support with a continuous
function is integrable. -/
private theorem integrable_sub_smul (hρ : Continuous ρ)
    (hρs : HasCompactSupport ρ) (hp : Continuous p) (x : V) :
    Integrable (fun y ↦ ρ (x - y) • p y) μ :=
  Continuous.integrable_of_hasCompactSupport (by fun_prop)
    ((hρs.comp_homeomorph (Homeomorph.subLeft x)).smul_right)

section Contraction

variable {ε : ℝ} (hρ : Continuous ρ) (hρs : HasCompactSupport ρ) (hρ₀ : ∀ x, 0 ≤ ρ x)
  (hρ₁ : ∫ x, ρ x ∂μ = 1)
  (hρε : ∀ x ∈ fundamentalDomain b, ∀ y ∈ fundamentalDomain b, ε ≤ ρ (x - y))

include hρ hρs hρ₀ hρ₁ hρε

/-- The mass of the constant `ε` over a fundamental domain is at most the mass of `ρ`. -/
private theorem mul_measureReal_le_one : ε * μ.real (fundamentalDomain b) ≤ 1 := by
  have : FiniteDimensional ℝ V := b.finiteDimensional_of_finite
  have hF := fundamentalDomain_measurableSet b
  have hi : Integrable (fun y ↦ ρ (0 - y)) μ :=
    (hρ.integrable_of_hasCompactSupport hρs).comp_sub_left 0
  have h0 : (0 : V) ∈ fundamentalDomain b := by simp [mem_fundamentalDomain]
  calc ε * μ.real (fundamentalDomain b) = ∫ _ in fundamentalDomain b, ε ∂μ := by simp [mul_comm]
    _ ≤ ∫ y in fundamentalDomain b, ρ (0 - y) ∂μ :=
      setIntegral_mono_on (integrableOn_const (fundamentalDomain_isBounded b).measure_lt_top.ne)
        hi.integrableOn hF fun y hy ↦ hρε 0 h0 y hy
    _ ≤ ∫ y, ρ (0 - y) ∂μ := setIntegral_le_integral hi (.of_forall fun _ ↦ hρ₀ _)
    _ = 1 := by rw [integral_sub_left_eq_self ρ μ 0, hρ₁]

/-- **Convolution contracts periodic functions of mean zero.** Let `ρ` be a continuous probability
density of compact support with `ρ ≥ ε` on the differences of points of the fundamental domain `F`.
If `p` is continuous and periodic with `∫_F p = 0` and `‖p‖ ≤ C`, then
`‖ρ ⋆ p‖ ≤ (1 - ε vol F) C`. -/
theorem norm_convolution_le_of_setIntegral_eq_zero (hp : Continuous p)
    (hper : ∀ a ∈ span ℤ (range b), Periodic p a) (hp₀ : ∫ x in fundamentalDomain b, p x ∂μ = 0)
    {C : ℝ} (hC : ∀ x, ‖p x‖ ≤ C) (x : V) :
    ‖(ρ ⋆[.lsmul ℝ ℝ, μ] p) x‖ ≤ (1 - ε * μ.real (fundamentalDomain b)) * C := by
  have : FiniteDimensional ℝ V := b.finiteDimensional_of_finite
  -- By periodicity `x` may be taken in `F`.
  wlog hx : x ∈ fundamentalDomain b generalizing x
  · obtain ⟨a, ha, -⟩ := exist_unique_vadd_mem_fundamentalDomain b x
    rw [← (hper a a.property).convolution_right (μ := μ) (.lsmul ℝ ℝ) x, add_comm]
    exact this _ ha
  set F := fundamentalDomain b
  have hF : MeasurableSet F := fundamentalDomain_measurableSet b
  have hFfin : μ F ≠ ⊤ := (fundamentalDomain_isBounded b).measure_lt_top.ne
  have hi := integrable_sub_smul (μ := μ) hρ hρs hp x
  have hiF : Integrable (F.indicator fun y ↦ ε • p y) μ :=
    (integrable_indicator_iff hF).2 <| (hp.continuousOn.integrableOn_compact
      (fundamentalDomain_isBounded b).isCompact_closure).mono_set subset_closure |>.smul ε
  have hiρ : Integrable (fun y ↦ ρ (x - y)) μ :=
    (hρ.integrable_of_hasCompactSupport hρs).comp_sub_left x
  have hiε : Integrable (F.indicator fun _ ↦ ε) μ :=
    (integrable_indicator_iff hF).2 (integrableOn_const hFfin)
  -- Subtract `ε ∫_F p = 0`; the remaining kernel is nonnegative, of mass `1 - ε vol F`.
  have h : (ρ ⋆[.lsmul ℝ ℝ, μ] p) x =
      ∫ y, (ρ (x - y) • p y - F.indicator (fun y ↦ ε • p y) y) ∂μ := by
    rw [integral_sub hi hiF, integral_indicator hF, integral_smul, hp₀, smul_zero, sub_zero,
      convolution_lsmul_swap]
  calc ‖(ρ ⋆[.lsmul ℝ ℝ, μ] p) x‖
      ≤ ∫ y, (ρ (x - y) - F.indicator (fun _ ↦ ε) y) * C ∂μ := by
        rw [h]
        refine norm_integral_le_of_norm_le ((hiρ.sub hiε).mul_const C) (.of_forall fun y ↦ ?_)
        by_cases hy : y ∈ F
        · simp only [indicator_of_mem hy, ← sub_smul, norm_smul]
          rw [Real.norm_of_nonneg (sub_nonneg.2 (hρε x hx y hy))]
          exact mul_le_mul_of_nonneg_left (hC y) (sub_nonneg.2 (hρε x hx y hy))
        · simp only [indicator_of_notMem hy, sub_zero, norm_smul]
          rw [Real.norm_of_nonneg (hρ₀ _)]
          exact mul_le_mul_of_nonneg_left (hC y) (hρ₀ _)
    _ = (1 - ε * μ.real F) * C := by
        rw [integral_mul_const, integral_sub hiρ hiε, integral_sub_left_eq_self ρ μ x, hρ₁,
          integral_indicator hF, setIntegral_const, smul_eq_mul, mul_comm (μ.real F)]

/-- The iterated convolutions of a continuous periodic function of mean zero are continuous,
periodic, of mean zero, and decrease geometrically. -/
private theorem iterate_convolution (hp : Continuous p)
    (hper : ∀ a ∈ span ℤ (range b), Periodic p a) (hp₀ : ∫ x in fundamentalDomain b, p x ∂μ = 0)
    {C : ℝ} (hC : ∀ x, ‖p x‖ ≤ C) (n : ℕ) :
    Continuous ((ρ ⋆[.lsmul ℝ ℝ, μ] ·)^[n] p) ∧
      (∀ a ∈ span ℤ (range b), Periodic ((ρ ⋆[.lsmul ℝ ℝ, μ] ·)^[n] p) a) ∧
      ∫ x in fundamentalDomain b, (ρ ⋆[.lsmul ℝ ℝ, μ] ·)^[n] p x ∂μ = 0 ∧
      ∀ x, ‖(ρ ⋆[.lsmul ℝ ℝ, μ] ·)^[n] p x‖ ≤
        (1 - ε * μ.real (fundamentalDomain b)) ^ n * C := by
  have : FiniteDimensional ℝ V := b.finiteDimensional_of_finite
  induction n with
  | zero => exact ⟨hp, hper, hp₀, by simpa using hC⟩
  | succ n ih =>
    obtain ⟨h₁, h₂, h₃, h₄⟩ := ih
    simp only [iterate_succ_apply']
    refine ⟨hρs.continuous_convolution_left _ hρ h₁.locallyIntegrable,
      fun a ha ↦ (h₂ a ha).convolution_right _, ?_, fun x ↦ ?_⟩
    · by_cases hW : CompleteSpace W
      · rw [setIntegral_convolution_eq b hρ hρs h₁ h₂, h₃, smul_zero]
      · exact integral_of_not_completeSpace hW
    · rw [pow_succ', mul_assoc]
      exact norm_convolution_le_of_setIntegral_eq_zero b hρ hρs hρ₀ hρ₁ hρε h₁ h₂ h₃ h₄ x

variable [CompleteSpace W] (hε : 0 < ε)

include hε

omit hρ hρs hρ₀ hρ₁ hρε in
private theorem one_sub_mul_measureReal_lt_one :
    1 - ε * μ.real (fundamentalDomain b) < 1 := by
  have : FiniteDimensional ℝ V := b.finiteDimensional_of_finite
  have h : 0 < μ.real (fundamentalDomain b) :=
    measureReal_nonneg.lt_of_ne' <|
      (measureReal_ne_zero_iff (fundamentalDomain_isBounded b).measure_lt_top.ne).2
        (measure_fundamentalDomain_ne_zero b)
  linarith [mul_pos hε h]

/-- **A continuous periodic function reproduced by a probability density is constant**, if the
density is bounded below by `ε > 0` on the differences of points of a fundamental domain. -/
theorem eq_of_convolution_eq_self (hp : Continuous p)
    (hper : ∀ a ∈ span ℤ (range b), Periodic p a) (h : ρ ⋆[.lsmul ℝ ℝ, μ] p = p) (x y : V) :
    p x = p y := by
  have : FiniteDimensional ℝ V := b.finiteDimensional_of_finite
  -- Subtract the mean value `m`.
  let m : W := (μ.real (fundamentalDomain b))⁻¹ • ∫ x in fundamentalDomain b, p x ∂μ
  have hq : Continuous fun x ↦ p x - m := by fun_prop
  have hqper (a : V) (ha : a ∈ span ℤ (range b)) : Periodic (fun x ↦ p x - m) a :=
    fun x ↦ by simp only [hper a ha x]
  have hq₀ : ∫ x in fundamentalDomain b, (p x - m) ∂μ = 0 := setIntegral_sub_mean_eq_zero b hp
  have hqρ : ρ ⋆[.lsmul ℝ ℝ, μ] (fun x ↦ p x - m) = fun x ↦ p x - m := by
    ext z
    have hz := congrFun h z
    rw [convolution_lsmul_swap] at hz ⊢
    simp only [smul_sub]
    rw [integral_sub (integrable_sub_smul hρ hρs hp z)
      (integrable_sub_smul hρ hρs continuous_const z), hz, integral_smul_const,
      integral_sub_left_eq_self ρ μ z, hρ₁, one_smul]
  obtain ⟨C, hC⟩ := exists_norm_le_of_periodic b hq hqper
  have hlim : Filter.Tendsto (fun n : ℕ ↦ (1 - ε * μ.real (fundamentalDomain b)) ^ n * C)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (sub_nonneg.2 (mul_measureReal_le_one b hρ hρs hρ₀ hρ₁ hρε))
      (one_sub_mul_measureReal_lt_one b hε)).mul_const C
  have hzero (z : V) : p z - m = 0 := norm_le_zero_iff.1 <|
    ge_of_tendsto' hlim fun n ↦ by
      have hn := (iterate_convolution b hρ hρs hρ₀ hρ₁ hρε hq hqper hq₀ hC n).2.2.2 z
      rwa [iterate_fixed (f := (ρ ⋆[.lsmul ℝ ℝ, μ] ·)) hqρ] at hn
  rw [sub_eq_zero.1 (hzero x), sub_eq_zero.1 (hzero y)]

/-- **The equation `p - ρ ⋆ p = q` for periodic functions.** Let `ρ` be a continuous probability
density of compact support, bounded below by `ε > 0` on the differences of points of a fundamental
domain `F`. For every continuous periodic `q` with `∫_F q = 0` there is a continuous periodic `p`
with `p - ρ ⋆ p = q`. -/
theorem exists_sub_convolution_eq {q : V → W} (hq : Continuous q)
    (hqper : ∀ a ∈ span ℤ (range b), Periodic q a)
    (hq₀ : ∫ x in fundamentalDomain b, q x ∂μ = 0) :
    ∃ p : V → W, Continuous p ∧ (∀ a ∈ span ℤ (range b), Periodic p a) ∧
      p - ρ ⋆[.lsmul ℝ ℝ, μ] p = q := by
  have : FiniteDimensional ℝ V := b.finiteDimensional_of_finite
  obtain ⟨C, hC⟩ := exists_norm_le_of_periodic b hq hqper
  have hf := iterate_convolution b hρ hρs hρ₀ hρ₁ hρε hq hqper hq₀ hC
  set r := 1 - ε * μ.real (fundamentalDomain b)
  have hsum : Summable fun n : ℕ ↦ r ^ n * C := (summable_geometric_of_lt_one
    (sub_nonneg.2 (mul_measureReal_le_one b hρ hρs hρ₀ hρ₁ hρε))
    (one_sub_mul_measureReal_lt_one b hε)).mul_right C
  set f : ℕ → V → W := fun n ↦ (ρ ⋆[.lsmul ℝ ℝ, μ] ·)^[n] q
  have hfs (x : V) : Summable (f · x) := .of_norm_bounded hsum fun n ↦ (hf n).2.2.2 x
  refine ⟨fun x ↦ ∑' n, f n x, continuous_tsum (fun n ↦ (hf n).1) hsum fun n ↦ (hf n).2.2.2,
    fun a ha x ↦ tsum_congr fun n ↦ (hf n).2.1 a ha x, funext fun x ↦ ?_⟩
  have hi (n : ℕ) := integrable_sub_smul (μ := μ) hρ hρs (hf n).1 x
  have hiρ : Integrable (fun y ↦ ρ (x - y)) μ :=
    (hρ.integrable_of_hasCompactSupport hρs).comp_sub_left x
  -- Convolution with `ρ` commutes with the sum, and shifts it by one.
  have hconv : (ρ ⋆[.lsmul ℝ ℝ, μ] fun x ↦ ∑' n, f n x) x = ∑' n, f (n + 1) x := by
    rw [convolution_lsmul_swap]
    simp only [← tsum_const_smul'']
    rw [← integral_tsum_of_summable_integral_norm hi]
    · refine tsum_congr fun n ↦ ?_
      simp only [f, iterate_succ_apply']
      exact convolution_lsmul_swap.symm
    · refine hsum.of_nonneg_of_le (fun n ↦ by positivity) fun n ↦ ?_
      calc ∫ y, ‖ρ (x - y) • f n y‖ ∂μ ≤ ∫ y, ρ (x - y) * (r ^ n * C) ∂μ :=
            integral_mono (hi n).norm (hiρ.mul_const _) fun y ↦ by
              rw [norm_smul, Real.norm_of_nonneg (hρ₀ _)]
              exact mul_le_mul_of_nonneg_left ((hf n).2.2.2 y) (hρ₀ _)
        _ = r ^ n * C := by
            rw [integral_mul_const, integral_sub_left_eq_self ρ μ x, hρ₁, one_mul]
  rw [Pi.sub_apply, hconv, (hfs x).tsum_eq_zero_add, add_sub_cancel_right]
  -- The iterate of index zero is `q`.
  rfl

/-- **The equation `p - ρ ⋆ p = q` up to a constant.** Let `ρ` be a continuous probability density
of compact support, bounded below by `ε > 0` on the differences of points of a fundamental domain.
For every continuous periodic `q` there are a continuous periodic `p` and a constant `m` with
`p - ρ ⋆ p = q - m`. -/
theorem exists_sub_convolution_eq_sub_const {q : V → W} (hq : Continuous q)
    (hqper : ∀ a ∈ span ℤ (range b), Periodic q a) :
    ∃ (p : V → W) (m : W), Continuous p ∧ (∀ a ∈ span ℤ (range b), Periodic p a) ∧
      p - ρ ⋆[.lsmul ℝ ℝ, μ] p = fun x ↦ q x - m := by
  obtain ⟨p, hp⟩ := exists_sub_convolution_eq b hρ hρs hρ₀ hρ₁ hρε hε (hq.sub continuous_const)
    (fun a ha x ↦ congrArg (· - _) (hqper a ha x)) (setIntegral_sub_mean_eq_zero (μ := μ) b hq)
  exact ⟨p, _, hp⟩

end Contraction

end ZSpan
