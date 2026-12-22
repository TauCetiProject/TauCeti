/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.ConditionalProbability
public import TauCeti.MeasureTheory.Group.Convolution.Basic
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.MeasureTheory.Function.Lp.AverageProduct

/-!
# Iterated almost periods and averaging for group convolutions

Let `G` be a group carrying a measure `μ`, and let `μ_A = (μ.real A)⁻¹ • A.indicator 1` be the
normalised indicator of a measurable set `A` with `0 < μ A < ∞`. Convolving `μ_A` with `f` averages
the left translates `x ↦ f (a⁻¹ * x)` over `a ∈ A` with respect to Mathlib's conditional measure
`μ[|A] = (μ A)⁻¹ • μ.restrict A`.

This file provides:

* **Normalised indicator convolution as conditional expectation.**
  `MeasureTheory.mconvolution_normalizedIndicator_apply` and its a.e.-representative form
  `MeasureTheory.mconvolution_normalizedIndicator_eq_cond`, plus left-translation invariance of
  `eLpNorm` (`MeasureTheory.eLpNorm_comp_mul_left_eq`).
* **Iterated almost periods.** Triangle inequalities extend `δ`-almost periods from a set `A` to
  `jδ`-almost periods on `A ^ j`, both pointwise
  (`MeasureTheory.norm_comp_inv_mul_sub_le_of_mem_pow`) and in `Lᵖ`
  (`MeasureTheory.eLpNorm_comp_inv_mul_sub_le_of_mem_pow`).
* **Averaging identity and bounds.** For a measurable set `X` with `0 < μ X < ∞`,
  `(μ_X ⋆ₘ[μ] h) y - h y` equals the average of `h (x⁻¹ * y) - h y` over `x ∈ X`
  (`MeasureTheory.mconvolution_normalized_sub_eq_integral`), controlling `μ_X ⋆ₘ[μ] h - h` in both
  pointwise norm (`MeasureTheory.norm_mconvolution_normalized_sub_le`) and `Lᵖ` norm
  (`MeasureTheory.eLpNorm_mconvolution_normalized_sub_le`).

## References

* T. Sanders, *The structure theory of set addition revisited*, Bull. Amer. Math. Soc. 50 (2013),
  93–127, §§7–8.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Pointwise ProbabilityTheory

namespace MeasureTheory

open Measure

variable {G 𝕜 : Type*} {mG : MeasurableSpace G} [RCLike 𝕜]

private theorem integral_cond_eq {μ : Measure G} (A : Set G) (h : G → 𝕜) :
    ∫ a, h a ∂μ[|A] = (μ.real A)⁻¹ • ∫ a in A, h a ∂μ := by
  simp [ProbabilityTheory.cond, integral_smul_measure, measureReal_def, ENNReal.toReal_inv]

/-- Convolving a normalised indicator `μ_A = (μ.real A)⁻¹ • A.indicator 1` with `f` computes the
expectation of `y ↦ f (y⁻¹ * x)` under the conditional measure `μ[|A]`. -/
theorem mconvolution_normalizedIndicator_apply {μ : Measure G} [Mul G] [Inv G] {A : Set G}
    (hA : MeasurableSet A) (f : G → 𝕜) (x : G) :
    ((μ.real A)⁻¹ • A.indicator (1 : G → 𝕜) ⋆ₘ[μ] f) x = ∫ y, f (y⁻¹ * x) ∂μ[|A] := by
  rw [mconvolution_def, integral_cond_eq, ← integral_indicator hA, ← integral_smul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ A <;> simp [hy, Algebra.smul_def]

/-- Left-translation invariance of `eLpNorm` for a left-invariant measure. -/
theorem eLpNorm_comp_mul_left_eq [Group G] [MeasurableMul G] {μ : Measure G}
    [μ.IsMulLeftInvariant] (h : G → 𝕜) (p : ℝ≥0∞) (g : G) :
    eLpNorm (fun y ↦ h (g * y)) p μ = eLpNorm h p μ := by
  have hmp := measurePreserving_mul_left μ g
  by_cases hh : AEStronglyMeasurable h μ
  · exact eLpNorm_comp_measurePreserving hh hmp
  · have hh' : ¬ AEStronglyMeasurable (fun y ↦ h (g * y)) μ := fun hcomp ↦ hh <| by
      have := hcomp.comp_measurePreserving (measurePreserving_mul_left μ g⁻¹)
      simpa only [Function.comp_def, mul_inv_cancel_left] using this
    rw [eLpNorm_of_not_aestronglyMeasurable hh', eLpNorm_of_not_aestronglyMeasurable hh]

/-- Pointwise conditional-expectation formula for `μ_A ⋆ₘ[μ] f` using any `μ`-a.e. equal
representative `f₀` of `f`. -/
theorem mconvolution_normalizedIndicator_eq_cond [Group G] [MeasurableMul₂ G]
    [MeasurableInv G] {μ : Measure G} [μ.IsMulLeftInvariant] [μ.IsInvInvariant]
    {A : Set G} (hA : MeasurableSet A) {f f₀ : G → 𝕜} (hff₀ : f =ᵐ[μ] f₀) (x : G) :
    ((μ.real A)⁻¹ • A.indicator (1 : G → 𝕜) ⋆ₘ[μ] f) x = ∫ y, f₀ (y⁻¹ * x) ∂μ[|A] := by
  have hmp : MeasurePreserving (fun a : G ↦ a⁻¹ * x) μ μ := by
    simpa only [mul_inv_rev, inv_inv] using Measure.measurePreserving_mul_right_inv μ x⁻¹
  rw [mconvolution_normalizedIndicator_apply hA]
  exact integral_congr_ae
    (ae_smul_measure (ae_restrict_of_ae (hmp.quasiMeasurePreserving.ae hff₀)) _)

variable [Group G]

/-- Subadditivity along pointwise powers: if `d 1 = 0`, `d (x * z) ≤ d x + d z`, and `d ≤ δ` on
`A`, then `d ≤ j • δ` on `A ^ j`. -/
private theorem le_nsmul_of_mem_pow {α : Type*} [AddCommMonoid α] [PartialOrder α]
    [IsOrderedAddMonoid α] {d : G → α} (hd1 : d 1 = 0)
    (hdmul : ∀ x z, d (x * z) ≤ d x + d z) {A : Set G} {δ : α}
    (hA : ∀ x ∈ A, d x ≤ δ) (j : ℕ) {x : G} (hx : x ∈ A ^ j) :
    d x ≤ j • δ := by
  induction j generalizing x with
  | zero => rw [pow_zero, Set.mem_one] at hx; simp [hx, hd1]
  | succ j ih =>
    rw [pow_succ, Set.mem_mul] at hx
    obtain ⟨u, hu, v, hv, rfl⟩ := hx
    exact ((hdmul u v).trans (add_le_add (ih hu) (hA v hv))).trans_eq (succ_nsmul δ j).symm

/-- Iterated pointwise almost periods: if every `x ∈ A` translates `h` by at most `δ` at every
point, then every `x ∈ A ^ j` translates `h` by at most `j * δ` at every point. -/
theorem norm_comp_inv_mul_sub_le_of_mem_pow {h : G → 𝕜} {A : Set G} {δ : ℝ}
    (hA : ∀ x ∈ A, ∀ y, ‖h (x⁻¹ * y) - h y‖ ≤ δ) (j : ℕ) {x : G} (hx : x ∈ A ^ j) (y : G) :
    ‖h (x⁻¹ * y) - h y‖ ≤ j * δ := by
  induction j generalizing x y with
  | zero => rw [pow_zero, Set.mem_one] at hx; simp [hx]
  | succ j ih =>
    rw [pow_succ, Set.mem_mul] at hx
    obtain ⟨u, hu, v, hv, rfl⟩ := hx
    calc ‖h ((u * v)⁻¹ * y) - h y‖
        = ‖(h (v⁻¹ * (u⁻¹ * y)) - h (u⁻¹ * y)) + (h (u⁻¹ * y) - h y)‖ := by
          congr 1; simp [mul_assoc]
      _ ≤ ‖h (v⁻¹ * (u⁻¹ * y)) - h (u⁻¹ * y)‖ + ‖h (u⁻¹ * y) - h y‖ := norm_add_le _ _
      _ ≤ δ + j * δ := add_le_add (hA v hv (u⁻¹ * y)) (ih hu y)
      _ = (j + 1 : ℕ) * δ := by push_cast; ring

/-- Iterated `Lᵖ` almost periods: if `1 ≤ p` and every `x ∈ A` satisfies
`‖L_x h - h‖_p ≤ δ`, then every `x ∈ A ^ j` satisfies `‖L_x h - h‖_p ≤ j • δ`. -/
theorem eLpNorm_comp_inv_mul_sub_le_of_mem_pow [MeasurableMul G] {μ : Measure G}
    [μ.IsMulLeftInvariant] {p : ℝ≥0∞} (hp : 1 ≤ p) {h : G → 𝕜}
    {A : Set G} {δ : ℝ≥0∞} (hA : ∀ x ∈ A, eLpNorm (fun y ↦ h (x⁻¹ * y) - h y) p μ ≤ δ)
    (j : ℕ) {x : G} (hx : x ∈ A ^ j) :
    eLpNorm (fun y ↦ h (x⁻¹ * y) - h y) p μ ≤ j • δ := by
  refine le_nsmul_of_mem_pow (d := fun x ↦ eLpNorm (fun y ↦ h (x⁻¹ * y) - h y) p μ)
    (by simp) ?_ hA j hx
  intro u v
  have heq : (fun y ↦ h ((u * v)⁻¹ * y) - h y) =
      fun y ↦ (h (v⁻¹ * (u⁻¹ * y)) - h (u⁻¹ * y)) + (h (u⁻¹ * y) - h y) := by
    ext y; simp [mul_assoc]
  calc eLpNorm (fun y ↦ h ((u * v)⁻¹ * y) - h y) p μ
      ≤ eLpNorm (fun y ↦ h (v⁻¹ * (u⁻¹ * y)) - h (u⁻¹ * y)) p μ +
          eLpNorm (fun y ↦ h (u⁻¹ * y) - h y) p μ := by rw [heq]; exact eLpNorm_add_le hp
    _ = eLpNorm (fun y ↦ h (v⁻¹ * y) - h y) p μ + eLpNorm (fun y ↦ h (u⁻¹ * y) - h y) p μ := by
        rw [eLpNorm_comp_mul_left_eq (fun y ↦ h (v⁻¹ * y) - h y) p u⁻¹]
    _ = _ := add_comm _ _

/-- **Averaging identity.** For a measurable set `X` with `0 < μ X < ∞`, the difference
`(μ_X ⋆ₘ[μ] h) y - h y` is the average over `x ∈ X` of `h (x⁻¹ * y) - h y`. -/
theorem mconvolution_normalized_sub_eq_integral {μ : Measure G} {X : Set G}
    (hX : MeasurableSet X) (hX₀ : μ X ≠ 0) (hX₁ : μ X ≠ ∞) {h : G → 𝕜} {y : G}
    (hh : IntegrableOn (fun x ↦ h (x⁻¹ * y)) X μ) :
    ((μ.real X)⁻¹ • X.indicator (1 : G → 𝕜) ⋆ₘ[μ] h) y - h y =
      (μ.real X)⁻¹ • ∫ x in X, (h (x⁻¹ * y) - h y) ∂μ := by
  have hXpos : 0 < μ.real X := ENNReal.toReal_pos hX₀ hX₁
  rw [mconvolution_normalizedIndicator_apply hX, integral_cond_eq,
    integral_sub hh (integrableOn_const hX₁), setIntegral_const, smul_sub, smul_smul,
    inv_mul_cancel₀ hXpos.ne', one_smul]

/-- Pointwise bound from averaging over almost periods: if `‖h (x⁻¹ * y) - h y‖ ≤ δ` for every
`x ∈ X`, then `‖(μ_X ⋆ₘ[μ] h) y - h y‖ ≤ δ`. -/
theorem norm_mconvolution_normalized_sub_le {μ : Measure G} {X : Set G}
    (hX : MeasurableSet X) (hX₀ : μ X ≠ 0) (hX₁ : μ X ≠ ∞) {h : G → 𝕜} {y : G}
    (hh : IntegrableOn (fun x ↦ h (x⁻¹ * y)) X μ) {δ : ℝ}
    (hδ : ∀ x ∈ X, ‖h (x⁻¹ * y) - h y‖ ≤ δ) :
    ‖((μ.real X)⁻¹ • X.indicator (1 : G → 𝕜) ⋆ₘ[μ] h) y - h y‖ ≤ δ := by
  have hXpos : 0 < μ.real X := ENNReal.toReal_pos hX₀ hX₁
  rw [mconvolution_normalized_sub_eq_integral hX hX₀ hX₁ hh, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 hXpos.le)]
  calc (μ.real X)⁻¹ * ‖∫ x in X, (h (x⁻¹ * y) - h y) ∂μ‖
      ≤ (μ.real X)⁻¹ * ∫ x in X, ‖h (x⁻¹ * y) - h y‖ ∂μ := by
        gcongr; exact norm_integral_le_integral_norm _
    _ ≤ (μ.real X)⁻¹ * ∫ _ in X, δ ∂μ :=
        mul_le_mul_of_nonneg_left
          (setIntegral_mono_on (hh.sub (integrableOn_const hX₁)).norm
            (integrableOn_const hX₁) hX hδ)
          (inv_nonneg.2 hXpos.le)
    _ = δ := by simp [inv_mul_cancel_left₀ hXpos.ne']

/-- Membership in `Lᵖ(μ × ν)` for the left-translate pullback `(y, x) ↦ h₀ (x⁻¹ * y)` when
`h₀ ∈ Lᵖ(μ)` and `ν` is a probability measure. -/
private theorem memLp_inv_mul_prod [MeasurableMul₂ G] [MeasurableInv G] {μ ν : Measure G}
    [SigmaFinite μ] [IsProbabilityMeasure ν] [μ.IsMulLeftInvariant] {p : ℝ≥0∞} (hp : 1 ≤ p)
    {h₀ : G → 𝕜} (hh₀m : Measurable h₀) (hh₀ : MemLp h₀ p μ) :
    MemLp (fun q : G × G ↦ h₀ (q.2⁻¹ * q.1)) p (μ.prod ν) := by
  have hm_s : Measurable (fun q : G × G ↦ h₀ (q.2⁻¹ * q.1)) :=
    hh₀m.comp (measurable_snd.inv.mul measurable_fst)
  rw [memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp).ne']
  rcases eq_or_ne p ∞ with rfl | hpt
  · rw [eLpNorm_exponent_top hm_s.aestronglyMeasurable]
    have hlt := hh₀.eLpNorm_lt_top
    rw [eLpNorm_exponent_top hh₀m.aestronglyMeasurable] at hlt
    refine (eLpNormEssSup_le_of_ae_eNorm_bound ?_).trans_lt hlt
    have hswap : ∀ᵐ x ∂ν, ∀ᵐ y ∂μ, ‖h₀ (x⁻¹ * y)‖ₑ ≤ eLpNormEssSup h₀ μ :=
      .of_forall fun x ↦ (measurePreserving_mul_left μ x⁻¹).quasiMeasurePreserving.ae
        ae_le_eLpNormEssSup
    have hm_set : MeasurableSet {q : G × G | ‖h₀ (q.1⁻¹ * q.2)‖ₑ ≤ eLpNormEssSup h₀ μ} :=
      ((hm_s.comp measurable_swap).eNorm) measurableSet_Iic
    exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae
      ((Measure.ae_prod_iff_ae_ae hm_set).2 hswap)
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hm_s.aestronglyMeasurable,
      lintegral_prod_symm _ (hm_s.eNorm.aemeasurable.pow_const _)]
    have hinner (x : G) : ∫⁻ y, ‖h₀ (x⁻¹ * y)‖ₑ ^ p.toReal ∂μ = ∫⁻ y, ‖h₀ y‖ₑ ^ p.toReal ∂μ :=
      lintegral_mul_left_eq_self (fun y ↦ ‖h₀ y‖ₑ ^ p.toReal) x⁻¹
    simp_rw [hinner]
    rw [lintegral_const, measure_univ, mul_one,
      ← eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hh₀m.aestronglyMeasurable]
    exact hh₀.eLpNorm_lt_top

/-- Product `Lᵖ` bound for `(y, x) ↦ h₀ (x⁻¹ * y) - h₀ y` from slice bounds on `X`. -/
private theorem eLpNorm_inv_mul_sub_prod_le [MeasurableMul₂ G] [MeasurableInv G] {μ : Measure G}
    [SigmaFinite μ] {X : Set G} (hX : MeasurableSet X) (hX₀ : μ X ≠ 0) (hX₁ : μ X ≠ ∞)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {h₀ : G → 𝕜} (hh₀m : Measurable h₀) {δ : ℝ≥0∞}
    (hslice : ∀ x ∈ X, eLpNorm (fun y ↦ h₀ (x⁻¹ * y) - h₀ y) p μ ≤ δ) :
    eLpNorm (fun q : G × G ↦ h₀ (q.2⁻¹ * q.1) - h₀ q.1) p (μ.prod μ[|X]) ≤ δ := by
  have : IsProbabilityMeasure μ[|X] := cond_isProbabilityMeasure_of_finite hX₀ hX₁
  have hmeas_q : Measurable (fun q : G × G ↦ h₀ (q.2⁻¹ * q.1) - h₀ q.1) :=
    (hh₀m.comp (measurable_snd.inv.mul measurable_fst)).sub (hh₀m.comp measurable_fst)
  have hx_mem : ∀ᵐ x ∂μ[|X], x ∈ X := ae_smul_measure (ae_restrict_mem hX) _
  rcases eq_or_ne p ∞ with rfl | hpt
  · rw [eLpNorm_exponent_top hmeas_q.aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
    have hswap : ∀ᵐ x ∂μ[|X], ∀ᵐ y ∂μ, ‖h₀ (x⁻¹ * y) - h₀ y‖ₑ ≤ δ := hx_mem.mono fun x hx ↦ by
      have hle := hslice x hx
      have hm_sl : AEStronglyMeasurable (fun y ↦ h₀ (x⁻¹ * y) - h₀ y) μ :=
        ((hh₀m.comp (measurable_const_mul x⁻¹)).sub hh₀m).aestronglyMeasurable
      rw [eLpNorm_exponent_top hm_sl] at hle
      exact ae_le_eLpNormEssSup.mono fun y hy ↦ hy.trans hle
    have hm_set : MeasurableSet {q : G × G | ‖h₀ (q.1⁻¹ * q.2) - h₀ q.2‖ₑ ≤ δ} :=
      ((hmeas_q.comp measurable_swap).eNorm) measurableSet_Iic
    exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae
      ((Measure.ae_prod_iff_ae_ae hm_set).2 hswap)
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hmeas_q.aestronglyMeasurable,
      lintegral_prod_symm _ (hmeas_q.eNorm.aemeasurable.pow_const _)]
    have hbd : ∫⁻ x, ∫⁻ y, ‖h₀ (x⁻¹ * y) - h₀ y‖ₑ ^ p.toReal ∂μ ∂μ[|X] ≤ δ ^ p.toReal := by
      calc ∫⁻ x, ∫⁻ y, ‖h₀ (x⁻¹ * y) - h₀ y‖ₑ ^ p.toReal ∂μ ∂μ[|X]
          ≤ ∫⁻ _, δ ^ p.toReal ∂μ[|X] :=
            lintegral_mono_ae (hx_mem.mono fun x hx ↦ by
              have hle := hslice x hx
              have hm_sl : AEStronglyMeasurable (fun y ↦ h₀ (x⁻¹ * y) - h₀ y) μ :=
                ((hh₀m.comp (measurable_const_mul x⁻¹)).sub hh₀m).aestronglyMeasurable
              rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hm_sl] at hle
              have hpow := ENNReal.rpow_le_rpow hle hp_pos.le
              rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one] at hpow)
        _ = δ ^ p.toReal := by rw [lintegral_const, measure_univ, mul_one]
    exact (ENNReal.rpow_le_rpow hbd (by positivity)).trans_eq
      (by rw [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one])

/-- `Lᵖ` bound from averaging over almost periods: for `1 ≤ p` and a measurable set `X` with
`0 < μ X < ∞`, if `‖L_x h - h‖_p ≤ δ` for every `x ∈ X`, then `‖μ_X ⋆ₘ[μ] h - h‖_p ≤ δ`. -/
theorem eLpNorm_mconvolution_normalized_sub_le [MeasurableMul₂ G] [MeasurableInv G]
    {μ : Measure G} [SigmaFinite μ] [μ.IsMulLeftInvariant] [μ.IsInvInvariant]
    {X : Set G} (hX : MeasurableSet X) (hX₀ : μ X ≠ 0) (hX₁ : μ X ≠ ∞)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {h : G → 𝕜} (hh : MemLp h p μ) {δ : ℝ≥0∞}
    (hδ : ∀ x ∈ X, eLpNorm (fun y ↦ h (x⁻¹ * y) - h y) p μ ≤ δ) :
    eLpNorm (fun y ↦ ((μ.real X)⁻¹ • X.indicator (1 : G → 𝕜) ⋆ₘ[μ] h) y - h y) p μ ≤ δ := by
  have : IsProbabilityMeasure μ[|X] := cond_isProbabilityMeasure_of_finite hX₀ hX₁
  set h₀ := hh.aestronglyMeasurable.mk h
  have hhh₀ : h =ᵐ[μ] h₀ := hh.aestronglyMeasurable.ae_eq_mk
  have hh₀m : Measurable h₀ := hh.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hslice (x : G) (hx : x ∈ X) : eLpNorm (fun y ↦ h₀ (x⁻¹ * y) - h₀ y) p μ ≤ δ := by
    refine (eLpNorm_congr_ae ?_).trans_le (hδ x hx)
    filter_upwards [hhh₀, (measurePreserving_mul_left μ x⁻¹).quasiMeasurePreserving.ae hhh₀]
      with y hy hy'
    simp [hy, hy']
  have hmem_shift := memLp_inv_mul_prod (ν := μ[|X]) hp hh₀m (hh.ae_eq hhh₀)
  have hdiff_ae : (fun y ↦ ((μ.real X)⁻¹ • X.indicator (1 : G → 𝕜) ⋆ₘ[μ] h) y - h y) =ᵐ[μ]
      fun y ↦ ∫ x, (h₀ (x⁻¹ * y) - h₀ y) ∂μ[|X] := by
    filter_upwards [hhh₀, hmem_shift.ae_memLp_prod_right] with y hy hys
    rw [mconvolution_normalizedIndicator_eq_cond hX hhh₀ y, hy,
      integral_sub (hys.integrable hp) (integrable_const _),
      integral_const, probReal_univ, one_smul]
  rw [eLpNorm_congr_ae hdiff_ae]
  exact (eLpNorm_integral_prod_left_le hp (fun q : G × G ↦ h₀ (q.2⁻¹ * q.1) - h₀ q.1)).trans
    (eLpNorm_inv_mul_sub_prod_le hX hX₀ hX₁ hp hh₀m hslice)

end MeasureTheory
