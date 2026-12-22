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
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.Probability.ConditionalProbability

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

/-- Convolving a normalised indicator `μ_A = (μ.real A)⁻¹ • A.indicator 1` with `f` computes the
expectation of `y ↦ f (y⁻¹ * x)` under the conditional measure `μ[|A]`. -/
theorem mconvolution_normalizedIndicator_apply {μ : Measure G} [Mul G] [Inv G] {A : Set G}
    (hA : MeasurableSet A) (f : G → 𝕜) (x : G) :
    ((μ.real A)⁻¹ • A.indicator (1 : G → 𝕜) ⋆ₘ[μ] f) x = ∫ y, f (y⁻¹ * x) ∂μ[|A] := by
  rw [mconvolution_def, ProbabilityTheory.integral_cond_eq_setAverage, setAverage_eq,
    ← integral_indicator hA, ← integral_smul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ A <;> simp [hy, Algebra.smul_def]

/-- Left-translation invariance of `eLpNorm` for a left-invariant measure. -/
theorem eLpNorm_comp_mul_left_eq [Group G] [MeasurableMul G] {μ : Measure G}
    [μ.IsMulLeftInvariant] (h : G → 𝕜) (p : ℝ≥0∞) (g : G) :
    eLpNorm (fun y ↦ h (g * y)) p μ = eLpNorm h p μ := by
  simpa only [Function.comp_def, map_mul_left_eq_self μ g] using
    ((measurableEmbedding_mulLeft g).eLpNorm_map_measure (μ := μ) (g := h) (p := p)).symm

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
  rw [mconvolution_normalizedIndicator_apply hX, ProbabilityTheory.integral_cond_eq_setAverage,
    setAverage_eq, integral_sub hh (integrableOn_const hX₁), setIntegral_const, smul_sub,
    smul_smul, inv_mul_cancel₀ hXpos.ne', one_smul]

/-- Pointwise bound from averaging over almost periods: if `‖h (x⁻¹ * y) - h y‖ ≤ δ` for every
`x ∈ X`, then `‖(μ_X ⋆ₘ[μ] h) y - h y‖ ≤ δ`. -/
theorem norm_mconvolution_normalized_sub_le {μ : Measure G} {X : Set G}
    (hX : MeasurableSet X) (hX₀ : μ X ≠ 0) (hX₁ : μ X ≠ ∞) {h : G → 𝕜} {y : G}
    (hh : IntegrableOn (fun x ↦ h (x⁻¹ * y)) X μ) {δ : ℝ}
    (hδ : ∀ x ∈ X, ‖h (x⁻¹ * y) - h y‖ ≤ δ) :
    ‖((μ.real X)⁻¹ • X.indicator (1 : G → 𝕜) ⋆ₘ[μ] h) y - h y‖ ≤ δ := by
  obtain ⟨x₀, hx₀⟩ := nonempty_of_measure_ne_zero hX₀
  rw [mconvolution_normalized_sub_eq_integral hX hX₀ hX₁ hh, ← setAverage_eq]
  exact TauCeti.norm_setAverage_le_of_norm_le_const ((norm_nonneg _).trans (hδ x₀ hx₀)) hδ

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
  have hmem_shift : MemLp (fun q : G × G ↦ h₀ (q.2⁻¹ * q.1)) p (μ.prod μ[|X]) :=
    ((hh.ae_eq hhh₀).comp_snd μ[|X]).comp_measurePreserving
      (measurePreserving_prod_inv_mul_swap μ μ[|X])
  have hdiff_ae : (fun y ↦ ((μ.real X)⁻¹ • X.indicator (1 : G → 𝕜) ⋆ₘ[μ] h) y - h y) =ᵐ[μ]
      fun y ↦ ∫ x, (h₀ (x⁻¹ * y) - h₀ y) ∂μ[|X] := by
    filter_upwards [hhh₀, hmem_shift.ae_memLp_prod_right] with y hy hys
    rw [mconvolution_normalizedIndicator_eq_cond hX hhh₀ y, hy,
      integral_sub (hys.integrable hp) (integrable_const _),
      integral_const, probReal_univ, one_smul]
  have hmeas_q : Measurable (fun q : G × G ↦ h₀ (q.2⁻¹ * q.1) - h₀ q.1) :=
    (hh₀m.comp (measurable_snd.inv.mul measurable_fst)).sub (hh₀m.comp measurable_fst)
  rw [eLpNorm_congr_ae hdiff_ae]
  refine (eLpNorm_integral_prod_left_le hp (fun q : G × G ↦ h₀ (q.2⁻¹ * q.1) - h₀ q.1)).trans ?_
  rw [TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm_left hmeas_q.aestronglyMeasurable]
  simpa only [measure_univ, ENNReal.one_rpow, smul_eq_mul, mul_one] using
    eLpNorm_le_of_ae_eNorm_bound (μ := μ[|X]) (p := p)
      hmeas_q.aestronglyMeasurable.eLpNorm_prod_left (ae_cond_of_forall_mem hX hslice)

end MeasureTheory
