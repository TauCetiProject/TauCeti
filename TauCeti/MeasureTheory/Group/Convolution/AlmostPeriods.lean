/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.ConditionalProbability
public import TauCeti.MeasureTheory.Group.Convolution.Basic
import TauCeti.Algebra.Group.Pointwise.Set.Pow
import TauCeti.MeasureTheory.Function.Lp.AverageProduct
import TauCeti.MeasureTheory.Function.LpSeminorm.Translation
import TauCeti.MeasureTheory.Group.Measure
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.Probability.ConditionalProbability

/-!
# Normalised indicator convolutions, iterated almost periods, and averaging

Let `G` be a group carrying a measure `μ`, and let `μ_A = (μ.real A)⁻¹ • A.indicator 1` be the
normalised indicator of a measurable set `A` with `0 < μ A < ∞`. Convolving `μ_A` with `f` averages
the left translates `x ↦ f (a⁻¹ * x)` over `a ∈ A` with respect to Mathlib's conditional measure
`μ[|A] = (μ A)⁻¹ • μ.restrict A`.

This file provides:

* **Normalised indicator convolution as conditional expectation.**
  `MeasureTheory.measureReal_inv_smul_indicator_one_mconvolution_apply`, its pointwise
  a.e.-representative form
  `MeasureTheory.measureReal_inv_smul_indicator_one_mconvolution_apply_of_ae_eq`, and its
  a.e.-equality form
  `MeasureTheory.measureReal_inv_smul_indicator_one_mconvolution_ae_eq_integral_cond` (needing only
  left invariance).
* **Iterated almost periods.** The general principle for any left-translation-invariant
  subadditive functional (`MeasureTheory.comp_inv_mul_sub_le_of_mem_pow`, and additively
  `MeasureTheory.comp_neg_add_sub_le_of_mem_nsmul`), extending `δ`-almost periods from a set `A`
  to `j • δ`-almost periods on `A ^ j` (or `j • A`), specialized both pointwise
  (`MeasureTheory.norm_comp_inv_mul_sub_le_of_mem_pow`,
  `MeasureTheory.norm_comp_neg_add_sub_le_of_mem_nsmul`) and in `Lᵖ`
  (`MeasureTheory.eLpNorm_comp_inv_mul_sub_le_of_mem_pow`,
  `MeasureTheory.eLpNorm_comp_neg_add_sub_le_of_mem_nsmul`).
* **Averaging identity and bounds.** For a measurable set `X` with `0 < μ X < ∞`, if the translated
  slice `x ↦ h (x⁻¹ * y)` is integrable on `X`, then `(μ_X ⋆ₘ[μ] h) y - h y` equals the average of
  `h (x⁻¹ * y) - h y` over `x ∈ X`
  (`MeasureTheory.measureReal_inv_smul_indicator_one_mconvolution_sub_eq_integral`), controlling
  `μ_X ⋆ₘ[μ] h - h` in pointwise norm
  (`MeasureTheory.norm_measureReal_inv_smul_indicator_one_mconvolution_sub_le`). For `h ∈ Lᵖ(μ)`
  with `1 ≤ p`, it controls `μ_X ⋆ₘ[μ] h - h` in `Lᵖ` norm
  (`MeasureTheory.eLpNorm_measureReal_inv_smul_indicator_one_mconvolution_sub_le`).

## References

* T. Sanders, *The structure theory of set addition revisited*, Bull. Amer. Math. Soc. 50 (2013),
  93–127, §§7–8.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Pointwise ProbabilityTheory

namespace MeasureTheory

open Measure

variable {G E 𝕜 : Type*} {mG : MeasurableSpace G} [RCLike 𝕜]

/-- Convolving a normalised indicator `μ_A = (μ.real A)⁻¹ • A.indicator 1` with `f` computes the
expectation of `y ↦ f (y⁻¹ * x)` under the conditional measure `μ[|A]`. -/
theorem measureReal_inv_smul_indicator_one_mconvolution_apply {μ : Measure G} [Mul G] [Inv G]
    {A : Set G} (hA : MeasurableSet A) (f : G → 𝕜) (x : G) :
    ((μ.real A)⁻¹ • A.indicator (1 : G → 𝕜) ⋆ₘ[μ] f) x = ∫ y, f (y⁻¹ * x) ∂μ[|A] := by
  rw [mconvolution_def, ProbabilityTheory.integral_cond_eq_setAverage, setAverage_eq,
    ← integral_indicator hA, ← integral_smul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ A <;> simp [hy, Algebra.smul_def]

/-- Pointwise conditional-expectation formula for `μ_A ⋆ₘ[μ] f` using any `μ`-a.e. equal
representative `f₀` of `f`. -/
theorem measureReal_inv_smul_indicator_one_mconvolution_apply_of_ae_eq [Group G] [MeasurableMul G]
    [MeasurableInv G] {μ : Measure G} [μ.IsMulLeftInvariant] [μ.IsInvInvariant]
    {A : Set G} (hA : MeasurableSet A) {f f₀ : G → 𝕜} (hff₀ : f =ᵐ[μ] f₀) (x : G) :
    ((μ.real A)⁻¹ • A.indicator (1 : G → 𝕜) ⋆ₘ[μ] f) x = ∫ y, f₀ (y⁻¹ * x) ∂μ[|A] := by
  rw [measureReal_inv_smul_indicator_one_mconvolution_apply hA]
  exact integral_congr_ae
    (ae_smul_measure (ae_restrict_of_ae
      ((Measure.measurePreserving_inv_mul_right μ x).quasiMeasurePreserving.ae hff₀)) _)

/-- Almost-everywhere conditional-expectation formula for `μ_A ⋆ₘ[μ] f` using any `μ`-a.e. equal
representative `f₀` of `f`. Unlike
`measureReal_inv_smul_indicator_one_mconvolution_apply_of_ae_eq`, this needs only left invariance
of `μ`. -/
theorem measureReal_inv_smul_indicator_one_mconvolution_ae_eq_integral_cond [Group G]
    [MeasurableMul₂ G] [MeasurableInv G] {μ : Measure G} [SFinite μ] [μ.IsMulLeftInvariant]
    {A : Set G} (hA : MeasurableSet A) {f f₀ : G → 𝕜} (hff₀ : f =ᵐ[μ] f₀) :
    ((μ.real A)⁻¹ • A.indicator (1 : G → 𝕜) ⋆ₘ[μ] f) =ᵐ[μ]
      fun x ↦ ∫ y, f₀ (y⁻¹ * x) ∂μ[|A] := by
  filter_upwards [mconvolution_congr_ae (ν := μ) .rfl hff₀] with x hx
  rw [hx, measureReal_inv_smul_indicator_one_mconvolution_apply hA]

/-- **Averaging identity.** For a measurable set `X` with `0 < μ X < ∞` and `h` such that the
translated slice `x ↦ h (x⁻¹ * y)` is integrable on `X`, the difference `(μ_X ⋆ₘ[μ] h) y - h y`
is the average over `x ∈ X` of `h (x⁻¹ * y) - h y`. -/
theorem measureReal_inv_smul_indicator_one_mconvolution_sub_eq_integral [Mul G] [Inv G]
    {μ : Measure G} {X : Set G} (hX : MeasurableSet X) (hX₀ : μ X ≠ 0) (hX₁ : μ X ≠ ∞)
    {h : G → 𝕜} {y : G} (hh : IntegrableOn (fun x ↦ h (x⁻¹ * y)) X μ) :
    ((μ.real X)⁻¹ • X.indicator (1 : G → 𝕜) ⋆ₘ[μ] h) y - h y =
      (μ.real X)⁻¹ • ∫ x in X, (h (x⁻¹ * y) - h y) ∂μ := by
  rw [measureReal_inv_smul_indicator_one_mconvolution_apply hX,
    ProbabilityTheory.integral_cond_eq_setAverage,
    ← setAverage_eq, setAverage_fun_sub hh (integrableOn_const hX₁), setAverage_const hX₀ hX₁]

/-- Pointwise bound from averaging over almost periods: if `x ↦ h (x⁻¹ * y)` is integrable on `X`
and `‖h (x⁻¹ * y) - h y‖ ≤ δ` for every `x ∈ X`, then `‖(μ_X ⋆ₘ[μ] h) y - h y‖ ≤ δ`. -/
theorem norm_measureReal_inv_smul_indicator_one_mconvolution_sub_le [Mul G] [Inv G] {μ : Measure G}
    {X : Set G} (hX : MeasurableSet X) (hX₀ : μ X ≠ 0) (hX₁ : μ X ≠ ∞) {h : G → 𝕜} {y : G}
    (hh : IntegrableOn (fun x ↦ h (x⁻¹ * y)) X μ) {δ : ℝ}
    (hδ : ∀ x ∈ X, ‖h (x⁻¹ * y) - h y‖ ≤ δ) :
    ‖((μ.real X)⁻¹ • X.indicator (1 : G → 𝕜) ⋆ₘ[μ] h) y - h y‖ ≤ δ := by
  obtain ⟨x₀, hx₀⟩ := nonempty_of_measure_ne_zero hX₀
  rw [measureReal_inv_smul_indicator_one_mconvolution_sub_eq_integral hX hX₀ hX₁ hh,
    ← setAverage_eq]
  exact TauCeti.norm_setAverage_le_of_norm_le_const ((norm_nonneg _).trans (hδ x₀ hx₀)) hδ

section Iteration

variable [Group G]

/-- **General iterated almost periods.** Let `ν` be a left-translation-invariant, subadditive
functional on functions `G → E` with `ν 0 = 0` (for example any left-translation-invariant norm or
`Lᵖ` seminorm). If every `x ∈ A` satisfies `ν (fun y ↦ h (x⁻¹ * y) - h y) ≤ δ`, then every
`x ∈ A ^ j` satisfies `ν (fun y ↦ h (x⁻¹ * y) - h y) ≤ j • δ`. -/
@[to_additive
/-- **General iterated almost periods (additive).** Let `ν` be a left-translation-invariant,
subadditive functional on functions `G → E` with `ν 0 = 0`. If every `x ∈ A` satisfies
`ν (fun y ↦ h (-x + y) - h y) ≤ δ`, then every `x ∈ j • A` satisfies
`ν (fun y ↦ h (-x + y) - h y) ≤ j • δ`. -/]
theorem comp_inv_mul_sub_le_of_mem_pow {α : Type*} [AddCommGroup E] [AddCommMonoid α]
    [PartialOrder α] [IsOrderedAddMonoid α] {ν : (G → E) → α} (hν0 : ν 0 = 0)
    (hνadd : ∀ f g, ν (f + g) ≤ ν f + ν g)
    (hνtrans : ∀ (f : G → E) (g : G), ν (fun y ↦ f (g * y)) = ν f)
    {h : G → E} {A : Set G} {δ : α}
    (hA : ∀ x ∈ A, ν (fun y ↦ h (x⁻¹ * y) - h y) ≤ δ) (j : ℕ) {x : G} (hx : x ∈ A ^ j) :
    ν (fun y ↦ h (x⁻¹ * y) - h y) ≤ j • δ := by
  refine Set.le_nsmul_of_mem_pow (d := fun x ↦ ν (fun y ↦ h (x⁻¹ * y) - h y))
    (by simpa only [inv_one, one_mul, sub_self, Pi.zero_def] using hν0) ?_ hA j hx
  intro u v
  have heq : (fun y ↦ h ((u * v)⁻¹ * y) - h y) =
      (fun y ↦ h (v⁻¹ * (u⁻¹ * y)) - h (u⁻¹ * y)) + (fun y ↦ h (u⁻¹ * y) - h y) := by
    ext y; simp [mul_assoc]
  rw [heq]
  exact (hνadd _ _).trans_eq (by rw [hνtrans (fun y ↦ h (v⁻¹ * y) - h y) u⁻¹, add_comm])

/-- Iterated pointwise almost periods: if every `x ∈ A` translates `h : G → E` by at most `δ` at
every point, then every `x ∈ A ^ j` translates `h` by at most `j * δ` at every point. -/
@[to_additive
/-- Iterated pointwise almost periods (additive): if every `x ∈ A` satisfies
`‖h (-x + y) - h y‖ ≤ δ` for all `y`, then every `x ∈ j • A` satisfies
`‖h (-x + y) - h y‖ ≤ j * δ` for all `y`. -/]
theorem norm_comp_inv_mul_sub_le_of_mem_pow [SeminormedAddCommGroup E] {h : G → E} {A : Set G}
    {δ : ℝ} (hA : ∀ x ∈ A, ∀ y, ‖h (x⁻¹ * y) - h y‖ ≤ δ) (j : ℕ) {x : G} (hx : x ∈ A ^ j)
    (y : G) :
    ‖h (x⁻¹ * y) - h y‖ ≤ j * δ := by
  cases j with
  | zero =>
    rw [pow_zero, Set.mem_one] at hx
    simp [hx]
  | succ j =>
    have h0 : 0 ≤ δ := by
      rw [pow_succ, Set.mem_mul] at hx
      obtain ⟨_, _, v, hv, _⟩ := hx
      exact (norm_nonneg _).trans (hA v hv y)
    have hle : (⨆ z, ‖h (x⁻¹ * z) - h z‖ₑ) ≤ (j + 1) • ENNReal.ofReal δ :=
      comp_inv_mul_sub_le_of_mem_pow (ν := fun f : G → E ↦ ⨆ z, ‖f z‖ₑ)
        (by simp)
        (fun f g ↦ iSup_le fun z ↦ (eNorm_add_le (f z) (g z)).trans
          (add_le_add (le_iSup (fun z ↦ ‖f z‖ₑ) z) (le_iSup (fun z ↦ ‖g z‖ₑ) z)))
        (fun f g ↦ (Equiv.mulLeft g).iSup_comp (g := fun z ↦ ‖f z‖ₑ))
        (fun a ha ↦ iSup_le fun z ↦ by
          rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hA a ha z))
        (j + 1) hx
    have hy : ‖h (x⁻¹ * y) - h y‖ₑ ≤ ENNReal.ofReal ((j + 1 : ℕ) * δ) :=
      ((le_iSup (fun z ↦ ‖h (x⁻¹ * z) - h z‖ₑ) y).trans hle).trans_eq
        (by rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)])
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg _) h0)).1
      (by rwa [ofReal_norm])

/-- Iterated `Lᵖ` almost periods: for a left-invariant measure `μ`, if `1 ≤ p` and every `x ∈ A`
satisfies `‖fun y ↦ h (x⁻¹ * y) - h y‖_p ≤ δ`, then every `x ∈ A ^ j` satisfies
`‖fun y ↦ h (x⁻¹ * y) - h y‖_p ≤ j • δ`. -/
@[to_additive
/-- Iterated `Lᵖ` almost periods (additive): for a left-addition-invariant measure `μ`, if `1 ≤ p`
and every `x ∈ A` satisfies `‖fun y ↦ h (-x + y) - h y‖_p ≤ δ`, then every `x ∈ j • A` satisfies
`‖fun y ↦ h (-x + y) - h y‖_p ≤ j • δ`. -/]
theorem eLpNorm_comp_inv_mul_sub_le_of_mem_pow [MeasurableMul G] [SeminormedAddCommGroup E]
    {μ : Measure G} [μ.IsMulLeftInvariant] {p : ℝ≥0∞} (hp : 1 ≤ p) {h : G → E}
    {A : Set G} {δ : ℝ≥0∞} (hA : ∀ x ∈ A, eLpNorm (fun y ↦ h (x⁻¹ * y) - h y) p μ ≤ δ)
    (j : ℕ) {x : G} (hx : x ∈ A ^ j) :
    eLpNorm (fun y ↦ h (x⁻¹ * y) - h y) p μ ≤ j • δ :=
  comp_inv_mul_sub_le_of_mem_pow (ν := fun f : G → E ↦ eLpNorm f p μ)
    (by simp) (fun _ _ ↦ eLpNorm_add_le hp) (fun f g ↦ eLpNorm_mul_left_eq_self f p g) hA j hx

/-- `Lᵖ` bound from averaging over almost periods: for `1 ≤ p`, `h ∈ Lᵖ(μ)`, and a measurable set
`X` with `0 < μ X < ∞`, if `‖L_x h - h‖_p ≤ δ` for every `x ∈ X`, then `‖μ_X ⋆ₘ[μ] h - h‖_p ≤ δ`.
Only left invariance and `s`-finiteness of `μ` are required. -/
theorem eLpNorm_measureReal_inv_smul_indicator_one_mconvolution_sub_le [MeasurableMul₂ G]
    [MeasurableInv G] {μ : Measure G} [SFinite μ] [μ.IsMulLeftInvariant]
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
    filter_upwards [measureReal_inv_smul_indicator_one_mconvolution_ae_eq_integral_cond hX hhh₀,
      hhh₀, hmem_shift.ae_memLp_prod_right] with y hym hy hys
    rw [hym, hy, integral_sub (hys.integrable hp) (integrable_const _),
      integral_const, probReal_univ, one_smul]
  have hmeas_q : Measurable (fun q : G × G ↦ h₀ (q.2⁻¹ * q.1) - h₀ q.1) :=
    (hh₀m.comp (measurable_snd.inv.mul measurable_fst)).sub (hh₀m.comp measurable_fst)
  rw [eLpNorm_congr_ae hdiff_ae]
  refine (eLpNorm_integral_prod_left_le hp (fun q : G × G ↦ h₀ (q.2⁻¹ * q.1) - h₀ q.1)).trans ?_
  rw [TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm_left hmeas_q.aestronglyMeasurable]
  simpa only [measure_univ, ENNReal.one_rpow, smul_eq_mul, mul_one] using
    eLpNorm_le_of_ae_eNorm_bound (μ := μ[|X]) (p := p)
      hmeas_q.aestronglyMeasurable.eLpNorm_prod_left (ae_cond_of_forall_mem hX hslice)

end Iteration

end MeasureTheory
