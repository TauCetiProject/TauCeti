/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Additive.Energy
public import Mathlib.MeasureTheory.Measure.Count
public import TauCeti.MeasureTheory.Group.Convolution.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.MeasureTheory.Group.Convolution.Comparison

/-!
# Convolutions of indicators and multiplicative energy

Let `G` be a group with a measure `μ`. For measurable sets `A` and `B`, the convolution of their
indicators measures how often a point is a product: `(1_A ⋆ₘ[μ] 1_B) x = μ (A ∩ x • B⁻¹)`, the
measure of the set of `a ∈ A` with `a⁻¹ * x ∈ B`. It is supported in `A * B` and, when `μ` is left
invariant and `A`, `B` have finite measure, it has total integral `μ A * μ B`.

The *multiplicative energy* of `A` and `B` is the squared `L²` norm of this convolution,
`μ.mulEnergy A B = ∫ x, (1_A ⋆ₘ[μ] 1_B) x ^ 2 ∂μ`. It measures the solutions of
`a * b = a' * b'` with `a, a' ∈ A` and `b, b' ∈ B`, and for the counting measure it is Mathlib's
`Finset.mulEnergy`. The Cauchy–Schwarz inequality bounds it below in terms of the measure of the
product set: `μ A ^ 2 * μ B ^ 2 ≤ μ.mulEnergy A B * μ (A * B)`. So sets with small product set
have large energy; the Balog–Szemerédi–Gowers theorem is a partial converse. The statements
follow their `Finset` counterparts in Mathlib, `Finset.le_card_mul_mul_mulEnergy` and
`Finset.mulEnergy_eq_sum_sq'`.

## Main declarations

* `MeasureTheory.indicator_one_mconvolution_indicator_one_apply`:
  `(1_A ⋆ₘ[μ] 1_B) x = μ.real (A ∩ x • B⁻¹)`.
* `MeasureTheory.support_indicator_one_mconvolution_indicator_one_subset`: the convolution of
  indicators is supported in `A * B`.
* `MeasureTheory.integral_indicator_one_mconvolution_indicator_one`: its integral is
  `μ.real A * μ.real B`.
* `MeasureTheory.indicator_one_mconvolution_indicator_one_subgroup`: for a subgroup `H`,
  `1_H ⋆ₘ[μ] 1_H = μ.real H • 1_H`.
* `MeasureTheory.Measure.mulEnergy`: the multiplicative energy `μ.mulEnergy A B`.
* `MeasureTheory.Measure.sq_measureReal_mul_sq_measureReal_le_mulEnergy_mul`: the Cauchy–Schwarz
  bound `μ.real A ^ 2 * μ.real B ^ 2 ≤ μ.mulEnergy A B * μ.real (A * B)`.
* `MeasureTheory.Measure.mulEnergy_le_sq_measureReal_mul_measureReal`: the trivial bound
  `μ.mulEnergy A B ≤ μ.real A ^ 2 * μ.real B`.
* `MeasureTheory.Measure.mulEnergy_inv_inv`: `μ.mulEnergy B⁻¹ A⁻¹ = μ.mulEnergy A B`.
* `MeasureTheory.Measure.mulEnergy_count`: for the counting measure, `mulEnergy` is
  `Finset.mulEnergy`.
* `MeasureTheory.Measure.mulEnergy_subgroup`: a subgroup `H` has energy `μ.real H ^ 3`.

## References

* T. Tao and V. Vu, *Additive combinatorics*, Cambridge Studies in Advanced Mathematics 105,
  Cambridge University Press, 2006, §2.3.
-/

public section

open Function Set
open scoped ENNReal Pointwise Combinatorics.Additive

namespace MeasureTheory

open Measure

variable {G 𝕜 : Type*} {mG : MeasurableSpace G} [RCLike 𝕜] [Group G] {μ : Measure G}
  {A B : Set G}

/-! ### Convolutions of indicators -/

section Indicator

/-- The convolution of the indicators of measurable sets `A` and `B` at `x` is the measure of the
set `A ∩ x • B⁻¹` of points `a ∈ A` with `a⁻¹ * x ∈ B`. -/
theorem indicator_one_mconvolution_indicator_one_apply [MeasurableMul G] [MeasurableInv G]
    (hA : MeasurableSet A) (hB : MeasurableSet B) (x : G) :
    (A.indicator (1 : G → 𝕜) ⋆ₘ[μ] B.indicator 1) x = μ.real (A ∩ x • B⁻¹) := by
  have h : (fun y ↦ A.indicator (1 : G → 𝕜) y * B.indicator 1 (y⁻¹ * x)) =
      (A ∩ x • B⁻¹).indicator 1 := by
    ext y
    rw [inter_indicator_one, Pi.mul_apply]
    congr 1
    exact indicator_const_eq_indicator_const (by simp [mem_smul_set_iff_inv_smul_mem])
  rw [mconvolution_def, h, Pi.one_def, integral_indicator_const _ (hA.inter (hB.inv.const_smul x)),
    RCLike.real_smul_eq_coe_mul, mul_one]

/-- The convolution of the indicators of `A` and `B` is supported in the product set `A * B`. -/
theorem support_indicator_one_mconvolution_indicator_one_subset (A B : Set G) (μ : Measure G) :
    support (A.indicator (1 : G → 𝕜) ⋆ₘ[μ] B.indicator 1) ⊆ A * B :=
  (support_mconvolution_subset _ _ μ).trans <|
    mul_subset_mul (support_indicator_subset) (support_indicator_subset)

variable [MeasurableMul₂ G] [MeasurableInv G] [SFinite μ] [μ.IsMulLeftInvariant]

/-- The integral of the convolution of the indicators of sets `A` and `B` of finite measure is
`μ.real A * μ.real B`. -/
theorem integral_indicator_one_mconvolution_indicator_one (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hAfin : μ A ≠ ∞) (hBfin : μ B ≠ ∞) :
    ∫ x, (A.indicator (1 : G → 𝕜) ⋆ₘ[μ] B.indicator 1) x ∂μ = μ.real A * μ.real B := by
  rw [Pi.one_def, integral_mconvolution ((integrable_indicator_iff hA).2 (integrableOn_const hAfin))
    ((integrable_indicator_iff hB).2 (integrableOn_const hBfin)),
    integral_indicator_const _ hA, integral_indicator_const _ hB, RCLike.real_smul_eq_coe_mul,
    RCLike.real_smul_eq_coe_mul, mul_one, mul_one]

end Indicator

/-- For a measurable subgroup `H`, the convolution of the indicator of `H` with itself is
`μ.real H` times that indicator. -/
theorem indicator_one_mconvolution_indicator_one_subgroup [MeasurableMul G] [MeasurableInv G]
    (H : Subgroup G) (hH : MeasurableSet (H : Set G)) :
    (H : Set G).indicator (1 : G → 𝕜) ⋆ₘ[μ] (H : Set G).indicator 1 =
      (μ.real (H : Set G) : 𝕜) • (H : Set G).indicator 1 := by
  ext x
  rw [indicator_one_mconvolution_indicator_one_apply hH hH, Pi.smul_apply, inv_coe_set]
  by_cases hx : x ∈ H
  · simp [smul_coe_set hx, indicator_of_mem (SetLike.mem_coe.2 hx)]
  · have hxH : (H : Set G) ∩ x • (H : Set G) = ∅ := by
      refine eq_empty_of_forall_notMem fun y ⟨hy, hyx⟩ ↦ hx ?_
      rw [mem_smul_set_iff_inv_smul_mem, smul_eq_mul] at hyx
      simpa using H.mul_mem (SetLike.mem_coe.1 hy) (H.inv_mem hyx)
    simp [hxH, indicator_of_notMem (mt SetLike.mem_coe.1 hx)]

/-! ### Multiplicative energy -/

namespace Measure

/-- The *multiplicative energy* of sets `A` and `B` with respect to a measure `μ` on a group: the
squared `L²` norm `∫ x, (1_A ⋆ₘ[μ] 1_B) x ^ 2 ∂μ` of the convolution of their indicators. It
measures the solutions of `a * b = a' * b'` with `a, a' ∈ A` and `b, b' ∈ B`; for the counting
measure it is `Finset.mulEnergy` (`MeasureTheory.Measure.mulEnergy_count`). -/
noncomputable def mulEnergy (μ : Measure G) (A B : Set G) : ℝ :=
  ∫ x, (A.indicator (1 : G → ℝ) ⋆ₘ[μ] B.indicator 1) x ^ 2 ∂μ

theorem mulEnergy_def (μ : Measure G) (A B : Set G) :
    μ.mulEnergy A B = ∫ x, (A.indicator (1 : G → ℝ) ⋆ₘ[μ] B.indicator 1) x ^ 2 ∂μ := (rfl)

theorem mulEnergy_nonneg (μ : Measure G) (A B : Set G) : 0 ≤ μ.mulEnergy A B :=
  integral_nonneg fun _ ↦ sq_nonneg _

section Measurable

variable [MeasurableMul G] [MeasurableInv G]

/-- The multiplicative energy is the integral of the squared measures `μ.real (A ∩ x • B⁻¹)`. -/
theorem mulEnergy_eq_integral_measureReal_sq (hA : MeasurableSet A) (hB : MeasurableSet B) :
    μ.mulEnergy A B = ∫ x, μ.real (A ∩ x • B⁻¹) ^ 2 ∂μ := by
  simp only [mulEnergy_def, indicator_one_mconvolution_indicator_one_apply (𝕜 := ℝ) hA hB,
    RCLike.ofReal_real_eq_id, id]

/-- A measurable subgroup `H` has multiplicative energy `μ.real H ^ 3`. -/
theorem mulEnergy_subgroup (H : Subgroup G) (hH : MeasurableSet (H : Set G)) :
    μ.mulEnergy H H = μ.real (H : Set G) ^ 3 := by
  have h (x : G) : (((H : Set G).indicator (1 : G → ℝ) ⋆ₘ[μ] (H : Set G).indicator 1) x) ^ 2 =
      (H : Set G).indicator (fun _ ↦ μ.real (H : Set G) ^ 2) x := by
    rw [indicator_one_mconvolution_indicator_one_subgroup H hH]
    by_cases hx : x ∈ (H : Set G) <;> simp [hx]
  simp only [mulEnergy_def, h, integral_indicator_const _ hH, smul_eq_mul]
  ring

/-- The convolution of the indicators of sets of finite measure lies between `0` and
`μ.real A`. -/
private theorem indicator_one_mconvolution_indicator_one_mem_Icc (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hAfin : μ A ≠ ∞) (x : G) :
    (A.indicator (1 : G → ℝ) ⋆ₘ[μ] B.indicator 1) x ∈ Icc 0 (μ.real A) := by
  rw [indicator_one_mconvolution_indicator_one_apply hA hB, RCLike.ofReal_real_eq_id, id]
  exact ⟨measureReal_nonneg, measureReal_mono inter_subset_left hAfin⟩

/-- Inverting both sets and exchanging them preserves the multiplicative energy:
`μ.mulEnergy B⁻¹ A⁻¹ = μ.mulEnergy A B` for a measure invariant under left translation and
inversion. -/
theorem mulEnergy_inv_inv [μ.IsMulLeftInvariant] [μ.IsInvInvariant] (A B : Set G) :
    μ.mulEnergy B⁻¹ A⁻¹ = μ.mulEnergy A B := by
  have h (x : G) : (B⁻¹.indicator (1 : G → ℝ) ⋆ₘ[μ] A⁻¹.indicator 1) x =
      (A.indicator (1 : G → ℝ) ⋆ₘ[μ] B.indicator 1) x⁻¹ := by
    have hinv (S : Set G) : S⁻¹.indicator (1 : G → ℝ) = fun y ↦ S.indicator 1 y⁻¹ := by
      ext y
      by_cases hy : y⁻¹ ∈ S <;> simp [hy]
    rw [mconvolution_apply_inv, hinv, hinv]
  simp only [mulEnergy_def, h]
  exact integral_inv_eq_self (fun x ↦ (A.indicator (1 : G → ℝ) ⋆ₘ[μ] B.indicator 1) x ^ 2) μ

end Measurable

section Invariant

variable [MeasurableMul₂ G] [MeasurableInv G] [SFinite μ] [μ.IsMulLeftInvariant]

/-- The convolution of the indicators of sets of finite measure is integrable. -/
private theorem integrable_indicator_one_mconvolution_indicator_one (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hAfin : μ A ≠ ∞) (hBfin : μ B ≠ ∞) :
    Integrable (A.indicator (1 : G → ℝ) ⋆ₘ[μ] B.indicator 1) μ :=
  ((integrable_indicator_iff hA).2 (integrableOn_const hAfin)).mconvolution
    ((integrable_indicator_iff hB).2 (integrableOn_const hBfin))

/-- The square of the convolution of the indicators of sets of finite measure is integrable. -/
private theorem integrable_indicator_one_mconvolution_indicator_one_sq (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hAfin : μ A ≠ ∞) (hBfin : μ B ≠ ∞) :
    Integrable (fun x ↦ (A.indicator (1 : G → ℝ) ⋆ₘ[μ] B.indicator 1) x ^ 2) μ := by
  have hi := integrable_indicator_one_mconvolution_indicator_one hA hB hAfin hBfin
  refine (hi.const_mul (μ.real A)).mono (hi.aestronglyMeasurable.pow 2) (.of_forall fun x ↦ ?_)
  obtain ⟨h0, h1⟩ := indicator_one_mconvolution_indicator_one_mem_Icc hA hB hAfin x
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (mul_nonneg measureReal_nonneg h0),
    sq]
  exact mul_le_mul_of_nonneg_right h1 h0

/-- **Cauchy–Schwarz bound for the multiplicative energy.** For measurable sets `A` and `B` whose
product set `A * B` has finite (outer) measure,
`μ.real A ^ 2 * μ.real B ^ 2 ≤ μ.mulEnergy A B * μ.real (A * B)`. -/
theorem sq_measureReal_mul_sq_measureReal_le_mulEnergy_mul (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hAB : μ (A * B) ≠ ∞) :
    μ.real A ^ 2 * μ.real B ^ 2 ≤ μ.mulEnergy A B * μ.real (A * B) := by
  -- If `A` or `B` has infinite measure, its real measure is `0` and the bound is trivial.
  have hRHS : 0 ≤ μ.mulEnergy A B * μ.real (A * B) :=
    mul_nonneg (mulEnergy_nonneg μ A B) measureReal_nonneg
  rcases eq_or_ne (μ A) ∞ with hAinf | hAfin
  · simpa [measureReal_def, hAinf] using hRHS
  rcases eq_or_ne (μ B) ∞ with hBinf | hBfin
  · simpa [measureReal_def, hBinf] using hRHS
  set f := A.indicator (1 : G → ℝ) ⋆ₘ[μ] B.indicator 1
  set T := toMeasurable μ (A * B)
  have hT : MeasurableSet T := measurableSet_toMeasurable μ _
  have hTμ : μ.real T = μ.real (A * B) := by simp only [T, measureReal_def, measure_toMeasurable]
  have hTfin : μ T ≠ ∞ := by rwa [measure_toMeasurable]
  have hf0 (x : G) : 0 ≤ f x :=
    (indicator_one_mconvolution_indicator_one_mem_Icc hA hB hAfin x).1
  -- `f` vanishes off `T ⊇ A * B`, so `f = f * 1_T`.
  have hfT : (fun x ↦ f x * T.indicator (fun _ ↦ (1 : ℝ)) x) = f := by
    ext x
    by_cases hx : x ∈ T
    · simp [indicator_of_mem hx]
    · have : x ∉ support f := fun h ↦ hx <| subset_toMeasurable μ _ <|
        support_indicator_one_mconvolution_indicator_one_subset A B μ h
      simp [notMem_support.1 this, indicator_of_notMem hx]
  have hfm : MemLp f (ENNReal.ofReal 2) μ := by
    rw [ENNReal.ofReal_ofNat, memLp_two_iff_integrable_sq
      (integrable_indicator_one_mconvolution_indicator_one hA hB hAfin hBfin).aestronglyMeasurable]
    exact integrable_indicator_one_mconvolution_indicator_one_sq hA hB hAfin hBfin
  have hTm : MemLp (T.indicator fun _ ↦ (1 : ℝ)) (ENNReal.ofReal 2) μ :=
    memLp_indicator_const _ hT.nullMeasurableSet 1 (.inr hTfin)
  -- Cauchy–Schwarz: `∫ f * 1_T ≤ ‖f‖₂ ‖1_T‖₂`.
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (.of_forall hf0) (.of_forall fun x ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) x) hfm hTm
  have hT2 : (fun x ↦ T.indicator (fun _ ↦ (1 : ℝ)) x ^ 2) = T.indicator fun _ ↦ 1 := by
    ext x
    by_cases hx : x ∈ T <;> simp [hx]
  have hE : ∫ x, f x ^ 2 ∂μ = μ.mulEnergy A B := (mulEnergy_def μ A B).symm
  have hint : ∫ x, f x ∂μ = μ.real A * μ.real B := by
    simpa using integral_indicator_one_mconvolution_indicator_one (𝕜 := ℝ) hA hB hAfin hBfin
  simp only [hfT, Real.rpow_two, ← Real.sqrt_eq_rpow] at hCS
  rw [hT2, integral_indicator_const _ hT, smul_eq_mul, mul_one, hTμ, hE, hint] at hCS
  calc μ.real A ^ 2 * μ.real B ^ 2 = (μ.real A * μ.real B) ^ 2 := by ring
    _ ≤ (√(μ.mulEnergy A B) * √(μ.real (A * B))) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg measureReal_nonneg measureReal_nonneg) hCS 2
    _ = μ.mulEnergy A B * μ.real (A * B) := by
        rw [mul_pow, Real.sq_sqrt (mulEnergy_nonneg μ A B), Real.sq_sqrt measureReal_nonneg]

/-- **Trivial bound for the multiplicative energy.** For measurable sets `A` and `B` of finite
measure, `μ.mulEnergy A B ≤ μ.real A ^ 2 * μ.real B`. -/
theorem mulEnergy_le_sq_measureReal_mul_measureReal (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hAfin : μ A ≠ ∞) (hBfin : μ B ≠ ∞) :
    μ.mulEnergy A B ≤ μ.real A ^ 2 * μ.real B := by
  have hint : ∫ x, (A.indicator (1 : G → ℝ) ⋆ₘ[μ] B.indicator 1) x ∂μ = μ.real A * μ.real B := by
    simpa using integral_indicator_one_mconvolution_indicator_one (𝕜 := ℝ) hA hB hAfin hBfin
  calc μ.mulEnergy A B
      ≤ ∫ x, μ.real A * (A.indicator (1 : G → ℝ) ⋆ₘ[μ] B.indicator 1) x ∂μ := by
        refine integral_mono (integrable_indicator_one_mconvolution_indicator_one_sq hA hB hAfin
          hBfin) ((integrable_indicator_one_mconvolution_indicator_one hA hB hAfin
          hBfin).const_mul _) fun x ↦ ?_
        obtain ⟨h0, h1⟩ := indicator_one_mconvolution_indicator_one_mem_Icc hA hB hAfin x
        rw [sq]
        exact mul_le_mul_of_nonneg_right h1 h0
    _ = μ.real A ^ 2 * μ.real B := by rw [integral_const_mul, hint]; ring

end Invariant

/-- For the counting measure, the multiplicative energy of finite sets is `Finset.mulEnergy`. -/
theorem mulEnergy_count [MeasurableSingletonClass G] [DecidableEq G] (A B : Finset G) :
    (count : Measure G).mulEnergy A B = Eₘ[A, B] := by
  have h0 : ∀ x ∉ ((A * B : Finset G) : Set G), (A.convolution B x : ℝ) ^ 2 = 0 := by
    intro x hx
    rw [Finset.mem_coe, ← Finset.convolution_eq_zero] at hx
    simp [hx]
  have hint : IntegrableOn (fun x ↦ (A.convolution B x : ℝ) ^ 2) ((A * B : Finset G) : Set G)
      count := by
    rw [← biUnion_of_singleton ((A * B : Finset G) : Set G)]
    exact (integrableOn_finite_biUnion (Finset.finite_toSet _)).2 fun x _ ↦
      integrableOn_singleton (hx := by simp)
  simp only [mulEnergy_def, mconvolution_indicator_count (𝕜 := ℝ)]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0, setIntegral_finset _ hint,
    Finset.mulEnergy_eq_sum_sq']
  simp [Finset.convolution]

end Measure

end MeasureTheory
