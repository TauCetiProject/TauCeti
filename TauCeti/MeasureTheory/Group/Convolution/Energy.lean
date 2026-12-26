/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Additive.Energy
public import TauCeti.MeasureTheory.Group.Convolution.Comparison
public import TauCeti.MeasureTheory.Group.Convolution.Inv
public import TauCeti.MeasureTheory.Group.Convolution.Support
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Convolutions of indicators and multiplicative energy

Let `μ` be a measure on a group `G`. The convolution of the indicators of two sets `A` and `B`
measures the ways of writing a point as a product:

`(1_A ⋆ₘ[μ] 1_B) x = ∫ y, 1_A y * 1_B (y⁻¹ * x) ∂μ = μ.real (A ∩ x • B⁻¹)`

whenever `A ∩ x • B⁻¹` is measurable (`MeasureTheory.mconvolution_indicator_apply`, in
`TauCeti.MeasureTheory.Group.Convolution.Comparison`). Here `μ.real` reads the measure in `ℝ`, so
the right side is `0` when `A ∩ x • B⁻¹` has infinite measure. The convolution is supported in
`A * B` and, in `ℝ`, takes values in `[0, μ.real A]` when `μ A` is finite. For an s-finite
left-invariant `μ` and measurable sets of finite measure, its integral is `μ.real A * μ.real B`.

The *multiplicative energy* of `A` and `B` is the integral

`μ.mulEnergy A B = ∫ x, (1_A ⋆ₘ[μ] 1_B) x ^ 2 ∂μ`

(`MeasureTheory.Measure.mulEnergy`). When the square is integrable, for instance for measurable sets
of finite measure and an s-finite left-invariant `μ`
(`MeasureTheory.integrable_mconvolution_indicator_sq`), this is the squared `L²(μ)` norm of the
convolution; otherwise the integral is `0` by convention. For finite sets and the counting
measure it is Mathlib's `Finset.mulEnergy`, the number of quadruples
`(a₁, a₂, b₁, b₂) ∈ A × A × B × B` with `a₁ * b₁ = a₂ * b₂`
(`MeasureTheory.Measure.mulEnergy_count`).

Let `μ` be s-finite and left invariant, and let `A` and `B` be measurable sets of finite measure.
Energy measures how far `A * B` is from being as large as possible: if `μ (A * B)` is finite as
well, the Cauchy–Schwarz inequality gives

`μ.real A ^ 2 * μ.real B ^ 2 ≤ μ.real (A * B) * μ.mulEnergy A B`

(`MeasureTheory.Measure.le_measureReal_mul_mul_mulEnergy`), so a product set with
`μ.real (A * B) ≤ K * μ.real A` for some `K > 0` forces energy at least
`μ.real A * μ.real B ^ 2 / K`. The Balog–Szemerédi–Gowers theorem is a partial converse. In the
same setting the energy is at most `μ.real A ^ 2 * μ.real B`
(`MeasureTheory.Measure.mulEnergy_le_measureReal_sq_mul`). For a measure invariant under left
translation and inversion, the energy of any two sets is unchanged by `(A, B) ↦ (B⁻¹, A⁻¹)`
(`MeasureTheory.Measure.mulEnergy_inv_inv`).

## Main declarations

* `MeasureTheory.integral_mconvolution_indicator`: for measurable sets of finite measure, the
  integral of the convolution of their indicators is `ν.real A * μ.real B`.
* `MeasureTheory.Measure.mulEnergy`: the multiplicative energy of two sets.
* `MeasureTheory.Measure.le_measureReal_mul_mul_mulEnergy`: the Cauchy–Schwarz lower bound for
  the energy.
* `MeasureTheory.Measure.mulEnergy_count`: agreement with `Finset.mulEnergy`.

## References

* T. Tao, *Product set estimates for non-commutative groups*, Combinatorica 28 (2008), 547–594.
* T. Tao and V. Vu, *Additive combinatorics*, Cambridge University Press, 2006, Section 2.3.
-/

public section

open scoped Pointwise ENNReal
open Function

namespace MeasureTheory

open Measure

variable {G 𝕜 : Type*} {mG : MeasurableSpace G} [RCLike 𝕜]

section Def

variable [Mul G] [Inv G] {μ ν : Measure G} {A B : Set G}

/-- The multiplicative energy of two sets `A` and `B` of a group with respect to a measure `μ`:
the integral `∫ x, (1_A ⋆ₘ[μ] 1_B) x ^ 2 ∂μ` of the square of the convolution of their
indicators. When this square is integrable, as for measurable sets of finite measure and an
s-finite left-invariant `μ` (`MeasureTheory.integrable_mconvolution_indicator_sq`), it is the
squared `L²(μ)` norm of the convolution. For finite sets and the counting measure it is
`Finset.mulEnergy` (`MeasureTheory.Measure.mulEnergy_count`). -/
noncomputable def Measure.mulEnergy (μ : Measure G) (A B : Set G) : ℝ :=
  ∫ x, (A.indicator (1 : G → ℝ) ⋆ₘ[μ] B.indicator 1) x ^ 2 ∂μ

theorem Measure.mulEnergy_def (μ : Measure G) (A B : Set G) :
    μ.mulEnergy A B = ∫ x, (A.indicator (1 : G → ℝ) ⋆ₘ[μ] B.indicator 1) x ^ 2 ∂μ := (rfl)

theorem Measure.mulEnergy_nonneg (μ : Measure G) (A B : Set G) : 0 ≤ μ.mulEnergy A B :=
  integral_nonneg fun _ ↦ sq_nonneg _

@[simp]
theorem Measure.mulEnergy_empty_left (μ : Measure G) (B : Set G) : μ.mulEnergy ∅ B = 0 := by
  rw [mulEnergy_def, Set.indicator_empty', zero_mconvolution]
  simp

@[simp]
theorem Measure.mulEnergy_empty_right (μ : Measure G) (A : Set G) : μ.mulEnergy A ∅ = 0 := by
  rw [mulEnergy_def, Set.indicator_empty', mconvolution_zero]
  simp

/-- The convolution of the indicators of two sets, read in `ℝ`, is nonnegative. -/
theorem mconvolution_indicator_nonneg (A B : Set G) (μ : Measure G) (x : G) :
    0 ≤ (A.indicator (1 : G → ℝ) ⋆ₘ[μ] B.indicator 1) x :=
  mconvolution_nonneg (Set.indicator_nonneg fun _ _ ↦ zero_le_one)
    (Set.indicator_nonneg fun _ _ ↦ zero_le_one) x

/-- The convolution of the indicators of `A` and `B`, read in `ℝ`, is at most `μ.real A` when
`μ A` is finite. No measurability is needed. -/
theorem mconvolution_indicator_le (hμA : μ A ≠ ∞) (x : G) :
    (A.indicator (1 : G → ℝ) ⋆ₘ[μ] B.indicator 1) x ≤ μ.real A := by
  rw [mconvolution_def, measureReal_def, ← ENNReal.ofReal_le_iff_le_toReal hμA]
  refine integral_le_measure (fun y hy ↦ ?_) fun y hy ↦ ?_
  · rw [Set.indicator_of_mem hy, Pi.one_apply, one_mul]
    exact Set.indicator_le_self' (fun _ _ ↦ zero_le_one) _
  · rw [Set.indicator_of_notMem hy, zero_mul]

/-- Convolving with the indicator of a measurable set `A` as first factor is convolving against
the restriction of the measure to `A`. -/
theorem indicator_mconvolution (hA : MeasurableSet A) (f g : G → 𝕜) :
    A.indicator f ⋆ₘ[ν] g = f ⋆ₘ[ν.restrict A] g := by
  ext x
  rw [mconvolution_def, mconvolution_def, ← integral_indicator hA]
  exact integral_congr_ae (.of_forall fun y ↦ (Set.indicator_mul_left A f fun y ↦ g (y⁻¹ * x)).symm)

/-- The convolution of the indicators of `A` and `B`, read in `ℝ` or `ℂ`, is the image of the
real convolution. No measurability is needed. -/
theorem mconvolution_indicator_ofReal (A B : Set G) (μ : Measure G) (x : G) :
    (A.indicator (1 : G → 𝕜) ⋆ₘ[μ] B.indicator 1) x =
      ((A.indicator (1 : G → ℝ) ⋆ₘ[μ] B.indicator 1) x : 𝕜) := by
  rw [mconvolution_def, mconvolution_def, ← integral_ofReal]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ A <;> by_cases hx : y⁻¹ * x ∈ B <;> simp [hy, hx]

/-- The energy is the squared `L²` norm of the convolution of the indicators of `A` and `B`
read in `ℝ` or `ℂ`, in the sense of the defining integral. No measurability is needed. -/
theorem Measure.mulEnergy_eq_integral_norm_sq (μ : Measure G) (A B : Set G) :
    μ.mulEnergy A B = ∫ x, ‖(A.indicator (1 : G → 𝕜) ⋆ₘ[μ] B.indicator 1) x‖ ^ 2 ∂μ := by
  simp [mulEnergy_def, mconvolution_indicator_ofReal (𝕜 := 𝕜), sq_abs]

end Def

variable [Group G] {μ ν : Measure G} {A B : Set G}

/-- The convolution of the indicators of `A` and `B` is supported in `A * B`. -/
theorem support_mconvolution_indicator_subset (A B : Set G) (μ : Measure G) :
    support (A.indicator (1 : G → 𝕜) ⋆ₘ[μ] B.indicator 1) ⊆ A * B :=
  (support_mconvolution_subset _ _ μ).trans
    (Set.mul_subset_mul Set.support_indicator_subset Set.support_indicator_subset)

/-- The convolution of the indicators of `A` and `B` vanishes outside `A * B`. -/
theorem mconvolution_indicator_eq_zero {x : G} (hx : x ∉ A * B) :
    (A.indicator (1 : G → 𝕜) ⋆ₘ[μ] B.indicator 1) x = 0 :=
  notMem_support.1 fun h ↦ hx (support_mconvolution_indicator_subset A B μ h)

section Integrable

variable [MeasurableMul₂ G] [MeasurableInv G] [SFinite μ] [μ.IsMulLeftInvariant]

/-- The convolution of the indicators of measurable sets of finite measure is integrable. -/
theorem integrable_mconvolution_indicator (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hνA : ν A ≠ ∞) (hμB : μ B ≠ ∞) :
    Integrable (A.indicator (1 : G → 𝕜) ⋆ₘ[ν] B.indicator 1) μ := by
  have : IsFiniteMeasure (ν.restrict A) := isFiniteMeasure_restrict.2 hνA
  rw [indicator_mconvolution hA]
  exact (integrable_const 1).mconvolution
    ((integrable_indicator_iff hB).2 (integrableOn_const hμB))

/-- The integral of the convolution of the indicators of measurable sets `A` and `B` of finite
measure is `ν.real A * μ.real B`. -/
theorem integral_mconvolution_indicator (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hνA : ν A ≠ ∞) (hμB : μ B ≠ ∞) :
    ∫ x, (A.indicator (1 : G → 𝕜) ⋆ₘ[ν] B.indicator 1) x ∂μ = ν.real A * μ.real B := by
  have : IsFiniteMeasure (ν.restrict A) := isFiniteMeasure_restrict.2 hνA
  rw [indicator_mconvolution hA, integral_mconvolution (f := 1) (g := B.indicator 1)
    (integrable_const 1) ((integrable_indicator_iff hB).2 (integrableOn_const hμB)), Pi.one_def,
    integral_indicator_const _ hB]
  simp [Algebra.smul_def]

/-- The square of the convolution of the indicators of measurable sets of finite measure is
integrable, so that their energy is the square of an `L²` norm. -/
theorem integrable_mconvolution_indicator_sq (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hμA : μ A ≠ ∞) (hμB : μ B ≠ ∞) :
    Integrable (fun x ↦ (A.indicator (1 : G → ℝ) ⋆ₘ[μ] B.indicator 1) x ^ 2) μ := by
  have hc := integrable_mconvolution_indicator (𝕜 := ℝ) hA hB hμA hμB
  refine (hc.mul_bdd hc.aestronglyMeasurable (c := μ.real A)
    (Filter.Eventually.of_forall fun x ↦ ?_)).congr (.of_forall fun x ↦ (sq _).symm)
  rw [Real.norm_of_nonneg (mconvolution_indicator_nonneg A B μ x)]
  exact mconvolution_indicator_le hμA x

end Integrable

namespace Measure

/-- For measurable `A` and `B`, the energy is `∫ x, μ.real (A ∩ x • B⁻¹) ^ 2 ∂μ`, where
`μ.real` reads an infinite measure as `0`. -/
theorem mulEnergy_eq_integral_measureReal_sq [MeasurableMul G] [MeasurableInv G]
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    μ.mulEnergy A B = ∫ x, μ.real (A ∩ x • B⁻¹) ^ 2 ∂μ := by
  simp [mulEnergy_def, mconvolution_indicator_apply (hA.inter (hB.inv.const_smul _))]

/-- The energy is unchanged by `(A, B) ↦ (B⁻¹, A⁻¹)` for a measure invariant under left
translation and inversion. -/
@[simp]
theorem mulEnergy_inv_inv [MeasurableMul G] [MeasurableInv G] [μ.IsMulLeftInvariant]
    [μ.IsInvInvariant] (A B : Set G) : μ.mulEnergy B⁻¹ A⁻¹ = μ.mulEnergy A B := by
  have hinv (s : Set G) : s⁻¹.indicator (1 : G → ℝ) = fun y ↦ s.indicator 1 y⁻¹ := by
    ext y
    exact Set.indicator_const_eq_indicator_const Set.mem_inv
  rw [mulEnergy_def, hinv, hinv, ← mconvolution_comp_inv, mulEnergy_def]
  exact integral_inv_eq_self (fun x ↦ (A.indicator (1 : G → ℝ) ⋆ₘ[μ] B.indicator 1) x ^ 2) μ

variable [MeasurableMul₂ G] [MeasurableInv G] [SFinite μ] [μ.IsMulLeftInvariant]

/-- For an s-finite left-invariant measure, the energy of measurable sets `A` and `B` of finite
measure is at most `μ.real A ^ 2 * μ.real B`. -/
theorem mulEnergy_le_measureReal_sq_mul (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hμA : μ A ≠ ∞) (hμB : μ B ≠ ∞) : μ.mulEnergy A B ≤ μ.real A ^ 2 * μ.real B := by
  calc μ.mulEnergy A B
      ≤ ∫ x, μ.real A * (A.indicator (1 : G → ℝ) ⋆ₘ[μ] B.indicator 1) x ∂μ := by
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _)
          ((integrable_mconvolution_indicator hA hB hμA hμB).const_mul _)
          (.of_forall fun x ↦ ?_)
        dsimp only
        rw [sq]
        exact mul_le_mul_of_nonneg_right (mconvolution_indicator_le hμA x)
          (mconvolution_indicator_nonneg A B μ x)
    _ = μ.real A ^ 2 * μ.real B := by
        rw [integral_const_mul, integral_mconvolution_indicator hA hB hμA hμB]
        simp only [RCLike.ofReal_real_eq_id, id]
        ring

/-- **Cauchy–Schwarz lower bound for the energy.** For an s-finite left-invariant measure and
measurable sets `A` and `B` of finite measure whose product set has finite outer measure,
`μ.real A ^ 2 * μ.real B ^ 2 ≤ μ.real (A * B) * μ.mulEnergy A B`. The product set need not be
measurable. -/
theorem le_measureReal_mul_mul_mulEnergy (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hμA : μ A ≠ ∞) (hμB : μ B ≠ ∞) (hμAB : μ (A * B) ≠ ∞) :
    μ.real A ^ 2 * μ.real B ^ 2 ≤ μ.real (A * B) * μ.mulEnergy A B := by
  set c := A.indicator (1 : G → ℝ) ⋆ₘ[μ] B.indicator 1
  have hc2 := integrable_mconvolution_indicator_sq hA hB hμA hμB
  have hint : ∫ x in A * B, c x ∂μ = μ.real A * μ.real B := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hx ↦
      mconvolution_indicator_eq_zero hx, integral_mconvolution_indicator hA hB hμA hμB]
    simp only [RCLike.ofReal_real_eq_id, id]
  calc μ.real A ^ 2 * μ.real B ^ 2 = (∫ x in A * B, c x ∂μ) ^ 2 := by rw [hint]; ring
    _ ≤ μ.real (A * B) * ∫ x in A * B, c x ^ 2 ∂μ :=
      TauCeti.sq_setIntegral_le_measureReal_mul_setIntegral_sq c (A * B) hμAB hc2.integrableOn
    _ ≤ μ.real (A * B) * μ.mulEnergy A B := by
      gcongr
      exact setIntegral_le_integral hc2 (.of_forall fun _ ↦ sq_nonneg _)

end Measure

/-- For the counting measure, the energy of finite sets `A` and `B` is `Finset.mulEnergy A B`, the
number of quadruples `(a₁, a₂, b₁, b₂) ∈ A × A × B × B` with `a₁ * b₁ = a₂ * b₂`. -/
theorem Measure.mulEnergy_count [MeasurableSingletonClass G] [DecidableEq G] (A B : Finset G) :
    (count : Measure G).mulEnergy A B = A.mulEnergy B := by
  rw [mulEnergy_def]
  simp_rw [mconvolution_indicator_count (𝕜 := ℝ)]
  rw [integral_count_eq_sum (s := A * B) fun x hx ↦ by simp [Finset.convolution_eq_zero.2 hx],
    Finset.mulEnergy_eq_sum_sq']
  simp [Finset.card_mul_eq]

end MeasureTheory
