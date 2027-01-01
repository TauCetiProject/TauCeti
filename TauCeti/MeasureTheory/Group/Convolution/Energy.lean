/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Convolution.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.Analysis.Convolution.Young
import TauCeti.MeasureTheory.Group.LIntegral
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Integral.Bochner.Set

/-!
# Convolutions of indicators and multiplicative energy

Let `G` be a group with a measure `μ`. For measurable sets `A` and `B`, the convolution of their
indicators measures how often a point is a product: `(1_A ⋆ₘ[μ] 1_B) x = μ.real (A ∩ x • B⁻¹)`,
the measure of the set of `a ∈ A` with `a⁻¹ * x ∈ B`. It is supported in `A * B` and, when `μ` is
left invariant and `A` has finite measure, it has total integral `μ.real A * μ.real B`.
The measure `ν` of the convolution may differ from the left-invariant measure `μ` of the integral,
and then the total integral is `ν.real A * μ.real B`. For example, when singletons are measurable,
`A` is finite and `ν` is the counting measure, `1_A ⋆ₘ[ν] 1_B` is the sum of the indicators of the
translates `a • B` over `a ∈ A`.

The *multiplicative energy* of `A` and `B` is the Bochner integral
`μ.mulEnergy A B = ∫ x, (1_A ⋆ₘ[μ] 1_B) x ^ 2 ∂μ`. When `A` and `B` are null-measurable of finite
measure and `μ` is left invariant, the convolution is in `L²` and this is its squared `L²` norm;
when the square is not integrable, the integral is `0` by convention. The energy measures the
solutions of `a * b = a' * b'` with `a, a' ∈ A` and `b, b' ∈ B`, and for the counting measure it is
Mathlib's `Finset.mulEnergy` (`MeasureTheory.Measure.mulEnergy_count`, in
`TauCeti.MeasureTheory.Group.Convolution.Comparison`). The Cauchy–Schwarz inequality bounds it
below in terms of the measure of the product set:
`μ.real A ^ 2 * μ.real B ^ 2 ≤ μ.mulEnergy A B * μ.real (A * B)` when `μ (A * B) ≠ ∞`, and
`ENNReal.ofReal (μ.real A ^ 2 * μ.real B ^ 2) ≤ ENNReal.ofReal (μ.mulEnergy A B) * μ (A * B)`
with no finiteness assumption. So sets with small
product set have large energy; the Balog–Szemerédi–Gowers theorem is a partial converse. The
statements follow their `Finset` counterparts in Mathlib, `Finset.le_card_mul_mul_mulEnergy` and
`Finset.mulEnergy_eq_sum_sq'`.

## Main declarations

* `MeasureTheory.indicator_one_mconvolution_indicator_one_apply`:
  `(1_A ⋆ₘ[μ] 1_B) x = μ.real (A ∩ x • B⁻¹)` whenever `A ∩ x • B⁻¹` is null-measurable;
  `MeasureTheory.indicator_one_mconvolution_indicator_one_eq` is the equality of functions for
  measurable `A` and `B`.
* `MeasureTheory.support_indicator_one_mconvolution_indicator_one_subset`: the convolution of
  indicators is supported in `A * B`.
* `MeasureTheory.indicator_one_mconvolution_indicator_one_le_measureReal`,
  `MeasureTheory.indicator_one_mconvolution_indicator_one_le_measureReal_right`: it is at most
  `μ.real A` and, if `μ` is also inversion-invariant, at most `μ.real B`.
* `MeasureTheory.integral_indicator_one_mconvolution_indicator_one`: the integral of
  `1_A ⋆ₘ[ν] 1_B` against `μ` is `ν.real A * μ.real B`, for null-measurable sets with `ν A`
  finite.
* `MeasureTheory.integrable_indicator_one_mconvolution_indicator_one`,
  `MeasureTheory.memLp_indicator_one_mconvolution_indicator_one`: for null-measurable sets with
  `ν A` and `μ B` finite, `1_A ⋆ₘ[ν] 1_B` is `μ`-integrable and in `Lᵖ(μ)` for every `1 ≤ p`.
* `MeasureTheory.integrable_measureReal_inter_smul_inv`,
  `MeasureTheory.integral_measureReal_inter_smul_inv`: the integrability and the integral, stated
  for the function `x ↦ ν.real (A ∩ x • B⁻¹)` and measurable sets.
* `MeasureTheory.indicator_one_mconvolution_indicator_one_subgroup`: for a null-measurable
  subgroup `H`, `1_H ⋆ₘ[μ] 1_H = μ.real H • 1_H`.
* `MeasureTheory.Measure.mulEnergy`: the multiplicative energy `μ.mulEnergy A B`.
* `MeasureTheory.Measure.mulEnergy_eq_integral_norm_sq`: the energy is
  `∫ x, ‖(1_A ⋆ₘ[μ] 1_B) x‖ ^ 2 ∂μ` for indicators read in any `RCLike` field, such as `ℂ`.
* `MeasureTheory.Measure.mulEnergy_mono`: the energy is monotone in both sets, among
  null-measurable sets of finite measure.
* `MeasureTheory.Measure.sq_measureReal_mul_sq_measureReal_le_mulEnergy_mul`: the Cauchy–Schwarz
  bound `μ.real A ^ 2 * μ.real B ^ 2 ≤ μ.mulEnergy A B * μ.real (A * B)`, for `μ (A * B) ≠ ∞`.
* `MeasureTheory.Measure.ofReal_sq_measureReal_mul_sq_measureReal_le_ofReal_mulEnergy_mul`: the
  same bound with `μ (A * B)` in `ℝ≥0∞`, which needs no finiteness.
* `MeasureTheory.Measure.mulEnergy_le_sq_measureReal_mul_measureReal`: the trivial bound
  `μ.mulEnergy A B ≤ μ.real A ^ 2 * μ.real B`.
* `MeasureTheory.Measure.mulEnergy_pos`: null-measurable sets of positive finite measure
  have positive energy.
* `MeasureTheory.Measure.mulEnergy_inv_inv`: `μ.mulEnergy B⁻¹ A⁻¹ = μ.mulEnergy A B`.
* `MeasureTheory.Measure.mulEnergy_subgroup`: a null-measurable subgroup `H` has energy
  `μ.real H ^ 3`.

## References

* T. Tao and V. Vu, *Additive combinatorics*, Cambridge Studies in Advanced Mathematics 105,
  Cambridge University Press, 2006, §2.3.
-/

public section

open Function Set
open scoped ENNReal Pointwise

namespace MeasureTheory

open Measure

variable {G 𝕜 : Type*} {mG : MeasurableSpace G} [RCLike 𝕜] [Group G] {μ ν : Measure G}
  {A B : Set G}

/-! ### Convolutions of indicators -/

section Indicator

/-- The convolution of the indicators of `A` and `B` at `x` is the measure of the set
`A ∩ x • B⁻¹` of points `a ∈ A` with `a⁻¹ * x ∈ B`, when that set is null-measurable. -/
theorem indicator_one_mconvolution_indicator_one_apply {x : G}
    (h : NullMeasurableSet (A ∩ x • B⁻¹) μ) :
    (A.indicator (1 : G → 𝕜) ⋆ₘ[μ] B.indicator 1) x = μ.real (A ∩ x • B⁻¹) := by
  rw [mconvolution_def, indicator_one_mul_indicator_one_inv_mul, Pi.one_def,
    integral_indicator₀ h, setIntegral_const, RCLike.real_smul_eq_coe_mul, mul_one]

/-- The convolution of the indicators of any sets `A` and `B`, read in an `RCLike` field, is the
image of their real convolution. -/
theorem ofReal_indicator_one_mconvolution_indicator_one (A B : Set G) (μ : Measure G) (x : G) :
    (((A.indicator (1 : G → ℝ) ⋆ₘ[μ] B.indicator 1) x : ℝ) : 𝕜) =
      (A.indicator (1 : G → 𝕜) ⋆ₘ[μ] B.indicator 1) x := by
  have h (S : Set G) : (fun y ↦ ((S.indicator (1 : G → ℝ) y : ℝ) : 𝕜)) = S.indicator 1 := by
    ext y
    by_cases hy : y ∈ S <;> simp [hy]
  rw [← h A, ← h B, mconvolution_ofReal]

/-- The convolution of the indicators of measurable sets `A` and `B` is the function
`x ↦ μ.real (A ∩ x • B⁻¹)`. -/
theorem indicator_one_mconvolution_indicator_one_eq [MeasurableMul G] [MeasurableInv G]
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    A.indicator (1 : G → 𝕜) ⋆ₘ[μ] B.indicator 1 = fun x ↦ (μ.real (A ∩ x • B⁻¹) : 𝕜) :=
  funext fun x ↦ indicator_one_mconvolution_indicator_one_apply
    (hA.inter (hB.inv.const_smul x)).nullMeasurableSet

/-- The convolution of the indicators of `A` and `B` is supported in the product set `A * B`. -/
theorem support_indicator_one_mconvolution_indicator_one_subset (A B : Set G) (μ : Measure G) :
    support (A.indicator (1 : G → 𝕜) ⋆ₘ[μ] B.indicator 1) ⊆ A * B :=
  (support_mconvolution_subset _ _ μ).trans <|
    mul_subset_mul (support_indicator_subset) (support_indicator_subset)

/-- The convolution of the indicators of any sets `A` and `B` is nonnegative. -/
theorem indicator_one_mconvolution_indicator_one_nonneg (A B : Set G) (μ : Measure G) (x : G) :
    0 ≤ (A.indicator (1 : G → ℝ) ⋆ₘ[μ] B.indicator 1) x := by
  rw [mconvolution_def]
  exact integral_nonneg fun _ ↦ mul_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    (indicator_nonneg (fun _ _ ↦ zero_le_one) _)

/-- The convolution of the indicators of sets `A` and `B`, where `A` has finite (outer) measure,
is at most `μ.real A`. Neither set needs to be measurable. -/
theorem indicator_one_mconvolution_indicator_one_le_measureReal (hAfin : μ A ≠ ∞) (x : G) :
    (A.indicator (1 : G → ℝ) ⋆ₘ[μ] B.indicator 1) x ≤ μ.real A := by
  rw [mconvolution_def, indicator_one_mul_indicator_one_inv_mul]
  exact integral_le_measureReal hAfin
    (.of_forall (indicator_le_indicator_of_subset inter_subset_left fun _ ↦ zero_le_one))

/-- The convolution of the indicators of sets `A` and `B`, where `B` has finite (outer) measure,
is at most `μ.real B` for a measure invariant under left translation and inversion. Neither set
needs to be measurable. -/
theorem indicator_one_mconvolution_indicator_one_le_measureReal_right [MeasurableMul G]
    [MeasurableInv G] [μ.IsMulLeftInvariant] [μ.IsInvInvariant] (hBfin : μ B ≠ ∞) (x : G) :
    (A.indicator (1 : G → ℝ) ⋆ₘ[μ] B.indicator 1) x ≤ μ.real B := by
  have hxB : μ (x • B⁻¹) = μ B := by rw [measure_smul, measure_inv]
  rw [mconvolution_def, indicator_one_mul_indicator_one_inv_mul,
    show μ.real B = μ.real (x • B⁻¹) by rw [measureReal_def, measureReal_def, hxB]]
  exact integral_le_measureReal (hxB ▸ hBfin)
    (.of_forall (indicator_le_indicator_of_subset inter_subset_right fun _ ↦ zero_le_one))

variable [MeasurableMul₂ G] [MeasurableInv G] [SFinite μ] [μ.IsMulLeftInvariant]

/-- For sets `A` and `B`, null-measurable for `ν` and `μ` respectively, with `ν A` and `μ B` finite,
the convolution `1_A ⋆ₘ[ν] 1_B` is integrable with respect to the s-finite left-invariant measure
`μ`. The measure `ν` is arbitrary. -/
theorem integrable_indicator_one_mconvolution_indicator_one (hA : NullMeasurableSet A ν)
    (hB : NullMeasurableSet B μ) (hAfin : ν A ≠ ∞) (hBfin : μ B ≠ ∞) :
    Integrable (A.indicator (1 : G → 𝕜) ⋆ₘ[ν] B.indicator 1) μ := by
  have : IsFiniteMeasure (ν.restrict A) := isFiniteMeasure_restrict.2 hAfin
  rw [indicator_mconvolution hA]
  exact (integrable_const 1).mconvolution
    ((integrable_indicator_iff₀ hB).2 (integrableOn_const hBfin))

/-- For measurable sets `A` and `B` with `ν A` and `μ B` finite, the function
`x ↦ ν.real (A ∩ x • B⁻¹)` is integrable with respect to the s-finite left-invariant measure `μ`.
The measure `ν` is arbitrary. -/
theorem integrable_measureReal_inter_smul_inv (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAfin : ν A ≠ ∞) (hBfin : μ B ≠ ∞) : Integrable (fun x ↦ ν.real (A ∩ x • B⁻¹)) μ := by
  simpa [indicator_one_mconvolution_indicator_one_eq hA hB] using
    integrable_indicator_one_mconvolution_indicator_one (𝕜 := ℝ) hA.nullMeasurableSet
      hB.nullMeasurableSet hAfin hBfin

/-- For sets `A` and `B`, null-measurable for `ν` and `μ` respectively, with `ν A` and `μ B` finite,
the convolution `1_A ⋆ₘ[ν] 1_B` is in `Lᵖ(μ)` for every `1 ≤ p`, where `μ` is s-finite and left
invariant and `ν` is arbitrary. For `ν = μ`, `p = 2` and real values,
`MeasureTheory.Measure.mulEnergy` is its squared `L²` norm. -/
theorem memLp_indicator_one_mconvolution_indicator_one {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hA : NullMeasurableSet A ν) (hB : NullMeasurableSet B μ) (hAfin : ν A ≠ ∞)
    (hBfin : μ B ≠ ∞) :
    MemLp (A.indicator (1 : G → 𝕜) ⋆ₘ[ν] B.indicator 1) p μ := by
  have : IsFiniteMeasure (ν.restrict A) := isFiniteMeasure_restrict.2 hAfin
  rw [indicator_mconvolution hA]
  exact (integrable_const 1).memLp_mconvolution
    (memLp_indicator_const p hB (1 : 𝕜) (.inr hBfin)) hp

/-- For sets `A` and `B`, null-measurable for `ν` and `μ` respectively, with `ν A` finite, the
integral of the convolution `1_A ⋆ₘ[ν] 1_B` with respect to the s-finite left-invariant measure `μ`
is `ν.real A * μ.real B`. The measure `ν` is arbitrary. When `μ B = ∞` both sides are `0`. -/
theorem integral_indicator_one_mconvolution_indicator_one (hA : NullMeasurableSet A ν)
    (hB : NullMeasurableSet B μ) (hAfin : ν A ≠ ∞) :
    ∫ x, (A.indicator (1 : G → 𝕜) ⋆ₘ[ν] B.indicator 1) x ∂μ = ν.real A * μ.real B := by
  have : IsFiniteMeasure (ν.restrict A) := isFiniteMeasure_restrict.2 hAfin
  have hB' : MeasurableSet (toMeasurable μ B) := measurableSet_toMeasurable μ B
  -- Restrict `ν` to `A`, and replace `B` by an almost everywhere equal measurable set.
  have h : A.indicator (1 : G → 𝕜) ⋆ₘ[ν] B.indicator 1 =ᵐ[μ]
      univ.indicator 1 ⋆ₘ[ν.restrict A] (toMeasurable μ B).indicator 1 := by
    rw [indicator_mconvolution hA, indicator_univ]
    exact mconvolution_congr_ae .rfl (indicator_ae_eq_of_ae_eq_set hB.toMeasurable_ae_eq.symm)
  simp_rw [integral_congr_ae h, indicator_one_mconvolution_indicator_one_apply
    (MeasurableSet.univ.inter (hB'.inv.const_smul _)).nullMeasurableSet, integral_ofReal,
    measureReal_def]
  rw [integral_toReal (measurable_measure_inter_smul_inv .univ hB').aemeasurable
    (.of_forall fun x ↦ measure_lt_top _ _),
    lintegral_measure_inter_smul_inv nullMeasurableSet_univ hB'.nullMeasurableSet,
    restrict_apply_univ, measure_toMeasurable, ENNReal.toReal_mul, RCLike.ofReal_mul]

/-- For measurable sets `A` and `B` with `ν A` finite, the integral of the function
`x ↦ ν.real (A ∩ x • B⁻¹)` with respect to the s-finite left-invariant measure `μ` is
`ν.real A * μ.real B`. The measure `ν` is arbitrary. When `μ B = ∞` both sides are `0`. -/
theorem integral_measureReal_inter_smul_inv (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAfin : ν A ≠ ∞) : ∫ x, ν.real (A ∩ x • B⁻¹) ∂μ = ν.real A * μ.real B := by
  simpa [indicator_one_mconvolution_indicator_one_eq hA hB] using
    integral_indicator_one_mconvolution_indicator_one (𝕜 := ℝ) hA.nullMeasurableSet
      hB.nullMeasurableSet hAfin

end Indicator

/-- For a null-measurable subgroup `H`, the convolution of the indicator of `H` with itself is
`μ.real H` times that indicator. -/
theorem indicator_one_mconvolution_indicator_one_subgroup (H : Subgroup G)
    (hH : NullMeasurableSet (H : Set G) μ) :
    (H : Set G).indicator (1 : G → 𝕜) ⋆ₘ[μ] (H : Set G).indicator 1 =
      (μ.real (H : Set G) : 𝕜) • (H : Set G).indicator 1 := by
  ext x
  by_cases hx : x ∈ H
  · have hxH : (H : Set G) ∩ x • (H : Set G)⁻¹ = H := by
      rw [inv_coe_set, smul_coe_set hx, inter_self]
    rw [indicator_one_mconvolution_indicator_one_apply (hxH.symm ▸ hH), hxH]
    simp [indicator_of_mem (SetLike.mem_coe.2 hx)]
  · have hxH : (H : Set G) ∩ x • (H : Set G)⁻¹ = ∅ := by
      refine eq_empty_of_forall_notMem fun y ⟨hy, hyx⟩ ↦ hx ?_
      rw [inv_coe_set, mem_smul_set_iff_inv_smul_mem, smul_eq_mul] at hyx
      simpa using H.mul_mem (SetLike.mem_coe.1 hy) (H.inv_mem hyx)
    rw [indicator_one_mconvolution_indicator_one_apply (hxH.symm ▸ .empty), hxH]
    simp [indicator_of_notMem (mt SetLike.mem_coe.1 hx)]

/-! ### Multiplicative energy -/

namespace Measure

/-- The *multiplicative energy* of sets `A` and `B` with respect to a measure `μ` on a group: the
Bochner integral `∫ x, (1_A ⋆ₘ[μ] 1_B) x ^ 2 ∂μ` of the squared convolution of their indicators.
For null-measurable `A`, `B` of finite measure and left-invariant `μ` this is the squared `L²` norm
of the convolution (`MeasureTheory.memLp_indicator_one_mconvolution_indicator_one`); when the
square is not integrable it is `0` by convention. It measures the solutions of `a * b = a' * b'`
with `a, a' ∈ A` and `b, b' ∈ B`; for the counting measure it is `Finset.mulEnergy`
(`MeasureTheory.Measure.mulEnergy_count`). -/
noncomputable def mulEnergy (μ : Measure G) (A B : Set G) : ℝ :=
  ∫ x, (A.indicator (1 : G → ℝ) ⋆ₘ[μ] B.indicator 1) x ^ 2 ∂μ

theorem mulEnergy_def (μ : Measure G) (A B : Set G) :
    μ.mulEnergy A B = ∫ x, (A.indicator (1 : G → ℝ) ⋆ₘ[μ] B.indicator 1) x ^ 2 ∂μ := (rfl)

theorem mulEnergy_nonneg (μ : Measure G) (A B : Set G) : 0 ≤ μ.mulEnergy A B :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- The empty set has multiplicative energy `0` against any set. -/
@[simp]
theorem mulEnergy_empty_left (μ : Measure G) (B : Set G) : μ.mulEnergy ∅ B = 0 := by
  simp [mulEnergy_def, ← Pi.zero_def]

/-- Any set has multiplicative energy `0` against the empty set. -/
@[simp]
theorem mulEnergy_empty_right (μ : Measure G) (A : Set G) : μ.mulEnergy A ∅ = 0 := by
  simp [mulEnergy_def, ← Pi.zero_def]

/-- The multiplicative energy of any two sets is the integral of the squared norm of the convolution
of their indicators read in any `RCLike` field, such as `ℂ`. -/
theorem mulEnergy_eq_integral_norm_sq (𝕜 : Type*) [RCLike 𝕜] (μ : Measure G) (A B : Set G) :
    μ.mulEnergy A B = ∫ x, ‖(A.indicator (1 : G → 𝕜) ⋆ₘ[μ] B.indicator 1) x‖ ^ 2 ∂μ := by
  simp only [mulEnergy_def, ← ofReal_indicator_one_mconvolution_indicator_one (𝕜 := 𝕜),
    RCLike.norm_ofReal, sq_abs]

/-- The multiplicative energy is the integral of the squared measures `μ.real (A ∩ x • B⁻¹)`,
when the sets `A ∩ x • B⁻¹` are null-measurable for almost every `x`. -/
theorem mulEnergy_eq_integral_measureReal_sq
    (h : ∀ᵐ x ∂μ, NullMeasurableSet (A ∩ x • B⁻¹) μ) :
    μ.mulEnergy A B = ∫ x, μ.real (A ∩ x • B⁻¹) ^ 2 ∂μ := by
  rw [mulEnergy_def]
  refine integral_congr_ae (h.mono fun x hx ↦ ?_)
  simp [indicator_one_mconvolution_indicator_one_apply (𝕜 := ℝ) hx]

/-- A null-measurable subgroup `H` has multiplicative energy `μ.real H ^ 3`. -/
theorem mulEnergy_subgroup (H : Subgroup G) (hH : NullMeasurableSet (H : Set G) μ) :
    μ.mulEnergy H H = μ.real (H : Set G) ^ 3 := by
  have h (x : G) : (((H : Set G).indicator (1 : G → ℝ) ⋆ₘ[μ] (H : Set G).indicator 1) x) ^ 2 =
      (H : Set G).indicator (fun _ ↦ μ.real (H : Set G) ^ 2) x := by
    rw [indicator_one_mconvolution_indicator_one_subgroup H hH]
    by_cases hx : x ∈ (H : Set G) <;> simp [hx]
  simp only [mulEnergy_def, h, integral_indicator₀ hH, setIntegral_const, smul_eq_mul]
  ring

section Measurable

variable [MeasurableMul G] [MeasurableInv G]

/-- Inverting both sets and exchanging them preserves the multiplicative energy:
`μ.mulEnergy B⁻¹ A⁻¹ = μ.mulEnergy A B` for a measure invariant under left translation and
inversion. -/
@[simp]
theorem mulEnergy_inv_inv [μ.IsMulLeftInvariant] [μ.IsInvInvariant] (A B : Set G) :
    μ.mulEnergy B⁻¹ A⁻¹ = μ.mulEnergy A B := by
  have h (x : G) : (B⁻¹.indicator (1 : G → ℝ) ⋆ₘ[μ] A⁻¹.indicator 1) x =
      (A.indicator (1 : G → ℝ) ⋆ₘ[μ] B.indicator 1) x⁻¹ := by
    simp_rw [mconvolution_apply_inv, ← indicator_comp_right, Set.inv_preimage, Pi.one_comp]
  simp only [mulEnergy_def, h]
  exact integral_inv_eq_self (fun x ↦ (A.indicator (1 : G → ℝ) ⋆ₘ[μ] B.indicator 1) x ^ 2) μ

end Measurable

section Invariant

variable [MeasurableMul₂ G] [MeasurableInv G] [SFinite μ] [μ.IsMulLeftInvariant]

/-- **Cauchy–Schwarz bound for the multiplicative energy.** For null-measurable sets `A` and `B`
whose product set `A * B` has finite (outer) measure,
`μ.real A ^ 2 * μ.real B ^ 2 ≤ μ.mulEnergy A B * μ.real (A * B)`. -/
theorem sq_measureReal_mul_sq_measureReal_le_mulEnergy_mul (hA : NullMeasurableSet A μ)
    (hB : NullMeasurableSet B μ) (hAB : μ (A * B) ≠ ∞) :
    μ.real A ^ 2 * μ.real B ^ 2 ≤ μ.mulEnergy A B * μ.real (A * B) := by
  -- If `A` or `B` has infinite measure, its real measure is `0` and the bound is trivial.
  have hRHS : 0 ≤ μ.mulEnergy A B * μ.real (A * B) :=
    mul_nonneg (mulEnergy_nonneg μ A B) measureReal_nonneg
  rcases eq_or_ne (μ A) ∞ with hAinf | hAfin
  · simpa [measureReal_def, hAinf] using hRHS
  rcases eq_or_ne (μ B) ∞ with hBinf | hBfin
  · simpa [measureReal_def, hBinf] using hRHS
  set f := A.indicator (1 : G → ℝ) ⋆ₘ[μ] B.indicator 1
  -- `f` vanishes off `A * B`, so its integrals over `A * B` are its integrals over `G`.
  have h0 (x : G) (hx : x ∉ A * B) : f x = 0 := notMem_support.1 fun h ↦
    hx (support_indicator_one_mconvolution_indicator_one_subset A B μ h)
  have hint : ∫ x, f x ∂μ = μ.real A * μ.real B := by
    simpa using integral_indicator_one_mconvolution_indicator_one (𝕜 := ℝ) hA hB hAfin
  have hCS := TauCeti.sq_setIntegral_le_measureReal_mul_setIntegral_sq f (A * B) hAB
    (memLp_indicator_one_mconvolution_indicator_one (𝕜 := ℝ) one_le_two
      hA hB hAfin hBfin).integrable_sq.integrableOn
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero h0,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by simp [h0 x hx], hint,
    ← mulEnergy_def] at hCS
  rw [← mul_pow, mul_comm (μ.mulEnergy A B)]
  exact hCS

/-- Null-measurable sets `A` and `B` of positive finite measure have positive multiplicative
energy. -/
theorem mulEnergy_pos (hA : NullMeasurableSet A μ) (hB : NullMeasurableSet B μ)
    (hA0 : 0 < μ.real A) (hB0 : 0 < μ.real B) : 0 < μ.mulEnergy A B := by
  have hAfin : μ A ≠ ∞ := fun h ↦ by simp [measureReal_def, h] at hA0
  have hBfin : μ B ≠ ∞ := fun h ↦ by simp [measureReal_def, h] at hB0
  set f := A.indicator (1 : G → ℝ) ⋆ₘ[μ] B.indicator 1
  have hf0 : 0 ≤ f := indicator_one_mconvolution_indicator_one_nonneg A B μ
  have hint : 0 < ∫ x, f x ∂μ := by
    simpa [f] using (integral_indicator_one_mconvolution_indicator_one (𝕜 := ℝ) (μ := μ)
      hA hB hAfin).symm ▸ mul_pos hA0 hB0
  rw [mulEnergy_def, integral_pos_iff_support_of_nonneg (fun x ↦ sq_nonneg (f x))
    (memLp_indicator_one_mconvolution_indicator_one (𝕜 := ℝ) one_le_two
      hA hB hAfin hBfin).integrable_sq,
    support_pow f two_ne_zero]
  exact (integral_pos_iff_support_of_nonneg hf0
    (integrable_indicator_one_mconvolution_indicator_one hA hB hAfin hBfin)).1 hint

/-- **Cauchy–Schwarz bound for the multiplicative energy**, with the measure of the product set
in `ℝ≥0∞`: `ENNReal.ofReal (μ.real A ^ 2 * μ.real B ^ 2) ≤ ENNReal.ofReal (μ.mulEnergy A B) *
μ (A * B)` for all null-measurable sets `A` and `B`. -/
theorem ofReal_sq_measureReal_mul_sq_measureReal_le_ofReal_mulEnergy_mul
    (hA : NullMeasurableSet A μ) (hB : NullMeasurableSet B μ) :
    ENNReal.ofReal (μ.real A ^ 2 * μ.real B ^ 2) ≤
      ENNReal.ofReal (μ.mulEnergy A B) * μ (A * B) := by
  rcases ne_or_eq (μ (A * B)) ∞ with hAB | hAB
  · rw [← ofReal_measureReal hAB, ← ENNReal.ofReal_mul (mulEnergy_nonneg μ A B)]
    exact ENNReal.ofReal_le_ofReal (sq_measureReal_mul_sq_measureReal_le_mulEnergy_mul hA hB hAB)
  rcases (measureReal_nonneg (μ := μ) (s := A)).eq_or_lt with hA0 | hA0
  · simp [← hA0]
  rcases (measureReal_nonneg (μ := μ) (s := B)).eq_or_lt with hB0 | hB0
  · simp [← hB0]
  rw [hAB, ENNReal.mul_top (ENNReal.ofReal_pos.2 (mulEnergy_pos hA hB hA0 hB0)).ne']
  exact le_top

/-- **Monotonicity of the multiplicative energy.** If `A' ⊆ A` and `B' ⊆ B`, where `A` and `B`
are null-measurable sets of finite measure, then `μ.mulEnergy A' B' ≤ μ.mulEnergy A B`. The
subsets need not be null-measurable. -/
@[gcongr]
theorem mulEnergy_mono {A' B' : Set G} (hA : NullMeasurableSet A μ) (hB : NullMeasurableSet B μ)
    (hAfin : μ A ≠ ∞) (hBfin : μ B ≠ ∞) (hA' : A' ⊆ A) (hB' : B' ⊆ B) :
    μ.mulEnergy A' B' ≤ μ.mulEnergy A B := by
  have h1 {S : Set G} {y : G} : 0 ≤ S.indicator (1 : G → ℝ) y :=
    indicator_apply_nonneg fun _ ↦ zero_le_one
  -- Pointwise, the convolution of the smaller indicators is at most that of the larger ones.
  have hle (x : G) : (A'.indicator (1 : G → ℝ) ⋆ₘ[μ] B'.indicator 1) x ≤
      (A.indicator (1 : G → ℝ) ⋆ₘ[μ] B.indicator 1) x := by
    rw [mconvolution_def, mconvolution_def]
    refine integral_mono_of_nonneg (.of_forall fun y ↦ mul_nonneg h1 h1) ?_
      (.of_forall fun y ↦ mul_le_mul (indicator_le_indicator_apply_of_subset hA' zero_le_one)
        (indicator_le_indicator_apply_of_subset hB' zero_le_one) h1 h1)
    have hBinv : NullMeasurableSet B⁻¹ μ := hB.preimage (quasiMeasurePreserving_inv μ)
    rw [indicator_one_mul_indicator_one_inv_mul, Pi.one_def,
      integrable_indicator_iff₀ (hA.inter (hBinv.smul x))]
    exact integrableOn_const (measure_ne_top_of_subset inter_subset_left hAfin)
  rw [mulEnergy_def, mulEnergy_def]
  exact integral_mono_of_nonneg (.of_forall fun x ↦ sq_nonneg _)
    (memLp_indicator_one_mconvolution_indicator_one (𝕜 := ℝ) one_le_two
      hA hB hAfin hBfin).integrable_sq
    (.of_forall fun x ↦ pow_le_pow_left₀ (indicator_one_mconvolution_indicator_one_nonneg _ _ _ x)
      (hle x) 2)

/-- The multiplicative energy is monotone in its first set, which is contained in a
null-measurable set `A` of finite measure, against a null-measurable set `B` of finite measure. -/
theorem mulEnergy_mono_left {A' : Set G} (hA : NullMeasurableSet A μ) (hB : NullMeasurableSet B μ)
    (hAfin : μ A ≠ ∞) (hBfin : μ B ≠ ∞) (hA' : A' ⊆ A) :
    μ.mulEnergy A' B ≤ μ.mulEnergy A B :=
  mulEnergy_mono hA hB hAfin hBfin hA' subset_rfl

/-- The multiplicative energy is monotone in its second set, which is contained in a
null-measurable set `B` of finite measure, against a null-measurable set `A` of finite measure. -/
theorem mulEnergy_mono_right {B' : Set G} (hA : NullMeasurableSet A μ) (hB : NullMeasurableSet B μ)
    (hAfin : μ A ≠ ∞) (hBfin : μ B ≠ ∞) (hB' : B' ⊆ B) :
    μ.mulEnergy A B' ≤ μ.mulEnergy A B :=
  mulEnergy_mono hA hB hAfin hBfin subset_rfl hB'

/-- **Trivial bound for the multiplicative energy.** For sets `A` and `B` of finite (outer)
measure, `μ.mulEnergy A B ≤ μ.real A ^ 2 * μ.real B`. Neither set needs to be measurable. -/
theorem mulEnergy_le_sq_measureReal_mul_measureReal (hAfin : μ A ≠ ∞) (hBfin : μ B ≠ ∞) :
    μ.mulEnergy A B ≤ μ.real A ^ 2 * μ.real B := by
  -- Reduce to the measurable hulls, which have the same measure and larger energy.
  set A' := toMeasurable μ A
  set B' := toMeasurable μ B
  have hA : NullMeasurableSet A' μ := (measurableSet_toMeasurable μ A).nullMeasurableSet
  have hB : NullMeasurableSet B' μ := (measurableSet_toMeasurable μ B).nullMeasurableSet
  have hA'fin : μ A' ≠ ∞ := by rwa [measure_toMeasurable]
  have hB'fin : μ B' ≠ ∞ := by rwa [measure_toMeasurable]
  have hint : ∫ x, (A'.indicator (1 : G → ℝ) ⋆ₘ[μ] B'.indicator 1) x ∂μ =
      μ.real A' * μ.real B' := by
    simpa using integral_indicator_one_mconvolution_indicator_one (𝕜 := ℝ) hA hB hA'fin
  calc μ.mulEnergy A B
      ≤ μ.mulEnergy A' B' :=
        mulEnergy_mono hA hB hA'fin hB'fin (subset_toMeasurable μ A) (subset_toMeasurable μ B)
    _ ≤ ∫ x, μ.real A' * (A'.indicator (1 : G → ℝ) ⋆ₘ[μ] B'.indicator 1) x ∂μ := by
        refine integral_mono (memLp_indicator_one_mconvolution_indicator_one (𝕜 := ℝ) one_le_two
          hA hB hA'fin hB'fin).integrable_sq
          ((integrable_indicator_one_mconvolution_indicator_one hA hB hA'fin hB'fin).const_mul _)
          fun x ↦ ?_
        rw [sq]
        exact mul_le_mul_of_nonneg_right
          (indicator_one_mconvolution_indicator_one_le_measureReal hA'fin x)
          (indicator_one_mconvolution_indicator_one_nonneg A' B' μ x)
    _ = μ.real A ^ 2 * μ.real B := by
        rw [integral_const_mul, hint, measureReal_def, measureReal_def, measure_toMeasurable,
          measure_toMeasurable, measureReal_def, measureReal_def]
        ring

end Invariant

end Measure

end MeasureTheory
