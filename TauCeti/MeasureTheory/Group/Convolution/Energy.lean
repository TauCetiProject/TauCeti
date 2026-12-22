/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Additive.Energy
public import TauCeti.MeasureTheory.Group.Convolution.Comparison
public import TauCeti.MeasureTheory.Group.Convolution.Support
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Convolutions of indicators and multiplicative energy

Let `μ` be a measure on a group `G`. For measurable sets `A` and `B`, the convolution of their
indicators counts, in measure, the ways of writing a point as a product:

`(1_A ⋆ₘ[μ] 1_B) x = ∫ y, 1_A y * 1_B (y⁻¹ * x) ∂μ = μ (A ∩ x • B⁻¹)`

(`MeasureTheory.mconvolution_indicator_apply`). It is supported in `A * B`, takes values in
`[0, μ A]`, and has integral `μ A * μ B` when `μ` is left invariant.

The *multiplicative energy* of `A` and `B` is the squared `L²` norm of this convolution,

`μ.mulEnergy A B = ∫ x, (1_A ⋆ₘ[μ] 1_B) x ^ 2 ∂μ`

(`MeasureTheory.Measure.mulEnergy`). For finite sets and the counting measure it is Mathlib's
`Finset.mulEnergy`, the number of quadruples `(a₁, a₂, b₁, b₂) ∈ A × A × B × B` with
`a₁ * b₁ = a₂ * b₂` (`MeasureTheory.Measure.mulEnergy_count`). Energy measures how far `A * B` is
from being as large as possible: by the Cauchy–Schwarz inequality,

`μ A ^ 2 * μ B ^ 2 ≤ μ (A * B) * μ.mulEnergy A B`

(`MeasureTheory.Measure.le_measureReal_mul_mul_mulEnergy`), so a product set of measure at most
`K * μ A` forces energy at least `μ A * μ B ^ 2 / K`. The Balog–Szemerédi–Gowers theorem is a
partial converse. The energy is at most `μ A ^ 2 * μ B`
(`MeasureTheory.Measure.mulEnergy_le_measureReal_sq_mul`), and for a measure invariant under
left translation and inversion it is unchanged by `(A, B) ↦ (B⁻¹, A⁻¹)`
(`MeasureTheory.Measure.mulEnergy_inv_inv`).

## Main declarations

* `MeasureTheory.mconvolution_indicator_apply`: the convolution of indicators at `x` is
  `μ (A ∩ x • B⁻¹)`.
* `MeasureTheory.integral_mconvolution_indicator`: its integral is `μ A * μ B`.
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

variable [Mul G] [Inv G]

/-- The multiplicative energy of two sets `A` and `B` of a group with respect to a measure `μ`:
the squared `L²(μ)` norm `∫ x, (1_A ⋆ₘ[μ] 1_B) x ^ 2 ∂μ` of the convolution of their indicators.
For finite sets and the counting measure it is `Finset.mulEnergy`
(`MeasureTheory.Measure.mulEnergy_count`). -/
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

/-- The convolution of nonnegative real functions is nonnegative. -/
theorem mconvolution_nonneg {f g : G → ℝ} {μ : Measure G} (hf : 0 ≤ f) (hg : 0 ≤ g) :
    0 ≤ f ⋆ₘ[μ] g := fun x ↦ by
  rw [Pi.zero_apply, mconvolution_def]
  exact integral_nonneg fun y ↦ mul_nonneg (hf y) (hg _)

end Def

variable [Group G] {μ ν : Measure G} {A B : Set G}

/-- The convolution `f ⋆ₘ[μ] g` is supported in the pointwise product `support f * support g`.
No measurability or invariance is needed. -/
theorem support_mconvolution_subset (f g : G → 𝕜) (μ : Measure G) :
    support (f ⋆ₘ[μ] g) ⊆ support f * support g := by
  rw [show f ⋆ₘ[μ] g = fun x ↦ ∫ y, f y * g (y⁻¹ * x) ∂μ from funext mconvolution_def]
  exact TauCeti.support_integral_subset_mul μ fun _ _ h ↦
    TauCeti.mem_support_and_inv_mul_mem_support h (fun hf ↦ by rw [hf, zero_mul])
      fun hg ↦ by rw [hg, mul_zero]

/-- Composing a convolution with inversion exchanges the factors and composes each of them with
inversion: `(f ⋆ₘ[μ] g) x⁻¹ = ((g ·⁻¹) ⋆ₘ[μ] (f ·⁻¹)) x` for a left-invariant measure. -/
theorem mconvolution_comp_inv [MeasurableMul G] [μ.IsMulLeftInvariant] (f g : G → 𝕜) :
    (fun x ↦ (f ⋆ₘ[μ] g) x⁻¹) = (fun y ↦ g y⁻¹) ⋆ₘ[μ] fun y ↦ f y⁻¹ := by
  ext x
  simp only [mconvolution_def]
  rw [← integral_mul_left_eq_self (fun y ↦ g y⁻¹ * f (y⁻¹ * x)⁻¹) x]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  simp [mul_comm, mul_assoc]

/-- The convolution of the indicators of `A` and `B` is supported in `A * B`. -/
theorem support_mconvolution_indicator_subset (A B : Set G) (μ : Measure G) :
    support (A.indicator (1 : G → 𝕜) ⋆ₘ[μ] B.indicator 1) ⊆ A * B :=
  (support_mconvolution_subset _ _ μ).trans
    (Set.mul_subset_mul Set.support_indicator_subset Set.support_indicator_subset)

/-- The convolution of the indicators of `A` and `B` vanishes outside `A * B`. -/
theorem mconvolution_indicator_eq_zero {x : G} (hx : x ∉ A * B) :
    (A.indicator (1 : G → 𝕜) ⋆ₘ[μ] B.indicator 1) x = 0 :=
  notMem_support.1 fun h ↦ hx (support_mconvolution_indicator_subset A B μ h)

/-- The convolution of the indicators of two sets, read in `ℝ`, is nonnegative. -/
theorem mconvolution_indicator_nonneg (A B : Set G) (μ : Measure G) (x : G) :
    0 ≤ (A.indicator (1 : G → ℝ) ⋆ₘ[μ] B.indicator 1) x :=
  mconvolution_nonneg (Set.indicator_nonneg fun _ _ ↦ zero_le_one)
    (Set.indicator_nonneg fun _ _ ↦ zero_le_one) x

section Measurable

variable [MeasurableMul G] [MeasurableInv G]

/-- The convolution of the indicators of measurable sets `A` and `B` at `x` is the measure of the
set `A ∩ x • B⁻¹` of `y ∈ A` with `y⁻¹ * x ∈ B`. -/
theorem mconvolution_indicator_apply (hA : MeasurableSet A) (hB : MeasurableSet B) (x : G) :
    (A.indicator (1 : G → 𝕜) ⋆ₘ[μ] B.indicator 1) x = μ.real (A ∩ x • B⁻¹) := by
  have h : (fun y ↦ A.indicator (1 : G → 𝕜) y * B.indicator 1 (y⁻¹ * x)) =
      (A ∩ x • B⁻¹).indicator 1 := by
    ext y
    rw [Set.inter_indicator_one, Pi.mul_apply]
    congr 1
    exact Set.indicator_const_eq_indicator_const (by simp [Set.mem_smul_set_iff_inv_smul_mem])
  rw [mconvolution_def, h, Pi.one_def,
    integral_indicator_const _ (hA.inter (hB.inv.const_smul x))]
  simp [Algebra.smul_def]

/-- The convolution of the indicators of measurable sets `A` and `B` is at most `μ A`. -/
theorem mconvolution_indicator_le (hA : MeasurableSet A) (hB : MeasurableSet B) (hμA : μ A ≠ ∞)
    (x : G) : (A.indicator (1 : G → ℝ) ⋆ₘ[μ] B.indicator 1) x ≤ μ.real A := by
  rw [mconvolution_indicator_apply hA hB]
  exact measureReal_mono Set.inter_subset_left hμA

end Measurable

section Integrable

variable [MeasurableMul₂ G] [MeasurableInv G] [SFinite μ] [μ.IsMulLeftInvariant]

/-- The convolution of the indicators of measurable sets of finite measure is integrable. -/
theorem integrable_mconvolution_indicator [SFinite ν] (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hνA : ν A ≠ ∞) (hμB : μ B ≠ ∞) :
    Integrable (A.indicator (1 : G → 𝕜) ⋆ₘ[ν] B.indicator 1) μ := by
  have hA' : Integrable (A.indicator (1 : G → 𝕜)) ν :=
    (integrable_indicator_iff hA).2 (integrableOn_const hνA)
  have hB' : Integrable (B.indicator (1 : G → 𝕜)) μ :=
    (integrable_indicator_iff hB).2 (integrableOn_const hμB)
  exact hA'.mconvolution hB'

/-- The integral of the convolution of the indicators of measurable sets `A` and `B` of finite
measure is `ν A * μ B`. -/
theorem integral_mconvolution_indicator [SFinite ν] (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hνA : ν A ≠ ∞) (hμB : μ B ≠ ∞) :
    ∫ x, (A.indicator (1 : G → 𝕜) ⋆ₘ[ν] B.indicator 1) x ∂μ = ν.real A * μ.real B := by
  have hA' : Integrable (A.indicator (1 : G → 𝕜)) ν :=
    (integrable_indicator_iff hA).2 (integrableOn_const hνA)
  have hB' : Integrable (B.indicator (1 : G → 𝕜)) μ :=
    (integrable_indicator_iff hB).2 (integrableOn_const hμB)
  rw [integral_mconvolution hA' hB', Pi.one_def, integral_indicator_const _ hA,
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
  exact mconvolution_indicator_le hA hB hμA x

end Integrable

namespace Measure

/-- For measurable `A` and `B`, the energy is `∫ x, μ (A ∩ x • B⁻¹) ^ 2 ∂μ`. -/
theorem mulEnergy_eq_integral_measureReal_sq [MeasurableMul G] [MeasurableInv G]
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    μ.mulEnergy A B = ∫ x, μ.real (A ∩ x • B⁻¹) ^ 2 ∂μ := by
  simp [mulEnergy_def, mconvolution_indicator_apply hA hB]

/-- For measurable `A` and `B`, the energy is the squared `L²` norm of the convolution of the
indicators of `A` and `B` read in `ℝ` or `ℂ`. -/
theorem mulEnergy_eq_integral_norm_sq [MeasurableMul G] [MeasurableInv G]
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    μ.mulEnergy A B = ∫ x, ‖(A.indicator (1 : G → 𝕜) ⋆ₘ[μ] B.indicator 1) x‖ ^ 2 ∂μ := by
  simp [mulEnergy_eq_integral_measureReal_sq hA hB, mconvolution_indicator_apply hA hB]

/-- The energy is unchanged by `(A, B) ↦ (B⁻¹, A⁻¹)` for a measure invariant under left
translation and inversion. -/
theorem mulEnergy_inv_inv [MeasurableMul G] [MeasurableInv G] [μ.IsMulLeftInvariant]
    [μ.IsInvInvariant] (A B : Set G) : μ.mulEnergy B⁻¹ A⁻¹ = μ.mulEnergy A B := by
  have hinv (s : Set G) : s⁻¹.indicator (1 : G → ℝ) = fun y ↦ s.indicator 1 y⁻¹ := by
    ext y
    exact Set.indicator_const_eq_indicator_const Set.mem_inv
  rw [mulEnergy_def, hinv, hinv, ← mconvolution_comp_inv, mulEnergy_def]
  exact integral_inv_eq_self (fun x ↦ (A.indicator (1 : G → ℝ) ⋆ₘ[μ] B.indicator 1) x ^ 2) μ

variable [MeasurableMul₂ G] [MeasurableInv G] [SFinite μ] [μ.IsMulLeftInvariant]

/-- The energy of measurable sets `A` and `B` of finite measure is at most `μ A ^ 2 * μ B`. -/
theorem mulEnergy_le_measureReal_sq_mul (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hμA : μ A ≠ ∞) (hμB : μ B ≠ ∞) : μ.mulEnergy A B ≤ μ.real A ^ 2 * μ.real B := by
  calc μ.mulEnergy A B
      ≤ ∫ x, μ.real A * (A.indicator (1 : G → ℝ) ⋆ₘ[μ] B.indicator 1) x ∂μ := by
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _)
          ((integrable_mconvolution_indicator hA hB hμA hμB).const_mul _)
          (.of_forall fun x ↦ ?_)
        dsimp only
        rw [sq]
        exact mul_le_mul_of_nonneg_right (mconvolution_indicator_le hA hB hμA x)
          (mconvolution_indicator_nonneg A B μ x)
    _ = μ.real A ^ 2 * μ.real B := by
        rw [integral_const_mul, integral_mconvolution_indicator hA hB hμA hμB]
        simp only [RCLike.ofReal_real_eq_id, id]
        ring

/-- **Cauchy–Schwarz lower bound for the energy.** For measurable sets `A` and `B` of finite
measure whose product set has finite outer measure,
`μ A ^ 2 * μ B ^ 2 ≤ μ (A * B) * μ.mulEnergy A B`. The product set need not be measurable. -/
theorem le_measureReal_mul_mul_mulEnergy (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hμA : μ A ≠ ∞) (hμB : μ B ≠ ∞) (hμAB : μ (A * B) ≠ ∞) :
    μ.real A ^ 2 * μ.real B ^ 2 ≤ μ.real (A * B) * μ.mulEnergy A B := by
  set c := A.indicator (1 : G → ℝ) ⋆ₘ[μ] B.indicator 1
  set S := toMeasurable μ (A * B)
  have hS : MeasurableSet S := measurableSet_toMeasurable μ _
  have hμS : μ S ≠ ∞ := by rwa [measure_toMeasurable]
  have : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.2 hμS
  have hc0 : 0 ≤ c := mconvolution_indicator_nonneg A B μ
  have hc2 := integrable_mconvolution_indicator_sq hA hB hμA hμB
  have hcS : MemLp c (ENNReal.ofReal 2) (μ.restrict S) := by
    rw [ENNReal.ofReal_ofNat, memLp_two_iff_integrable_sq
      (integrable_mconvolution_indicator hA hB hμA hμB).aestronglyMeasurable.restrict]
    exact hc2.restrict
  -- Hölder's inequality with exponents `2, 2` against the constant `1` on `S ⊇ A * B`.
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (.of_forall hc0) (.of_forall fun _ ↦ zero_le_one) hcS (memLp_const 1)
  have hint : ∫ x in S, c x ∂μ = μ.real A * μ.real B := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
      mconvolution_indicator_eq_zero fun h ↦ hx (subset_toMeasurable μ _ h),
      integral_mconvolution_indicator hA hB hμA hμB]
    simp only [RCLike.ofReal_real_eq_id, id]
  have hsq : ∫ x in S, c x ^ 2 ∂μ ≤ μ.mulEnergy A B :=
    setIntegral_le_integral hc2 (.of_forall fun _ ↦ sq_nonneg _)
  simp only [mul_one, Real.rpow_two, one_pow, integral_const, smul_eq_mul,
    measureReal_restrict_apply_univ, hint, ← Real.sqrt_eq_rpow] at hH
  have hAB : μ.real (A * B) = μ.real S := by simp [S, measureReal_def, measure_toMeasurable]
  rw [hAB]
  calc μ.real A ^ 2 * μ.real B ^ 2 = (μ.real A * μ.real B) ^ 2 := by ring
    _ ≤ (√(∫ x in S, c x ^ 2 ∂μ) * √(μ.real S)) ^ 2 := by gcongr
    _ = μ.real S * ∫ x in S, c x ^ 2 ∂μ := by
        rw [mul_pow, Real.sq_sqrt (setIntegral_nonneg hS fun _ _ ↦ sq_nonneg _),
          Real.sq_sqrt measureReal_nonneg, mul_comm]
    _ ≤ μ.real S * μ.mulEnergy A B := by gcongr

end Measure

/-- For the counting measure, the energy of finite sets `A` and `B` is `Finset.mulEnergy A B`, the
number of quadruples `(a₁, a₂, b₁, b₂) ∈ A × A × B × B` with `a₁ * b₁ = a₂ * b₂`. -/
theorem Measure.mulEnergy_count [MeasurableSingletonClass G] [DecidableEq G] (A B : Finset G) :
    (count : Measure G).mulEnergy A B = A.mulEnergy B := by
  have hint : IntegrableOn (fun x ↦ ((A.convolution B x : ℝ)) ^ 2) ↑(A * B) count := by
    rw [← Set.biUnion_of_singleton ((A * B : Finset G) : Set G)]
    exact (integrableOn_finite_biUnion (Finset.finite_toSet _)).2 fun x _ ↦
      integrableOn_singleton (by simp) (by simp)
  rw [mulEnergy_def]
  simp_rw [mconvolution_indicator_count (𝕜 := ℝ)]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ((A * B : Finset G) : Set G))
      fun x hx ↦ by simp [Finset.convolution_eq_zero.2 hx], setIntegral_finset _ hint,
    Finset.mulEnergy_eq_sum_sq']
  simp [measureReal_def, Finset.card_mul_eq]

end MeasureTheory
