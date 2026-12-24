/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Additive.Energy
public import TauCeti.MeasureTheory.Group.Convolution.Comparison
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.MeasureTheory.Group.TypeTags
import TauCeti.MeasureTheory.Integral.MeanInequalities
import TauCeti.MeasureTheory.MeasurableSpace.TypeTags

/-!
# Convolutions of indicators and energy

For measurable sets `A` and `B` in a group with a left-invariant measure `μ`, the convolution of
their indicators is `x ↦ μ.real (A ∩ x • B⁻¹)`, the measure of the set of `a ∈ A` with
`a⁻¹ * x ∈ B`. It is supported in `A * B`, and its integral is `μ.real A * μ.real B`. The
**multiplicative energy** `μ.mulEnergy A B` is the integral of its squared absolute value. For the
counting measure and finite sets it is Mathlib's `Finset.mulEnergy`. The Cauchy–Schwarz inequality
on `A * B` gives `μ.real A ^ 2 * μ.real B ^ 2 ≤ μ.mulEnergy A B * μ (A * B)`, so sets with small
product set have large energy.

On a commutative group written additively, the **additive energy** `μ.addEnergy A B` is defined in
the same way from Mathlib's `MeasureTheory.convolution`. It is the multiplicative energy of the
corresponding subsets of `Multiplicative G` (`MeasureTheory.addEnergy_eq_mulEnergy_map`), through
which its properties are proved.

The energies are Bochner integrals, so they are `0` by convention when the convolution of the
indicators is not square-integrable. For sets of finite measure it is square-integrable, being
integrable and bounded by `μ.real A`.

## Main definitions

* `MeasureTheory.Measure.mulEnergy`, `MeasureTheory.Measure.addEnergy`: the multiplicative and the
  additive energy of two sets.

## Main results

* `MeasureTheory.mconvolution_indicator_apply`: `(1_A ⋆ₘ[μ] 1_B) x = μ.real (A ∩ x • B⁻¹)`.
* `MeasureTheory.support_mconvolution_indicator_subset`: the support of `1_A ⋆ₘ[μ] 1_B` is
  contained in `A * B`.
* `MeasureTheory.lintegral_measure_inter_smul_inv`: `∫⁻ x, μ (A ∩ x • B⁻¹) ∂μ = μ A * μ B`.
* `MeasureTheory.integral_mconvolution_indicator`: `∫ 1_A ⋆ₘ[μ] 1_B = μ.real A * μ.real B`.
* `MeasureTheory.mulEnergy_eq_integral_measureReal_sq`: the energy is
  `∫ x, μ.real (A ∩ x • B⁻¹) ^ 2 ∂μ`.
* `MeasureTheory.mulEnergy_inv_inv`: `μ.mulEnergy B⁻¹ A⁻¹ = μ.mulEnergy A B`.
* `MeasureTheory.mulEnergy_le_measureReal_sq_mul_measureReal`: the trivial upper bound
  `μ.mulEnergy A B ≤ μ.real A ^ 2 * μ.real B`.
* `MeasureTheory.le_mulEnergy_mul_measure`, `MeasureTheory.le_mulEnergy_mul_measureReal`: the
  Cauchy–Schwarz lower bound, with the outer measure of `A * B` in `ℝ≥0∞` and in `ℝ`.
* `MeasureTheory.mulEnergy_count`: for the counting measure the energy is `Finset.mulEnergy`.

The additive counterparts are named with `convolution` and `addEnergy`.
-/

public section

open scoped Pointwise ENNReal

namespace MeasureTheory

open Measure

/-! ### Definitions -/

namespace Measure

section Mul

variable {G : Type*} [Mul G] [Inv G] [MeasurableSpace G]

/-- The **multiplicative energy** of two sets with respect to a measure: the integral
`∫ x, ‖(1_A ⋆ₘ[μ] 1_B) x‖ ^ 2 ∂μ` of the squared absolute value of the convolution of their
indicators. It is `0` by convention when that function is not integrable. -/
noncomputable def mulEnergy (μ : Measure G) (A B : Set G) : ℝ :=
  ∫ x, ‖(A.indicator (1 : G → ℂ) ⋆ₘ[μ] B.indicator (1 : G → ℂ)) x‖ ^ 2 ∂μ

/-- The defining equation of `μ.mulEnergy A B`. -/
theorem mulEnergy_def (μ : Measure G) (A B : Set G) :
    μ.mulEnergy A B = ∫ x, ‖(A.indicator (1 : G → ℂ) ⋆ₘ[μ] B.indicator (1 : G → ℂ)) x‖ ^ 2 ∂μ :=
  (rfl)

/-- Multiplicative energy is nonnegative. -/
theorem mulEnergy_nonneg (μ : Measure G) (A B : Set G) : 0 ≤ μ.mulEnergy A B :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- The multiplicative energy of the empty set with any set is zero. -/
@[simp]
theorem mulEnergy_empty_left (μ : Measure G) (B : Set G) : μ.mulEnergy ∅ B = 0 := by
  simp [mulEnergy_def, mconvolution_def]

/-- The multiplicative energy of any set with the empty set is zero. -/
@[simp]
theorem mulEnergy_empty_right (μ : Measure G) (A : Set G) : μ.mulEnergy A ∅ = 0 := by
  simp [mulEnergy_def, mconvolution_def]

end Mul

section Add

variable {G : Type*} [Sub G] [MeasurableSpace G]

/-- The **additive energy** of two sets with respect to a measure: the integral
`∫ x, ‖(1_A ⋆ 1_B) x‖ ^ 2 ∂μ` of the squared absolute value of the additive convolution of their
indicators. It is `0` by convention when that function is not integrable. -/
noncomputable def addEnergy (μ : Measure G) (A B : Set G) : ℝ :=
  ∫ x, ‖convolution (A.indicator (1 : G → ℂ)) (B.indicator (1 : G → ℂ))
    (ContinuousLinearMap.mul ℂ ℂ) μ x‖ ^ 2 ∂μ

/-- The defining equation of `μ.addEnergy A B`. -/
theorem addEnergy_def (μ : Measure G) (A B : Set G) :
    μ.addEnergy A B = ∫ x, ‖convolution (A.indicator (1 : G → ℂ)) (B.indicator (1 : G → ℂ))
      (ContinuousLinearMap.mul ℂ ℂ) μ x‖ ^ 2 ∂μ := (rfl)

/-- Additive energy is nonnegative. -/
theorem addEnergy_nonneg (μ : Measure G) (A B : Set G) : 0 ≤ μ.addEnergy A B :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- The additive energy of the empty set with any set is zero. -/
@[simp]
theorem addEnergy_empty_left (μ : Measure G) (B : Set G) : μ.addEnergy ∅ B = 0 := by
  simp [addEnergy_def, convolution_def]

/-- The additive energy of any set with the empty set is zero. -/
@[simp]
theorem addEnergy_empty_right (μ : Measure G) (A : Set G) : μ.addEnergy A ∅ = 0 := by
  simp [addEnergy_def, convolution_def]

end Add

end Measure

/-! ### Multiplicative groups -/

section Group

variable {G : Type*} (𝕜 : Type*) {mG : MeasurableSpace G} [RCLike 𝕜] [Group G] {μ : Measure G}
  {A B : Set G}

omit mG in
/-- The indicator of the inverse of a set is the indicator of the set at the inverse point. -/
private theorem indicator_inv_one (A : Set G) :
    A⁻¹.indicator (1 : G → 𝕜) = fun y ↦ A.indicator 1 y⁻¹ := by
  ext y
  by_cases h : y⁻¹ ∈ A <;> simp [h]

omit mG in
/-- The indicator of `x • B⁻¹` at `y` is the indicator of `B` at `y⁻¹ * x`. -/
private theorem indicator_smul_inv_one {R : Type*} [Zero R] [One R] (B : Set G) (x y : G) :
    (x • B⁻¹).indicator (1 : G → R) y = B.indicator 1 (y⁻¹ * x) := by
  by_cases h : y⁻¹ * x ∈ B <;> simp [h, Set.mem_smul_set_iff_inv_smul_mem]

/-- The support of the convolution of the indicators of `A` and `B` is contained in `A * B`. -/
theorem support_mconvolution_indicator_subset :
    Function.support (A.indicator (1 : G → 𝕜) ⋆ₘ[μ] B.indicator 1) ⊆ A * B :=
  (support_mconvolution_subset _ _).trans
    (Set.mul_subset_mul Set.support_indicator_subset Set.support_indicator_subset)

/-- **Energy for the counting measure.** On finite sets the multiplicative energy with respect to
the counting measure is `Finset.mulEnergy`, the number of quadruples
`(a₁, a₂, b₁, b₂)` with `a₁ * b₁ = a₂ * b₂`. -/
@[simp]
theorem mulEnergy_count [MeasurableSingletonClass G] [DecidableEq G] (A B : Finset G) :
    (count : Measure G).mulEnergy A B = A.mulEnergy B := by
  have hsupp (x : G) (hx : x ∉ ((A * B : Finset G) : Set G)) :
      ‖((A : Set G).indicator (1 : G → ℂ) ⋆ₘ[count] (B : Set G).indicator 1) x‖ ^ 2 = 0 := by
    rw [Finset.coe_mul] at hx
    rw [Function.notMem_support.1 fun h ↦ hx (support_mconvolution_indicator_subset ℂ h)]
    simp
  have hint : IntegrableOn (fun x ↦ ‖((A : Set G).indicator (1 : G → ℂ) ⋆ₘ[count]
      (B : Set G).indicator 1) x‖ ^ 2) (A * B : Finset G) count := by
    rw [← Set.biUnion_of_singleton ((A * B : Finset G) : Set G)]
    exact integrableOn_finset_iUnion.2 fun x _ ↦ integrableOn_singleton (hx := by simp)
  rw [mulEnergy_def, ← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
    setIntegral_finset _ hint, Finset.mulEnergy_eq_sum_sq']
  push_cast
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [mconvolution_indicator_count, count_real_singleton, one_smul, RCLike.norm_natCast,
    ← Finset.card_mul_eq]

section MeasurableMul

variable [MeasurableMul G]

/-- Inversion and exchange of the two sets preserve multiplicative energy. No measurability of the
sets is needed. -/
@[simp]
theorem mulEnergy_inv_inv [MeasurableInv G] [μ.IsMulLeftInvariant] [μ.IsInvInvariant]
    (A B : Set G) : μ.mulEnergy B⁻¹ A⁻¹ = μ.mulEnergy A B := by
  simp only [mulEnergy_def, indicator_inv_one, mconvolution_comp_inv_apply]
  exact integral_inv_eq_self
    (fun x ↦ ‖(A.indicator (1 : G → ℂ) ⋆ₘ[μ] B.indicator 1) x‖ ^ 2) μ

variable [MeasurableInv G]

/-- The set `x • B⁻¹` is measurable when `B` is. -/
private theorem measurableSet_smul_inv (hB : MeasurableSet B) (x : G) :
    MeasurableSet (x • B⁻¹) := by
  rw [← Set.preimage_smul_inv]
  exact measurable_const_mul x⁻¹ hB.inv

/-- The convolution of the indicators of two measurable sets at `x` is the measure of
`A ∩ x • B⁻¹`, read in the scalar field. -/
@[simp]
theorem mconvolution_indicator_apply (hA : MeasurableSet A) (hB : MeasurableSet B) (x : G) :
    (A.indicator (1 : G → 𝕜) ⋆ₘ[μ] B.indicator 1) x = (μ.real (A ∩ x • B⁻¹) : 𝕜) := by
  have h : (fun y ↦ A.indicator (1 : G → 𝕜) y * B.indicator 1 (y⁻¹ * x)) =
      (A ∩ x • B⁻¹).indicator 1 := by
    ext y
    rw [Set.inter_indicator_one, Pi.mul_apply, indicator_smul_inv_one]
  rw [mconvolution_def, h, Pi.one_def,
    integral_indicator_const _ (hA.inter (measurableSet_smul_inv hB x)),
    RCLike.real_smul_eq_coe_mul, mul_one]

/-- The multiplicative energy is the integral of the squared measure of `A ∩ x • B⁻¹`. -/
theorem mulEnergy_eq_integral_measureReal_sq (hA : MeasurableSet A) (hB : MeasurableSet B) :
    μ.mulEnergy A B = ∫ x, μ.real (A ∩ x • B⁻¹) ^ 2 ∂μ := by
  simp [mulEnergy_def, hA, hB]

end MeasurableMul

variable [MeasurableMul₂ G] [MeasurableInv G] [SFinite μ]

/-- The measure of `A ∩ x • B⁻¹` is a measurable function of `x`. -/
theorem measurable_measure_inter_smul_inv (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Measurable fun x : G ↦ μ (A ∩ x • B⁻¹) := by
  have h : MeasurableSet {p : G × G | p.2 ∈ A ∧ p.2⁻¹ * p.1 ∈ B} :=
    (measurable_snd hA).inter ((by fun_prop : Measurable fun p : G × G ↦ p.2⁻¹ * p.1) hB)
  convert measurable_measure_prodMk_left (ν := μ) h using 3 with x
  ext y
  simp [Set.mem_smul_set_iff_inv_smul_mem]

variable [μ.IsMulLeftInvariant]

/-- **The total mass of a convolution of indicators**, in `ℝ≥0∞`: the integral of
`x ↦ μ (A ∩ x • B⁻¹)` is `μ A * μ B`, also when these are infinite. -/
theorem lintegral_measure_inter_smul_inv (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫⁻ x, μ (A ∩ x • B⁻¹) ∂μ = μ A * μ B := by
  have hF : Measurable fun p : G × G ↦ A.indicator (1 : G → ℝ≥0∞) p.2 *
      B.indicator 1 (p.2⁻¹ * p.1) :=
    ((measurable_one.indicator hA).comp measurable_snd).mul
      ((measurable_one.indicator hB).comp (by fun_prop))
  calc ∫⁻ x, μ (A ∩ x • B⁻¹) ∂μ
      = ∫⁻ x, ∫⁻ y, A.indicator (1 : G → ℝ≥0∞) y * B.indicator 1 (y⁻¹ * x) ∂μ ∂μ := by
        refine lintegral_congr fun x ↦ ?_
        rw [← lintegral_indicator_one (hA.inter (measurableSet_smul_inv hB x))]
        refine lintegral_congr fun y ↦ ?_
        rw [Set.inter_indicator_one, Pi.mul_apply, indicator_smul_inv_one]
    _ = ∫⁻ y, A.indicator (1 : G → ℝ≥0∞) y * μ B ∂μ := by
        rw [lintegral_lintegral_swap hF.aemeasurable]
        refine lintegral_congr fun y ↦ ?_
        have hBy : Measurable fun x ↦ B.indicator (1 : G → ℝ≥0∞) (y⁻¹ * x) :=
          (measurable_one.indicator hB).comp (measurable_const_mul _)
        rw [lintegral_const_mul _ hBy,
          lintegral_mul_left_eq_self (μ := μ) (B.indicator (1 : G → ℝ≥0∞)) y⁻¹,
          lintegral_indicator_one hB]
    _ = μ A * μ B := by
        rw [lintegral_mul_const _ (measurable_one.indicator hA), lintegral_indicator_one hA]

/-- The convolution of the indicators of two measurable sets of finite measure is integrable. -/
theorem integrable_mconvolution_indicator (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAfin : μ A ≠ ∞) (hBfin : μ B ≠ ∞) :
    Integrable (A.indicator (1 : G → 𝕜) ⋆ₘ[μ] B.indicator 1) μ :=
  ((integrableOn_const hAfin).integrable_indicator hA).mconvolution
    ((integrableOn_const hBfin).integrable_indicator hB)

/-- The integral of the convolution of the indicators of `A` and `B` is `μ.real A * μ.real B`,
for `A` of finite measure. When `μ B = ∞` both sides are zero. -/
theorem integral_mconvolution_indicator (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAfin : μ A ≠ ∞) :
    ∫ x, (A.indicator (1 : G → 𝕜) ⋆ₘ[μ] B.indicator 1) x ∂μ = (μ.real A * μ.real B : 𝕜) := by
  simp_rw [mconvolution_indicator_apply 𝕜 hA hB]
  rw [integral_ofReal, ← RCLike.ofReal_mul]
  congr 1
  simp_rw [measureReal_def]
  rw [integral_toReal (measurable_measure_inter_smul_inv hA hB).aemeasurable
    (.of_forall fun x ↦ (measure_mono Set.inter_subset_left).trans_lt hAfin.lt_top),
    lintegral_measure_inter_smul_inv hA hB, ENNReal.toReal_mul]

omit [μ.IsMulLeftInvariant] in
/-- For `A` of finite measure, the energy is the lower integral of `μ (A ∩ x • B⁻¹) ^ 2`, read in
`ℝ`. -/
private theorem mulEnergy_eq_toReal_lintegral (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAfin : μ A ≠ ∞) :
    μ.mulEnergy A B = (∫⁻ x, μ (A ∩ x • B⁻¹) ^ 2 ∂μ).toReal := by
  simp_rw [mulEnergy_eq_integral_measureReal_sq hA hB, measureReal_def, ← ENNReal.toReal_pow]
  exact integral_toReal ((measurable_measure_inter_smul_inv hA hB).pow_const 2).aemeasurable
    (.of_forall fun x ↦
      ENNReal.pow_lt_top ((measure_mono Set.inter_subset_left).trans_lt hAfin.lt_top))

/-- The lower integral of `μ (A ∩ x • B⁻¹) ^ 2` is at most `μ A ^ 2 * μ B`. -/
private theorem lintegral_measure_inter_smul_inv_sq_le (hA : MeasurableSet A)
    (hB : MeasurableSet B) : ∫⁻ x, μ (A ∩ x • B⁻¹) ^ 2 ∂μ ≤ μ A ^ 2 * μ B := by
  calc ∫⁻ x, μ (A ∩ x • B⁻¹) ^ 2 ∂μ
      ≤ ∫⁻ x, μ A * μ (A ∩ x • B⁻¹) ∂μ := lintegral_mono fun x ↦ by
        rw [sq]
        gcongr
        exact Set.inter_subset_left
    _ = μ A ^ 2 * μ B := by
        rw [lintegral_const_mul _ (measurable_measure_inter_smul_inv hA hB),
          lintegral_measure_inter_smul_inv hA hB, sq, mul_assoc]

/-- **The trivial upper bound on the energy** of two measurable sets of finite measure. -/
theorem mulEnergy_le_measureReal_sq_mul_measureReal (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAfin : μ A ≠ ∞) (hBfin : μ B ≠ ∞) : μ.mulEnergy A B ≤ μ.real A ^ 2 * μ.real B := by
  rw [mulEnergy_eq_toReal_lintegral hA hB hAfin, measureReal_def, measureReal_def,
    ← ENNReal.toReal_pow, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (by finiteness) (lintegral_measure_inter_smul_inv_sq_le hA hB)

/-- **The Cauchy–Schwarz lower bound on the energy**, with the outer measure of the product set:
`μ.real A ^ 2 * μ.real B ^ 2 ≤ μ.mulEnergy A B * μ (A * B)`. When `A` or `B` has infinite measure
the left side is zero. -/
theorem le_mulEnergy_mul_measure (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ENNReal.ofReal (μ.real A ^ 2 * μ.real B ^ 2) ≤
      ENNReal.ofReal (μ.mulEnergy A B) * μ (A * B) := by
  by_cases hAfin : μ A = ∞
  · simp [measureReal_def, hAfin]
  by_cases hBfin : μ B = ∞
  · simp [measureReal_def, hBfin]
  have hsupp : Function.support (fun x ↦ μ (A ∩ x • B⁻¹)) ⊆ A * B := fun x hx ↦ by
    obtain ⟨a, haA, haB⟩ := nonempty_of_measure_ne_zero hx
    exact ⟨a, haA, a⁻¹ * x, by simpa [Set.mem_smul_set_iff_inv_smul_mem] using haB, by simp⟩
  have hfin : ∫⁻ x, μ (A ∩ x • B⁻¹) ^ 2 ∂μ ≠ ∞ :=
    ne_top_of_le_ne_top (by finiteness) (lintegral_measure_inter_smul_inv_sq_le hA hB)
  have h := sq_lintegral_le_lintegral_sq_mul_measure_of_support_subset (μ := μ) hsupp
  rw [mulEnergy_eq_toReal_lintegral hA hB hAfin, ENNReal.ofReal_toReal hfin, ← mul_pow,
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul (by positivity),
    ofReal_measureReal hAfin, ofReal_measureReal hBfin, ← lintegral_measure_inter_smul_inv hA hB]
  exact h

/-- **The Cauchy–Schwarz lower bound on the energy**, in `ℝ`, when the product set has finite
outer measure. -/
theorem le_mulEnergy_mul_measureReal (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hABfin : μ (A * B) ≠ ∞) :
    μ.real A ^ 2 * μ.real B ^ 2 ≤ μ.mulEnergy A B * μ.real (A * B) := by
  have h := le_mulEnergy_mul_measure (μ := μ) hA hB
  rwa [← ofReal_measureReal hABfin, ← ENNReal.ofReal_mul (mulEnergy_nonneg ..),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mulEnergy_nonneg ..) measureReal_nonneg)] at h

end Group

/-! ### Additive commutative groups -/

section AddCommGroup

-- Use Mathlib's σ-algebra on `Multiplicative G`, the one of `mconvolution_map_ofAdd_apply`.
attribute [-instance] TauCeti.instMeasurableSpaceMultiplicative

variable {G : Type*} (𝕜 : Type*) {mG : MeasurableSpace G} [RCLike 𝕜] [AddCommGroup G]
  {μ : Measure G} {A B : Set G}

omit [AddCommGroup G] in
/-- `Multiplicative.ofAdd` is a measurable embedding. -/
private theorem measurableEmbedding_ofAdd :
    MeasurableEmbedding (Multiplicative.ofAdd : G → Multiplicative G) :=
  MeasurableEquiv.multiplicative.measurableEmbedding

/-- The convolution of two indicators on `G` is the convolution of the indicators of the
corresponding subsets of `Multiplicative G`. -/
private theorem convolution_indicator_eq_mconvolution (x : G) :
    convolution (A.indicator (1 : G → 𝕜)) (B.indicator 1) (ContinuousLinearMap.mul 𝕜 𝕜) μ x =
      ((Multiplicative.toAdd ⁻¹' A).indicator (1 : Multiplicative G → 𝕜)
        ⋆ₘ[μ.map Multiplicative.ofAdd] (Multiplicative.toAdd ⁻¹' B).indicator 1)
          (Multiplicative.ofAdd x) := by
  have h (S : Set G) : (Multiplicative.toAdd ⁻¹' S).indicator (1 : Multiplicative G → 𝕜) =
      S.indicator 1 ∘ Multiplicative.toAdd := by
    ext y
    by_cases hy : y.toAdd ∈ S <;> simp [hy]
  rw [h, h, mconvolution_map_ofAdd_apply]

/-- The additive energy of `A` and `B` is the multiplicative energy of the corresponding subsets of
`Multiplicative G`, for the image of the measure under `Multiplicative.ofAdd`. -/
theorem addEnergy_eq_mulEnergy_map (μ : Measure G) (A B : Set G) :
    μ.addEnergy A B = (μ.map Multiplicative.ofAdd).mulEnergy
      (Multiplicative.toAdd ⁻¹' A) (Multiplicative.toAdd ⁻¹' B) := by
  simp_rw [addEnergy_def, mulEnergy_def, convolution_indicator_eq_mconvolution]
  rw [measurableEmbedding_ofAdd.integral_map]

omit [AddCommGroup G] in
/-- The image of `μ` under `Multiplicative.ofAdd` gives the subset of `Multiplicative G`
corresponding to `S` the measure of `S`. -/
private theorem map_ofAdd_preimage_toAdd (μ : Measure G) (S : Set G) :
    μ.map Multiplicative.ofAdd (Multiplicative.toAdd ⁻¹' S) = μ S :=
  measurableEmbedding_ofAdd.map_apply μ _

omit [AddCommGroup G] in
/-- The real-valued form of `map_ofAdd_preimage_toAdd`. -/
private theorem measureReal_map_ofAdd_preimage_toAdd (μ : Measure G) (S : Set G) :
    (μ.map Multiplicative.ofAdd).real (Multiplicative.toAdd ⁻¹' S) = μ.real S := by
  rw [measureReal_def, map_ofAdd_preimage_toAdd, measureReal_def]

/-- Products of subsets of `Multiplicative G` correspond to sums of subsets of `G`. -/
private theorem preimage_toAdd_mul (A B : Set G) :
    Multiplicative.toAdd ⁻¹' A * Multiplicative.toAdd ⁻¹' B = Multiplicative.toAdd ⁻¹' (A + B) := by
  ext x
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a.toAdd, ha, b.toAdd, hb, (toAdd_mul a b).symm⟩
  · rintro ⟨a, ha, b, hb, h⟩
    exact ⟨.ofAdd a, ha, .ofAdd b, hb, congrArg Multiplicative.ofAdd h⟩

/-- The support of the additive convolution of the indicators of `A` and `B` is contained in
`A + B`. -/
theorem support_convolution_indicator_subset :
    Function.support (convolution (A.indicator (1 : G → 𝕜)) (B.indicator 1)
      (ContinuousLinearMap.mul 𝕜 𝕜) μ) ⊆ A + B :=
  (support_convolution_subset _).trans
    (Set.add_subset_add Set.support_indicator_subset Set.support_indicator_subset)

/-- **Energy for the counting measure.** On finite sets the additive energy with respect to the
counting measure is `Finset.addEnergy`, the number of quadruples `(a₁, a₂, b₁, b₂)` with
`a₁ + b₁ = a₂ + b₂`. -/
@[simp]
theorem addEnergy_count [MeasurableSingletonClass G] [DecidableEq G] (A B : Finset G) :
    (count : Measure G).addEnergy A B = A.addEnergy B := by
  have hcount : (count : Measure G).map Multiplicative.ofAdd = count := by
    ext S hS
    rw [measurableEmbedding_ofAdd.map_apply, count_apply hS,
      count_apply (measurable_ofAdd hS)]
    exact congrArg _ (Set.encard_preimage_of_bijective Multiplicative.ofAdd.bijective S)
  have hpre (S : Finset G) : Multiplicative.toAdd ⁻¹' (S : Set G) =
      (S.map Multiplicative.ofAdd.toEmbedding : Finset (Multiplicative G)) := by
    ext x
    simp
  rw [addEnergy_eq_mulEnergy_map, hcount, hpre, hpre, mulEnergy_count]
  congr 1
  let e := (Multiplicative.ofAdd (α := G)).prodCongr (Multiplicative.ofAdd (α := G))
  exact (Finset.card_equiv (e.prodCongr e) fun x ↦ by simp [e, ← ofAdd_add]).symm

section MeasurableAdd

variable [MeasurableAdd G] [MeasurableNeg G]

/-- The additive convolution of the indicators of two measurable sets at `x` is the measure of
`A ∩ (x +ᵥ -B)`, read in the scalar field. -/
@[simp]
theorem convolution_indicator_apply (hA : MeasurableSet A) (hB : MeasurableSet B) (x : G) :
    convolution (A.indicator (1 : G → 𝕜)) (B.indicator 1) (ContinuousLinearMap.mul 𝕜 𝕜) μ x =
      (μ.real (A ∩ (x +ᵥ -B)) : 𝕜) := by
  have hset : Multiplicative.toAdd ⁻¹' (A ∩ (x +ᵥ -B)) =
      Multiplicative.toAdd ⁻¹' A ∩ Multiplicative.ofAdd x • (Multiplicative.toAdd ⁻¹' B)⁻¹ := by
    ext y
    simp [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_vadd_set_iff_neg_vadd_mem]
  rw [convolution_indicator_eq_mconvolution, mconvolution_indicator_apply 𝕜 (measurable_toAdd hA)
    (measurable_toAdd hB), ← measureReal_map_ofAdd_preimage_toAdd μ, hset]

/-- The additive energy is the integral of the squared measure of `A ∩ (x +ᵥ -B)`. -/
theorem addEnergy_eq_integral_measureReal_sq (hA : MeasurableSet A) (hB : MeasurableSet B) :
    μ.addEnergy A B = ∫ x, μ.real (A ∩ (x +ᵥ -B)) ^ 2 ∂μ := by
  simp [addEnergy_def, hA, hB]

/-- Negation and exchange of the two sets preserve additive energy. No measurability of the sets
is needed. -/
@[simp]
theorem addEnergy_neg_neg [μ.IsAddLeftInvariant] [μ.IsNegInvariant] (A B : Set G) :
    μ.addEnergy (-B) (-A) = μ.addEnergy A B := by
  have hneg (S : Set G) :
      Multiplicative.toAdd ⁻¹' (-S) = (Multiplicative.toAdd ⁻¹' S)⁻¹ := by
    ext y
    simp
  rw [addEnergy_eq_mulEnergy_map, addEnergy_eq_mulEnergy_map, hneg, hneg, mulEnergy_inv_inv]

end MeasurableAdd

variable [MeasurableAdd₂ G] [MeasurableNeg G] [SFinite μ] [μ.IsAddLeftInvariant]

/-- The integral of the additive convolution of the indicators of `A` and `B` is
`μ.real A * μ.real B`, for `A` of finite measure. When `μ B = ∞` both sides are zero. -/
theorem integral_convolution_indicator (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAfin : μ A ≠ ∞) :
    ∫ x, convolution (A.indicator (1 : G → 𝕜)) (B.indicator 1) (ContinuousLinearMap.mul 𝕜 𝕜) μ x
      ∂μ = (μ.real A * μ.real B : 𝕜) := by
  simp_rw [convolution_indicator_eq_mconvolution]
  rw [← measureReal_map_ofAdd_preimage_toAdd μ A, ← measureReal_map_ofAdd_preimage_toAdd μ B,
    ← integral_mconvolution_indicator 𝕜 (measurable_toAdd hA) (measurable_toAdd hB)
      (by rwa [map_ofAdd_preimage_toAdd]),
    measurableEmbedding_ofAdd.integral_map]

/-- **The trivial upper bound on the additive energy** of two measurable sets of finite measure. -/
theorem addEnergy_le_measureReal_sq_mul_measureReal (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAfin : μ A ≠ ∞) (hBfin : μ B ≠ ∞) : μ.addEnergy A B ≤ μ.real A ^ 2 * μ.real B := by
  rw [← map_ofAdd_preimage_toAdd μ] at hAfin hBfin
  simpa only [addEnergy_eq_mulEnergy_map, measureReal_map_ofAdd_preimage_toAdd] using
    mulEnergy_le_measureReal_sq_mul_measureReal (measurable_toAdd hA) (measurable_toAdd hB)
      hAfin hBfin

/-- **The Cauchy–Schwarz lower bound on the additive energy**, with the outer measure of the
sumset. When `A` or `B` has infinite measure the left side is zero. -/
theorem le_addEnergy_mul_measure (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ENNReal.ofReal (μ.real A ^ 2 * μ.real B ^ 2) ≤
      ENNReal.ofReal (μ.addEnergy A B) * μ (A + B) := by
  simpa only [addEnergy_eq_mulEnergy_map, measureReal_map_ofAdd_preimage_toAdd,
    preimage_toAdd_mul, map_ofAdd_preimage_toAdd] using
    le_mulEnergy_mul_measure (μ := μ.map Multiplicative.ofAdd) (measurable_toAdd hA)
      (measurable_toAdd hB)

/-- **The Cauchy–Schwarz lower bound on the additive energy**, in `ℝ`, when the sumset has finite
outer measure. -/
theorem le_addEnergy_mul_measureReal (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hABfin : μ (A + B) ≠ ∞) :
    μ.real A ^ 2 * μ.real B ^ 2 ≤ μ.addEnergy A B * μ.real (A + B) := by
  rw [← map_ofAdd_preimage_toAdd μ, ← preimage_toAdd_mul] at hABfin
  simpa only [addEnergy_eq_mulEnergy_map, measureReal_map_ofAdd_preimage_toAdd,
    preimage_toAdd_mul] using
    le_mulEnergy_mul_measureReal (measurable_toAdd hA) (measurable_toAdd hB) hABfin

end AddCommGroup

end MeasureTheory
