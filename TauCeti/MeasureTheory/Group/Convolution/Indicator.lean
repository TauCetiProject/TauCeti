/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.MeasureTheory.Group.Convolution.Comparison
public import TauCeti.MeasureTheory.Group.TypeTags
import Mathlib.MeasureTheory.Group.Prod

/-!
# Convolutions of indicators

For measurable sets `A` and `B` in a group with a measure `ν`, the convolution of their indicators
is `x ↦ ν.real (A ∩ x • B⁻¹)`, the measure of the set of `a ∈ A` with `a⁻¹ * x ∈ B`. It is supported
in `A * B`. If `μ` is a left-invariant measure, its integral against `μ` is `ν.real A * μ.real B`,
and for sets of finite measure it is integrable and square-integrable for `μ`. The kernel measure
`ν` and the outer measure `μ` need not agree.

On a commutative group written additively, the same holds for Mathlib's
`MeasureTheory.convolution`. The statements on convolutions are transported from
`Multiplicative G` by `MeasureTheory.convolution_indicator_eq_mconvolution`.

## Main results

* `MeasureTheory.mconvolution_indicator_apply`: `(1_A ⋆ₘ[ν] 1_B) x = ν.real (A ∩ x • B⁻¹)`.
* `MeasureTheory.support_mconvolution_indicator_subset`: the support of `1_A ⋆ₘ[ν] 1_B` is
  contained in `A * B`.
* `MeasureTheory.lintegral_measure_inter_smul_inv`: `∫⁻ x, ν (A ∩ x • B⁻¹) ∂μ = ν A * μ B`.
* `MeasureTheory.integral_mconvolution_indicator`: `∫ 1_A ⋆ₘ[ν] 1_B ∂μ = ν.real A * μ.real B`.
* `MeasureTheory.integrable_mconvolution_indicator`,
  `MeasureTheory.memLp_two_mconvolution_indicator`: integrability and square-integrability.

The additive counterparts are named with `convolution` in place of `mconvolution` and `vadd_neg` in
place of `smul_inv`.
-/

public section

open scoped Pointwise ENNReal

namespace MeasureTheory

open Measure TauCeti

/-! ### Multiplicative groups -/

section Group

variable {G : Type*} (𝕜 : Type*) {mG : MeasurableSpace G} [RCLike 𝕜] [Group G] {μ ν : Measure G}
  {A B : Set G}

omit mG in
/-- The indicator of `x • B⁻¹` at `y` is the indicator of `B` at `y⁻¹ * x`. -/
private theorem indicator_smul_inv_one {R : Type*} [Zero R] [One R] (B : Set G) (x y : G) :
    (x • B⁻¹).indicator (1 : G → R) y = B.indicator 1 (y⁻¹ * x) := by
  by_cases h : y⁻¹ * x ∈ B <;> simp [h, Set.mem_smul_set_iff_inv_smul_mem]

/-- The support of the convolution of the indicators of `A` and `B` is contained in `A * B`. -/
theorem support_mconvolution_indicator_subset :
    Function.support (A.indicator (1 : G → 𝕜) ⋆ₘ[ν] B.indicator 1) ⊆ A * B :=
  (support_mconvolution_subset _ _).trans
    (Set.mul_subset_mul Set.support_indicator_subset Set.support_indicator_subset)

section MeasurableMul

variable [MeasurableMul G] [MeasurableInv G]

/-- The convolution of the indicators of two measurable sets at `x` is the measure of
`A ∩ x • B⁻¹`, read in the scalar field. -/
@[simp]
theorem mconvolution_indicator_apply (hA : MeasurableSet A) (hB : MeasurableSet B) (x : G) :
    (A.indicator (1 : G → 𝕜) ⋆ₘ[ν] B.indicator 1) x = (ν.real (A ∩ x • B⁻¹) : 𝕜) := by
  have h : (fun y ↦ A.indicator (1 : G → 𝕜) y * B.indicator 1 (y⁻¹ * x)) =
      (A ∩ x • B⁻¹).indicator 1 := by
    ext y
    rw [Set.inter_indicator_one, Pi.mul_apply, indicator_smul_inv_one]
  rw [mconvolution_def, h, Pi.one_def,
    integral_indicator_const _ (hA.inter (hB.inv.const_smul x)),
    RCLike.real_smul_eq_coe_mul, mul_one]

end MeasurableMul

omit mG in
/-- The preimage of `A ×ˢ B` under the shear `(x, y) ↦ (y, y⁻¹ * x)` has the sections
`A ∩ x • B⁻¹`. -/
@[to_additive /-- The preimage of `A ×ˢ B` under the shear `(x, y) ↦ (y, -y + x)` has the sections
`A ∩ (x +ᵥ -B)`. -/]
private theorem prodMk_preimage_shear (A B : Set G) (x : G) :
    Prod.mk x ⁻¹' ((fun z : G × G ↦ (z.2, z.2⁻¹ * z.1)) ⁻¹' A ×ˢ B) = A ∩ x • B⁻¹ := by
  ext y
  simp [Set.mem_smul_set_iff_inv_smul_mem]

variable [MeasurableMul₂ G] [MeasurableInv G] [SFinite ν]

/-- The measure of `A ∩ x • B⁻¹` is a measurable function of `x`. -/
@[to_additive /-- The measure of `A ∩ (x +ᵥ -B)` is a measurable function of `x`. -/]
theorem measurable_measure_inter_smul_inv (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Measurable fun x : G ↦ ν (A ∩ x • B⁻¹) := by
  simp_rw [← prodMk_preimage_shear]
  exact measurable_measure_prodMk_left ((hA.prod hB).preimage (by fun_prop))

variable [SFinite μ] [μ.IsMulLeftInvariant]

/-- **The total mass of a convolution of indicators**, in `ℝ≥0∞`: the integral of
`x ↦ ν (A ∩ x • B⁻¹)` against a left-invariant measure `μ` is `ν A * μ B`, also when these are
infinite. -/
@[to_additive /-- **The total mass of a convolution of indicators**, in `ℝ≥0∞`: the integral of
`x ↦ ν (A ∩ (x +ᵥ -B))` against a left-invariant measure `μ` is `ν A * μ B`, also when these are
infinite. -/]
theorem lintegral_measure_inter_smul_inv (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫⁻ x, ν (A ∩ x • B⁻¹) ∂μ = ν A * μ B := by
  simp_rw [← prodMk_preimage_shear]
  rw [← prod_apply ((hA.prod hB).preimage (by fun_prop)),
    (measurePreserving_prod_inv_mul_swap μ ν).measure_preimage (hA.prod hB).nullMeasurableSet,
    prod_prod]

/-- The convolution of the indicators of two measurable sets of finite measure is integrable. -/
theorem integrable_mconvolution_indicator (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAfin : ν A ≠ ∞) (hBfin : μ B ≠ ∞) :
    Integrable (A.indicator (1 : G → 𝕜) ⋆ₘ[ν] B.indicator 1) μ :=
  ((integrableOn_const hAfin).integrable_indicator hA).mconvolution
    ((integrableOn_const hBfin).integrable_indicator hB)

/-- The convolution of the indicators of two measurable sets of finite measure is
square-integrable. -/
theorem memLp_two_mconvolution_indicator (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAfin : ν A ≠ ∞) (hBfin : μ B ≠ ∞) :
    MemLp (A.indicator (1 : G → 𝕜) ⋆ₘ[ν] B.indicator 1) 2 μ := by
  have h := integrable_mconvolution_indicator 𝕜 hA hB hAfin hBfin
  refine (memLp_two_iff_integrable_sq_norm h.1).2
    ((h.norm.const_mul (ν.real A)).mono' (h.1.norm.pow 2) (.of_forall fun x ↦ ?_))
  have hx : ν.real (A ∩ x • B⁻¹) ≤ ν.real A := measureReal_mono Set.inter_subset_left hAfin
  rw [mconvolution_indicator_apply 𝕜 hA hB, RCLike.norm_ofReal, abs_of_nonneg measureReal_nonneg,
    Real.norm_of_nonneg (by positivity), sq]
  gcongr

/-- The integral of the convolution of the indicators of `A` and `B` is `ν.real A * μ.real B`,
for `A` of finite measure. When `μ B = ∞` both sides are zero. -/
theorem integral_mconvolution_indicator (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAfin : ν A ≠ ∞) :
    ∫ x, (A.indicator (1 : G → 𝕜) ⋆ₘ[ν] B.indicator 1) x ∂μ = (ν.real A * μ.real B : 𝕜) := by
  simp_rw [mconvolution_indicator_apply 𝕜 hA hB]
  rw [integral_ofReal, ← RCLike.ofReal_mul]
  congr 1
  simp_rw [measureReal_def]
  rw [integral_toReal (measurable_measure_inter_smul_inv hA hB).aemeasurable
    (.of_forall fun x ↦ (measure_mono Set.inter_subset_left).trans_lt hAfin.lt_top),
    lintegral_measure_inter_smul_inv hA hB, ENNReal.toReal_mul]

end Group

/-! ### Additive commutative groups -/

section AddCommGroup

-- Use Mathlib's σ-algebra on `Multiplicative G`, the one of `mconvolution_map_ofAdd_apply`.
attribute [-instance] TauCeti.instMeasurableSpaceMultiplicative

variable {G : Type*} (𝕜 : Type*) {mG : MeasurableSpace G} [RCLike 𝕜] [AddCommGroup G]
  {μ ν : Measure G} {A B : Set G}

/-- The convolution of two indicators on `G` is the convolution of the indicators of the
corresponding subsets of `Multiplicative G`. -/
theorem convolution_indicator_eq_mconvolution (x : G) :
    convolution (A.indicator (1 : G → 𝕜)) (B.indicator 1) (ContinuousLinearMap.mul 𝕜 𝕜) ν x =
      ((Multiplicative.toAdd ⁻¹' A).indicator (1 : Multiplicative G → 𝕜)
        ⋆ₘ[ν.map Multiplicative.ofAdd] (Multiplicative.toAdd ⁻¹' B).indicator 1)
          (Multiplicative.ofAdd x) := by
  have h (S : Set G) : (Multiplicative.toAdd ⁻¹' S).indicator (1 : Multiplicative G → 𝕜) =
      S.indicator 1 ∘ Multiplicative.toAdd := by
    ext y
    by_cases hy : y.toAdd ∈ S <;> simp [hy]
  rw [h, h, mconvolution_map_ofAdd_apply]

/-- The support of the additive convolution of the indicators of `A` and `B` is contained in
`A + B`. -/
theorem support_convolution_indicator_subset :
    Function.support (convolution (A.indicator (1 : G → 𝕜)) (B.indicator 1)
      (ContinuousLinearMap.mul 𝕜 𝕜) ν) ⊆ A + B :=
  (support_convolution_subset _).trans
    (Set.add_subset_add Set.support_indicator_subset Set.support_indicator_subset)

/-- The additive convolution of the indicators of two measurable sets at `x` is the measure of
`A ∩ (x +ᵥ -B)`, read in the scalar field. -/
@[simp]
theorem convolution_indicator_apply [MeasurableAdd G] [MeasurableNeg G]
    (hA : MeasurableSet A) (hB : MeasurableSet B) (x : G) :
    convolution (A.indicator (1 : G → 𝕜)) (B.indicator 1) (ContinuousLinearMap.mul 𝕜 𝕜) ν x =
      (ν.real (A ∩ (x +ᵥ -B)) : 𝕜) := by
  have hset : Multiplicative.toAdd ⁻¹' (A ∩ (x +ᵥ -B)) =
      Multiplicative.toAdd ⁻¹' A ∩ Multiplicative.ofAdd x • (Multiplicative.toAdd ⁻¹' B)⁻¹ := by
    ext y
    simp [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_vadd_set_iff_neg_vadd_mem]
  rw [convolution_indicator_eq_mconvolution, mconvolution_indicator_apply 𝕜 (measurable_toAdd hA)
    (measurable_toAdd hB), ← hset,
    measureReal_map_ofAdd_preimage_toAdd]

variable [MeasurableAdd₂ G] [MeasurableNeg G] [SFinite ν] [SFinite μ] [μ.IsAddLeftInvariant]

/-- The additive convolution of the indicators of two measurable sets of finite measure is
integrable. -/
theorem integrable_convolution_indicator (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAfin : ν A ≠ ∞) (hBfin : μ B ≠ ∞) :
    Integrable (convolution (A.indicator (1 : G → 𝕜)) (B.indicator 1)
      (ContinuousLinearMap.mul 𝕜 𝕜) ν) μ := by
  rw [← map_ofAdd_preimage_toAdd] at hAfin hBfin
  have h := integrable_mconvolution_indicator 𝕜 (measurable_toAdd hA) (measurable_toAdd hB)
    hAfin hBfin
  rw [measurableEmbedding_ofAdd.integrable_map_iff] at h
  exact h.congr (.of_forall fun x ↦ (convolution_indicator_eq_mconvolution 𝕜 x).symm)

/-- The additive convolution of the indicators of two measurable sets of finite measure is
square-integrable. -/
theorem memLp_two_convolution_indicator (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAfin : ν A ≠ ∞) (hBfin : μ B ≠ ∞) :
    MemLp (convolution (A.indicator (1 : G → 𝕜)) (B.indicator 1)
      (ContinuousLinearMap.mul 𝕜 𝕜) ν) 2 μ := by
  rw [← map_ofAdd_preimage_toAdd] at hAfin hBfin
  have h := memLp_two_mconvolution_indicator 𝕜 (measurable_toAdd hA) (measurable_toAdd hB)
    hAfin hBfin
  rw [measurableEmbedding_ofAdd.memLp_map_measure_iff] at h
  exact h.ae_eq (.of_forall fun x ↦ (convolution_indicator_eq_mconvolution 𝕜 x).symm)

/-- The integral of the additive convolution of the indicators of `A` and `B` is
`ν.real A * μ.real B`, for `A` of finite measure. When `μ B = ∞` both sides are zero. -/
theorem integral_convolution_indicator (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAfin : ν A ≠ ∞) :
    ∫ x, convolution (A.indicator (1 : G → 𝕜)) (B.indicator 1) (ContinuousLinearMap.mul 𝕜 𝕜) ν x
      ∂μ = (ν.real A * μ.real B : 𝕜) := by
  simp_rw [convolution_indicator_eq_mconvolution]
  rw [← measureReal_map_ofAdd_preimage_toAdd ν A, ← measureReal_map_ofAdd_preimage_toAdd μ B,
    ← integral_mconvolution_indicator 𝕜 (measurable_toAdd hA) (measurable_toAdd hB)
      (by rwa [map_ofAdd_preimage_toAdd]),
    measurableEmbedding_ofAdd.integral_map]

end AddCommGroup

end MeasureTheory
