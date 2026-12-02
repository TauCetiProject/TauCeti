/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Count
public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.KernelUnitary

/-!
# Matrix coefficients of integral operators

For a kernel `K ∈ L²(μ ⊗ ν)` and measurable sets `s`, `t` of finite measure, the coefficient of
the integral operator `T_K` between the indicators of `t` and `s` is the integral of `K` over the
rectangle `s × t`: `⟪1_s, T_K 1_t⟫ = ∫_{s × t} K`. For counting measures this is the matrix
formula: the kernel of a Hilbert–Schmidt operator `A` between `L²` spaces of counting measures is
its matrix, `k_A(i, j) = ⟪δ_i, A δ_j⟫`.

On `Fin 2` with counting measure, the kernel `1_{(0, 1)}` has the single nonzero matrix
coefficient `⟪δ_0, T δ_1⟫ = 1`: it gives the matrix unit `E₀₁`, with `E₀₁ δ_1 = δ_0`, not its
transpose.

## Main declarations

* `TauCeti.prodMul_indicatorConstLp_star`: `1_s ⊗ conj 1_t = 1_{s × t}` in `L²(μ ⊗ ν)`.
* `TauCeti.inner_indicatorConstLp_integralOperatorL2`: `⟪1_s, T_K 1_t⟫ = ∫_{s × t} K`.
* `TauCeti.SchattenClass.inner_indicatorConstLp_apply`: `⟪1_s, A 1_t⟫ = ∫_{s × t} k_A` for a
  Hilbert–Schmidt operator `A`.
* `TauCeti.countDelta`: the indicator `δ_i` of a point in `L²` of counting measure.
* `TauCeti.inner_countDelta_integralOperatorL2`: `⟪δ_i, T_K δ_j⟫ = K(i, j)` for counting measures.
* `TauCeti.SchattenClass.kernel_apply_eq_inner`: the matrix formula `k_A(i, j) = ⟪δ_i, A δ_j⟫`.
* `TauCeti.inner_countDelta_integralOperatorL2_matrixUnit`: the Check with the matrix unit.
-/

public section

noncomputable section

open MeasureTheory MeasureTheory.Lp
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace TauCeti

variable {α β 𝕜 : Type*} [RCLike 𝕜] {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  {μ : Measure α} {ν : Measure β}

section Rectangle

variable [SFinite ν] {s : Set α} {t : Set β}

/-- The product of the indicators of `s` and `t`, with the second conjugated, is the indicator of
the rectangle `s × t` in `L²(μ ⊗ ν)`. -/
theorem prodMul_indicatorConstLp_star (hs : MeasurableSet s) (hμs : μ s ≠ ∞)
    (ht : MeasurableSet t) (hνt : ν t ≠ ∞) :
    prodMul (indicatorConstLp 2 hs hμs (1 : 𝕜)) (star (indicatorConstLp 2 ht hνt (1 : 𝕜))) =
      indicatorConstLp 2 (hs.prod ht)
        (by rw [Measure.prod_prod]; exact ENNReal.mul_ne_top hμs hνt) (1 : 𝕜) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_prodMul (indicatorConstLp 2 hs hμs (1 : 𝕜))
      (star (indicatorConstLp 2 ht hνt (1 : 𝕜))),
    Measure.quasiMeasurePreserving_fst.ae_eq_comp (indicatorConstLp_coeFn (p := 2) (hs := hs)
      (hμs := hμs) (c := (1 : 𝕜))),
    Measure.quasiMeasurePreserving_snd.ae_eq_comp
      (coeFn_star (indicatorConstLp 2 ht hνt (1 : 𝕜))),
    Measure.quasiMeasurePreserving_snd.ae_eq_comp (indicatorConstLp_coeFn (p := 2) (hs := ht)
      (hμs := hνt) (c := (1 : 𝕜))),
    indicatorConstLp_coeFn (p := 2) (hs := hs.prod ht) (c := (1 : 𝕜))
      (hμs := by rw [Measure.prod_prod]; exact ENNReal.mul_ne_top hμs hνt)] with
    z hz h₁ h₂ h₃ h₄
  simp only [Function.comp_apply, Pi.star_apply] at h₁ h₂ h₃
  rw [hz, h₁, h₂, h₃, h₄]
  by_cases hz₁ : z.1 ∈ s <;> by_cases hz₂ : z.2 ∈ t <;>
    simp [Set.indicator_of_mem, Set.indicator_of_notMem, Set.mem_prod, hz₁, hz₂]

/-- **Coefficients between indicators.** For `K ∈ L²(μ ⊗ ν)` and measurable sets `s`, `t` of
finite measure, `⟪1_s, T_K 1_t⟫ = ∫_{s × t} K`. -/
theorem inner_indicatorConstLp_integralOperatorL2 [SFinite μ] (K : Lp 𝕜 2 (μ.prod ν))
    (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (ht : MeasurableSet t) (hνt : ν t ≠ ∞) :
    ⟪indicatorConstLp 2 hs hμs (1 : 𝕜),
        integralOperatorL2 μ ν K (indicatorConstLp 2 ht hνt (1 : 𝕜))⟫_𝕜 =
      ∫ z in s ×ˢ t, K z ∂μ.prod ν := by
  rw [inner_integralOperatorL2, prodMul_indicatorConstLp_star, L2.inner_indicatorConstLp_one]

omit [SFinite ν] in
/-- **Coefficients of a Hilbert–Schmidt operator between indicators.** For `A ∈ S₂` and
measurable sets `s`, `t` of finite measure, `⟪1_s, A 1_t⟫ = ∫_{s × t} k_A`. -/
theorem SchattenClass.inner_indicatorConstLp_apply [SigmaFinite μ] [SigmaFinite ν]
    (A : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)) (hs : MeasurableSet s) (hμs : μ s ≠ ∞)
    (ht : MeasurableSet t) (hνt : ν t ≠ ∞) :
    ⟪indicatorConstLp 2 hs hμs (1 : 𝕜),
        A.toContinuousLinearMap (indicatorConstLp 2 ht hνt (1 : 𝕜))⟫_𝕜 =
      ∫ z in s ×ˢ t, kernel A z ∂μ.prod ν := by
  rw [← integralOperatorL2_kernel, inner_indicatorConstLp_integralOperatorL2]

end Rectangle

section Count

variable {ι κ : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι]
  [MeasurableSpace κ] [MeasurableSingletonClass κ] [Countable κ]

variable (𝕜) in
/-- The indicator `δ_i` of the point `i` in `L²` of counting measure. -/
def countDelta (i : ι) : Lp 𝕜 2 (Measure.count : Measure ι) :=
  indicatorConstLp 2 (measurableSet_singleton i) (by simp) 1

omit [Countable ι] in
/-- For counting measures, the product measure gives mass one to every point. -/
theorem measureReal_count_prod_count_singleton (z : ι × κ) :
    ((Measure.count : Measure ι).prod Measure.count).real {z} = 1 := by
  rw [← Prod.mk.eta (p := z), ← Set.singleton_prod_singleton, measureReal_def,
    Measure.prod_prod]
  simp

/-- **Matrix coefficients for counting measures.** For a kernel `K` in `L²` of the product of
counting measures, `⟪δ_i, T_K δ_j⟫ = K(i, j)`. -/
theorem inner_countDelta_integralOperatorL2
    (K : Lp 𝕜 2 ((Measure.count : Measure ι).prod (Measure.count : Measure κ))) (i : ι) (j : κ) :
    ⟪countDelta 𝕜 i, integralOperatorL2 Measure.count Measure.count K (countDelta 𝕜 j)⟫_𝕜 =
      K (i, j) := by
  rw [countDelta, countDelta, inner_indicatorConstLp_integralOperatorL2,
    Set.singleton_prod_singleton, integral_singleton, measureReal_count_prod_count_singleton,
    one_smul]

/-- **The kernel of a Hilbert–Schmidt operator between counting measures is its matrix.**
`k_A(i, j) = ⟪δ_i, A δ_j⟫`. -/
theorem SchattenClass.kernel_apply_eq_inner
    (A : SchattenClass 𝕜 2 (Lp 𝕜 2 (Measure.count : Measure κ))
      (Lp 𝕜 2 (Measure.count : Measure ι))) (i : ι) (j : κ) :
    kernel A (i, j) = ⟪countDelta 𝕜 i, A.toContinuousLinearMap (countDelta 𝕜 j)⟫_𝕜 := by
  rw [← integralOperatorL2_kernel, inner_countDelta_integralOperatorL2]

end Count

variable (𝕜) in
/-- The kernel `1_{(0, 1)}` on `Fin 2 × Fin 2` with counting measure. -/
def matrixUnitKernel :
    Lp 𝕜 2 ((Measure.count : Measure (Fin 2)).prod (Measure.count : Measure (Fin 2))) :=
  indicatorConstLp 2 (measurableSet_singleton ((0 : Fin 2), (1 : Fin 2))) (by simp) 1

/-- **Check: the matrix unit.** On `Fin 2` with counting measure, the kernel `1_{(0, 1)}` has the
matrix coefficients `⟪δ_i, T δ_j⟫ = 1` for `(i, j) = (0, 1)` and `0` otherwise: it gives the
matrix unit `E₀₁` (`E₀₁ δ_1 = δ_0`), while the transposed convention would give `E₁₀`. -/
theorem inner_countDelta_integralOperatorL2_matrixUnit (i j : Fin 2) :
    ⟪countDelta 𝕜 i,
        integralOperatorL2 Measure.count Measure.count (matrixUnitKernel 𝕜)
          (countDelta 𝕜 j)⟫_𝕜 =
      if (i, j) = (0, 1) then 1 else 0 := by
  rw [countDelta, countDelta, inner_indicatorConstLp_integralOperatorL2,
    Set.singleton_prod_singleton, matrixUnitKernel,
    integral_congr_ae (ae_restrict_of_ae indicatorConstLp_coeFn), integral_singleton,
    measureReal_count_prod_count_singleton, one_smul]
  by_cases h : (i, j) = (0, 1) <;> simp [h]

end TauCeti
