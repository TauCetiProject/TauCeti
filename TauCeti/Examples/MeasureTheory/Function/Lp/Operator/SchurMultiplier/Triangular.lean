/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Operator.SchurMultiplier.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Order.Interval.Set.Basic

/-!
# Examples: the triangular truncation of the constant kernel on `[0, 1]`

On `[0, 1]` (Lebesgue measure restricted to `[0, 1]`) let `A = T_1` be the integral operator of
the constant kernel `1`, and let `M = 1_{x < y}` be the indicator of the strict upper triangle.
The Schur multiplier `S_M` truncates the kernel of `A` to the triangle:

* `k_{S_M(A)} = 1_{x < y}` almost everywhere
  (`kernel_schurMultiplierOperator_triangleSymbol_constKernelOperator_ae`);
* `S_M(A)` is the Volterra-type operator `g ↦ (x ↦ ∫_x^1 g)`
  (`coeFn_schurMultiplierOperator_triangleSymbol_constKernelOperator`);
* `‖S_M(A)‖₂² = ∫∫ 1_{x < y} = 1/2`
  (`norm_schurMultiplierOperator_triangleSymbol_constKernelOperator_sq`).
-/

public section

noncomputable section

open MeasureTheory MeasureTheory.Lp Set
open scoped ENNReal

namespace TauCeti.Examples.SchurMultiplier

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Lebesgue measure on `[0, 1]`. -/
abbrev unitIntervalMeasure : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

/-- The strict upper triangle `{(x, y) | x < y}`. -/
def strictUpperTriangle : Set (ℝ × ℝ) := {p | p.1 < p.2}

@[simp]
theorem mem_strictUpperTriangle {p : ℝ × ℝ} : p ∈ strictUpperTriangle ↔ p.1 < p.2 := Iff.rfl

theorem measurableSet_strictUpperTriangle : MeasurableSet strictUpperTriangle :=
  measurableSet_lt measurable_fst measurable_snd

/-- The slice of the strict upper triangle at `x` is `(x, ∞)`. -/
theorem preimage_mk_strictUpperTriangle (x : ℝ) : Prod.mk x ⁻¹' strictUpperTriangle = Ioi x := by
  ext
  simp

variable (𝕜) in
/-- The triangular-truncation symbol `M = 1_{x < y}` in `L^∞([0, 1]²)`. -/
def triangleSymbol : Lp 𝕜 ∞ (unitIntervalMeasure.prod unitIntervalMeasure) :=
  linftyIndicator _ 𝕜 strictUpperTriangle measurableSet_strictUpperTriangle

/-- The symbol `M` is almost everywhere the indicator `1_{x < y}`. -/
theorem coeFn_triangleSymbol :
    triangleSymbol 𝕜
      =ᵐ[unitIntervalMeasure.prod unitIntervalMeasure] strictUpperTriangle.indicator 1 :=
  coeFn_linftyIndicator measurableSet_strictUpperTriangle

variable (𝕜) in
/-- The constant kernel `1` in `L²([0, 1]²)`. -/
def constKernel : Lp 𝕜 2 (unitIntervalMeasure.prod unitIntervalMeasure) :=
  (memLp_const 1).toLp _

/-- The kernel `constKernel 𝕜` is almost everywhere the constant `1`. -/
theorem coeFn_constKernel : constKernel 𝕜 =ᵐ[unitIntervalMeasure.prod unitIntervalMeasure] 1 :=
  MemLp.coeFn_toLp _

variable (𝕜) in
/-- The integral operator `T_1` of the constant kernel on `[0, 1]`, as a Hilbert–Schmidt
operator. -/
def constKernelOperator :
    SchattenClass 𝕜 2 (Lp 𝕜 2 unitIntervalMeasure) (Lp 𝕜 2 unitIntervalMeasure) :=
  kernelUnitary 𝕜 _ _ (constKernel 𝕜)

/-- The kernel of `T_1` is the constant kernel `1`. -/
@[simp]
theorem kernel_constKernelOperator :
    SchattenClass.kernel (constKernelOperator 𝕜) = constKernel 𝕜 := by
  rw [constKernelOperator, ← kernelUnitary_symm_apply, LinearIsometryEquiv.symm_apply_apply]

/-- **The truncated kernel.** `k_{S_M(T_1)} = 1_{x < y}` almost everywhere. -/
theorem kernel_schurMultiplierOperator_triangleSymbol_constKernelOperator_ae :
    SchattenClass.kernel (schurMultiplierOperator (triangleSymbol 𝕜) (constKernelOperator 𝕜))
      =ᵐ[unitIntervalMeasure.prod unitIntervalMeasure] strictUpperTriangle.indicator 1 := by
  filter_upwards [SchattenClass.kernel_schurMultiplierOperator_ae (triangleSymbol 𝕜)
      (constKernelOperator 𝕜), coeFn_triangleSymbol (𝕜 := 𝕜), coeFn_constKernel (𝕜 := 𝕜)]
    with z hz hM h1
  rw [hz, hM, kernel_constKernelOperator, h1, Pi.one_apply, mul_one]

/-- **The truncation is a Volterra operator**: `S_M(T_1) g = (x ↦ ∫_x^1 g)` almost everywhere on
`[0, 1]`. -/
theorem coeFn_schurMultiplierOperator_triangleSymbol_constKernelOperator
    (g : Lp 𝕜 2 unitIntervalMeasure) :
    (schurMultiplierOperator (triangleSymbol 𝕜) (constKernelOperator 𝕜)).toContinuousLinearMap g
      =ᵐ[unitIntervalMeasure] fun x ↦ ∫ y in Ioc x 1, g y := by
  rw [← SchattenClass.integralOperatorL2_kernel
    (schurMultiplierOperator (triangleSymbol 𝕜) (constKernelOperator 𝕜))]
  filter_upwards [coeFn_integralOperatorL2 _ g,
    Measure.ae_ae_of_ae_prod
      (kernel_schurMultiplierOperator_triangleSymbol_constKernelOperator_ae (𝕜 := 𝕜)),
    ae_restrict_mem measurableSet_Icc] with x hx hk hx01
  rw [hx]
  calc ∫ y, SchattenClass.kernel (schurMultiplierOperator (triangleSymbol 𝕜)
          (constKernelOperator 𝕜)) (x, y) * g y ∂unitIntervalMeasure
      = ∫ y, (Ioi x).indicator (fun y ↦ g y) y ∂unitIntervalMeasure := by
        refine integral_congr_ae ?_
        filter_upwards [hk] with y hy
        rw [hy]
        by_cases hxy : x < y <;> simp [hxy]
    _ = ∫ y in Ioc x 1, g y := by
        rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
          Ioi_inter_Icc_of_le hx01.1]

/-- The strict upper triangle of `[0, 1]²` has area `1/2`. -/
theorem prod_apply_strictUpperTriangle :
    (unitIntervalMeasure.prod unitIntervalMeasure) strictUpperTriangle
      = ENNReal.ofReal (1 / 2) := by
  rw [Measure.prod_apply measurableSet_strictUpperTriangle]
  have hslice : ∀ x ∈ Icc (0 : ℝ) 1,
      unitIntervalMeasure (Prod.mk x ⁻¹' strictUpperTriangle) = ENNReal.ofReal (1 - x) := by
    intro x hx
    rw [Measure.restrict_apply
        (measurableSet_strictUpperTriangle.preimage measurable_prodMk_left),
      preimage_mk_strictUpperTriangle, Ioi_inter_Icc_of_le hx.1, Real.volume_Ioc]
  rw [setLIntegral_congr_fun measurableSet_Icc hslice,
    ← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_sub intervalIntegrable_const
        intervalIntegral.intervalIntegrable_id]
    norm_num
  · exact (continuous_const.sub continuous_id).integrableOn_Icc
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    simpa using hx.2

/-- **The Hilbert–Schmidt norm of the truncation**: `‖S_M(T_1)‖₂² = ∫∫ 1_{x < y} = 1/2`. -/
theorem norm_schurMultiplierOperator_triangleSymbol_constKernelOperator_sq :
    ‖schurMultiplierOperator (triangleSymbol 𝕜) (constKernelOperator 𝕜)‖ ^ 2 = 1 / 2 := by
  have hfin : (unitIntervalMeasure.prod unitIntervalMeasure) strictUpperTriangle ≠ ∞ := by
    rw [prod_apply_strictUpperTriangle]
    exact ENNReal.ofReal_ne_top
  have hk : SchattenClass.kernel (schurMultiplierOperator (triangleSymbol 𝕜)
      (constKernelOperator 𝕜))
        = indicatorConstLp 2 measurableSet_strictUpperTriangle.nullMeasurableSet hfin (1 : 𝕜) :=
    Lp.ext (kernel_schurMultiplierOperator_triangleSymbol_constKernelOperator_ae.trans
      (indicatorConstLp_coeFn).symm)
  rw [← SchattenClass.norm_kernel, hk, norm_indicatorConstLp (by norm_num) (by norm_num)]
  simp only [Measure.real, prod_apply_strictUpperTriangle, norm_one, one_mul,
    ENNReal.toReal_ofNat]
  rw [ENNReal.toReal_ofReal (by norm_num), ← Real.sqrt_eq_rpow, Real.sq_sqrt (by norm_num)]

end TauCeti.Examples.SchurMultiplier
