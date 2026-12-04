/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Operator.SchurMultiplier.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Examples: the triangular truncation of the constant kernel on `[0, 1]`

On `[0, 1]` (Lebesgue measure restricted to `[0, 1]`) let `A = T_1` be the integral operator of
the constant kernel `1`, and let `M = 1_{x < y}` be the indicator of the upper triangle. The Schur
multiplier `S_M` truncates the kernel of `A` to the triangle:

* `k_{S_M(A)} = 1_{x < y}` almost everywhere
  (`TauCeti.Examples.SchurMultiplier.kernel_schurMultiplierOperator_triangle_constKernel`);
* `S_M(A)` is the Volterra-type operator `g ↦ (x ↦ ∫_x^1 g)`
  (`TauCeti.Examples.SchurMultiplier.schurMultiplierOperator_triangle_constKernel_apply`);
* `‖S_M(A)‖₂² = ∫∫ 1_{x < y} = 1/2`
  (`TauCeti.Examples.SchurMultiplier.norm_schurMultiplierOperator_triangle_constKernel_sq`).
-/

public section

noncomputable section

open MeasureTheory MeasureTheory.Lp Set
open scoped ENNReal

namespace TauCeti.Examples.SchurMultiplier

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Lebesgue measure on `[0, 1]`. -/
abbrev unitIntervalMeasure : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

/-- The upper triangle `{(x, y) | x < y}`. -/
def upperTriangle : Set (ℝ × ℝ) := {p | p.1 < p.2}

theorem measurableSet_upperTriangle : MeasurableSet upperTriangle :=
  measurableSet_lt measurable_fst measurable_snd

variable (𝕜) in
/-- The triangular-truncation symbol `M = 1_{x < y}` in `L^∞([0, 1]²)`. -/
def triangleSymbol : Lp 𝕜 ∞ (unitIntervalMeasure.prod unitIntervalMeasure) :=
  linftyIndicator _ 𝕜 upperTriangle measurableSet_upperTriangle

variable (𝕜) in
/-- The constant kernel `1` in `L²([0, 1]²)`. -/
def constKernel : Lp 𝕜 2 (unitIntervalMeasure.prod unitIntervalMeasure) :=
  (memLp_const 1).toLp _

variable (𝕜) in
/-- The integral operator `T_1` of the constant kernel on `[0, 1]`, as a Hilbert–Schmidt
operator. -/
def constKernelOperator :
    SchattenClass 𝕜 2 (Lp 𝕜 2 unitIntervalMeasure) (Lp 𝕜 2 unitIntervalMeasure) :=
  kernelUnitary 𝕜 _ _ (constKernel 𝕜)

/-- **The truncated kernel.** `k_{S_M(T_1)} = 1_{x < y}` almost everywhere. -/
theorem kernel_schurMultiplierOperator_triangle_constKernel :
    SchattenClass.kernel (schurMultiplierOperator (triangleSymbol 𝕜) (constKernelOperator 𝕜))
      =ᵐ[unitIntervalMeasure.prod unitIntervalMeasure] upperTriangle.indicator 1 := by
  filter_upwards [SchattenClass.kernel_schurMultiplierOperator_ae (triangleSymbol 𝕜)
      (constKernelOperator 𝕜),
    coeFn_linftyIndicator (μ := unitIntervalMeasure.prod unitIntervalMeasure) (R := 𝕜)
      measurableSet_upperTriangle,
    MemLp.coeFn_toLp (memLp_const (1 : 𝕜) (μ := unitIntervalMeasure.prod unitIntervalMeasure)
      (p := 2))] with z hz hM h1
  rw [hz, triangleSymbol, hM, constKernelOperator, ← kernelUnitary_symm_apply,
    LinearIsometryEquiv.symm_apply_apply]
  change _ * (constKernel 𝕜) z = _
  rw [constKernel, h1, mul_one]

/-- **The truncation is a Volterra operator**: `S_M(T_1) g = (x ↦ ∫_x^1 g)` almost everywhere on
`[0, 1]`. -/
theorem schurMultiplierOperator_triangle_constKernel_apply (g : Lp 𝕜 2 unitIntervalMeasure) :
    (schurMultiplierOperator (triangleSymbol 𝕜) (constKernelOperator 𝕜)).toContinuousLinearMap g
      =ᵐ[unitIntervalMeasure] fun x ↦ ∫ y in Ioc x 1, g y := by
  rw [← SchattenClass.integralOperatorL2_kernel
    (schurMultiplierOperator (triangleSymbol 𝕜) (constKernelOperator 𝕜))]
  filter_upwards [coeFn_integralOperatorL2 _ g,
    Measure.ae_ae_of_ae_prod (kernel_schurMultiplierOperator_triangle_constKernel (𝕜 := 𝕜)),
    ae_restrict_mem measurableSet_Icc] with x hx hk hx01
  rw [hx]
  have hset : Ioi x ∩ Icc (0 : ℝ) 1 = Ioc x 1 := by
    ext y
    simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_Ioc]
    constructor
    · rintro ⟨hxy, -, hy1⟩
      exact ⟨hxy, hy1⟩
    · rintro ⟨hxy, hy1⟩
      exact ⟨hxy, hx01.1.trans hxy.le, hy1⟩
  calc ∫ y, SchattenClass.kernel (schurMultiplierOperator (triangleSymbol 𝕜)
          (constKernelOperator 𝕜)) (x, y) * g y ∂unitIntervalMeasure
      = ∫ y, (Ioi x).indicator (fun y ↦ g y) y ∂unitIntervalMeasure := by
        refine integral_congr_ae ?_
        filter_upwards [hk] with y hy
        rw [hy]
        by_cases hxy : x < y
        · simp [upperTriangle, hxy]
        · simp [upperTriangle, hxy]
    _ = ∫ y in Ioc x 1, g y := by
        rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
          hset]

/-- The upper triangle of `[0, 1]²` has area `1/2`. -/
theorem prod_upperTriangle :
    (unitIntervalMeasure.prod unitIntervalMeasure) upperTriangle = ENNReal.ofReal (1 / 2) := by
  rw [Measure.prod_apply measurableSet_upperTriangle]
  have hslice : ∀ x ∈ Icc (0 : ℝ) 1,
      unitIntervalMeasure (Prod.mk x ⁻¹' upperTriangle) = ENNReal.ofReal (1 - x) := by
    intro x hx
    have hset : Prod.mk x ⁻¹' upperTriangle ∩ Icc (0 : ℝ) 1 = Ioc x 1 := by
      ext y
      simp only [upperTriangle, mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_Icc, mem_Ioc]
      constructor
      · rintro ⟨hxy, -, hy1⟩
        exact ⟨hxy, hy1⟩
      · rintro ⟨hxy, hy1⟩
        exact ⟨hxy, hx.1.trans hxy.le, hy1⟩
    rw [Measure.restrict_apply (measurableSet_upperTriangle.preimage measurable_prodMk_left),
      hset, Real.volume_Ioc]
  rw [setLIntegral_congr_fun measurableSet_Icc hslice,
    ← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    rw [intervalIntegral.integral_sub (g := fun x : ℝ ↦ x) intervalIntegrable_const
      (continuous_id.intervalIntegrable (μ := volume) (0 : ℝ) 1),
      integral_id, intervalIntegral.integral_const]
    norm_num
  · exact (continuous_const.sub continuous_id).integrableOn_Icc
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    simp only [Pi.zero_apply, sub_nonneg]
    exact hx.2

/-- **The Hilbert–Schmidt norm of the truncation**: `‖S_M(T_1)‖₂² = ∫∫ 1_{x < y} = 1/2`. -/
theorem norm_schurMultiplierOperator_triangle_constKernel_sq :
    ‖schurMultiplierOperator (triangleSymbol 𝕜) (constKernelOperator 𝕜)‖ ^ 2 = 1 / 2 := by
  have hfin : (unitIntervalMeasure.prod unitIntervalMeasure) upperTriangle ≠ ∞ := by
    rw [prod_upperTriangle]
    exact ENNReal.ofReal_ne_top
  have hk : SchattenClass.kernel (schurMultiplierOperator (triangleSymbol 𝕜)
      (constKernelOperator 𝕜)) = indicatorConstLp 2 measurableSet_upperTriangle hfin (1 : 𝕜) :=
    Lp.ext (kernel_schurMultiplierOperator_triangle_constKernel.trans
      (indicatorConstLp_coeFn).symm)
  rw [← SchattenClass.norm_kernel, hk, norm_indicatorConstLp (by norm_num) (by norm_num)]
  rw [Measure.real, prod_upperTriangle, ENNReal.toReal_ofReal (by norm_num)]
  simp only [norm_one, one_mul, ENNReal.toReal_ofNat]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

end TauCeti.Examples.SchurMultiplier
