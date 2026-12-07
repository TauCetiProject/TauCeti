/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.MeasureTheory.Function.Lp.Operator.Integral.MatrixUnit.Basic
public import TauCeti.MeasureTheory.Function.Lp.Operator.SchurMultiplier.Basic

/-!
# Examples: Schur multipliers on `S₂`

These examples check the Schur multiplier `S_M(A) = T_{M · k_A}` of
`TauCeti.schurMultiplierOperator`.

* **A `2 × 2` symbol.** On `Fin 2` with counting measure and `M = [[1, 2], [3, 4]]`, `S_M`
  multiplies the matrix entries entrywise: `⟪δ_i, S_M(A) δ_j⟫ = M(i, j) ⟪δ_i, A δ_j⟫`, so
  `S_M([[a, b], [c, d]]) = [[a, 2b], [3c, 4d]]`. Its norm on `S₂` is `‖M‖_∞ = 4`, attained at the
  matrix unit `E₁₁`: `S_M(E₁₁) = 4 E₁₁`.
* **The diagonal symbol.** When `ν` vanishes on singletons, the indicator `1_{x = y}` of the
  diagonal is `0` almost everywhere, so its Schur multiplier is `0`: a pointwise definition on the
  diagonal would act on no Hilbert–Schmidt operator.
* **The zero measure.** For `μ = ν = 0`, `S_M = 0` and `‖M‖_∞ = 0`.
-/

public section

noncomputable section

open MeasureTheory MeasureTheory.Lp
open scoped ENNReal InnerProductSpace

namespace TauCeti.Examples.SchurMultiplier

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The symbol `M = [[1, 2], [3, 4]]` on `Fin 2 × Fin 2`: `M(i, j) = 2 i + j + 1`. -/
def symbol : Fin 2 × Fin 2 → 𝕜 := fun z ↦ ((2 * (z.1 : ℕ) + (z.2 : ℕ) + 1 : ℕ) : 𝕜)

theorem iSup_eNorm_symbol : ⨆ z : Fin 2 × Fin 2, ‖symbol (𝕜 := 𝕜) z‖ₑ = 4 := by
  simp only [symbol, ← ofReal_norm, RCLike.norm_natCast, ENNReal.ofReal_natCast]
  refine le_antisymm (iSup_le fun z ↦ ?_) (le_iSup_of_le (1, 1) ?_)
  · fin_cases z <;> norm_num
  · norm_num

theorem memLp_symbol :
    MemLp (symbol (𝕜 := 𝕜)) ∞
      ((Measure.count : Measure (Fin 2)).prod (Measure.count : Measure (Fin 2))) := by
  refine memLp_top_of_bound (measurable_of_countable _).aestronglyMeasurable 4
    (ae_of_all _ fun z ↦ ?_)
  fin_cases z <;> simp [symbol] <;> norm_num

variable (𝕜) in
/-- The class of `M = [[1, 2], [3, 4]]` in `L^∞`. -/
def symbolLp : Lp 𝕜 ∞ ((Measure.count : Measure (Fin 2)).prod (Measure.count : Measure (Fin 2))) :=
  memLp_symbol.toLp _

theorem symbolLp_apply (z : Fin 2 × Fin 2) : symbolLp 𝕜 z = symbol z :=
  ae_iff_of_countable.1 (MemLp.coeFn_toLp memLp_symbol) z (by simp)

/-- **Check: `S_M` on `M₂`.** For `M = [[1, 2], [3, 4]]`, `S_M([[a, b], [c, d]])` has entries
`a, 2b, 3c, 4d`. -/
theorem inner_countHilbertBasis_schurMultiplierOperator_symbolLp
    (A : SchattenClass 𝕜 2 (Lp 𝕜 2 (Measure.count : Measure (Fin 2)))
      (Lp 𝕜 2 (Measure.count : Measure (Fin 2)))) (i j : Fin 2) :
    ⟪L2.countHilbertBasis 𝕜 (Fin 2) i,
        (schurMultiplierOperator (symbolLp 𝕜) A).toContinuousLinearMap
          (L2.countHilbertBasis 𝕜 (Fin 2) j)⟫_𝕜 =
      ((2 * (i : ℕ) + (j : ℕ) + 1 : ℕ) : 𝕜) * ⟪L2.countHilbertBasis 𝕜 (Fin 2) i,
        A.toContinuousLinearMap (L2.countHilbertBasis 𝕜 (Fin 2) j)⟫_𝕜 := by
  rw [SchattenClass.inner_countHilbertBasis_schurMultiplierOperator, symbolLp_apply]
  rfl

/-- `‖M‖_∞ = 4` for `M = [[1, 2], [3, 4]]`. -/
theorem norm_symbolLp : ‖symbolLp 𝕜‖ = 4 := by
  rw [symbolLp, Lp.norm_toLp, eLpNorm_exponent_top,
    eLpNormEssSup_eq_iSup (fun z ↦ by simp), iSup_eNorm_symbol]
  · simp
  · exact (measurable_of_countable _).aestronglyMeasurable

/-- **Check: the norm of `S_M` on `S₂` is `4`** for `M = [[1, 2], [3, 4]]`. -/
theorem norm_schurMultiplierOperator_symbolLp : ‖schurMultiplierOperator (symbolLp 𝕜)‖ = 4 := by
  rw [norm_schurMultiplierOperator, norm_symbolLp]

variable (𝕜) in
/-- The matrix unit `E_{ab}` on `Fin 2`, as the Hilbert–Schmidt operator of the kernel
`1_{(a, b)}`. -/
def matrixUnit (a b : Fin 2) :
    SchattenClass 𝕜 2 (Lp 𝕜 2 (Measure.count : Measure (Fin 2)))
      (Lp 𝕜 2 (Measure.count : Measure (Fin 2))) :=
  kernelUnitary 𝕜 _ _ (matrixUnitKernel 𝕜 a b)

/-- The kernel of `E_{ab}` is the indicator `1_{(a, b)}`. -/
@[simp]
theorem kernel_matrixUnit (a b : Fin 2) :
    SchattenClass.kernel (matrixUnit 𝕜 a b) = matrixUnitKernel 𝕜 a b := by
  rw [matrixUnit, ← kernelUnitary_symm_apply, LinearIsometryEquiv.symm_apply_apply]

/-- **Check: the norm `4` is attained at `E₁₁`**: `S_M(E₁₁) = 4 E₁₁`. -/
theorem schurMultiplierOperator_symbolLp_matrixUnit :
    schurMultiplierOperator (symbolLp 𝕜) (matrixUnit 𝕜 1 1) = (4 : 𝕜) • matrixUnit 𝕜 1 1 := by
  refine SchattenClass.kernel_injective (Lp.ext ?_)
  rw [SchattenClass.kernel_smul]
  refine ae_iff_of_countable.2 fun z _ ↦ ?_
  rw [ae_iff_of_countable.1 (SchattenClass.kernel_schurMultiplierOperator_ae _ _) z (by simp),
    ae_iff_of_countable.1 (Lp.coeFn_smul _ _) z (by simp), Pi.smul_apply, smul_eq_mul]
  beta_reduce
  rw [kernel_matrixUnit, matrixUnitKernel_apply, symbolLp_apply]
  by_cases hz : z = (1, 1)
  · subst hz
    simp [symbol]
  · simp [hz]

/-! ### The diagonal symbol -/

/-- **Check: the diagonal symbol gives the zero multiplier.** When `ν` vanishes on singletons,
the indicator of the diagonal is `0` in `L^∞(μ ⊗ ν)`, so its Schur multiplier is `0`. -/
theorem schurMultiplierOperator_linftyIndicator_diagonal {α : Type*} [MeasurableSpace α]
    [MeasurableEq α] {μ ν : Measure α} [SigmaFinite μ] [SigmaFinite ν] [NullSingletonClass ν] :
    schurMultiplierOperator (linftyIndicator (μ.prod ν) 𝕜 (Set.diagonal α) measurableSet_diagonal) =
      0 := by
  have h : linftyIndicator (μ.prod ν) 𝕜 (Set.diagonal α) measurableSet_diagonal = 0 := by
    refine Lp.ext ((coeFn_linftyIndicator _).trans ?_ |>.trans (Lp.coeFn_zero _ _ _).symm)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (Measure.prod_graph_eq_zero (μ := μ)
      (ν := ν) measurable_id)] with p hp
    simp [Set.indicator_of_notMem fun h : p ∈ Set.diagonal α ↦ hp h.symm]
  rw [h, schurMultiplierOperator_zero]

/-! ### The zero measure -/

/-- **Check: the zero measure.** For `μ = ν = 0`, `S_M = 0` and `‖M‖_∞ = 0`. -/
theorem schurMultiplierOperator_zero_measure {α : Type*} [MeasurableSpace α]
    (M : Lp 𝕜 ∞ ((0 : Measure α).prod (0 : Measure α))) :
    schurMultiplierOperator M = 0 ∧ ‖M‖ = 0 := by
  have h : M = 0 := Lp.ext (by simp [Measure.prod_zero, Filter.EventuallyEq])
  subst h
  simp

end TauCeti.Examples.SchurMultiplier
