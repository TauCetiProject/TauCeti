/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Kernel.Matrix
public import TauCeti.MeasureTheory.Function.Lp.Operator.SchurMultiplier.Basic

/-!
# Examples: Schur multipliers on `S₂`

These examples check the Schur multiplier `S_M(A) = T_{M · k_A}` of
`TauCeti.schurMultiplier`.

* **A `2 × 2` symbol.** On `Fin 2` with counting measure and `M = [[1, 2], [3, 4]]`, `S_M`
  multiplies the matrix entries entrywise: `⟪δ_i, S_M(A) δ_j⟫ = M(i, j) ⟪δ_i, A δ_j⟫`, so
  `S_M([[a, b], [c, d]]) = [[a, 2b], [3c, 4d]]`. Its norm on `S₂` is `‖M‖_∞ = 4`, attained at the
  matrix unit `E₁₁`: `S_M(E₁₁) = 4 E₁₁`.
* **The diagonal symbol.** When `μ` has no atoms, the indicator `1_{x = y}` of the diagonal is
  `0` almost everywhere, so its Schur multiplier is `0`: a pointwise definition on the diagonal
  would act on no Hilbert–Schmidt operator.
* **The zero measure.** For `μ = 0`, `S_M = 0` and `‖M‖_∞ = 0`.
-/

public section

noncomputable section

open MeasureTheory MeasureTheory.Lp
open scoped ENNReal InnerProductSpace

namespace TauCeti.Examples.SchurMultiplier

variable {𝕜 : Type*} [RCLike 𝕜]

/-! ### Counting measure on a finite index set -/

section Count

variable {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι]

/-- **Schur multipliers act entrywise on matrices.** For counting measure,
`⟪δ_i, S_M(A) δ_j⟫ = M(i, j) ⟪δ_i, A δ_j⟫`. -/
theorem inner_countHilbertBasis_schurMultiplier
    (M : Lp 𝕜 ∞ ((Measure.count : Measure ι).prod (Measure.count : Measure ι)))
    (A : SchattenClass 𝕜 2 (Lp 𝕜 2 (Measure.count : Measure ι))
      (Lp 𝕜 2 (Measure.count : Measure ι))) (i j : ι) :
    ⟪L2.countHilbertBasis 𝕜 ι i,
        (schurMultiplier M A).toContinuousLinearMap (L2.countHilbertBasis 𝕜 ι j)⟫_𝕜 =
      M (i, j) * ⟪L2.countHilbertBasis 𝕜 ι i,
        A.toContinuousLinearMap (L2.countHilbertBasis 𝕜 ι j)⟫_𝕜 := by
  rw [← SchattenClass.kernel_apply_eq_inner, ← SchattenClass.kernel_apply_eq_inner]
  exact ae_iff_of_countable.1 (SchattenClass.kernel_schurMultiplier_ae M A) (i, j) (by simp)

end Count

/-- The symbol `M = [[1, 2], [3, 4]]` on `Fin 2 × Fin 2`: `M(i, j) = 2 i + j + 1`. -/
def symbol : Fin 2 × Fin 2 → 𝕜 := fun z ↦ ((2 * (z.1 : ℕ) + (z.2 : ℕ) + 1 : ℕ) : 𝕜)

theorem enorm_natCast (n : ℕ) : ‖(n : 𝕜)‖ₑ = n := by
  rw [← ofReal_norm, RCLike.norm_natCast, ENNReal.ofReal_natCast]

theorem iSup_enorm_symbol : ⨆ z : Fin 2 × Fin 2, ‖symbol (𝕜 := 𝕜) z‖ₑ = 4 := by
  simp only [symbol, enorm_natCast]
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
theorem inner_countHilbertBasis_schurMultiplier_symbolLp
    (A : SchattenClass 𝕜 2 (Lp 𝕜 2 (Measure.count : Measure (Fin 2)))
      (Lp 𝕜 2 (Measure.count : Measure (Fin 2)))) (i j : Fin 2) :
    ⟪L2.countHilbertBasis 𝕜 (Fin 2) i,
        (schurMultiplier (symbolLp 𝕜) A).toContinuousLinearMap
          (L2.countHilbertBasis 𝕜 (Fin 2) j)⟫_𝕜 =
      ((2 * (i : ℕ) + (j : ℕ) + 1 : ℕ) : 𝕜) * ⟪L2.countHilbertBasis 𝕜 (Fin 2) i,
        A.toContinuousLinearMap (L2.countHilbertBasis 𝕜 (Fin 2) j)⟫_𝕜 := by
  rw [inner_countHilbertBasis_schurMultiplier, symbolLp_apply]
  rfl

/-- `‖M‖_∞ = 4` for `M = [[1, 2], [3, 4]]`. -/
theorem norm_symbolLp : ‖symbolLp 𝕜‖ = 4 := by
  rw [symbolLp, Lp.norm_toLp, eLpNorm_exponent_top,
    eLpNormEssSup_eq_iSup (fun z ↦ by simp), iSup_enorm_symbol]
  · simp
  · exact (measurable_of_countable _).aestronglyMeasurable

/-- **Check: the norm of `S_M` on `S₂` is `4`** for `M = [[1, 2], [3, 4]]`. -/
theorem norm_schurMultiplier_symbolLp : ‖schurMultiplier (symbolLp 𝕜)‖ = 4 := by
  rw [norm_schurMultiplier, norm_symbolLp]

/-- The matrix unit `E₁₁` on `Fin 2`, as the Hilbert–Schmidt operator of the kernel
`1_{(1, 1)}`. -/
def matrixUnitOneOne :
    SchattenClass 𝕜 2 (Lp 𝕜 2 (Measure.count : Measure (Fin 2)))
      (Lp 𝕜 2 (Measure.count : Measure (Fin 2))) :=
  kernelUnitary 𝕜 _ _
    (indicatorConstLp 2 (measurableSet_singleton ((1 : Fin 2), (1 : Fin 2))) (by simp) 1)

/-- **Check: the norm `4` is attained at `E₁₁`**: `S_M(E₁₁) = 4 E₁₁`. -/
theorem schurMultiplier_symbolLp_matrixUnitOneOne :
    schurMultiplier (symbolLp 𝕜) matrixUnitOneOne = (4 : 𝕜) • matrixUnitOneOne := by
  refine SchattenClass.kernel_injective (Lp.ext ?_)
  rw [SchattenClass.kernel_smul]
  refine ae_iff_of_countable.2 fun z _ ↦ ?_
  have h₁ := ae_iff_of_countable.1 (SchattenClass.kernel_schurMultiplier_ae (symbolLp 𝕜)
    (matrixUnitOneOne (𝕜 := 𝕜))) z (by simp)
  have h₂ := ae_iff_of_countable.1 (Lp.coeFn_smul (4 : 𝕜)
    (SchattenClass.kernel (matrixUnitOneOne (𝕜 := 𝕜)))) z (by simp)
  have h₃ := ae_iff_of_countable.1 (indicatorConstLp_coeFn (p := 2)
    (μ := (Measure.count : Measure (Fin 2)).prod (Measure.count : Measure (Fin 2)))
    (hs := measurableSet_singleton ((1 : Fin 2), (1 : Fin 2))) (hμs := by simp)
    (c := (1 : 𝕜))) z (by simp)
  simp only [matrixUnitOneOne, kernelUnitary_apply, SchattenClass.kernel_integralOperatorL2S2]
    at h₁ h₂ ⊢
  rw [h₁, h₂, symbolLp_apply, Pi.smul_apply, smul_eq_mul]
  simp only [h₃]
  by_cases hz : z = (1, 1)
  · subst hz
    simp [symbol]
  · simp [Set.indicator_of_notMem (show z ∉ ({(1, 1)} : Set (Fin 2 × Fin 2)) from hz)]

/-! ### The diagonal symbol -/

/-- **Check: the diagonal symbol gives the zero multiplier.** When `ν` vanishes on singletons,
the indicator of the diagonal is `0` in `L^∞(μ ⊗ ν)`, so its Schur multiplier is `0`. -/
theorem schurMultiplier_linftyIndicator_diagonal {α : Type*} [MeasurableSpace α]
    [MeasurableEq α] {μ ν : Measure α} [SigmaFinite μ] [SigmaFinite ν] [NullSingletonClass ν] :
    schurMultiplier (linftyIndicator (μ.prod ν) 𝕜 (Set.diagonal α) measurableSet_diagonal) =
      0 := by
  have h : linftyIndicator (μ.prod ν) 𝕜 (Set.diagonal α) measurableSet_diagonal = 0 := by
    refine Lp.ext ((coeFn_linftyIndicator _).trans ?_ |>.trans (Lp.coeFn_zero _ _ _).symm)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (Measure.prod_graph_eq_zero (μ := μ)
      (ν := ν) measurable_id)] with p hp
    simp [Set.indicator_of_notMem fun h : p ∈ Set.diagonal α ↦ hp h.symm]
  rw [h, schurMultiplier_zero]

/-! ### The zero measure -/

/-- **Check: the zero measure.** For `μ = 0`, `S_M = 0` and `‖M‖_∞ = 0`. -/
theorem schurMultiplier_zero_measure {α : Type*} [MeasurableSpace α]
    (M : Lp 𝕜 ∞ ((0 : Measure α).prod (0 : Measure α))) :
    schurMultiplier M = 0 ∧ ‖M‖ = 0 := by
  have h : M = 0 := Lp.ext (by simp [Measure.prod_zero, Filter.EventuallyEq])
  subst h
  simp

end TauCeti.Examples.SchurMultiplier
