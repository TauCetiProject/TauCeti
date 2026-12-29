/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.MeasureTheory.Function.Lp.Operator.SchurMultiplier.Basic
public import TauCeti.Examples.MeasureTheory.Function.Lp.Operator.SchurMultiplier.Finite
public import TauCeti.MeasureTheory.Function.Lp.Indicator
public import TauCeti.MeasureTheory.Function.Lp.Operator.SchurMultiplier.CompletelyBounded
import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Duality
import TauCeti.MeasureTheory.Function.Lp.Linfty.Algebra
import TauCeti.MeasureTheory.Function.Lp.Operator.SchurMultiplier.Pairing

/-!
# Examples: lower semicontinuity and trace duality of Schur multiplier norms

**Lower semicontinuity can be strict.** On `ℕ` with counting measure let `M_k = 1_{(k, k)}`, the
symbol of the compression `A ↦ A_{kk} E_{kk}`. Every `M_k` has `‖S_{M_k}‖_p = 1` for every `p`
(`TauCeti.Examples.SchurMultiplierPairing.schurMultiplierNorm_diagonalSymbol`), the symbols are
bounded by `1` and they tend to `0` everywhere
(`TauCeti.Examples.SchurMultiplierPairing.ae_tendsto_diagonalSymbol`). So the bound
`‖S_0‖_p ≤ liminf ‖S_{M_k}‖_p` of `TauCeti.schurMultiplierNorm_le_liminf` is here `0 < 1`
(`TauCeti.Examples.SchurMultiplierPairing.schurMultiplierNorm_zero_lt_liminf`).

**The dual of `S_M` is `S_{Mᵗ}`, not `S_M`.** On `{0, 1}` let `M = 1_{(0, 1)}`. Then
`Tr (S_M(A) B) = A₀₁ B₁₀ = Tr (A S_{Mᵗ}(B))`, while `Tr (A S_M(B)) = A₁₀ B₀₁`
(`TauCeti.Examples.SchurMultiplierPairing.trace_schurMultiplierOperator_matrixUnitKernel_comp`,
`TauCeti.Examples.SchurMultiplierPairing.trace_comp_schurMultiplierOperator_matrixUnitKernel`).

**Conjugate exponents.** The triangular truncation of `2 × 2` matrices has the same norm `2 / √3` at
`p = 1` as at `p = ∞`
(`TauCeti.Examples.SchurMultiplierPairing.schurMultiplierNorm_one_triangle`).
-/

public section

noncomputable section

open Filter MeasureTheory MeasureTheory.Lp
open scoped ENNReal Topology

namespace TauCeti.Examples.SchurMultiplierPairing

variable (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- The symbol `1_{(k, k)}` on `ℕ × ℕ`. -/
def diagonalSymbol (k : ℕ) :
    Lp 𝕜 ∞ ((Measure.count : Measure ℕ).prod (Measure.count : Measure ℕ)) :=
  linftyIndicator _ 𝕜 {(k, k)} (measurableSet_singleton _)

/-- The symbol `1_{(k, k)}` is `1` at `(k, k)` and `0` elsewhere. -/
theorem coeFn_diagonalSymbol (k : ℕ) (z : ℕ × ℕ) :
    diagonalSymbol 𝕜 k z = if z = (k, k) then 1 else 0 := by
  rw [diagonalSymbol, ae_iff_of_countable.1 (coeFn_linftyIndicator _) z
    (by rcases z with ⟨a, b⟩; simp [← Set.singleton_prod_singleton])]
  simp [Set.indicator_apply]

/-- `1_{(k, k)} (x, y) = 1_{k} (x) 1_{k} (y)`. -/
private theorem diagonalSymbol_eq_prodMul (k : ℕ) : diagonalSymbol 𝕜 k =
    prodMul (linftyIndicator Measure.count 𝕜 {k} (measurableSet_singleton k))
      (linftyIndicator Measure.count 𝕜 {k} (measurableSet_singleton k)) := by
  have h : ∀ᵐ n ∂(Measure.count : Measure ℕ),
      linftyIndicator Measure.count 𝕜 {k} (measurableSet_singleton k) n =
        if n = k then 1 else 0 := by
    filter_upwards [coeFn_linftyIndicator (μ := Measure.count) (R := 𝕜)
      (measurableSet_singleton k)] with n hn
    rw [hn]
    simp [Set.indicator_apply]
  refine Lp.ext ?_
  filter_upwards [coeFn_prodMul (linftyIndicator Measure.count 𝕜 {k} (measurableSet_singleton k))
    (linftyIndicator Measure.count 𝕜 {k} (measurableSet_singleton k)),
    Measure.quasiMeasurePreserving_fst.ae h, Measure.quasiMeasurePreserving_snd.ae h]
    with z hz h₁ h₂
  rw [hz, h₁, h₂, coeFn_diagonalSymbol]
  by_cases hk : z.1 = k <;> simp [Prod.ext_iff, hk]

theorem isIdempotentElem_diagonalSymbol (k : ℕ) : IsIdempotentElem (diagonalSymbol 𝕜 k) :=
  isIdempotentElem_linftyIndicator _

theorem diagonalSymbol_ne_zero (k : ℕ) : diagonalSymbol 𝕜 k ≠ 0 := by
  rw [diagonalSymbol, Ne, linftyIndicator_eq_zero_iff, ← Set.singleton_prod_singleton]
  simp

/-- The symbols `1_{(k, k)}` are bounded by `1` in `L^∞`. -/
theorem norm_diagonalSymbol_le (k : ℕ) : ‖diagonalSymbol 𝕜 k‖ ≤ 1 :=
  (norm_linftyIndicator_le _).trans_eq norm_one

/-- **Check: `‖S_{M_k}‖_p = 1`** for the symbol `M_k = 1_{(k, k)}` and every `p`. -/
theorem schurMultiplierNorm_diagonalSymbol (k : ℕ) :
    schurMultiplierNorm p (diagonalSymbol 𝕜 k) = 1 := by
  refine le_antisymm ?_
    (one_le_schurMultiplierNorm_of_isIdempotentElem (isIdempotentElem_diagonalSymbol 𝕜 k)
      (diagonalSymbol_ne_zero 𝕜 k))
  have h : ‖linftyIndicator Measure.count 𝕜 {k} (measurableSet_singleton k)‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ENNReal.ofReal_le_one]
    exact (norm_linftyIndicator_le _).trans_eq norm_one
  rw [diagonalSymbol_eq_prodMul]
  exact (schurMultiplierNorm_prodMul_le _ _).trans (mul_le_one h h)

/-- The symbols `1_{(k, k)}` tend to `0`. -/
theorem ae_tendsto_diagonalSymbol :
    ∀ᵐ z ∂(Measure.count : Measure ℕ).prod (Measure.count : Measure ℕ),
      Tendsto (fun k ↦ diagonalSymbol 𝕜 k z) atTop
        (𝓝 ((0 : Lp 𝕜 ∞ ((Measure.count : Measure ℕ).prod (Measure.count : Measure ℕ))) z)) := by
  filter_upwards [Lp.coeFn_zero 𝕜 ∞ ((Measure.count : Measure ℕ).prod
    (Measure.count : Measure ℕ))] with z hz
  rw [hz]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop z.1] with k hk
  rw [coeFn_diagonalSymbol, ite_eq_right fun h ↦ hk.ne (congrArg Prod.fst h), Pi.zero_apply]

/-- The bound of `TauCeti.schurMultiplierNorm_le_liminf` for the symbols `1_{(k, k)}`. -/
example : schurMultiplierNorm p
      (0 : Lp 𝕜 ∞ ((Measure.count : Measure ℕ).prod (Measure.count : Measure ℕ))) ≤
    liminf (fun k ↦ schurMultiplierNorm p (diagonalSymbol 𝕜 k)) atTop :=
  schurMultiplierNorm_le_liminf p (.of_forall (norm_diagonalSymbol_le 𝕜))
    (ae_tendsto_diagonalSymbol 𝕜)

/-- **Check: lower semicontinuity can be strict.** The symbols `1_{(k, k)}` tend to `0`, and
`‖S_0‖_p = 0 < 1 = liminf ‖S_{1_{(k, k)}}‖_p`. -/
theorem schurMultiplierNorm_zero_lt_liminf :
    schurMultiplierNorm p
        (0 : Lp 𝕜 ∞ ((Measure.count : Measure ℕ).prod (Measure.count : Measure ℕ))) <
      liminf (fun k ↦ schurMultiplierNorm p (diagonalSymbol 𝕜 k)) atTop := by
  simp [schurMultiplierNorm_diagonalSymbol]

/-- **Check: the triangular truncation at `p = 1`** has the norm `2 / √3` which it has at
`p = ∞`. -/
theorem schurMultiplierNorm_one_triangle :
    schurMultiplierNorm 1 (Matrix.schurSymbol (FiniteSchurMultiplier.triangle 𝕜)) =
      ENNReal.ofReal (2 / √3) := by
  rw [schurMultiplierNorm_eq_of_holderConjugate 1 ∞,
    FiniteSchurMultiplier.schurMultiplierNorm_top_triangle]

/-! ### The dual of a Schur multiplier has the transposed symbol -/

section Transpose

variable {𝕜} (A B : SchattenClass 𝕜 2 (Lp 𝕜 2 (Measure.count : Measure (Fin 2)))
  (Lp 𝕜 2 (Measure.count : Measure (Fin 2))))

/-- **Check: the pairing for `M = 1_{(0, 1)}`** is `Tr (S_M(A) B) = A₀₁ B₁₀`. -/
theorem trace_schurMultiplierOperator_matrixUnitKernel_comp :
    ((schurMultiplierOperator (matrixUnitKernel 𝕜 0 1) A).toContinuousLinearMap ∘L
        B.toContinuousLinearMap).trace = A.kernel (0, 1) * B.kernel (1, 0) := by
  rw [trace_schurMultiplierOperator_comp, integral_fintype .of_finite]
  simp [Measure.count_prod_count_real_singleton]

/-- **Check: `Tr (A S_{Mᵗ}(B)) = A₀₁ B₁₀`** for `M = 1_{(0, 1)}`, which is `Tr (S_M(A) B)`. -/
theorem trace_comp_schurMultiplierOperator_swapKernel_matrixUnitKernel :
    (A.toContinuousLinearMap ∘L (schurMultiplierOperator (swapKernel (matrixUnitKernel 𝕜 0 1))
        B).toContinuousLinearMap).trace = A.kernel (0, 1) * B.kernel (1, 0) := by
  rw [← trace_schurMultiplierOperator_comp_eq, trace_schurMultiplierOperator_matrixUnitKernel_comp]

/-- **Check: `Tr (A S_M(B)) = A₁₀ B₀₁`** for `M = 1_{(0, 1)}`. -/
theorem trace_comp_schurMultiplierOperator_matrixUnitKernel :
    (A.toContinuousLinearMap ∘L
        (schurMultiplierOperator (matrixUnitKernel 𝕜 0 1) B).toContinuousLinearMap).trace =
      A.kernel (1, 0) * B.kernel (0, 1) := by
  rw [SchattenClass.trace_comp_comm, trace_schurMultiplierOperator_matrixUnitKernel_comp, mul_comm]

variable (𝕜) in
/-- **Check: `S_M` is not its own dual** for `M = 1_{(0, 1)}`: `Tr (S_M(E₀₁) E₁₀) = 1`, while
`Tr (E₀₁ S_M(E₁₀)) = 0`. -/
theorem trace_schurMultiplierOperator_matrixUnit_comp_ne :
    ((schurMultiplierOperator (matrixUnitKernel 𝕜 0 1)
          (SchurMultiplier.matrixUnit 𝕜 0 1)).toContinuousLinearMap ∘L
        (SchurMultiplier.matrixUnit 𝕜 1 0).toContinuousLinearMap).trace ≠
      ((SchurMultiplier.matrixUnit 𝕜 0 1).toContinuousLinearMap ∘L
        (schurMultiplierOperator (matrixUnitKernel 𝕜 0 1)
          (SchurMultiplier.matrixUnit 𝕜 1 0)).toContinuousLinearMap).trace := by
  rw [trace_schurMultiplierOperator_matrixUnitKernel_comp,
    trace_comp_schurMultiplierOperator_matrixUnitKernel]
  simp

end Transpose

end TauCeti.Examples.SchurMultiplierPairing
