/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Operator.SchurMultiplier.Norm
public import TauCeti.MeasureTheory.Function.Lp.Operator.Transpose.Schatten

/-!
# Schur multipliers and the transpose

Let `μ` and `ν` be σ-finite measures, with scalars `𝕜 = ℝ` or `ℂ`. For a symbol
`M ∈ L^∞(μ ⊗ ν)` let `Mᵗ ∈ L^∞(ν ⊗ μ)` be its transpose, `Mᵗ (y, x) = M (x, y)`, the exponent
`∞` case of `MeasureTheory.Lp.swapKernel`. The transpose `Aᵀ` of a Hilbert–Schmidt operator has
the flipped kernel, `k_{Aᵀ} (y, x) = k_A (x, y)` (`TauCeti.SchattenClass.kernel_l2Transposeₗᵢ`),
so transposing operators turns the Schur multiplier with symbol `M` into the one with symbol
`Mᵗ`:

`S_M(A)ᵀ = S_{Mᵗ}(Aᵀ)`

for `A ∈ S₂(L²(ν), L²(μ))` (`TauCeti.l2Transposeₗᵢ_schurMultiplierOperator`). Since the
transpose preserves every Schatten gauge (`TauCeti.schattenGauge_l2Transpose`), transposing the
symbol does not change the `S_p` norm of the multiplier:

`‖S_{Mᵗ}‖_p = ‖S_M‖_p` for `1 ≤ p ≤ ∞` (`TauCeti.schurMultiplierNorm_swapKernel`).

Unlike the adjoint identity `S_M(A)† = S_{M⋆}(A†)` (`TauCeti.adjoint_schurMultiplierOperator`),
this one involves no complex conjugation of the symbol.

## References

* V. Lafforgue and M. de la Salle, *Noncommutative Lp-spaces without the completely bounded
  approximation property*, Duke Math. J. **160** (2011), 71–116, for the transpose of a Schur
  multiplier (§1, lines 230–232 of the arXiv version) and the invariance of its norm (Lemma 1.9).
* J. M. Conde-Alonso, A. M. González-Pérez, J. Parcet and E. Tablate, *Schur multipliers in
  Schatten–von Neumann classes*, Ann. of Math. (2) **198** (2023), 1229–1260, for Schur
  multipliers on `S₂` and their transposes.
-/

public section

noncomputable section

open MeasureTheory MeasureTheory.Lp ContinuousLinearMap
open scoped ENNReal

namespace TauCeti

variable {α β 𝕜 : Type*} [RCLike 𝕜] {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  {μ : Measure α} {ν : Measure β}

/-- **The kernel form of the transpose**: the transpose of `M · K` is `Mᵗ · Kᵗ`. -/
@[simp]
theorem swapKernel_multiplicationOperator [SFinite μ] [SFinite ν] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (M : Lp 𝕜 ∞ (μ.prod ν)) (K : Lp 𝕜 p (μ.prod ν)) :
    swapKernel (multiplicationOperator M K) =
      multiplicationOperator (swapKernel M) (swapKernel K) := by
  rw [swapKernel_eq_compMeasurePreserving, swapKernel_eq_compMeasurePreserving,
    swapKernel_eq_compMeasurePreserving, compMeasurePreserving_multiplicationOperator_apply]

variable [SigmaFinite μ] [SigmaFinite ν]

/-- **The transpose of a Schur multiplier**: `S_M(A)ᵀ = S_{Mᵗ}(Aᵀ)`, where
`Mᵗ (y, x) = M (x, y)`. -/
@[simp]
theorem l2Transposeₗᵢ_schurMultiplierOperator (M : Lp 𝕜 ∞ (μ.prod ν))
    (A : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)) :
    SchattenClass.l2Transposeₗᵢ 2 μ ν (schurMultiplierOperator M A) =
      schurMultiplierOperator (swapKernel M) (SchattenClass.l2Transposeₗᵢ 2 μ ν A) :=
  SchattenClass.kernel_injective (by simp)

/-- Transposing the symbol does not increase the `S_p` norm of a Schur multiplier. -/
private theorem schurMultiplierNorm_swapKernel_le (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (M : Lp 𝕜 ∞ (μ.prod ν)) :
    schurMultiplierNorm p (swapKernel M) ≤ schurMultiplierNorm p M := by
  refine schurMultiplierNorm_le fun B hB ↦ ?_
  set A := SchattenClass.l2Transposeₗᵢ 2 ν μ B
  have hA : schattenGauge p A.toContinuousLinearMap ≤ 1 := by simpa [A] using hB
  have hAB : SchattenClass.l2Transposeₗᵢ 2 μ ν A = B := by simp [A]
  rw [← hAB, ← l2Transposeₗᵢ_schurMultiplierOperator,
    SchattenClass.toContinuousLinearMap_l2Transposeₗᵢ, schattenGauge_l2Transpose]
  calc schattenGauge p (schurMultiplierOperator M A).toContinuousLinearMap
      ≤ schurMultiplierNorm p M * schattenGauge p A.toContinuousLinearMap :=
        schattenGauge_schurMultiplierOperator_le M (hA.trans_lt ENNReal.one_lt_top).ne
    _ ≤ schurMultiplierNorm p M * 1 := by gcongr
    _ = schurMultiplierNorm p M := mul_one _

/-- **Transposing the symbol preserves the `S_p` norm**: `‖S_{Mᵗ}‖_p = ‖S_M‖_p`, where
`Mᵗ (y, x) = M (x, y)`, for `1 ≤ p ≤ ∞`. -/
@[simp]
theorem schurMultiplierNorm_swapKernel (p : ℝ≥0∞) [Fact (1 ≤ p)] (M : Lp 𝕜 ∞ (μ.prod ν)) :
    schurMultiplierNorm p (swapKernel M) = schurMultiplierNorm p M := by
  refine (schurMultiplierNorm_swapKernel_le p M).antisymm ?_
  simpa using schurMultiplierNorm_swapKernel_le p (swapKernel M)

end TauCeti
