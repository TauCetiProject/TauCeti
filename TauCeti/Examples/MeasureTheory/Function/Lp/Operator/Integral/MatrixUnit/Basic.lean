/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.L2
import TauCeti.MeasureTheory.Function.Lp.Star

/-!
# Matrix unit kernels on a two-point space

On `Fin 2` with counting measure, the kernel `1_{(i, j)}` (`TauCeti.Examples.matrixUnitKernel`)
gives the matrix unit `E_{ij}`. The Check
`TauCeti.Examples.inner_countHilbertBasis_integralOperatorL2_matrixUnitKernel` tests the
convention of the matrix formula `k_A(i, j) = ⟪δ_i, A δ_j⟫`
(`TauCeti.inner_countHilbertBasis_integralOperatorL2`): the kernel `1_{(0, 1)}` has the single
nonzero matrix coefficient `⟪δ_0, T δ_1⟫ = 1`, so it gives `E₀₁`, with `E₀₁ δ_1 = δ_0`, not its
transpose.
-/

public section

noncomputable section

open MeasureTheory MeasureTheory.Lp
open scoped ENNReal InnerProductSpace

namespace TauCeti.Examples

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞}

variable (𝕜) in
/-- The matrix unit kernel `1_{(i, j)}` on `Fin 2 × Fin 2` with counting measure, in `Lᵖ` for any
exponent `p`: for `p = 2` the kernel of the matrix unit `E_{ij}`, for `p = ∞` a Schur multiplier
symbol. -/
def matrixUnitKernel (i j : Fin 2) :
    Lp 𝕜 p ((Measure.count : Measure (Fin 2)).prod (Measure.count : Measure (Fin 2))) :=
  indicatorConstLp p (nullMeasurableSet_singleton (i, j)) (by simp) 1

/-- The matrix unit kernel `1_{(i, j)}` is `1` at `(i, j)` and `0` elsewhere. -/
@[simp]
theorem matrixUnitKernel_apply (i j : Fin 2) (z : Fin 2 × Fin 2) :
    (matrixUnitKernel 𝕜 i j : Lp 𝕜 p _) z = if z = (i, j) then 1 else 0 := by
  rw [matrixUnitKernel, ae_iff_of_countable.1 indicatorConstLp_coeFn z (by simp)]
  by_cases h : z = (i, j) <;> simp [h]

/-- The kernel `c • 1_{(i, j)}` is `c` at `(i, j)` and `0` elsewhere. -/
@[simp]
theorem smul_matrixUnitKernel_apply (c : 𝕜) (i j : Fin 2) (z : Fin 2 × Fin 2) :
    (c • (matrixUnitKernel 𝕜 i j : Lp 𝕜 p _)) z = if z = (i, j) then c else 0 := by
  rw [ae_iff_of_countable.1 (Lp.coeFn_smul c (matrixUnitKernel 𝕜 i j : Lp 𝕜 p _)) z (by simp),
    Pi.smul_apply, matrixUnitKernel_apply]
  split_ifs <;> simp

/-- The kernel `1_{(i, j)}` is real: `star 1_{(i, j)} = 1_{(i, j)}`. -/
@[simp]
theorem star_matrixUnitKernel (i j : Fin 2) :
    star (matrixUnitKernel 𝕜 i j : Lp 𝕜 p _) = matrixUnitKernel 𝕜 i j := by
  rw [matrixUnitKernel, star_indicatorConstLp (measurableSet_singleton _), star_one]

/-- **Check: the matrix unit.** On `Fin 2` with counting measure, the kernel `1_{(0, 1)}` has the
matrix coefficients `⟪δ_i, T δ_j⟫ = 1` for `(i, j) = (0, 1)` and `0` otherwise: it gives the
matrix unit `E₀₁` (`E₀₁ δ_1 = δ_0`), while the transposed convention would give `E₁₀`. -/
theorem inner_countHilbertBasis_integralOperatorL2_matrixUnitKernel (i j : Fin 2) :
    ⟪L2.countHilbertBasis 𝕜 (Fin 2) i,
        integralOperatorL2 Measure.count Measure.count (matrixUnitKernel 𝕜 0 1)
          (L2.countHilbertBasis 𝕜 (Fin 2) j)⟫_𝕜 =
      if (i, j) = (0, 1) then 1 else 0 := by
  rw [inner_countHilbertBasis_integralOperatorL2, matrixUnitKernel_apply]

end TauCeti.Examples
