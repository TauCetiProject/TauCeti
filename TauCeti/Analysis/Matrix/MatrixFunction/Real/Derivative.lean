/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.MatrixFunction.Real.Spectrum
import Mathlib.Analysis.Normed.Operator.Mul
import TauCeti.LinearAlgebra.Matrix.Block.Spectrum

/-!
# The derivative of a matrix function on the real-spectrum locus

Let `f : ℝ → ℂ` be of class `C^(2N - 1)` on an open set `D`. On matrices of order `N`
with spectrum in `D`, its primary matrix function has a complex-linear derivative relative
to this set. This holds for defective matrices as well as diagonalizable ones.

For two matrices `X, A` use the Hermite coefficients on the combined list of characteristic
roots. This list is independent of the upper-right block `E` of `[X E; 0 A]`. The upper-right
block of the resulting matrix function thus depends linearly on `E`, continuously on `X`,
and gives the exact difference of the two matrix functions at `E = X - A`.
Taking `X = A` gives the derivative.

## References

* N. J. Higham, *Functions of Matrices: Theory and Computation*, SIAM, 2008,
  Theorems 3.6 and 3.8.
-/

public section

open Matrix Finset Filter Topology
open scoped Matrix.Norms.L2Operator

namespace TauCeti

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

private def powSlope (A X : Matrix n n ℂ) : ℕ → Matrix n n ℂ →L[ℂ] Matrix n n ℂ
  | 0 => 0
  | k + 1 => ContinuousLinearMap.mul ℂ _ (X ^ k) +
      ((ContinuousLinearMap.mul ℂ _).flip A).comp (powSlope A X k)

private theorem powSlope_succ (A X E : Matrix n n ℂ) (k : ℕ) :
    powSlope A X (k + 1) E = X ^ k * E + powSlope A X k E * A := by
  simp [powSlope, ContinuousLinearMap.mul_apply']

private theorem continuous_powSlope (A : Matrix n n ℂ) (k : ℕ) :
    Continuous fun X => powSlope A X k := by
  induction k with
  | zero => simp only [powSlope]; exact continuous_const
  | succ k ih =>
    simp only [powSlope]
    exact ((ContinuousLinearMap.mul ℂ _).continuous.comp (continuous_id.pow k)).add
      (continuous_const.clm_comp ih)

private theorem powSlope_sub (A X : Matrix n n ℂ) (k : ℕ) :
    powSlope A X k (X - A) = X ^ k - A ^ k := by
  induction k with
  | zero => simp [powSlope]
  | succ k ih =>
    rw [powSlope_succ, ih, Matrix.mul_sub, Matrix.sub_mul, sub_add_sub_cancel, pow_succ,
      pow_succ]

private theorem fromBlocks_pow_slope (A X E : Matrix n n ℂ) (k : ℕ) :
    fromBlocks X E 0 A ^ k = fromBlocks (X ^ k) (powSlope A X k E) 0 (A ^ k) := by
  induction k with
  | zero => simp [powSlope, fromBlocks_one]
  | succ k ih =>
    rw [pow_succ, ih, fromBlocks_multiply, powSlope_succ, pow_succ, pow_succ]
    simp

/-- The two-point divided difference of the matrix function as a linear map. The coefficients
use the characteristic roots of both matrices, counted with multiplicity. -/
def realMatrixSlope (f : ℝ → ℂ) (A X : Matrix n n ℂ) : Matrix n n ℂ →L[ℂ] Matrix n n ℂ :=
  ∑ i : Fin (Fintype.card (n ⊕ n)),
    realMatrixCoeffs f (fromBlocks X 0 0 A) i • powSlope A X i.val

variable {D : Set ℝ} {f : ℝ → ℂ} {A X : Matrix n n ℂ}

omit [DecidableEq n] in
private theorem combined_order (hf : ContDiffOn ℝ (2 * Fintype.card n - 1 : ℕ) f D) :
    ContDiffOn ℝ (Fintype.card (n ⊕ n) - 1 : ℕ) f D := by
  rwa [Fintype.card_sum, ← two_mul]

private theorem combined_spectrum (hA : spectrum ℂ A ⊆ Complex.ofReal '' D)
    (hX : spectrum ℂ X ⊆ Complex.ofReal '' D) (E : Matrix n n ℂ) :
    spectrum ℂ (fromBlocks X E 0 A) ⊆ Complex.ofReal '' D := by
  rw [spectrum_fromBlocks_zero₂₁]
  exact Set.union_subset hX hA

/-- Keeping one argument fixed, the slope is continuous on the real-spectrum locus,
including at coincident arguments. -/
theorem continuousOn_realMatrixSlope (hD : IsOpen D)
    (hf : ContDiffOn ℝ (2 * Fintype.card n - 1 : ℕ) f D)
    (hA : spectrum ℂ A ⊆ Complex.ofReal '' D) :
    ContinuousOn (realMatrixSlope f A) {X | spectrum ℂ X ⊆ Complex.ofReal '' D} := by
  have hc : ContinuousOn (fun X => realMatrixCoeffs f (fromBlocks X 0 0 A))
      {X | spectrum ℂ X ⊆ Complex.ofReal '' D} :=
    (continuousOn_realMatrixCoeffs hD (combined_order hf)).comp
      (continuous_id.matrix_fromBlocks continuous_const continuous_const
        continuous_const).continuousOn (fun _ hX => combined_spectrum hA hX _)
  exact continuousOn_finsetSum _ fun i _ =>
    (continuousOn_pi.mp hc i).smul (continuous_powSlope A _).continuousOn

private theorem realMatrixFunction_blocks (hD : IsOpen D)
    (hf : ContDiffOn ℝ (2 * Fintype.card n - 1 : ℕ) f D)
    (hA : spectrum ℂ A ⊆ Complex.ofReal '' D) (hX : spectrum ℂ X ⊆ Complex.ofReal '' D)
    (E : Matrix n n ℂ) :
    let c := realMatrixCoeffs f (fromBlocks X 0 0 A)
    realMatrixFunction f (fromBlocks X E 0 A) =
      fromBlocks (∑ i, c i • X ^ i.val) (realMatrixSlope f A X E) 0 (∑ i, c i • A ^ i.val) := by
  have hc := realMatrixCoeffs_eq_of_charpoly_eq f
    (show (fromBlocks X E 0 A).charpoly = (fromBlocks X 0 0 A).charpoly by simp)
  dsimp only
  rw [realMatrixFunction_eq_sum hD (combined_order hf) (combined_spectrum hA hX E), hc]
  ext (i | i) (j | j) <;>
    simp [realMatrixSlope, Matrix.sum_apply, fromBlocks_pow_slope]

/-- **Block formula and exact difference.** The upper-right block depends linearly
on the off-diagonal entry. At `X - A` it gives exactly the increment of the function. -/
theorem realMatrixSlope_spec (hD : IsOpen D)
    (hf : ContDiffOn ℝ (2 * Fintype.card n - 1 : ℕ) f D)
    (hA : spectrum ℂ A ⊆ Complex.ofReal '' D) (hX : spectrum ℂ X ⊆ Complex.ofReal '' D) :
    realMatrixSlope f A X (X - A) = realMatrixFunction f X - realMatrixFunction f A ∧
      ∀ E, realMatrixFunction f (fromBlocks X E 0 A) =
        fromBlocks (realMatrixFunction f X) (realMatrixSlope f A X E) 0
          (realMatrixFunction f A) := by
  have he := realMatrixFunction_blocks hD hf hA hX 0
  rw [realMatrixFunction_def, primaryFunction_fromBlocks_zero₁₂_zero₂₁,
    ← realMatrixFunction_def, ← realMatrixFunction_def] at he
  obtain ⟨hx, -, -, ha⟩ := fromBlocks_inj.mp he
  rw [hx, ha]
  refine ⟨?_, realMatrixFunction_blocks hD hf hA hX⟩
  simp [realMatrixSlope, powSlope_sub, smul_sub, sum_sub_distrib]

/-- **Fréchet derivative within matrices with real spectrum.** At a matrix `A` with spectrum
in the open set `D`, the two-point slope evaluated at `(A,A)` is a complex-linear derivative.
The block formula holds for every direction, including directions that leave the set. -/
theorem hasFDerivWithinAt_realMatrixFunction (hD : IsOpen D)
    (hf : ContDiffOn ℝ (2 * Fintype.card n - 1 : ℕ) f D)
    (hA : spectrum ℂ A ⊆ Complex.ofReal '' D) :
    HasFDerivWithinAt (realMatrixFunction f) (realMatrixSlope f A A)
      {X | spectrum ℂ X ⊆ Complex.ofReal '' D} A ∧
      ∀ E, realMatrixFunction f (fromBlocks A E 0 A) =
        fromBlocks (realMatrixFunction f A) (realMatrixSlope f A A E) 0
          (realMatrixFunction f A) := by
  refine ⟨?_, (realMatrixSlope_spec hD hf hA hA).2⟩
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have ht := continuousOn_realMatrixSlope hD hf hA A hA
  filter_upwards [self_mem_nhdsWithin, Metric.tendsto_nhds.mp ht ε hε] with X hX he
  rw [dist_eq_norm] at he
  rw [← (realMatrixSlope_spec hD hf hA hX).1]
  exact ((realMatrixSlope f A X - realMatrixSlope f A A).le_opNorm (X - A)).trans
    (mul_le_mul_of_nonneg_right he.le (norm_nonneg _))

end

end TauCeti
