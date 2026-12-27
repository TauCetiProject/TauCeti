/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.MatrixFunction.Real.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import TauCeti.Algebra.Ring.GeomSum
import TauCeti.Data.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.Block.Polynomial
import TauCeti.LinearAlgebra.Matrix.Block.Spectrum
import TauCeti.LinearAlgebra.Matrix.PrimaryFunction.Block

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

The block formula alone needs fewer derivatives. At each spectral value, only positive
orders below the sum of the two Jordan indices matter: the block minimal polynomial
divides the product of the two diagonal minimal polynomials. In particular, disjoint
semisimple spectra require only function values, even at repeated eigenvalues.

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

private def powSlope (A X : Matrix n n ℂ) (k : ℕ) : Matrix n n ℂ →L[ℂ] Matrix n n ℂ :=
  ∑ i ∈ range k, ContinuousLinearMap.mulLeftRight ℂ _ (X ^ i) (A ^ (k - 1 - i))

private theorem powSlope_apply (A X E : Matrix n n ℂ) (k : ℕ) :
    powSlope A X k E = ∑ i ∈ range k, X ^ i * E * A ^ (k - 1 - i) := by
  simp [powSlope]

private theorem continuous_powSlope (A : Matrix n n ℂ) (k : ℕ) :
    Continuous fun X => powSlope A X k := by
  unfold powSlope
  refine continuous_finsetSum _ fun i _ ↦ ?_
  exact ((ContinuousLinearMap.mulLeftRight ℂ (Matrix n n ℂ)).continuous.comp
    (continuous_id.pow i)).clm_apply continuous_const

private theorem powSlope_sub (A X : Matrix n n ℂ) (k : ℕ) :
    powSlope A X k (X - A) = X ^ k - A ^ k := by
  rw [powSlope_apply, TauCeti.sum_range_pow_mul_sub_mul_pow]

/-- The two-point divided difference of the matrix function as a linear map. The coefficients
use the characteristic roots of both matrices, counted with multiplicity. -/
def realMatrixSlope (f : ℝ → ℂ) (A X : Matrix n n ℂ) : Matrix n n ℂ →L[ℂ] Matrix n n ℂ :=
  ∑ i : Fin (Fintype.card (n ⊕ n)),
    realMatrixCoeffs f (fromBlocks X 0 0 A) i • powSlope A X i.val

/-- The two-point slope is a finite convolution of powers with no smoothness or
spectral assumptions. -/
theorem realMatrixSlope_apply (f : ℝ → ℂ) (A X E : Matrix n n ℂ) :
    realMatrixSlope f A X E = ∑ i : Fin (Fintype.card (n ⊕ n)),
      realMatrixCoeffs f (fromBlocks X 0 0 A) i •
        ∑ j ∈ range i.val, X ^ j * E * A ^ (i.val - 1 - j) := by
  simp [realMatrixSlope, powSlope_apply]

variable {D : Set ℝ} {f : ℝ → ℂ} {A X : Matrix n n ℂ}

omit [DecidableEq n] in
private theorem combined_order (hf : ContDiffOn ℝ (2 * Fintype.card n - 1 : ℕ) f D) :
    ContDiffOn ℝ (Fintype.card (n ⊕ n) - 1 : ℕ) f D := by
  rwa [Fintype.card_sum, ← two_mul]

private theorem combined_spectrum {S : Set ℂ} (hA : spectrum ℂ A ⊆ S)
    (hX : spectrum ℂ X ⊆ S) (E : Matrix n n ℂ) :
    spectrum ℂ (fromBlocks X E 0 A) ⊆ S := by
  rw [spectrum_fromBlocks_zero₂₁]
  exact Set.union_subset hX hA

/-- Keeping one argument fixed, the slope is continuous when all spectral real parts
lie in the given open set, including at coincident arguments. -/
theorem continuousOn_realMatrixSlope (hD : IsOpen D)
    (hf : ContDiffOn ℝ (2 * Fintype.card n - 1 : ℕ) f D)
    (hA : spectrum ℂ A ⊆ Complex.re ⁻¹' D) :
    ContinuousOn (realMatrixSlope f A) {X | spectrum ℂ X ⊆ Complex.re ⁻¹' D} := by
  have hc : ContinuousOn (fun X => realMatrixCoeffs f (fromBlocks X 0 0 A))
      {X | spectrum ℂ X ⊆ Complex.re ⁻¹' D} :=
    (continuousOn_realMatrixCoeffs hD (combined_order hf)).comp
      (continuous_id.matrix_fromBlocks continuous_const continuous_const
        continuous_const).continuousOn (fun _ hX => combined_spectrum hA hX _)
  exact continuousOn_finsetSum _ fun i _ =>
    (continuousOn_pi.mp hc i).smul (continuous_powSlope A _).continuousOn

private theorem realMatrixFunction_blocks
    (hA : spectrum ℂ A ⊆ Complex.ofReal '' D) (hX : spectrum ℂ X ⊆ Complex.ofReal '' D)
    (hf : ∀ μ ∈ spectrum ℂ X ∪ spectrum ℂ A, ∀ j : ℕ, 0 < j →
      j < jordanIndex X μ + jordanIndex A μ → ContDiffAt ℝ j f μ.re)
    (E : Matrix n n ℂ) :
    let c := realMatrixCoeffs f (fromBlocks X 0 0 A)
    realMatrixFunction f (fromBlocks X E 0 A) =
      fromBlocks (∑ i, c i • X ^ i.val) (realMatrixSlope f A X E) 0 (∑ i, c i • A ^ i.val) := by
  have hc := realMatrixCoeffs_eq_of_charpoly_eq f
    (show (fromBlocks X E 0 A).charpoly = (fromBlocks X 0 0 A).charpoly by simp)
  dsimp only
  have hjet : ∀ μ ∈ spectrum ℂ (fromBlocks X E 0 A), ∀ j : ℕ, 0 < j →
      j < jordanIndex (fromBlocks X E 0 A) μ → ContDiffAt ℝ j f μ.re := by
    intro μ hμ j hj hj'
    rw [spectrum_fromBlocks_zero₂₁] at hμ
    apply hf μ hμ j hj
    have hn : minpoly ℂ X * minpoly ℂ A ≠ 0 :=
      mul_ne_zero (minpoly.ne_zero (Matrix.isIntegral X)) (minpoly.ne_zero (Matrix.isIntegral A))
    have h := Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd hn
      (minpoly_fromBlocks_zero₂₁_dvd_mul X E A) μ
    rw [Polynomial.rootMultiplicity_mul hn] at h
    rw [jordanIndex_def] at hj'
    rw [jordanIndex_def, jordanIndex_def]
    exact hj'.trans_le h
  rw [realMatrixFunction_eq_sum (combined_spectrum hA hX E) hjet, hc]
  ext (i | i) (j | j) <;>
    simp [realMatrixSlope, Matrix.sum_apply, Matrix.fromBlocks_zero₂₁_pow, powSlope_apply]

/-- **Block formula and exact difference.** Only positive derivative orders below the
sum of the two Jordan indices are required. Disjoint semisimple spectra need no derivatives. -/
theorem realMatrixSlope_spec
    (hA : spectrum ℂ A ⊆ Complex.ofReal '' D) (hX : spectrum ℂ X ⊆ Complex.ofReal '' D)
    (hf : ∀ μ ∈ spectrum ℂ X ∪ spectrum ℂ A, ∀ j : ℕ, 0 < j →
      j < jordanIndex X μ + jordanIndex A μ → ContDiffAt ℝ j f μ.re) :
    realMatrixSlope f A X (X - A) = realMatrixFunction f X - realMatrixFunction f A ∧
      ∀ E, realMatrixFunction f (fromBlocks X E 0 A) =
        fromBlocks (realMatrixFunction f X) (realMatrixSlope f A X E) 0
          (realMatrixFunction f A) := by
  have he := realMatrixFunction_blocks hA hX hf 0
  rw [realMatrixFunction_def, primaryFunction_fromBlocks_zero₁₂_zero₂₁,
    ← realMatrixFunction_def, ← realMatrixFunction_def] at he
  obtain ⟨hx, -, -, ha⟩ := fromBlocks_inj.mp he
  rw [hx, ha]
  refine ⟨?_, realMatrixFunction_blocks hA hX hf⟩
  simp [realMatrixSlope, powSlope_sub, smul_sub, sum_sub_distrib]

/-- It suffices to check smoothness up to the combined characteristic multiplicity,
excluding that order itself. This version needs no minimal polynomials in its hypotheses. -/
theorem realMatrixSlope_spec_of_charpoly
    (hA : spectrum ℂ A ⊆ Complex.ofReal '' D) (hX : spectrum ℂ X ⊆ Complex.ofReal '' D)
    (hf : ∀ μ ∈ spectrum ℂ X ∪ spectrum ℂ A, ∀ j : ℕ, 0 < j →
      j < (X.charpoly * A.charpoly).rootMultiplicity μ → ContDiffAt ℝ j f μ.re) :
    realMatrixSlope f A X (X - A) = realMatrixFunction f X - realMatrixFunction f A ∧
      ∀ E, realMatrixFunction f (fromBlocks X E 0 A) =
        fromBlocks (realMatrixFunction f X) (realMatrixSlope f A X E) 0
          (realMatrixFunction f A) := by
  apply realMatrixSlope_spec hA hX
  intro μ hμ j hj hj'
  apply hf μ hμ j hj
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero X.charpoly_monic.ne_zero
    A.charpoly_monic.ne_zero)]
  rw [jordanIndex_def, jordanIndex_def] at hj'
  exact hj'.trans_le (Nat.add_le_add
    (Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd X.charpoly_monic.ne_zero
      X.minpoly_dvd_charpoly μ)
    (Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd A.charpoly_monic.ne_zero
      A.minpoly_dvd_charpoly μ))

/-- Uniform smoothness through order twice the dimension minus one suffices
for all pairs of matrices with spectra in the given open set of real numbers. -/
theorem realMatrixSlope_spec_of_contDiffOn (hD : IsOpen D)
    (hf : ContDiffOn ℝ (2 * Fintype.card n - 1 : ℕ) f D)
    (hA : spectrum ℂ A ⊆ Complex.ofReal '' D) (hX : spectrum ℂ X ⊆ Complex.ofReal '' D) :
    realMatrixSlope f A X (X - A) = realMatrixFunction f X - realMatrixFunction f A ∧
      ∀ E, realMatrixFunction f (fromBlocks X E 0 A) =
        fromBlocks (realMatrixFunction f X) (realMatrixSlope f A X E) 0
          (realMatrixFunction f A) := by
  apply realMatrixSlope_spec_of_charpoly hA hX
  intro μ hμ j _ hj
  have hm : μ.re ∈ D :=
    Set.image_subset_preimage_of_inverse Complex.ofReal_re D (Set.union_subset hX hA hμ)
  let B := fromBlocks X (0 : Matrix n n ℂ) 0 A
  have hj' : j < B.charpoly.rootMultiplicity μ := by simpa [B] using hj
  classical
  rw [← Polynomial.count_roots] at hj'
  have hk := (hj'.trans_le (Multiset.count_le_card _ _)).trans_le
    (Polynomial.card_roots' _)
  rw [charpoly_natDegree_eq_dim] at hk
  exact ((combined_order hf).contDiffAt (hD.mem_nhds hm)).of_le
    (by exact_mod_cast (show j ≤ Fintype.card (n ⊕ n) - 1 by omega))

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
  refine ⟨?_, (realMatrixSlope_spec_of_contDiffOn hD hf hA hA).2⟩
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hsub : Complex.ofReal '' D ⊆ Complex.re ⁻¹' D :=
    Set.image_subset_preimage_of_inverse Complex.ofReal_re D
  have ht : ContinuousWithinAt (realMatrixSlope f A) {X | spectrum ℂ X ⊆ Complex.ofReal '' D} A :=
    (continuousOn_realMatrixSlope hD hf (hA.trans hsub) A (hA.trans hsub)).mono
      fun _ hX => Set.Subset.trans hX hsub
  filter_upwards [self_mem_nhdsWithin, Metric.tendsto_nhds.mp ht ε hε] with X hX he
  rw [dist_eq_norm] at he
  rw [← (realMatrixSlope_spec_of_contDiffOn hD hf hA hX).1]
  exact ((realMatrixSlope f A X - realMatrixSlope f A A).le_opNorm (X - A)).trans
    (mul_le_mul_of_nonneg_right he.le (norm_nonneg _))

end

end TauCeti
