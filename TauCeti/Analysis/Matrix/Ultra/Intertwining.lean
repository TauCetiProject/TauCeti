/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Ultra.Mul
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Pi
import Mathlib.Analysis.Normed.Ring.Ultra

/-!
# Ultrametric bounds for normalized intertwiners

An integral matrix between coordinate spaces is a contraction for the sup norm. When the
source and target frames are related by an intertwining identity up to a scalar, a shift of
the source frame pays for a normalization of the output. This also applies to tensor products
of integral branching matrices, with the scalar factors multiplied across the tensor factors.

The branching application follows the finite-place argument of `New.Data.GaugeLe.restrictToY`
and `New.Data.GaugeLe.restrictToY_of_diag` in [grh-lean, `ChainValuation.lean`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/ChainValuation.lean
-/

public section

namespace Matrix

/-- Suppose `B` has entries of norm at most one, and intertwines the coordinate changes `S` and
`T` up to a scalar `a`. Scaling by `c` with `‖c‖ ≤ ‖a‖` does not increase the sup norm from the
`S`-coordinates of the input to the `T`-coordinates of the output. -/
theorem norm_smul_mulVec_mulVec_le_of_mul_eq_smul {K m n : Type*}
    [SeminormedRing K] [NormMulClass K] [IsUltrametricDist K] [Fintype m] [Fintype n]
    (B : Matrix n m K) (S : Matrix m m K) (T : Matrix n n K) (x : m → K) {a c : K}
    (hB : ∀ i j, ‖B i j‖ ≤ 1) (h : B * S = a • (T * B)) (hc : ‖c‖ ≤ ‖a‖) :
    ‖c • (T *ᵥ (B *ᵥ x))‖ ≤ ‖S *ᵥ x‖ := by
  have heq : B *ᵥ (S *ᵥ x) = a • (T *ᵥ (B *ᵥ x)) := by
    rw [mulVec_mulVec, h, smul_mulVec, ← mulVec_mulVec]
  calc
    ‖c • (T *ᵥ (B *ᵥ x))‖ ≤ ‖a • (T *ᵥ (B *ᵥ x))‖ := by
      simpa only [norm_smul] using
        mul_le_mul_of_nonneg_right hc (norm_nonneg (T *ᵥ (B *ᵥ x)))
    _ = ‖B *ᵥ (S *ᵥ x)‖ := congrArg norm heq.symm
    _ ≤ ‖S *ᵥ x‖ := by
      simpa only [one_mul] using B.norm_mulVec_le_of_norm_le zero_le_one hB (S *ᵥ x)

/-- For a tensor product of integer branching matrices, the local frame scalars pay for the
normalization jointly. The input bound is measured after all source coordinate changes, and
there is no loss depending on the dimensions. In particular the normalization may have norm
greater than one, as long as the frame scalars compensate for it. -/
theorem norm_smul_mulVec_kroneckerPi_le_of_mul_eq_smul {K ι : Type*}
    [SeminormedCommRing K] [NormMulClass K] [NormOneClass K] [IsUltrametricDist K]
    [Fintype ι] [DecidableEq ι] {m n : ι → Type*}
    [∀ i, Fintype (m i)] [∀ i, Fintype (n i)]
    (B : ∀ i, Matrix (n i) (m i) ℤ) (S : ∀ i, Matrix (m i) (m i) K)
    (T : ∀ i, Matrix (n i) (n i) K) (x : (∀ i, m i) → K) {a : ι → K} {c : K}
    (h : ∀ i, (B i).map (Int.castRingHom K) * S i = a i • (T i * (B i).map (Int.castRingHom K)))
    (hc : ‖c‖ ≤ ‖∏ i, a i‖) :
    ‖c • (kroneckerPi T *ᵥ ((kroneckerPi B).map (Int.castRingHom K) *ᵥ x))‖ ≤
      ‖kroneckerPi S *ᵥ x‖ := by
  refine norm_smul_mulVec_mulVec_le_of_mul_eq_smul _ _ _ _ ?_ ?_ hc
  · intro i j
    simpa only [map_apply, Int.coe_castRingHom] using
      IsUltrametricDist.norm_intCast_le_one K (kroneckerPi B i j)
  · rw [map_kroneckerPi, ← kroneckerPi_mul, ← kroneckerPi_mul]
    simp_rw [h]
    ext i j
    simp only [Matrix.smul_apply, kroneckerPi_apply, smul_eq_mul, Finset.prod_mul_distrib]

end Matrix
