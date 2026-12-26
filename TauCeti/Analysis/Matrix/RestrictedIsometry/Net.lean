/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Cover
public import TauCeti.Analysis.Matrix.RestrictedIsometry
import Mathlib.Analysis.Matrix.Hermitian
import TauCeti.Analysis.InnerProductSpace.QuadraticForm.Net
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.EuclideanLin.Transpose
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.LinearAlgebra.Matrix.ConjTranspose

/-!
# Gram deviations from nets

The Gram deviation `‖A_Sᵀ A_S - 1‖` of the columns of a matrix `A` in a set `S` is the largest
value of `|‖A x‖² - ‖x‖²|` over the unit vectors `x` supported on `S`. This file bounds it by the
values at finitely many points: if `|‖A x‖² - ‖x‖²| ≤ t` on an `η`-net of these unit vectors, with
`η < 1/2`, then `‖A_Sᵀ A_S - 1‖ ≤ t / (1 - 2η)`. For a random matrix this reduces the restricted
isometry property to a concentration inequality for `‖A x‖²` at each fixed vector `x`.

## Main results

* `Matrix.restrictedGramDeviation_le_of_isCover`: the bound of the Gram deviation of the columns
  in `S` by the values of `|‖A x‖² - ‖x‖²|` on a net.

## References

* S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing*, Birkhäuser,
  2013, proof of Thm 9.9 (pp. 276–277).
-/

public section

open Metric
open scoped Matrix.Norms.L2Operator NNReal

namespace Matrix

variable {m ι : Type*} [Fintype m] [Fintype ι] [DecidableEq ι]

/-- If `|‖A x‖² - ‖x‖²| ≤ t` for every `x` in an `η`-net, `η < 1/2`, of the unit vectors supported
on `S`, whose points are supported on `S` and lie in the closed unit ball, then the Gram matrix of
the columns of `A` in `S` is within `(1 - 2η)⁻¹ t` of the identity in the Euclidean operator
norm. -/
theorem restrictedGramDeviation_le_of_isCover (A : Matrix m ι ℝ) (S : Finset ι) {η : ℝ≥0}
    (hη : η < 1 / 2) {N : Set (EuclideanSpace ℝ ι)}
    (hN : N ⊆ {x | ‖x‖ ≤ 1 ∧ ∀ i ∉ S, x i = 0})
    (hcover : IsCover η {x : EuclideanSpace ℝ ι | ‖x‖ = 1 ∧ ∀ i ∉ S, x i = 0} N) {t : ℝ}
    (ht : 0 ≤ t) (h : ∀ x ∈ N, |‖toEuclideanLin A x‖ ^ 2 - ‖x‖ ^ 2| ≤ t) :
    (A.restrictedGramDeviation S : ℝ) ≤ (1 - 2 * (η : ℝ))⁻¹ * t := by
  rw [coe_restrictedGramDeviation, ← conjTranspose_eq_transpose_of_trivial]
  set B := A.submatrix id (Subtype.val : S → ι)
  let f : S ↪ ι := Function.Embedding.subtype _
  -- Extension by zero identifies the vectors indexed by `S` with those supported on `S`.
  let E := LinearIsometry.piLpExtendByZero 2 ℝ ℝ f
  have hE0 (z : EuclideanSpace ℝ S) : ∀ i ∉ S, E z i = 0 := fun i hi ↦
    LinearIsometry.piLpExtendByZero_apply_eq_zero (by simpa [f] using hi) z
  have hgram : (Aᴴ * A - 1).submatrix f f = Bᴴ * B - 1 := by
    simpa only [B, f, Function.Embedding.coe_subtype] using
      submatrix_conjTranspose_mul_self_sub_one A f
  have hherm : (Bᴴ * B - 1).IsHermitian :=
    (isHermitian_conjTranspose_mul_self B).sub isHermitian_one
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.norm_le_of_isSymmetric_of_abs_re_inner_map_self_le_of_isCover
    _ (isSymmetric_toEuclideanLin_iff.mpr hherm) hη (N := E ⁻¹' N) ht
    (fun z hz ↦ ?_) (fun z hz ↦ ?_) fun z hz ↦ ?_
  · simpa using (hN hz).1
  · have hz' := h _ hz
    rw [norm_toEuclideanLin_sq_sub_norm_sq, inner_toEuclideanLin_piLpExtendByZero, hgram] at hz'
    exact hz'
  · -- A net point near `E z` is supported on `S`, so it is the extension of its restriction.
    obtain ⟨y, hyN, hy⟩ := hcover (show E z ∈ _ from ⟨by simpa using hz, hE0 z⟩)
    have hyE : E (WithLp.toLp 2 fun j ↦ y j) = y := by
      ext j
      by_cases hj : j ∈ S
      · exact LinearIsometry.piLpExtendByZero_apply_apply (f := f) _ ⟨j, hj⟩
      · rw [hE0 _ j hj, (hN hyN).2 j hj]
    refine ⟨WithLp.toLp 2 fun j ↦ y j, by rwa [Set.mem_preimage, hyE], ?_⟩
    rw [← hyE] at hy
    exact (E.isometry.edist_eq _ _).symm.trans_le hy

end Matrix
