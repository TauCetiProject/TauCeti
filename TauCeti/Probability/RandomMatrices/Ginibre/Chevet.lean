/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Analysis.Matrix.RowMajor
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.InnerProductSpace.BilinearNet
import TauCeti.Analysis.InnerProductSpace.Gram.Comparison
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.EuclideanLin.Rows
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.RowMajor.Integrable
import TauCeti.Analysis.Matrix.RowMajor.L2OpNorm
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.Data.Finset.Lattice.Fold
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Integrable
import TauCeti.Probability.Distributions.Gaussian.MatrixNorm
import TauCeti.Probability.Distributions.Gaussian.Sum.Multivariate
import TauCeti.Probability.Distributions.Gaussian.SudakovFernique
import TauCeti.Topology.Order.OrderClosed

/-!
# Chevet's inequality for Gaussian matrices

For a matrix `G` of independent standard real Gaussians and deterministic matrices `S` and `T`,
`E ‖S G T‖ ≤ ‖S‖ ‖T‖_F + ‖S‖_F ‖T‖`, with operator norms on the other factors.
This bounds the expected size of a Gaussian sketch after applying deterministic maps on both
sides of the random matrix. On finite sphere nets the proof applies Sudakov–Fernique to compare
the bilinear process `⟪a, G b⟫` to `‖b‖ ⟪a, g⟫ + ‖a‖ ⟪b, h⟫` for independent standard Gaussians
`g` and `h`, where `a = Sᵀ v` and `b = T u`. The finite-net reduction uses
`ContinuousLinearMap.one_sub_two_mul_opNorm_le_sup'_of_isCover_sphere`.

The Gaussian comparison and sphere-net arguments adapt
`integral_sup'_inner_toEuclideanLin_toMatrix_le` and
`one_sub_two_mul_integral_l2_opNorm_toMatrix_le` from the original formalization in
`TauCeti/Probability/RandomMatrices/Ginibre/OperatorNorm.lean`.

## Main results

* `TauCeti.Probability.integrable_opNorm_mul_toMatrix_mul`: integrability of `‖S G T‖`.
* `TauCeti.Probability.integral_opNorm_mul_toMatrix_mul_le_integral_norm`: the sharper bound
  in terms of the mean Euclidean norms of `S g` and `Tᵀ h`.
* `TauCeti.Probability.integral_opNorm_mul_toMatrix_mul_le`: the Frobenius-norm bound.

## References

* N. Halko, P.-G. Martinsson and J. A. Tropp, *Finding structure with randomness:
  probabilistic algorithms for constructing approximate matrix decompositions*, SIAM Review
  53 (2011), Proposition 10.1 and Proposition A.2.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Metric
open scoped Matrix RealInnerProductSpace NNReal

namespace TauCeti.Probability

open EuclideanSpace
open scoped Matrix.Norms.L2Operator

variable {ι p q m n : Type*} [Fintype ι] [Fintype p] [Fintype q] [Fintype m] [Fintype n]
  [DecidableEq m] [DecidableEq n] [DecidableEq q]

omit [DecidableEq m] in
/-- The ℓ² operator norm of a matrix of independent standard Gaussians is integrable. -/
theorem integrable_l2_opNorm_toMatrix :
    Integrable (fun x : EuclideanSpace ℝ (m × n) ↦ ‖toMatrix x‖) (stdGaussian _) :=
  IsGaussian.integrable_of_lipschitzWith lipschitzWith_toMatrix_l2_opNorm.norm

omit [DecidableEq m] in
/-- The expected maximum of a Gaussian matrix's bilinear forms is bounded by the sum of
the expected maxima of two independent Gaussian linear families when the sum of their
Gram matrices dominates the bilinear covariance in increments. -/
theorem integral_sup'_inner_toEuclideanLin_toMatrix_le_of_increment_le [Nonempty ι]
    (u u' : ι → EuclideanSpace ℝ n) (v v' : ι → EuclideanSpace ℝ m)
    (h : let K := Matrix.gram ℝ u ⊙ Matrix.gram ℝ v
         let L := Matrix.gram ℝ u' + Matrix.gram ℝ v'
         ∀ i j, K i i + K j j - 2 * K i j ≤ L i i + L j j - 2 * L i j) :
    ∫ x, univ.sup' univ_nonempty (fun p ↦ ⟪v p, (toMatrix x).toEuclideanLin (u p)⟫)
        ∂stdGaussian (EuclideanSpace ℝ (m × n)) ≤
      (∫ g, univ.sup' univ_nonempty (fun p ↦ ⟪u' p, g⟫) ∂stdGaussian (EuclideanSpace ℝ n)) +
        ∫ h, univ.sup' univ_nonempty (fun p ↦ ⟪v' p, h⟫) ∂stdGaussian (EuclideanSpace ℝ m) := by
  classical
  have hgu := Matrix.posSemidef_gram ℝ u'
  have hgv := Matrix.posSemidef_gram ℝ v'
  have h₁ (x : EuclideanSpace ℝ (m × n)) (p : ι) :
      (Matrix.of fun p (q : m × n) ↦ v p q.1 * u p q.2).toEuclideanLin x p =
        ⟪v p, (toMatrix x).toEuclideanLin (u p)⟫ := by
    simp [Matrix.inner_toEuclideanLin_eq_sum_prod, Matrix.mulVec, dotProduct]
  calc ∫ x, univ.sup' univ_nonempty (fun p ↦ ⟪v p, (toMatrix x).toEuclideanLin (u p)⟫)
        ∂stdGaussian (EuclideanSpace ℝ (m × n))
      = ∫ y, univ.sup' univ_nonempty (fun p ↦ y p)
          ∂multivariateGaussian 0 (Matrix.gram ℝ u ⊙ Matrix.gram ℝ v) := by
        rw [← Matrix.of_mul_transpose_of_eq_gram_hadamard_gram,
          ← Matrix.integral_comp_toEuclideanLin_stdGaussian _
            IsGaussian.integrable_id.sup'_eval_piLp.aestronglyMeasurable]
        simp only [h₁]
    _ ≤ ∫ y, univ.sup' univ_nonempty (fun p ↦ y p)
          ∂multivariateGaussian 0 (Matrix.gram ℝ u' + Matrix.gram ℝ v') :=
        (hgu.add hgv).sudakov_fernique h
    _ ≤ (∫ y, univ.sup' univ_nonempty (fun p ↦ y p) ∂multivariateGaussian 0 (Matrix.gram ℝ u')) +
          ∫ y, univ.sup' univ_nonempty (fun p ↦ y p) ∂multivariateGaussian 0 (Matrix.gram ℝ v') :=
        by simpa only [add_zero] using integral_sup'_multivariateGaussian_add_le 0 0 hgu hgv
    _ = _ := by
      rw [← Matrix.of_mul_transpose_of_eq_gram u', ← Matrix.of_mul_transpose_of_eq_gram v',
        ← Matrix.integral_comp_toEuclideanLin_stdGaussian _
          IsGaussian.integrable_id.sup'_eval_piLp.aestronglyMeasurable,
        ← Matrix.integral_comp_toEuclideanLin_stdGaussian _
          IsGaussian.integrable_id.sup'_eval_piLp.aestronglyMeasurable]
      simp only [Matrix.toEuclideanLin_of_apply]

/-- Each linear observable in the weighted comparison is bounded by the norm of the image of
the Gaussian vector under the unweighted matrix, times the other operator norm. -/
private theorem integral_sup'_weighted_inner_le {ι p m : Type*}
    [Fintype ι] [Nonempty ι] [Fintype p] [Fintype m] [DecidableEq p] [DecidableEq m]
    (A : Matrix p m ℝ) (v : ι → EuclideanSpace ℝ p) (hv : ∀ i, ‖v i‖ ≤ 1)
    (w : ι → ℝ) {C : ℝ} (hw : ∀ i, 0 ≤ w i) (hwC : ∀ i, w i ≤ C) :
    ∫ g, univ.sup' univ_nonempty (fun i ↦ ⟪w i • Aᴴ.toEuclideanLin (v i), g⟫)
        ∂stdGaussian (EuclideanSpace ℝ m) ≤
      C * ∫ g, ‖A.toEuclideanLin g‖ ∂stdGaussian (EuclideanSpace ℝ m) := by
  classical
  rw [← integral_const_mul]
  refine integral_mono (integrable_finset_sup' univ_nonempty fun i _ ↦
    IsGaussian.integrable_id.const_inner _) ?_ ?_
  · exact ((LinearMap.toContinuousLinearMap A.toEuclideanLin).integrable_comp
      IsGaussian.integrable_id).norm.const_mul C
  · intro g
    refine sup'_le _ _ fun i _ ↦ ?_
    rw [real_inner_smul_left, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      LinearMap.adjoint_inner_left]
    exact (mul_le_mul_of_nonneg_left
      ((real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hv i))) (hw i)).trans
      (mul_le_mul_of_nonneg_right (hwC i) (norm_nonneg _))

omit [DecidableEq m] in
private theorem inner_mul_toMatrix_mul [DecidableEq p] (S : Matrix p m ℝ) (T : Matrix n q ℝ)
    (x : EuclideanSpace ℝ (m × n)) (u : EuclideanSpace ℝ q) (v : EuclideanSpace ℝ p) :
    ⟪v, (S * toMatrix x * T).toEuclideanLin u⟫ =
      ⟪Sᴴ.toEuclideanLin v, (toMatrix x).toEuclideanLin (T.toEuclideanLin u)⟫ := by
  classical
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]

private theorem integral_sup'_inner_mul_toMatrix_mul_le [Nonempty ι]
    (S : Matrix p m ℝ) (T : Matrix n q ℝ) (u : ι → EuclideanSpace ℝ q)
    (v : ι → EuclideanSpace ℝ p) (hu : ∀ i, ‖u i‖ ≤ 1) (hv : ∀ i, ‖v i‖ ≤ 1) :
    ∫ x, univ.sup' univ_nonempty (fun i ↦ ⟪v i, (S * toMatrix x * T).toEuclideanLin (u i)⟫)
        ∂stdGaussian (EuclideanSpace ℝ (m × n)) ≤
      ‖T‖ * (∫ g, ‖S.toEuclideanLin g‖ ∂stdGaussian (EuclideanSpace ℝ m)) +
      ‖S‖ * (∫ h, ‖Tᴴ.toEuclideanLin h‖ ∂stdGaussian (EuclideanSpace ℝ n)) := by
  classical
  let a (i : ι) := Sᴴ.toEuclideanLin (v i)
  let b (i : ι) := T.toEuclideanLin (u i)
  have ha (i : ι) : ‖a i‖ ≤ ‖S‖ := by
    simpa only [a, Matrix.toLpLin_apply, Matrix.l2_opNorm_conjTranspose] using
      (Sᴴ.l2_opNorm_mulVec (v i).ofLp).trans
        (mul_le_of_le_one_right (norm_nonneg _) (hv i))
  have hb (i : ι) : ‖b i‖ ≤ ‖T‖ :=
    (T.l2_opNorm_mulVec (u i).ofLp).trans (mul_le_of_le_one_right (norm_nonneg _) (hu i))
  simp_rw [inner_mul_toMatrix_mul]
  have h := integral_sup'_inner_toEuclideanLin_toMatrix_le_of_increment_le
    b (fun i ↦ ‖a i‖ • b i) a (fun i ↦ ‖b i‖ • a i)
    (Matrix.gram_hadamard_gram_increment_le_weighted b a)
  rw [add_comm] at h
  refine h.trans (add_le_add ?_ ?_)
  · exact integral_sup'_weighted_inner_le S v hv (fun i ↦ ‖b i‖) (fun _ ↦ norm_nonneg _) hb
  · simpa only [b, Matrix.conjTranspose_conjTranspose] using
      integral_sup'_weighted_inner_le Tᴴ u hu (fun i ↦ ‖a i‖) (fun _ ↦ norm_nonneg _) ha

omit [DecidableEq m] [DecidableEq n] in
/-- The operator norm of a standard Gaussian matrix multiplied on both sides by fixed matrices
is integrable. -/
theorem integrable_opNorm_mul_toMatrix_mul (S : Matrix p m ℝ) (T : Matrix n q ℝ) :
    Integrable (fun x ↦ ‖S * toMatrix x * T‖) (stdGaussian (EuclideanSpace ℝ (m × n))) := by
  classical
  refine ((integrable_l2_opNorm_toMatrix.const_mul ‖S‖).mul_const ‖T‖).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact ((S * toMatrix x).l2_opNorm_mul T).trans
    (mul_le_mul_of_nonneg_right (S.l2_opNorm_mul (toMatrix x)) (norm_nonneg _))

private theorem one_sub_two_mul_integral_opNorm_mul_toMatrix_mul_le [Nonempty p] [Nonempty q]
    (S : Matrix p m ℝ) (T : Matrix n q ℝ) {η : ℝ≥0} (hη : 0 < η) (hη' : η < 1 / 2) :
    (1 - 2 * (η : ℝ)) * (∫ x, ‖S * toMatrix x * T‖ ∂stdGaussian (EuclideanSpace ℝ (m × n))) ≤
      ‖T‖ * (∫ g, ‖S.toEuclideanLin g‖ ∂stdGaussian (EuclideanSpace ℝ m)) +
      ‖S‖ * (∫ h, ‖Tᴴ.toEuclideanLin h‖ ∂stdGaussian (EuclideanSpace ℝ n)) := by
  classical
  obtain ⟨N, hNs, hNc, -⟩ :=
    TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℝ q) hη.ne'
  obtain ⟨P, hPs, hPc, hPneg⟩ :=
    TauCeti.exists_finset_isCover_sphere_neg_mem (E := EuclideanSpace ℝ p) hη.ne'
  have hNP : (N ×ˢ P).Nonempty := .product
    (by exact_mod_cast hNc.nonempty ⟨single (Classical.arbitrary q) 1, by simp⟩)
    (by exact_mod_cast hPc.nonempty ⟨single (Classical.arbitrary p) 1, by simp⟩)
  have : Nonempty (N ×ˢ P) := hNP.to_subtype
  let u : N ×ˢ P → EuclideanSpace ℝ q := fun i ↦ i.val.1
  let v : N ×ˢ P → EuclideanSpace ℝ p := fun i ↦ i.val.2
  have hu (i : N ×ˢ P) : ‖u i‖ ≤ 1 :=
    (mem_sphere_zero_iff_norm.1 (hNs (mem_product.1 i.property).1)).le
  have hv (i : N ×ˢ P) : ‖v i‖ ≤ 1 :=
    (mem_sphere_zero_iff_norm.1 (hPs (mem_product.1 i.property).2)).le
  let Φ (x : EuclideanSpace ℝ (m × n)) :=
    univ.sup' univ_nonempty fun i ↦ ⟪v i, (S * toMatrix x * T).toEuclideanLin (u i)⟫
  have hΦ : Integrable Φ (stdGaussian (EuclideanSpace ℝ (m × n))) := by
    simp only [Φ, inner_mul_toMatrix_mul]
    exact IsGaussian.integrable_id.sup'_inner_toEuclideanLin_toMatrix (X := id) univ_nonempty
      (fun i ↦ T.toEuclideanLin (u i)) (fun i ↦ Sᴴ.toEuclideanLin (v i))
  have hpoint (x : EuclideanSpace ℝ (m × n)) : (1 - 2 * (η : ℝ)) * ‖S * toMatrix x * T‖ ≤ Φ x := by
    have h := (LinearMap.toContinuousLinearMap (S * toMatrix x * T).toEuclideanLin
      ).one_sub_two_mul_opNorm_le_sup'_of_isCover_sphere hη' hNP
        (hPs.trans sphere_subset_closedBall) hPneg hNc hPc
    rw [Matrix.l2_opNorm_def, LinearEquiv.trans_apply]
    rw [← Finset.sup'_coe_sort hNP] at h
    simpa only [Φ, u, v, LinearMap.coe_toContinuousLinearMap'] using h
  rw [← integral_const_mul]
  calc
    _ ≤ ∫ x, Φ x ∂stdGaussian (EuclideanSpace ℝ (m × n)) :=
      integral_mono ((integrable_opNorm_mul_toMatrix_mul S T).const_mul _) hΦ hpoint
    _ ≤ _ := integral_sup'_inner_mul_toMatrix_mul_le S T u v hu hv

/-- Chevet's comparison with the mean Euclidean norms of the two Gaussian images. -/
theorem integral_opNorm_mul_toMatrix_mul_le_integral_norm
    (S : Matrix p m ℝ) (T : Matrix n q ℝ) :
    ∫ x, ‖S * toMatrix x * T‖ ∂stdGaussian (EuclideanSpace ℝ (m × n)) ≤
      ‖T‖ * (∫ g, ‖S.toEuclideanLin g‖ ∂stdGaussian (EuclideanSpace ℝ m)) +
      ‖S‖ * (∫ h, ‖Tᴴ.toEuclideanLin h‖ ∂stdGaussian (EuclideanSpace ℝ n)) := by
  have hC : 0 ≤ ‖T‖ * (∫ g, ‖S.toEuclideanLin g‖ ∂stdGaussian (EuclideanSpace ℝ m)) +
      ‖S‖ * (∫ h, ‖Tᴴ.toEuclideanLin h‖ ∂stdGaussian (EuclideanSpace ℝ n)) :=
    add_nonneg (mul_nonneg (norm_nonneg _) (integral_nonneg fun _ ↦ norm_nonneg _))
      (mul_nonneg (norm_nonneg _) (integral_nonneg fun _ ↦ norm_nonneg _))
  by_cases hempty : IsEmpty p ∨ IsEmpty q
  · have hz (x : EuclideanSpace ℝ (m × n)) : S * toMatrix x * T = 0 := by
      rcases hempty with h | h <;> exact Subsingleton.elim _ _
    simpa [hz] using hC
  have : Nonempty p := not_isEmpty_iff.mp fun h ↦ hempty (.inl h)
  have : Nonempty q := not_isEmpty_iff.mp fun h ↦ hempty (.inr h)
  let X := ∫ x, ‖S * toMatrix x * T‖ ∂stdGaussian (EuclideanSpace ℝ (m × n))
  have hX : 0 ≤ X := integral_nonneg fun _ ↦ norm_nonneg _
  refine TauCeti.le_of_forall_pos_le_add_smul (𝕜 := ℝ) (z := 2 * X) fun δ hδ ↦ ?_
  let η : ℝ≥0 := ⟨min δ (1 / 4), le_of_lt (lt_min hδ (by norm_num))⟩
  have hη : 0 < η := lt_min hδ (by norm_num)
  have hη' : η < 1 / 2 := (min_le_right δ (1 / 4)).trans_lt (by norm_num)
  have hηδ : (η : ℝ) ≤ δ := min_le_left _ _
  have h := one_sub_two_mul_integral_opNorm_mul_toMatrix_mul_le S T hη hη'
  rw [smul_eq_mul]
  nlinarith only [h, mul_nonneg (sub_nonneg.mpr hηδ) hX]

omit [DecidableEq n] in
/-- **Chevet's inequality.** For a standard real Gaussian matrix `G` and fixed rectangular
matrices `S` and `T`, the expected operator norm of `S G T` is bounded by the sum of
the operator norm of each factor times the Frobenius norm of the other. -/
theorem integral_opNorm_mul_toMatrix_mul_le (S : Matrix p m ℝ) (T : Matrix n q ℝ) :
    ∫ x, ‖S * toMatrix x * T‖ ∂stdGaussian (EuclideanSpace ℝ (m × n)) ≤
      ‖S‖ * @norm _ Matrix.frobeniusSeminormedAddCommGroup.toNorm T +
      @norm _ Matrix.frobeniusSeminormedAddCommGroup.toNorm S * ‖T‖ := by
  classical
  refine (integral_opNorm_mul_toMatrix_mul_le_integral_norm S T).trans ?_
  rw [mul_comm _ ‖T‖, add_comm]
  exact add_le_add
    (mul_le_mul_of_nonneg_left
      (Tᴴ.integral_norm_toEuclideanLin_stdGaussian_le.trans_eq
        (Matrix.frobenius_norm_conjTranspose T))
      (norm_nonneg _))
    (mul_le_mul_of_nonneg_left S.integral_norm_toEuclideanLin_stdGaussian_le (norm_nonneg _))

end TauCeti.Probability
