/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Analysis.Matrix.RowMajor
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.InnerProductSpace.BilinearNet
import TauCeti.Analysis.InnerProductSpace.Gram.Comparison
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.EuclideanLin.Rows
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.MatrixNorm
import TauCeti.Probability.Distributions.Gaussian.MixedMoments
import TauCeti.Probability.Distributions.Gaussian.Sum.Multivariate
import TauCeti.Probability.Distributions.Gaussian.SudakovFernique
import TauCeti.Probability.RandomMatrices.Ginibre.OperatorNorm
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
/-- Sudakov–Fernique applied to the weighted vector families of Chevet's comparison. -/
private theorem integral_sup'_bilinear_toMatrix_le [Nonempty ι]
    (a : ι → EuclideanSpace ℝ m) (b : ι → EuclideanSpace ℝ n) :
    ∫ x, univ.sup' univ_nonempty (fun i ↦ ⟪a i, (toMatrix x).toEuclideanLin (b i)⟫)
        ∂stdGaussian (EuclideanSpace ℝ (m × n)) ≤
      (∫ g, univ.sup' univ_nonempty (fun i ↦ ⟪‖b i‖ • a i, g⟫)
        ∂stdGaussian (EuclideanSpace ℝ m)) +
      ∫ h, univ.sup' univ_nonempty (fun i ↦ ⟪‖a i‖ • b i, h⟫)
        ∂stdGaussian (EuclideanSpace ℝ n) := by
  classical
  let a' : ι → EuclideanSpace ℝ m := fun i ↦ ‖b i‖ • a i
  let b' : ι → EuclideanSpace ℝ n := fun i ↦ ‖a i‖ • b i
  have ha := Matrix.posSemidef_gram ℝ a'
  have hb := Matrix.posSemidef_gram ℝ b'
  have hcoord (x : EuclideanSpace ℝ (m × n)) (i : ι) :
      (Matrix.of fun i (r : m × n) ↦ a i r.1 * b i r.2).toEuclideanLin x i =
        ⟪a i, (toMatrix x).toEuclideanLin (b i)⟫ := by
    simp [Matrix.inner_toEuclideanLin_eq_sum_prod, Matrix.mulVec, dotProduct]
  calc
    _ = ∫ y, univ.sup' univ_nonempty (fun i ↦ y i)
          ∂multivariateGaussian 0 (Matrix.gram ℝ b ⊙ Matrix.gram ℝ a) := by
      rw [← Matrix.of_mul_transpose_of_eq_gram_hadamard_gram,
        ← Matrix.integral_comp_toEuclideanLin_stdGaussian _
          IsGaussian.integrable_id.sup'_eval_piLp.aestronglyMeasurable]
      simp only [hcoord]
    _ ≤ ∫ y, univ.sup' univ_nonempty (fun i ↦ y i)
          ∂multivariateGaussian 0 (Matrix.gram ℝ a' + Matrix.gram ℝ b') :=
      (ha.add hb).sudakov_fernique fun i j ↦ by
        simpa only [a', b', add_comm, Matrix.hadamard_comm] using
          Matrix.gram_hadamard_gram_increment_le_weighted a b i j
    _ ≤ (∫ y, univ.sup' univ_nonempty (fun i ↦ y i) ∂multivariateGaussian 0 (Matrix.gram ℝ a')) +
        ∫ y, univ.sup' univ_nonempty (fun i ↦ y i) ∂multivariateGaussian 0 (Matrix.gram ℝ b') := by
      simpa only [add_zero] using integral_sup'_multivariateGaussian_add_le 0 0 ha hb
    _ = _ := by
      rw [← Matrix.of_mul_transpose_of_eq_gram a', ← Matrix.of_mul_transpose_of_eq_gram b',
        ← Matrix.integral_comp_toEuclideanLin_stdGaussian _
          IsGaussian.integrable_id.sup'_eval_piLp.aestronglyMeasurable,
        ← Matrix.integral_comp_toEuclideanLin_stdGaussian _
          IsGaussian.integrable_id.sup'_eval_piLp.aestronglyMeasurable]
      simp only [Matrix.toEuclideanLin_of_apply, a', b']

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
    (memLp_inner_stdGaussian _ 1 (by simp)).integrable le_rfl) ?_ ?_
  · have hId := IsGaussian.memLp_two_id (μ := stdGaussian (EuclideanSpace ℝ m))
    have hLp := hId.continuousLinearMap_comp (LinearMap.toContinuousLinearMap A.toEuclideanLin)
    exact (hLp.norm.integrable one_le_two).const_mul C
  · intro g
    refine sup'_le _ _ fun i _ ↦ ?_
    rw [real_inner_smul_left, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      LinearMap.adjoint_inner_left]
    exact (mul_le_mul_of_nonneg_left
      ((real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hv i))) (hw i)).trans
      (mul_le_mul_of_nonneg_right (hwC i) (norm_nonneg _))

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
  have hinner (x : EuclideanSpace ℝ (m × n)) (i : ι) :
      ⟪v i, (S * toMatrix x * T).toEuclideanLin (u i)⟫ =
        ⟪a i, (toMatrix x).toEuclideanLin (b i)⟫ := by
    dsimp only [a, b]
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  have ha (i : ι) : ‖a i‖ ≤ ‖S‖ := by
    simpa only [a, Matrix.toLpLin_apply, Matrix.l2_opNorm_conjTranspose] using
      (Sᴴ.l2_opNorm_mulVec (v i).ofLp).trans
        (mul_le_of_le_one_right (norm_nonneg _) (hv i))
  have hb (i : ι) : ‖b i‖ ≤ ‖T‖ :=
    (T.l2_opNorm_mulVec (u i).ofLp).trans (mul_le_of_le_one_right (norm_nonneg _) (hu i))
  simp_rw [hinner]
  refine (integral_sup'_bilinear_toMatrix_le a b).trans (add_le_add ?_ ?_)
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

omit [DecidableEq m] [DecidableEq n] in
private theorem integrable_inner_mul_toMatrix_mul (S : Matrix p m ℝ) (T : Matrix n q ℝ)
    (u : EuclideanSpace ℝ q) (v : EuclideanSpace ℝ p) :
    Integrable (fun x ↦ ⟪v, (S * toMatrix x * T).toEuclideanLin u⟫)
      (stdGaussian (EuclideanSpace ℝ (m × n))) := by
  classical
  have hc : Continuous (fun x : EuclideanSpace ℝ (m × n) ↦
      (S * toMatrix x * T).toEuclideanLin u) := by
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    exact S.toEuclideanLin.continuous_of_finiteDimensional.comp
      (continuous_toEuclideanLin_toMatrix _)
  refine ((integrable_opNorm_mul_toMatrix_mul S T).mul_const (‖v‖ * ‖u‖)).mono'
    (continuous_const.inner hc).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  calc
    _ ≤ ‖v‖ * ‖(S * toMatrix x * T).toEuclideanLin u‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖v‖ * (‖S * toMatrix x * T‖ * ‖u‖) :=
      mul_le_mul_of_nonneg_left ((S * toMatrix x * T).l2_opNorm_mulVec u.ofLp) (norm_nonneg _)
    _ = _ := by ring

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
  have hΦ : Integrable Φ (stdGaussian (EuclideanSpace ℝ (m × n))) :=
    integrable_finset_sup' univ_nonempty fun i _ ↦ integrable_inner_mul_toMatrix_mul S T (u i) (v i)
  have hpoint (x : EuclideanSpace ℝ (m × n)) : (1 - 2 * (η : ℝ)) * ‖S * toMatrix x * T‖ ≤ Φ x := by
    have h := (LinearMap.toContinuousLinearMap (S * toMatrix x * T).toEuclideanLin
      ).one_sub_two_mul_opNorm_le_sup'_of_isCover_sphere hη' hNP
        (hPs.trans sphere_subset_closedBall) hPneg hNc hPc
    rw [Matrix.l2_opNorm_def, LinearEquiv.trans_apply]
    refine h.trans (sup'_le _ _ fun i hi ↦ ?_)
    have hi' := le_sup' (fun j : N ×ˢ P ↦ ⟪v j, (S * toMatrix x * T).toEuclideanLin (u j)⟫)
      (mem_univ ⟨i, hi⟩)
    simpa only [Φ, u, v, LinearMap.coe_toContinuousLinearMap'] using hi'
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
