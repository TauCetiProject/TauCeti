/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.RowMajor
public import TauCeti.Probability.Distributions.Gaussian.Width
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.InnerProductSpace.Gram.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.EuclideanLin.Rows
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.FiniteExtrema
import TauCeti.Order.MinCoord
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Gaussian.Gordon
import TauCeti.Probability.Distributions.Gaussian.Sum.Multivariate
import TauCeti.Probability.RandomMatrices.Ginibre.OperatorNorm

/-!
# Gordon's lower bound on a subset of the sphere

For a standard Gaussian matrix `G` and a nonempty set `K` of unit vectors,
`E inf_{u ∈ K} ‖G u‖ ≥ E ‖h‖ - w(K)`, where `h` is standard Gaussian in the target space
and `w` is Gaussian width. For the whole sphere this bounds the smallest singular value.

The finite comparison uses `TauCeti.Probability.gordon_integral` on the arrays
`⟪v, h⟫ - ⟪u, g⟫` and `⟪v, G u⟫ + γ`. The independent standard normal `γ` equalizes the
variances without changing the expected min–max. As in the operator norm comparison
(`TauCeti.Probability.integral_sup'_inner_toEuclideanLin_toMatrix_le`), the bilinear array
has covariance the entrywise product of two Gram matrices. Finite samples of
dense sequences suffice even if `K` is not closed or measurable.

## References

* Y. Gordon, *On Milman's inequality and random subspaces which escape through a mesh in ℝⁿ*
  (1988).
* K. R. Davidson and S. J. Szarek, *Local operator theory, random matrices and Banach spaces*,
  Handbook of the Geometry of Banach Spaces, vol. 1 (2001), proof of Theorem II.13.
-/

public section

open MeasureTheory ProbabilityTheory Finset EuclideanSpace Metric TopologicalSpace
open scoped Matrix Matrix.Norms.L2Operator RealInnerProductSpace

namespace TauCeti.Probability

variable {m n : Type*} [Fintype m] [Fintype n]

section Finite

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]

/-- Realize the min–max with a sum of covariances using two independent standard vectors. -/
private theorem integral_inf'_sup'_add_cov [DecidableEq ι] [DecidableEq κ]
    [DecidableEq m] [DecidableEq n] (A : Matrix (ι × κ) m ℝ) (B : Matrix (ι × κ) n ℝ) :
    ∫ z, univ.inf' univ_nonempty (fun i ↦ univ.sup' univ_nonempty fun j ↦ z (i, j))
        ∂multivariateGaussian 0 (A * Aᵀ + B * Bᵀ) =
      ∫ x, ∫ y, univ.inf' univ_nonempty (fun i ↦ univ.sup' univ_nonempty fun j ↦
        A.toEuclideanLin x (i, j) + B.toEuclideanLin y (i, j))
          ∂stdGaussian (EuclideanSpace ℝ n) ∂stdGaussian (EuclideanSpace ℝ m) := by
  let F (z : EuclideanSpace ℝ (ι × κ)) :=
    univ.inf' univ_nonempty (fun i ↦ univ.sup' univ_nonempty fun j ↦ z (i, j))
  have hI : Integrable F (multivariateGaussian 0 (A * Aᵀ + B * Bᵀ)) := by
    let f (i : ι) (z : EuclideanSpace ℝ (ι × κ)) := univ.sup' univ_nonempty fun j ↦ z (i, j)
    have hi (i : ι) : Integrable (f i) (multivariateGaussian 0 (A * Aᵀ + B * Bᵀ)) :=
      integrable_finset_sup' _ fun j _ ↦ integrable_piLp_iff.1 IsGaussian.integrable_id (i, j)
    have h := Finset.inf'_induction (p := fun g ↦ Integrable g _) univ_nonempty f
      (fun _ h _ h' ↦ h.inf h') (fun i _ ↦ hi i)
    exact h.congr (.of_forall fun z ↦ Finset.inf'_apply _ _ _)
  simpa only [F, PiLp.add_apply] using
    A.integral_multivariateGaussian_mul_transpose_add_mul_transpose B hI

/-- The expected min–max of the separated array is the difference of the expected maxima. -/
private theorem integral_inf'_sup'_gram_add_gram [DecidableEq ι] [DecidableEq κ]
    (u : ι → EuclideanSpace ℝ n) (v : κ → EuclideanSpace ℝ m) :
    ∫ z, univ.inf' univ_nonempty (fun i ↦ univ.sup' univ_nonempty fun j ↦ z (i, j))
        ∂multivariateGaussian 0 (Matrix.gram ℝ (fun p : ι × κ ↦ v p.2) +
          Matrix.gram ℝ (fun p : ι × κ ↦ u p.1)) =
      (∫ h, univ.sup' univ_nonempty (fun j ↦ ⟪v j, h⟫) ∂stdGaussian (EuclideanSpace ℝ m)) -
        ∫ g, univ.sup' univ_nonempty (fun i ↦ ⟪u i, g⟫) ∂stdGaussian (EuclideanSpace ℝ n) := by
  classical
  have hneg : Matrix.gram ℝ (fun p : ι × κ ↦ u p.1) =
      Matrix.gram ℝ (fun p : ι × κ ↦ -u p.1) := by ext; simp
  rw [hneg, ← Matrix.of_mul_transpose_of_eq_gram, ← Matrix.of_mul_transpose_of_eq_gram,
    integral_inf'_sup'_add_cov]
  let U (g : EuclideanSpace ℝ n) := univ.sup' univ_nonempty fun i ↦ ⟪u i, g⟫
  let V (h : EuclideanSpace ℝ m) := univ.sup' univ_nonempty fun j ↦ ⟪v j, h⟫
  have hU : Integrable U (stdGaussian _) :=
    integrable_finset_sup' _ fun i _ ↦ IsGaussian.integrable_id.const_inner (u i)
  have hV : Integrable V (stdGaussian _) :=
    integrable_finset_sup' _ fun j _ ↦ IsGaussian.integrable_id.const_inner (v j)
  have hsep (h : EuclideanSpace ℝ m) (g : EuclideanSpace ℝ n) :
      univ.inf' univ_nonempty (fun i ↦
        univ.sup' univ_nonempty (fun j ↦ ⟪v j, h⟫) - ⟪u i, g⟫) = V h - U g := by
    apply le_antisymm
    · obtain ⟨i, hi, hmax⟩ := exists_mem_eq_sup' univ_nonempty (fun i ↦ ⟪u i, g⟫)
      rw [show U g = ⟪u i, g⟫ from hmax]
      exact inf'_le (fun k ↦ V h - ⟪u k, g⟫) hi
    · exact le_inf' _ _ fun i hi ↦ sub_le_sub_left (le_sup' (fun k ↦ ⟪u k, g⟫) hi) (V h)
  simp only [Matrix.toEuclideanLin_of_apply, inner_neg_left, ← Finset.sup'_add]
  simp_rw [← sub_eq_add_neg, hsep, integral_sub (integrable_const _) hU]
  simp only [integral_const, probReal_univ, one_smul]
  rw [integral_sub hV (integrable_const _)]
  simp [U, V]

/-- The extra common Gaussian shift has mean zero. The maximum over target directions is
bounded by the norm of the matrix image in each row. -/
private theorem integral_inf'_sup'_gram_hadamard_add_le [DecidableEq ι] [DecidableEq κ]
    [DecidableEq n] (u : ι → EuclideanSpace ℝ n) (v : κ → EuclideanSpace ℝ m)
    (hv : ∀ j, ‖v j‖ ≤ 1) (w : EuclideanSpace ℝ n) :
    ∫ z, univ.inf' univ_nonempty (fun i ↦ univ.sup' univ_nonempty fun j ↦ z (i, j))
        ∂multivariateGaussian 0 (Matrix.gram ℝ (fun p : ι × κ ↦ u p.1) ⊙
          Matrix.gram ℝ (fun p : ι × κ ↦ v p.2) + Matrix.gram ℝ (fun _ : ι × κ ↦ w)) ≤
      ∫ x, univ.inf' univ_nonempty (fun i ↦ ‖(toMatrix x).toEuclideanLin (u i)‖)
        ∂stdGaussian (EuclideanSpace ℝ (m × n)) := by
  classical
  rw [← Matrix.of_mul_transpose_of_eq_gram_hadamard_gram, ← Matrix.of_mul_transpose_of_eq_gram,
    integral_inf'_sup'_add_cov]
  let A := Matrix.of fun p : ι × κ ↦ fun q : m × n ↦ v p.2 q.1 * u p.1 q.2
  have hA (x : EuclideanSpace ℝ (m × n)) (i : ι) (j : κ) :
      A.toEuclideanLin x (i, j) = ⟪v j, (toMatrix x).toEuclideanLin (u i)⟫ := by
    simp [A, Matrix.inner_toEuclideanLin_eq_sum_prod, Matrix.mulVec, dotProduct]
  let R (x : EuclideanSpace ℝ (m × n)) (i : ι) := ‖(toMatrix x).toEuclideanLin (u i)‖
  have hR (x) : 0 ≤ univ.inf' univ_nonempty (R x) := le_inf' _ _ fun _ _ ↦ norm_nonneg _
  have hI : Integrable (fun x ↦ univ.inf' univ_nonempty (R x)) (stdGaussian _) := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    refine (integrable_l2_opNorm_toMatrix.mul_const ‖u i‖).mono' (Continuous.aestronglyMeasurable
      (Continuous.finset_inf'_apply _ fun j _ ↦ (continuous_toEuclideanLin_toMatrix (u j)).norm))
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (hR x)]
    exact (inf'_le (R x) (mem_univ i)).trans ((toMatrix x).l2_opNorm_mulVec (u i))
  refine TauCeti.MeasureTheory.integral_mono_of_integral_nonneg (.of_forall fun x ↦ ?_) hI
    (integral_nonneg hR)
  dsimp only
  simp only [Matrix.toEuclideanLin_of_apply, ← Finset.sup'_add]
  let M (i : ι) := univ.sup' univ_nonempty fun j ↦ A.toEuclideanLin x (i, j)
  have hshift (y : EuclideanSpace ℝ n) : univ.inf' univ_nonempty (fun i ↦ M i + ⟪w, y⟫) =
      univ.inf' univ_nonempty M + ⟪w, y⟫ := by
    simpa only [minCoord_def] using minCoord_add M ⟪w, y⟫
  have hw : Integrable (fun y ↦ ⟪w, y⟫) (stdGaussian _) := IsGaussian.integrable_id.const_inner w
  have hz : ∫ y, ⟪w, y⟫ ∂stdGaussian _ = 0 := integral_strongDual_stdGaussian (innerSL ℝ w)
  dsimp only [M, A] at hshift
  simp_rw [hshift]
  rw [integral_add (integrable_const _) hw, hz, add_zero, integral_const, probReal_univ, one_smul]
  refine le_inf' _ _ fun i hi ↦ (inf'_le M hi).trans (sup'_le _ _ fun j _ ↦ ?_)
  rw [hA]
  exact (real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hv j))

/-- **Finite Gordon comparison for a Gaussian matrix.** For unit vectors `u i` and `v j`,
the expected minimum length of `G (u i)` is at least the expected maximum of `⟪v j, h⟫`
minus that of `⟪u i, g⟫`, with standard Gaussian vectors `h` and `g`. -/
theorem integral_sup'_inner_sub_integral_sup'_inner_le_integral_inf'_norm_toEuclideanLin_toMatrix
    [DecidableEq n] (u : ι → EuclideanSpace ℝ n) (v : κ → EuclideanSpace ℝ m)
    (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ j, ‖v j‖ = 1) :
    (∫ h, univ.sup' univ_nonempty (fun j ↦ ⟪v j, h⟫) ∂stdGaussian (EuclideanSpace ℝ m)) -
        (∫ g, univ.sup' univ_nonempty (fun i ↦ ⟪u i, g⟫) ∂stdGaussian (EuclideanSpace ℝ n)) ≤
      ∫ x, univ.inf' univ_nonempty (fun i ↦ ‖(toMatrix x).toEuclideanLin (u i)‖)
        ∂stdGaussian (EuclideanSpace ℝ (m × n)) := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let U (p : ι × κ) := u p.1
  let V (p : ι × κ) := v p.2
  let W (_ : ι × κ) := u i₀
  have hU := Matrix.posSemidef_gram ℝ U
  have hV := Matrix.posSemidef_gram ℝ V
  rw [← integral_inf'_sup'_gram_add_gram u v, add_comm (Matrix.gram ℝ V)]
  refine le_trans (gordon_integral (hU.add hV)
    ((hU.hadamard hV).add (Matrix.posSemidef_gram ℝ W)) ?_ ?_ ?_)
    (integral_inf'_sup'_gram_hadamard_add_le u v (fun j ↦ (hv j).le) (u i₀))
  · intro p
    simp [U, V, W, hu, hv]
  · intro i j k
    simp [U, V, W, hu, hv, add_comm]
  · intro i l _ j k
    have h := Matrix.gram_hadamard_gram_increment_le_gram_add_gram_increment
      (u := U) (v := V) (fun p ↦ hu p.1) (fun p ↦ hv p.2) (i, j) (l, k)
    simp only [Matrix.add_apply, Matrix.gram_apply, Matrix.hadamard_apply, W] at h ⊢
    linarith

end Finite

/-- **Gordon's bound on a subset of the sphere.** For any nonempty set `K` of unit vectors,
the expected infimum of `‖G u‖` over `K` for a standard Gaussian matrix `G` is at least the
expected norm of a standard Gaussian in the target space minus the Gaussian width of `K`. -/
theorem integral_norm_sub_gaussianWidth_le_integral_iInf [DecidableEq n]
    {K : Set (EuclideanSpace ℝ n)} (hne : K.Nonempty) (hK : K ⊆ sphere 0 1) :
    (∫ h, ‖h‖ ∂stdGaussian (EuclideanSpace ℝ m)) - K.gaussianWidth ≤
      ∫ x, ⨅ u : K, ‖(toMatrix x).toEuclideanLin u‖ ∂stdGaussian (EuclideanSpace ℝ (m × n)) := by
  have := hne.to_subtype
  have hu (a : K) : ‖a.val‖ = 1 := mem_sphere_zero_iff_norm.mp (hK a.property)
  have hU := (denseRange_denseSeq K).tendsto_integral_sup'_inner_gaussianWidth
    (isBounded_sphere.subset hK)
  cases isEmpty_or_nonempty m with
  | inl hm =>
    have hz (h : EuclideanSpace ℝ m) : ‖h‖ = 0 := norm_eq_zero.mpr (Subsingleton.elim _ _)
    simp [hz, Set.gaussianWidth_nonneg (isBounded_sphere.subset hK)]
  | inr hm =>
    let S := sphere (0 : EuclideanSpace ℝ m) 1
    have : Nonempty S := (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype
    have hv (a : S) : ‖a.val‖ = 1 := mem_sphere_zero_iff_norm.mp a.property
    have hV := (denseRange_denseSeq S).tendsto_integral_sup'_inner_gaussianWidth isBounded_sphere
    have hS : S.gaussianWidth = ∫ h, ‖h‖ ∂stdGaussian (EuclideanSpace ℝ m) := by
      simpa [S, integral_norm_stdGaussian] using
        (⊤ : Submodule ℝ (EuclideanSpace ℝ m)).gaussianWidth_inter_sphere
    rw [hS] at hV
    have hG := (denseRange_denseSeq K).tendsto_integral_inf'_ciInf
      (f := fun x a ↦ ‖(toMatrix x).toEuclideanLin a.val‖)
      (fun a ↦ (continuous_toEuclideanLin_toMatrix a.val).norm.aestronglyMeasurable)
      (.of_forall fun x ↦ by fun_prop) (integrable_l2_opNorm_toMatrix (m := m))
      (.of_forall fun x a ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact ((toMatrix x).l2_opNorm_mulVec a.val).trans_eq (by simp [hu]))
    exact le_of_tendsto_of_tendsto' (hV.sub hU) hG fun k ↦
        integral_sup'_inner_sub_integral_sup'_inner_le_integral_inf'_norm_toEuclideanLin_toMatrix
          (fun i : Fin (k + 1) ↦ (denseSeq K i).val) (fun j : Fin (k + 1) ↦ (denseSeq S j).val)
          (fun _ ↦ hu _) (fun _ ↦ hv _)

end TauCeti.Probability
