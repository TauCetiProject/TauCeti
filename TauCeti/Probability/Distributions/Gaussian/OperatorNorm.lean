/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.InnerProductSpace.BilinearNet
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Sum.Multivariate
import TauCeti.Probability.Distributions.Gaussian.SudakovFernique

/-!
# The operator norm of a Gaussian matrix

For `x` in `EuclideanSpace 𝕜 (m × n)`, `EuclideanSpace.toMatrix x` is the `m × n` matrix with
entries `x (i, j)`. Under the standard Gaussian measure on `EuclideanSpace ℝ (m × n)` its entries
are independent standard Gaussians. This file bounds the expectation of its `ℓ²` operator norm
(the norm of the scope `Matrix.Norms.L2Operator`):
`E ‖G‖ ≤ E ‖g‖ + E ‖h‖ ≤ √m + √n`, where `g` and `h` are standard Gaussian vectors of `ℝᵐ`
and `ℝⁿ`.

## Main results

* `TauCeti.Probability.integral_sup'_multivariateGaussian_add_le`: the expected coordinate
  maximum of a centred Gaussian vector is subadditive in the covariance matrix.
* `TauCeti.Probability.integral_sup'_inner_toEuclideanLin_toMatrix_le`: for finitely many pairs
  of unit vectors `(uₚ, vₚ)`, `E maxₚ ⟪vₚ, G uₚ⟫ ≤ E maxₚ ⟪uₚ, g⟫ + E maxₚ ⟪vₚ, h⟫`.
* `TauCeti.Probability.integral_opNorm_toMatrix_le_integral_norm_add_integral_norm`:
  `E ‖G‖ ≤ E ‖h‖ + E ‖g‖` for standard Gaussian vectors `h` of `ℝᵐ` and `g` of `ℝⁿ`.
* `TauCeti.Probability.integral_opNorm_toMatrix_le`: `E ‖G‖ ≤ √m + √n`.

The comparison of the bilinear process `⟪v, G u⟫` with `⟪u, g⟫ + ⟪v, h⟫` is the
Sudakov–Fernique inequality (`Matrix.PosSemidef.sudakov_fernique`): the covariance of the first
process is the entrywise product of the Gram matrices of the `uₚ` and of the `vₚ`, that of the
second their sum, and for unit vectors the increments of the first are dominated by those of the
second. The operator norm is then recovered from finite nets of the unit spheres
(`ContinuousLinearMap.one_sub_two_mul_opNorm_le_sup'_of_isCover_sphere`), the net of the target
sphere being symmetric so that maxima control absolute values.

## References

* R. Vershynin, *High-Dimensional Probability*, Cambridge University Press, 2018,
  Theorem 7.3.1 and Exercise 7.3.2.
* K. R. Davidson and S. J. Szarek, *Local operator theory, random matrices and Banach spaces*,
  Handbook of the Geometry of Banach Spaces, vol. 1, 2001, Theorem II.13.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Finset
open scoped Matrix Matrix.Norms.L2Operator RealInnerProductSpace NNReal

namespace EuclideanSpace

variable {𝕜 m n : Type*}

/-- The `m × n` matrix with entries `x (i, j)`, for `x` in `EuclideanSpace 𝕜 (m × n)`. -/
def toMatrix (x : EuclideanSpace 𝕜 (m × n)) : Matrix m n 𝕜 :=
  Matrix.of fun i j ↦ x (i, j)

@[simp]
theorem toMatrix_apply (x : EuclideanSpace 𝕜 (m × n)) (i : m) (j : n) :
    toMatrix x i j = x (i, j) :=
  (rfl)

/-- `toMatrix` is continuous for the entrywise topology of matrices. -/
theorem continuous_toMatrix [TopologicalSpace 𝕜] :
    Continuous (toMatrix : EuclideanSpace 𝕜 (m × n) → _) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ PiLp.continuous_apply 2 _ (i, j)

/-- The bilinear form `(u, v) ↦ ⟪v, toMatrix x u⟫` pairs `x` with the entries `vᵢ uⱼ`. -/
theorem inner_toEuclideanLin_toMatrix [Fintype m] [Fintype n] [DecidableEq n]
    (x : EuclideanSpace ℝ (m × n)) (u : EuclideanSpace ℝ n) (v : EuclideanSpace ℝ m) :
    ⟪v, (toMatrix x).toEuclideanLin u⟫ = ∑ q : m × n, v q.1 * u q.2 * x q := by
  simp [PiLp.inner_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.mul_sum,
    mul_comm, mul_assoc]

end EuclideanSpace

namespace TauCeti.Probability

open EuclideanSpace

variable {ι m n : Type*} [Fintype ι] [Fintype m] [Fintype n]

/-- The coordinate maximum is integrable under every centred Gaussian law. -/
private theorem integrable_sup'_multivariateGaussian [DecidableEq ι] [Nonempty ι]
    (S : Matrix ι ι ℝ) :
    Integrable (fun y : EuclideanSpace ℝ ι ↦ univ.sup' univ_nonempty (fun p ↦ y p))
      (multivariateGaussian 0 S) :=
  integrable_finset_sup' univ_nonempty fun i _ ↦ integrable_piLp_iff.1 IsGaussian.integrable_id i

/-- The expected coordinate maximum of a centred Gaussian vector is subadditive in the covariance:
a vector with covariance `S₁ + S₂` is the sum of independent vectors with covariances `S₁` and
`S₂`, and the maximum of a sum is at most the sum of the maxima. -/
theorem integral_sup'_multivariateGaussian_add_le [DecidableEq ι] [Nonempty ι]
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) :
    ∫ x, univ.sup' univ_nonempty (fun i ↦ x i) ∂multivariateGaussian 0 (S₁ + S₂) ≤
      (∫ x, univ.sup' univ_nonempty (fun i ↦ x i) ∂multivariateGaussian 0 S₁) +
        ∫ x, univ.sup' univ_nonempty (fun i ↦ x i) ∂multivariateGaussian 0 S₂ := by
  set F : EuclideanSpace ℝ ι → ℝ := fun x ↦ univ.sup' univ_nonempty (fun i ↦ x i)
  have hF := integrable_sup'_multivariateGaussian (ι := ι)
  have hconv := multivariateGaussian_conv_multivariateGaussian (0 : EuclideanSpace ℝ ι) 0 hS₁ hS₂
  rw [add_zero] at hconv
  have hint := hF (S₁ + S₂)
  rw [← hconv, Measure.conv] at hint ⊢
  rw [integral_map (by fun_prop) hint.aestronglyMeasurable]
  have hint₂ := (integrable_map_measure hint.aestronglyMeasurable (by fun_prop)).mp hint
  have hfst := (hF S₁).comp_fst (multivariateGaussian 0 S₂)
  have hsnd := (hF S₂).comp_snd (multivariateGaussian 0 S₁)
  calc ∫ z, F (z.1 + z.2) ∂(multivariateGaussian 0 S₁).prod (multivariateGaussian 0 S₂)
      ≤ ∫ z, (F z.1 + F z.2) ∂(multivariateGaussian 0 S₁).prod (multivariateGaussian 0 S₂) :=
        integral_mono hint₂ (hfst.add hsnd) fun z ↦ sup'_le _ _ fun i _ ↦
          add_le_add (le_sup' (fun i ↦ z.1 i) (mem_univ i)) (le_sup' (fun i ↦ z.2 i) (mem_univ i))
    _ = _ := by
      have h₁ := integral_fun_fst (μ := multivariateGaussian 0 S₁)
        (ν := multivariateGaussian 0 S₂) F
      have h₂ := integral_fun_snd (μ := multivariateGaussian 0 S₁)
        (ν := multivariateGaussian 0 S₂) F
      simp only [probReal_univ, one_smul] at h₁ h₂
      rw [integral_add hfst hsnd]
      exact congrArg₂ (· + ·) h₁ h₂

/-- The image of a standard Gaussian vector under a matrix `L` has law `N(0, L Lᵀ)`, so its
expected coordinate maximum is that of `N(0, L Lᵀ)`. -/
private theorem integral_sup'_toEuclideanLin_stdGaussian {k : Type*} [Fintype k] [DecidableEq k]
    [DecidableEq ι] [Nonempty ι] (L : Matrix ι k ℝ) :
    ∫ z, univ.sup' univ_nonempty (fun p ↦ L.toEuclideanLin z p) ∂stdGaussian (EuclideanSpace ℝ k) =
      ∫ y, univ.sup' univ_nonempty (fun p ↦ y p) ∂multivariateGaussian 0 (L * L.transpose) := by
  have h := map_affine_multivariateGaussian 0 Matrix.PosSemidef.one L 0
  simp only [map_zero, add_zero, Matrix.mul_one, multivariateGaussian_zero_one] at h
  rw [← h, integral_map (by fun_prop)
    (h ▸ (integrable_sup'_multivariateGaussian _).aestronglyMeasurable)]

omit [Fintype ι] in
/-- The matrix whose rows are the vectors `w p` maps `z` to the vector of inner products
`⟪w p, z⟫`. -/
private theorem toEuclideanLin_of_apply {k : Type*} [Fintype k] [DecidableEq k]
    (w : ι → EuclideanSpace ℝ k) (z : EuclideanSpace ℝ k) (p : ι) :
    (Matrix.of fun p j ↦ w p j).toEuclideanLin z p = ⟪w p, z⟫ := by
  simp [PiLp.inner_apply, Matrix.mulVec, dotProduct, mul_comm]

omit [Fintype ι] in
/-- The matrix whose rows are the vectors `w p`, times its transpose, is the Gram matrix of
`w`. -/
private theorem of_mul_transpose_of {k : Type*} [Fintype k] (w : ι → EuclideanSpace ℝ k) :
    (Matrix.of fun p j ↦ w p j) * (Matrix.of fun p j ↦ w p j).transpose = Matrix.gram ℝ w := by
  ext p q
  simp [Matrix.mul_apply, Matrix.gram_apply, PiLp.inner_apply, mul_comm]

omit [Fintype ι] in
/-- The covariance of the bilinear process `⟪v p, G (u p)⟫` is the entrywise product of the Gram
matrices of `u` and of `v`. -/
private theorem faceSplit_mul_transpose (u : ι → EuclideanSpace ℝ n) (v : ι → EuclideanSpace ℝ m) :
    (Matrix.of fun p (q : m × n) ↦ v p q.1 * u p q.2) *
        (Matrix.of fun p (q : m × n) ↦ v p q.1 * u p q.2).transpose =
      Matrix.gram ℝ u ⊙ Matrix.gram ℝ v := by
  ext p q
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.hadamard_apply, Matrix.gram_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    by ring)

omit [Fintype ι] in
/-- For unit vectors, the increments of the covariance `gram u ⊙ gram v` are at most those of
`gram u + gram v`: with `a = ⟪u p, u q⟫ ≤ 1` and `b = ⟪v p, v q⟫ ≤ 1` they read
`2 - 2 a b ≤ 4 - 2 a - 2 b`. -/
private theorem hadamard_gram_increment_le (u : ι → EuclideanSpace ℝ n)
    (v : ι → EuclideanSpace ℝ m) (hu : ∀ p, ‖u p‖ = 1) (hv : ∀ p, ‖v p‖ = 1) (p q : ι) :
    (Matrix.gram ℝ u ⊙ Matrix.gram ℝ v) p p + (Matrix.gram ℝ u ⊙ Matrix.gram ℝ v) q q -
        2 * (Matrix.gram ℝ u ⊙ Matrix.gram ℝ v) p q ≤
      (Matrix.gram ℝ u + Matrix.gram ℝ v) p p + (Matrix.gram ℝ u + Matrix.gram ℝ v) q q -
        2 * (Matrix.gram ℝ u + Matrix.gram ℝ v) p q := by
  have ha : ⟪u p, u q⟫ ≤ 1 := by simpa [hu] using real_inner_le_norm (u p) (u q)
  have hb : ⟪v p, v q⟫ ≤ 1 := by simpa [hv] using real_inner_le_norm (v p) (v q)
  simp only [Matrix.hadamard_apply, Matrix.add_apply, Matrix.gram_apply,
    real_inner_self_eq_norm_sq, hu, hv]
  nlinarith [mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hb)]

/-- **Gaussian comparison for the bilinear process of a Gaussian matrix** (Vershynin, proof of
Theorem 7.3.1). For finitely many pairs of unit vectors `uₚ ∈ ℝⁿ`, `vₚ ∈ ℝᵐ`, the expected
maximum of `⟪vₚ, G uₚ⟫` over `p`, for `G` with independent standard Gaussian entries, is at most
the expected maximum of `⟪uₚ, g⟫` plus that of `⟪vₚ, h⟫`, for standard Gaussian vectors `g` and
`h`. -/
theorem integral_sup'_inner_toEuclideanLin_toMatrix_le [Nonempty ι] [DecidableEq n]
    (u : ι → EuclideanSpace ℝ n) (v : ι → EuclideanSpace ℝ m) (hu : ∀ p, ‖u p‖ = 1)
    (hv : ∀ p, ‖v p‖ = 1) :
    ∫ x, univ.sup' univ_nonempty (fun p ↦ ⟪v p, (toMatrix x).toEuclideanLin (u p)⟫)
        ∂stdGaussian (EuclideanSpace ℝ (m × n)) ≤
      (∫ g, univ.sup' univ_nonempty (fun p ↦ ⟪u p, g⟫) ∂stdGaussian (EuclideanSpace ℝ n)) +
        ∫ h, univ.sup' univ_nonempty (fun p ↦ ⟪v p, h⟫) ∂stdGaussian (EuclideanSpace ℝ m) := by
  classical
  have hgu := Matrix.posSemidef_gram ℝ u
  have hgv := Matrix.posSemidef_gram ℝ v
  have h₁ (x : EuclideanSpace ℝ (m × n)) (p : ι) :
      (Matrix.of fun p (q : m × n) ↦ v p q.1 * u p q.2).toEuclideanLin x p =
        ⟪v p, (toMatrix x).toEuclideanLin (u p)⟫ := by
    simp [inner_toEuclideanLin_toMatrix, Matrix.mulVec, dotProduct]
  calc ∫ x, univ.sup' univ_nonempty (fun p ↦ ⟪v p, (toMatrix x).toEuclideanLin (u p)⟫)
        ∂stdGaussian (EuclideanSpace ℝ (m × n))
      = ∫ y, univ.sup' univ_nonempty (fun p ↦ y p)
          ∂multivariateGaussian 0 (Matrix.gram ℝ u ⊙ Matrix.gram ℝ v) := by
        rw [← faceSplit_mul_transpose, ← integral_sup'_toEuclideanLin_stdGaussian]
        simp only [h₁]
    _ ≤ ∫ y, univ.sup' univ_nonempty (fun p ↦ y p)
          ∂multivariateGaussian 0 (Matrix.gram ℝ u + Matrix.gram ℝ v) :=
        (hgu.add hgv).sudakov_fernique (hadamard_gram_increment_le u v hu hv)
    _ ≤ (∫ y, univ.sup' univ_nonempty (fun p ↦ y p) ∂multivariateGaussian 0 (Matrix.gram ℝ u)) +
          ∫ y, univ.sup' univ_nonempty (fun p ↦ y p) ∂multivariateGaussian 0 (Matrix.gram ℝ v) :=
        integral_sup'_multivariateGaussian_add_le hgu hgv
    _ = _ := by
      rw [← of_mul_transpose_of u, ← of_mul_transpose_of v,
        ← integral_sup'_toEuclideanLin_stdGaussian, ← integral_sup'_toEuclideanLin_stdGaussian]
      simp only [toEuclideanLin_of_apply]

/-- The expected maximum of `⟪w p, g⟫` over unit vectors `w p` is at most the mean radius of the
standard Gaussian vector `g`. -/
private theorem integral_sup'_inner_le_integral_norm {k : Type*} [Fintype k] [Nonempty ι]
    (w : ι → EuclideanSpace ℝ k) (hw : ∀ p, ‖w p‖ = 1) :
    ∫ g, univ.sup' univ_nonempty (fun p ↦ ⟪w p, g⟫) ∂stdGaussian (EuclideanSpace ℝ k) ≤
      ∫ g, ‖g‖ ∂stdGaussian (EuclideanSpace ℝ k) :=
  integral_mono (integrable_finset_sup' univ_nonempty fun p _ ↦
      IsGaussian.integrable_id.const_inner (w p)) IsGaussian.integrable_id.norm fun g ↦
    sup'_le _ _ fun p _ ↦ by simpa [hw p] using real_inner_le_norm (w p) g

/-- The net bound integrated: for every `η ∈ (0, 1/2)`, `(1 - 2η) E ‖G‖ ≤ E ‖h‖ + E ‖g‖`. -/
private theorem one_sub_two_mul_integral_opNorm_toMatrix_le [DecidableEq n] [Nonempty m]
    [Nonempty n] {η : ℝ≥0} (hη0 : 0 < η) (hη1 : η < 1 / 2) :
    (1 - 2 * (η : ℝ)) * ∫ x, ‖toMatrix x‖ ∂stdGaussian (EuclideanSpace ℝ (m × n)) ≤
      (∫ y, ‖y‖ ∂stdGaussian (EuclideanSpace ℝ m)) +
        ∫ z, ‖z‖ ∂stdGaussian (EuclideanSpace ℝ n) := by
  classical
  obtain ⟨N, hNs, hN, -⟩ := TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℝ n) hη0.ne'
  obtain ⟨P, hPs, hPc, hPneg⟩ :=
    TauCeti.exists_finset_isCover_sphere_neg_mem (E := EuclideanSpace ℝ m) hη0.ne'
  have hNP : (N ×ˢ P).Nonempty := by
    obtain ⟨i⟩ := ‹Nonempty n›
    obtain ⟨j⟩ := ‹Nonempty m›
    refine Nonempty.product ?_ ?_
    · exact_mod_cast hN.nonempty ⟨EuclideanSpace.single i 1, by simp⟩
    · exact_mod_cast hPc.nonempty ⟨EuclideanSpace.single j 1, by simp⟩
  have : Nonempty (N ×ˢ P) := hNP.to_subtype
  let u : N ×ˢ P → EuclideanSpace ℝ n := fun p ↦ p.val.1
  let v : N ×ˢ P → EuclideanSpace ℝ m := fun p ↦ p.val.2
  have hu (p : N ×ˢ P) : ‖u p‖ = 1 :=
    mem_sphere_zero_iff_norm.1 (hNs (mem_product.1 p.property).1)
  have hv (p : N ×ˢ P) : ‖v p‖ = 1 :=
    mem_sphere_zero_iff_norm.1 (hPs (mem_product.1 p.property).2)
  set Φ : EuclideanSpace ℝ (m × n) → ℝ := fun x ↦
    univ.sup' univ_nonempty fun p ↦ ⟪v p, (toMatrix x).toEuclideanLin (u p)⟫
  have hpt (x : EuclideanSpace ℝ (m × n)) : (1 - 2 * (η : ℝ)) * ‖toMatrix x‖ ≤ Φ x := by
    have hT := (LinearMap.toContinuousLinearMap (toMatrix x).toEuclideanLin
      ).one_sub_two_mul_opNorm_le_sup'_of_isCover_sphere hη1 hNP
      (hPs.trans sphere_subset_closedBall) hPneg hN hPc
    rw [Matrix.l2_opNorm_def, LinearEquiv.trans_apply]
    refine hT.trans (sup'_le _ _ fun p hp ↦ ?_)
    have h := le_sup' (fun p : N ×ˢ P ↦ ⟪v p, (toMatrix x).toEuclideanLin (u p)⟫)
      (mem_univ ⟨p, hp⟩)
    simpa only [u, v, LinearMap.coe_toContinuousLinearMap'] using h
  have hΦ : Integrable Φ (stdGaussian (EuclideanSpace ℝ (m × n))) := by
    refine integrable_finset_sup' univ_nonempty fun p _ ↦ ?_
    simp only [inner_toEuclideanLin_toMatrix]
    exact integrable_finsetSum _ fun q _ ↦
      (integrable_piLp_iff.1 IsGaussian.integrable_id q).const_mul _
  have hden : 0 ≤ 1 - 2 * (η : ℝ) := by
    have : (η : ℝ) < 1 / 2 := by exact_mod_cast hη1
    linarith
  have hint : Integrable (fun x ↦ (1 - 2 * (η : ℝ)) * ‖toMatrix x‖)
      (stdGaussian (EuclideanSpace ℝ (m × n))) :=
    hΦ.mono'
      ((continuous_const.mul (continuous_norm.comp continuous_toMatrix)).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg hden (norm_nonneg _))]
        exact hpt x)
  rw [← integral_const_mul, add_comm]
  calc ∫ x, (1 - 2 * (η : ℝ)) * ‖toMatrix x‖ ∂stdGaussian (EuclideanSpace ℝ (m × n))
      ≤ ∫ x, Φ x ∂stdGaussian (EuclideanSpace ℝ (m × n)) := integral_mono hint hΦ hpt
    _ ≤ _ := integral_sup'_inner_toEuclideanLin_toMatrix_le u v hu hv
    _ ≤ _ := add_le_add (integral_sup'_inner_le_integral_norm u hu)
        (integral_sup'_inner_le_integral_norm v hv)

/-- **Operator norm of a Gaussian matrix**, sharp form (Vershynin, Theorem 7.3.1). For `G` with
independent standard Gaussian entries, `E ‖G‖ ≤ E ‖h‖ + E ‖g‖`, where `h` and `g` are standard
Gaussian vectors of `ℝᵐ` and `ℝⁿ`; the norm is the `ℓ²` operator norm. -/
theorem integral_opNorm_toMatrix_le_integral_norm_add_integral_norm [DecidableEq n] :
    ∫ x, ‖toMatrix x‖ ∂stdGaussian (EuclideanSpace ℝ (m × n)) ≤
      (∫ y, ‖y‖ ∂stdGaussian (EuclideanSpace ℝ m)) +
        ∫ z, ‖z‖ ∂stdGaussian (EuclideanSpace ℝ n) := by
  set C := (∫ y, ‖y‖ ∂stdGaussian (EuclideanSpace ℝ m)) +
    ∫ z, ‖z‖ ∂stdGaussian (EuclideanSpace ℝ n)
  set X := ∫ x, ‖toMatrix x‖ ∂stdGaussian (EuclideanSpace ℝ (m × n))
  have hC : 0 ≤ C :=
    add_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) (integral_nonneg fun _ ↦ norm_nonneg _)
  -- Without rows or without columns the matrix is zero.
  by_cases hmn : IsEmpty m ∨ IsEmpty n
  · have h0 (x : EuclideanSpace ℝ (m × n)) : ‖toMatrix x‖ = 0 := by
      have : Subsingleton (Matrix m n ℝ) := by
        rcases hmn with h | h <;> infer_instance
      rw [Subsingleton.elim (toMatrix x) 0, norm_zero]
    simpa [X, h0] using hC
  have : Nonempty m := not_isEmpty_iff.1 fun h ↦ hmn (.inl h)
  have : Nonempty n := not_isEmpty_iff.1 fun h ↦ hmn (.inr h)
  -- Let `η → 0` in `(1 - 2η) X ≤ C`: for `X > C`, the choice `η = (X - C) / (4 X)` fails.
  by_contra hXC
  rw [not_le] at hXC
  have hX : 0 < X := hC.trans_lt hXC
  set η : ℝ := (X - C) / (4 * X)
  have hη0 : 0 < η := div_pos (sub_pos.2 hXC) (by positivity)
  have hη1 : η < 1 / 2 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have key := one_sub_two_mul_integral_opNorm_toMatrix_le (m := m) (n := n)
    (Real.toNNReal_pos.2 hη0) (by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hη0.le]
      simpa using hη1)
  rw [Real.coe_toNNReal _ hη0.le] at key
  have h2 : 2 * η * X = (X - C) / 2 := by
    simp only [η]
    field_simp
    ring
  nlinarith

/-- **Operator norm of a Gaussian matrix** (Vershynin, Theorem 7.3.1; Davidson–Szarek,
Theorem II.13). An `m × n` matrix `G` with independent standard Gaussian entries has
`E ‖G‖ ≤ √m + √n` for its `ℓ²` operator norm. -/
theorem integral_opNorm_toMatrix_le [DecidableEq n] :
    ∫ x, ‖toMatrix x‖ ∂stdGaussian (EuclideanSpace ℝ (m × n)) ≤
      √(Fintype.card m) + √(Fintype.card n) := by
  refine integral_opNorm_toMatrix_le_integral_norm_add_integral_norm.trans (add_le_add ?_ ?_)
  · simpa using integral_norm_stdGaussian_le (EuclideanSpace ℝ m)
  · simpa using integral_norm_stdGaussian_le (EuclideanSpace ℝ n)

end TauCeti.Probability
