/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Analysis.Matrix.EuclideanLin.ToMatrix
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.InnerProductSpace.BilinearNet
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Integrable
import TauCeti.Probability.Distributions.Gaussian.Sum.Multivariate
import TauCeti.Probability.Distributions.Gaussian.SudakovFernique

/-!
# The operator norm of a Gaussian matrix

Under the standard Gaussian measure on `EuclideanSpace ℝ (m × n)`, the entries of the reshaped
matrix `EuclideanSpace.toMatrix x` are independent standard Gaussians. This file bounds the
expectation of its `ℓ²` operator norm (the norm of the scope `Matrix.Norms.L2Operator`):
`E ‖G‖ ≤ E ‖h‖ + E ‖g‖ ≤ √m + √n`, where `h` and `g` are standard Gaussian vectors of `ℝᵐ`
and `ℝⁿ`.

## Main results

* `TauCeti.Probability.integral_sup'_inner_toEuclideanLin_toMatrix_le`: for finitely many pairs
  of unit vectors `(uₚ, vₚ)` with `uₚ ∈ ℝⁿ` and `vₚ ∈ ℝᵐ`,
  `E maxₚ ⟪vₚ, G uₚ⟫ ≤ E maxₚ ⟪uₚ, g⟫ + E maxₚ ⟪vₚ, h⟫`.
* `TauCeti.Probability.integral_l2_opNorm_toMatrix_le_integral_norm_add_integral_norm`:
  `E ‖G‖ ≤ E ‖h‖ + E ‖g‖`.
* `TauCeti.Probability.integral_l2_opNorm_toMatrix_le`: `E ‖G‖ ≤ √m + √n`.

The comparison of the bilinear process `⟪v, G u⟫` with `⟪u, g⟫ + ⟪v, h⟫` is the
Sudakov–Fernique inequality (`Matrix.PosSemidef.sudakov_fernique`): the covariance of the first
process is the entrywise product of the Gram matrices of the `uₚ` and of the `vₚ`
(`Matrix.of_mul_transpose_of_eq_gram_hadamard_gram`), that of the second their sum
(`TauCeti.Probability.integral_sup'_multivariateGaussian_add_le`), and for unit vectors the
increments of the first are dominated by those of the second. The operator norm is then
recovered from finite nets of the unit spheres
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

namespace TauCeti.Probability

open EuclideanSpace

variable {ι m n : Type*} [Fintype ι] [Fintype m] [Fintype n]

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
the expected maximum of `⟪uₚ, g⟫` plus that of `⟪vₚ, h⟫`, for standard Gaussian vectors `g` of
`ℝⁿ` and `h` of `ℝᵐ`. -/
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
    simp [Matrix.inner_toEuclideanLin_eq_sum_prod, Matrix.mulVec, dotProduct]
  calc ∫ x, univ.sup' univ_nonempty (fun p ↦ ⟪v p, (toMatrix x).toEuclideanLin (u p)⟫)
        ∂stdGaussian (EuclideanSpace ℝ (m × n))
      = ∫ y, univ.sup' univ_nonempty (fun p ↦ y p)
          ∂multivariateGaussian 0 (Matrix.gram ℝ u ⊙ Matrix.gram ℝ v) := by
        rw [← Matrix.of_mul_transpose_of_eq_gram_hadamard_gram,
          ← integral_comp_toEuclideanLin_stdGaussian _ IsGaussian.integrable_sup'_apply.1]
        simp only [h₁]
    _ ≤ ∫ y, univ.sup' univ_nonempty (fun p ↦ y p)
          ∂multivariateGaussian 0 (Matrix.gram ℝ u + Matrix.gram ℝ v) :=
        (hgu.add hgv).sudakov_fernique (hadamard_gram_increment_le u v hu hv)
    _ ≤ (∫ y, univ.sup' univ_nonempty (fun p ↦ y p) ∂multivariateGaussian 0 (Matrix.gram ℝ u)) +
          ∫ y, univ.sup' univ_nonempty (fun p ↦ y p) ∂multivariateGaussian 0 (Matrix.gram ℝ v) :=
        integral_sup'_multivariateGaussian_add_le hgu hgv
    _ = _ := by
      rw [← Matrix.of_mul_transpose_of_eq_gram u, ← Matrix.of_mul_transpose_of_eq_gram v,
        ← integral_comp_toEuclideanLin_stdGaussian _ IsGaussian.integrable_sup'_apply.1,
        ← integral_comp_toEuclideanLin_stdGaussian _ IsGaussian.integrable_sup'_apply.1]
      simp only [Matrix.toEuclideanLin_of_apply]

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
private theorem one_sub_two_mul_integral_l2_opNorm_toMatrix_le [DecidableEq n] [Nonempty m]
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
    simp only [Matrix.inner_toEuclideanLin_eq_sum_prod, toMatrix_apply]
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

/-- **Operator norm of a Gaussian matrix**, sharper form (Vershynin, Theorem 7.3.1). For `G` with
independent standard Gaussian entries, `E ‖G‖ ≤ E ‖h‖ + E ‖g‖`, where `h` and `g` are standard
Gaussian vectors of `ℝᵐ` and `ℝⁿ`; the norm is the `ℓ²` operator norm. -/
theorem integral_l2_opNorm_toMatrix_le_integral_norm_add_integral_norm [DecidableEq n] :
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
  have key := one_sub_two_mul_integral_l2_opNorm_toMatrix_le (m := m) (n := n)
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
theorem integral_l2_opNorm_toMatrix_le [DecidableEq n] :
    ∫ x, ‖toMatrix x‖ ∂stdGaussian (EuclideanSpace ℝ (m × n)) ≤
      √(Fintype.card m) + √(Fintype.card n) := by
  refine integral_l2_opNorm_toMatrix_le_integral_norm_add_integral_norm.trans (add_le_add ?_ ?_)
  · simpa using integral_norm_stdGaussian_le (EuclideanSpace ℝ m)
  · simpa using integral_norm_stdGaussian_le (EuclideanSpace ℝ n)

end TauCeti.Probability
