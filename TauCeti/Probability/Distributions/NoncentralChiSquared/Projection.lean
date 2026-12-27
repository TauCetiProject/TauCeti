/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Projection
public import TauCeti.Probability.Distributions.NoncentralChiSquared.Gaussian
import TauCeti.Probability.Distributions.Gaussian.Isotropic

/-!
# Noncentral chi-squared laws of projections of a shifted standard Gaussian

Let `Z` be a standard Gaussian vector in a finite-dimensional real inner product space `E`, and
let `v : E`. The squared length `‖v + Z‖²` has the noncentral chi-squared law with `dim E`
degrees of freedom and noncentrality `‖v‖²`. More generally, for a subspace `K`, the squared
length `‖P_K (v + Z)‖²` of the orthogonal projection has the noncentral chi-squared law with
`dim K` degrees of freedom and noncentrality `‖P_K v‖²`, and for finitely many pairwise
orthogonal subspaces `Kᵢ`, not assumed to span `E`, these squared lengths are independent:
their joint law is the product of the noncentral chi-squared laws. This is Cochran's theorem
for a Gaussian vector with a mean.

With a scale, `‖P_K (μ + σ Z)‖² / σ²` has the noncentral chi-squared law with `dim K` degrees
of freedom and noncentrality `‖P_K μ‖² / σ²` for every `σ ≠ 0`. These are the laws of the sums
of squares of a Gaussian linear model `Y = μ + σ Z`, from which the noncentral `t` and `F` laws
of its test statistics are obtained.

The single-subspace laws reduce, through an orthonormal basis of the subspace, to the
noncentral chi-squared law of the squared norm of an identity-covariance Gaussian vector,
`TauCeti.Probability.map_norm_sq_multivariateGaussian_noncentral`; the independence comes from
`TauCeti.Probability.iIndepFun_orthogonalProjectionOnto_stdGaussian`.

Zero subspaces, a zero ambient space and empty families are included; the noncentral
chi-squared law with no degrees of freedom and no noncentrality is the point mass at zero.

## Main results

* `TauCeti.Probability.map_norm_sq_add_stdGaussian`: the law of `‖v + Z‖²`;
* `Submodule.map_norm_sq_starProjection_add_stdGaussian`: the law of `‖P_K (v + Z)‖²`;
* `TauCeti.Probability.map_norm_sq_starProjection_add_stdGaussian_pi`: the joint law for
  pairwise orthogonal subspaces;
* `ProbabilityTheory.HasLaw.pi_norm_sq_starProjection_add_stdGaussian`,
  `ProbabilityTheory.HasLaw.iIndepFun_norm_sq_starProjection_add_stdGaussian`: the same for a
  random vector of law `stdGaussian E`;
* `ProbabilityTheory.HasLaw.norm_sq_starProjection_add_smul_stdGaussian_div_sq`: the law of
  `‖P_K (μ + σ Z)‖² / σ²`.

## References

* W. G. Cochran, *The distribution of quadratic forms in a normal system, with applications to
  the analysis of covariance*, Proc. Cambridge Philos. Soc. 30 (1934), 178–191.
* M. L. Eaton, *Multivariate Statistics: A Vector Space Approach*, Chapter 3.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Module
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

namespace TauCeti.Probability

/-- The squared length of a standard Gaussian vector shifted by `v` has the noncentral
chi-squared law with `dim E` degrees of freedom and noncentrality `‖v‖²`. -/
@[simp]
theorem map_norm_sq_add_stdGaussian (v : E) :
    (stdGaussian E).map (fun x ↦ ‖v + x‖ ^ 2) =
      noncentralChiSquaredMeasure (finrank ℝ E) (‖v‖₊ ^ 2) := by
  let f := (stdOrthonormalBasis ℝ E).repr
  have hmv : multivariateGaussian (f v) (1 : Matrix (Fin (finrank ℝ E)) _ ℝ) =
      (stdGaussian (EuclideanSpace ℝ (Fin (finrank ℝ E)))).map (fun y ↦ f v + y) := by
    simpa using EuclideanSpace.multivariateGaussian_sq_smul_one_eq_map_stdGaussian (f v) 1
  have hcomp : (fun x : E ↦ ‖v + x‖ ^ 2) = (fun y ↦ ‖y‖ ^ 2) ∘ (fun y ↦ f v + y) ∘ f := by
    funext x
    simp [← map_add]
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map (by fun_prop) (by fun_prop), stdGaussian_map, ← hmv,
    map_norm_sq_multivariateGaussian_noncentral, Fintype.card_fin,
    LinearIsometryEquiv.nnNorm_map]

end TauCeti.Probability

namespace Submodule

omit [MeasurableSpace E] [BorelSpace E] in
/-- `‖P_K (v + x)‖²` is a function of the projection of `x` onto `K`. -/
private theorem norm_sq_starProjection_add_eq_comp (K : Submodule ℝ E) (v : E) :
    (fun x ↦ ‖K.starProjection (v + x)‖ ^ 2) =
      (fun y : K ↦ ‖K.orthogonalProjectionOnto v + y‖ ^ 2) ∘ K.orthogonalProjectionOnto := by
  funext x
  simp only [Function.comp_apply, ← map_add, starProjection_apply, norm_coe]

/-- The squared length of the orthogonal projection onto `K` of a standard Gaussian vector
shifted by `v` has the noncentral chi-squared law with `dim K` degrees of freedom and
noncentrality `‖P_K v‖²`. A zero subspace gives the point mass at zero. -/
theorem map_norm_sq_starProjection_add_stdGaussian (K : Submodule ℝ E) (v : E) :
    (stdGaussian E).map (fun x ↦ ‖K.starProjection (v + x)‖ ^ 2) =
      TauCeti.Probability.noncentralChiSquaredMeasure (finrank ℝ K)
        (‖K.starProjection v‖₊ ^ 2) := by
  have hv : ‖K.orthogonalProjectionOnto v‖₊ = ‖K.starProjection v‖₊ := by
    ext
    simp only [coe_nnNorm, starProjection_apply, norm_coe]
  rw [K.norm_sq_starProjection_add_eq_comp v, ← Measure.map_map (by fun_prop) (by fun_prop),
    map_orthogonalProjectionOnto_stdGaussian,
    TauCeti.Probability.map_norm_sq_add_stdGaussian, hv]

end Submodule

namespace TauCeti.Probability

variable {ι : Type*}

/-- For pairwise orthogonal subspaces `K i`, the squared lengths of the projections of a
shifted standard Gaussian vector are jointly independent. The subspaces need not span `E`. -/
theorem iIndepFun_norm_sq_starProjection_add_stdGaussian (K : ι → Submodule ℝ E)
    (hK : Pairwise fun i j ↦ K i ⟂ K j) (v : E) :
    iIndepFun (fun i x ↦ ‖(K i).starProjection (v + x)‖ ^ 2) (stdGaussian E) := by
  have h := (iIndepFun_orthogonalProjectionOnto_stdGaussian K hK).comp
    (fun i (y : K i) ↦ ‖(K i).orthogonalProjectionOnto v + y‖ ^ 2) (fun _ ↦ by fun_prop)
  convert h using 2 with i
  exact (K i).norm_sq_starProjection_add_eq_comp v

/-- **Cochran's theorem with a mean.** For pairwise orthogonal subspaces `K i`, not assumed to
span `E`, the squared lengths `‖P_{K i} (v + Z)‖²` of the projections of a shifted standard
Gaussian vector have the product of the noncentral chi-squared laws with `dim K i` degrees of
freedom and noncentralities `‖P_{K i} v‖²`. -/
theorem map_norm_sq_starProjection_add_stdGaussian_pi [Fintype ι] (K : ι → Submodule ℝ E)
    (hK : Pairwise fun i j ↦ K i ⟂ K j) (v : E) :
    (stdGaussian E).map (fun x i ↦ ‖(K i).starProjection (v + x)‖ ^ 2) =
      Measure.pi fun i ↦
        noncentralChiSquaredMeasure (finrank ℝ (K i)) (‖(K i).starProjection v‖₊ ^ 2) :=
  ((iIndepFun_norm_sq_starProjection_add_stdGaussian K hK v).hasLaw_pi fun i ↦
    ⟨by fun_prop, (K i).map_norm_sq_starProjection_add_stdGaussian v⟩).map_eq

end TauCeti.Probability

namespace ProbabilityTheory

open TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → E}

/-- For a random vector `X` of law `stdGaussian E`, the squared length `‖P_K (v + X)‖²` has the
noncentral chi-squared law with `dim K` degrees of freedom and noncentrality `‖P_K v‖²`. -/
theorem HasLaw.norm_sq_starProjection_add_stdGaussian (hX : HasLaw X (stdGaussian E) P)
    (K : Submodule ℝ E) (v : E) :
    HasLaw (fun ω ↦ ‖K.starProjection (v + X ω)‖ ^ 2)
      (noncentralChiSquaredMeasure (finrank ℝ K) (‖K.starProjection v‖₊ ^ 2)) P :=
  (HasLaw.mk (by fun_prop) (K.map_norm_sq_starProjection_add_stdGaussian v)).comp hX

/-- For a random vector `X` of law `stdGaussian E` and pairwise orthogonal subspaces `K i`, the
squared lengths `‖P_{K i} (v + X)‖²` are jointly independent. -/
theorem HasLaw.iIndepFun_norm_sq_starProjection_add_stdGaussian
    (hX : HasLaw X (stdGaussian E) P) {ι : Type*} (K : ι → Submodule ℝ E)
    (hK : Pairwise fun i j ↦ K i ⟂ K j) (v : E) :
    iIndepFun (fun i ω ↦ ‖(K i).starProjection (v + X ω)‖ ^ 2) P := by
  have h := (hX.iIndepFun_orthogonalProjectionOnto_stdGaussian K hK).comp
    (fun i (y : K i) ↦ ‖(K i).orthogonalProjectionOnto v + y‖ ^ 2) (fun _ ↦ by fun_prop)
  convert h using 2 with i
  exact congrArg (· ∘ X) ((K i).norm_sq_starProjection_add_eq_comp v)

/-- **Cochran's theorem with a mean.** For a random vector `X` of law `stdGaussian E` and
pairwise orthogonal subspaces `K i`, not assumed to span `E`, the squared lengths
`‖P_{K i} (v + X)‖²` are independent, and the `i`-th has the noncentral chi-squared law with
`dim K i` degrees of freedom and noncentrality `‖P_{K i} v‖²`. -/
theorem HasLaw.pi_norm_sq_starProjection_add_stdGaussian (hX : HasLaw X (stdGaussian E) P)
    {ι : Type*} [Fintype ι] (K : ι → Submodule ℝ E) (hK : Pairwise fun i j ↦ K i ⟂ K j)
    (v : E) :
    HasLaw (fun ω i ↦ ‖(K i).starProjection (v + X ω)‖ ^ 2)
      (Measure.pi fun i ↦
        noncentralChiSquaredMeasure (finrank ℝ (K i)) (‖(K i).starProjection v‖₊ ^ 2)) P :=
  (HasLaw.mk (by fun_prop) (map_norm_sq_starProjection_add_stdGaussian_pi K hK v)).comp hX

/-- For a random vector `X` of law `stdGaussian E`, a mean `μ` and a scale `σ ≠ 0`, the
squared length `‖P_K (μ + σ X)‖² / σ²` has the noncentral chi-squared law with `dim K` degrees
of freedom and noncentrality `‖P_K μ‖² / σ²`. -/
theorem HasLaw.norm_sq_starProjection_add_smul_stdGaussian_div_sq
    (hX : HasLaw X (stdGaussian E) P) (K : Submodule ℝ E) (μ : E) {σ : ℝ} (hσ : σ ≠ 0) :
    HasLaw (fun ω ↦ ‖K.starProjection (μ + σ • X ω)‖ ^ 2 / σ ^ 2)
      (noncentralChiSquaredMeasure (finrank ℝ K) ((‖K.starProjection μ‖₊ / ‖σ‖₊) ^ 2)) P := by
  have h := hX.norm_sq_starProjection_add_stdGaussian K (σ⁻¹ • μ)
  have hfun : (fun ω ↦ ‖K.starProjection (μ + σ • X ω)‖ ^ 2 / σ ^ 2) =
      fun ω ↦ ‖K.starProjection (σ⁻¹ • μ + X ω)‖ ^ 2 := by
    funext ω
    rw [show μ + σ • X ω = σ • (σ⁻¹ • μ + X ω) by rw [smul_add, smul_inv_smul₀ hσ], map_smul,
      norm_smul]
    simp [mul_pow, hσ]
  rw [hfun]
  convert h using 2
  simp [nnNorm_smul, div_eq_inv_mul]

/-- **Chi-squared law of the residual sum of squares.** Let `X` be standard Gaussian, `σ ≠ 0`,
and `μ ∈ L` for a subspace `L` of dimension `p` in `E` of dimension `n`. Then the scaled residual
sum of squares `‖(μ + σ • X) - P_L (μ + σ • X)‖² / σ²` has the chi-squared law with `n - p`
degrees of freedom. When `p = n`, `χ²(0)` is the Dirac mass at `0`. -/
theorem HasLaw.chiSquared_norm_sub_starProjection_sq_div
    (hZ : HasLaw X (stdGaussian E) P) {L : Submodule ℝ E} {μ : E}
    (hμ : μ ∈ L) {σ : ℝ} (hσ : σ ≠ 0) :
    HasLaw (fun ω ↦ ‖μ + σ • X ω - L.starProjection (μ + σ • X ω)‖ ^ 2 / σ ^ 2)
      (chiSquaredMeasure (finrank ℝ E - finrank ℝ L)) P := by
  have h := hZ.norm_sq_starProjection_add_smul_stdGaussian_div_sq Lᗮ μ hσ
  have hdim : (finrank ℝ Lᗮ : ℝ) = finrank ℝ E - finrank ℝ L := by
    rw [← L.finrank_add_finrank_orthogonal, Nat.cast_add, add_sub_cancel_left]
  rw [Lᗮ.starProjection_apply_eq_zero_iff.2 (L.le_orthogonal_orthogonal hμ), nnNorm_zero,
    zero_div, zero_pow two_ne_zero, noncentralChiSquaredMeasure_zero_noncentrality, hdim] at h
  simpa only [Submodule.starProjection_orthogonal_val] using h

end ProbabilityTheory
