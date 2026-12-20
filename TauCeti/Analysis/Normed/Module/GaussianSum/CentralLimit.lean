/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.GaussianSum.Basic
public import TauCeti.Analysis.Normed.Module.GaussianSum.ComplexCovariance
public import TauCeti.Analysis.Normed.Module.RademacherSum.Kahane
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Measure.FiniteMeasure.UniformIntegrable
import TauCeti.Probability.Distributions.Rademacher.Realization
import TauCeti.Probability.Independence.InfinitePi

/-!
# Gaussian sums as limits of Rademacher block sums

Replace each coefficient of a finite family `x : ι → E` in a real normed space by a block of `n`
independent random signs divided by `√n`. The resulting Rademacher sum
`∑ i, (n ^ (-1/2) ∑ l < n, ε_{i,l}) x i` is the Rademacher sum of the family
`(i, l) ↦ n ^ (-1/2) • x i` indexed by `ι × Fin n`. By the multivariate central limit theorem the
vector of normalized blocks converges in distribution to a standard Gaussian vector, and Kahane's
inequality bounds a higher moment of the block sums uniformly in `n`. Hence every positive finite
moment of the block sums converges to the corresponding moment of the Gaussian sum
`∑ i, gᵢ x i`.

Consequently every moment comparison that holds for all finite Rademacher sums in a fixed space
holds with the same constant for all finite Gaussian sums in that space. With Kahane's inequality
this gives the Gaussian Kahane–Khintchine inequality with the Rademacher constant, at every pair of
positive finite exponents. A sum with independent standard circular Gaussian coefficients in a
complex normed space is a real Gaussian sum of twice as many vectors in the underlying real space,
so both conclusions hold for circular Gaussian sums with the same constants.

## Main results

* `TauCeti.tendsto_ofReal_rademacherMoment_inv_sqrt_smul`: the `p`-th Rademacher moment of the
  block family `(i, l) ↦ n ^ (-1/2) • x i` tends to the `p`-th Gaussian moment of `x`, for every
  `0 < p < ∞`.
* `TauCeti.eLpNorm_gaussianSumCLM_le_mul_of_rademacherMoment_le`: a comparison
  `R_q(y) ≤ C R_p(y)` for all finite Rademacher sums in `E` gives `G_q(x) ≤ C G_p(x)` for all finite
  Gaussian sums in `E`.
* `TauCeti.eLpNorm_gaussianSumCLM_le_kahaneConst_mul`: the Gaussian Kahane–Khintchine inequality
  `G_q(x) ≤ kahaneConst p q * G_p(x)` for `0 < p, q < ∞`.
* `ProbabilityTheory.iIndepFun.eLpNorm_sum_smul_gaussianReal_eq_eLpNorm_gaussianSumCLM`: on any
  realization of independent standard real Gaussian coefficients, the moments of a Gaussian sum are
  those of `TauCeti.gaussianSumCLM x`.
* `ProbabilityTheory.iIndepFun.eLpNorm_sum_smul_gaussianReal_le_mul_of_rademacherMoment_le`,
  `ProbabilityTheory.iIndepFun.eLpNorm_sum_smul_gaussianReal_le_kahaneConst_mul`:
  the same two comparisons on any realization of independent standard real Gaussian
  coefficients.
* `TauCeti.eLpNorm_complexGaussianSum_le_mul_of_rademacherMoment_le`,
  `TauCeti.eLpNorm_complexGaussianSum_le_kahaneConst_mul`: the same two results for circular
  Gaussian sums in a complex normed space.

## Implementation notes

The signs are realized as the coordinates of a countable product of Rademacher laws. Mathlib's
multivariate central limit theorem, in the form
`ProbabilityTheory.tendstoInDistribution_inv_sqrt_smul_sum_stdGaussian`, gives weak convergence of
the normalized row sums. The realization identity
`ProbabilityTheory.iIndepFun.eLpNorm_sum_smul_eq_ofReal_rademacherMoment` identifies their moments
with `TauCeti.rademacherMoment`, and `TauCeti.tendsto_lintegral_of_rpow_bound` turns the uniform
moment bound from Kahane's inequality `TauCeti.rademacherMoment_le_kahaneConst_mul` into
convergence of moments. The circular case reduces to the real one through the identity in law
`TauCeti.identDistrib_complexGaussianSum_real` with the real Gaussian sum of
`TauCeti.circularRealFamily`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*, Springer,
  2017, §6.2, pp. 23–26.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset
open TauCeti.Probability (rademacherMeasure)
open scoped ENNReal NNReal Topology

namespace TauCeti

/-! ### An independent array of signs -/

/-- The law of an array `ω l i`, `l : ℕ`, `i : ι`, of independent real Rademacher signs. -/
private abbrev signArray (ι : Type*) : Measure (ℕ → ι → ℝ) :=
  Measure.infinitePi fun _ ↦ Measure.infinitePi fun _ ↦ rademacherMeasure

/-- Row `l` of the sign array, as a vector of `EuclideanSpace ℝ ι`. -/
private abbrev row {ι : Type*} (l : ℕ) (ω : ℕ → ι → ℝ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (ω l)

/-- The `n`-th normalized row sum `n ^ (-1/2) ∑ l < n, ω l` of the sign array. -/
private abbrev rowSum {ι : Type*} (n : ℕ) (ω : ℕ → ι → ℝ) : EuclideanSpace ℝ ι :=
  (√(n : ℝ))⁻¹ • ∑ l ∈ range n, row l ω

private theorem iIndepFun_signArray {ι : Type*} :
    iIndepFun (fun (j : ℕ × ι) (ω : ℕ → ι → ℝ) ↦ ω j.1 j.2) (signArray ι) :=
  iIndepFun_uncurry_infinitePi' (X := fun _ _ ↦ id) (fun _ _ ↦ rademacherMeasure)
    fun _ _ ↦ measurable_id

private theorem hasLaw_signArray {ι : Type*} (l : ℕ) (i : ι) :
    HasLaw (fun ω : ℕ → ι → ℝ ↦ ω l i) rademacherMeasure (signArray ι) where
  aemeasurable := ((measurable_pi_apply i).comp (measurable_pi_apply l)).aemeasurable
  map_eq := by
    calc (signArray ι).map (fun ω ↦ ω l i)
        = ((signArray ι).map fun ω ↦ ω l).map fun u ↦ u i :=
          (Measure.map_map (measurable_pi_apply i) (measurable_pi_apply l)).symm
      _ = rademacherMeasure := by rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]

private theorem iIndepFun_row {ι : Type*} : iIndepFun (row (ι := ι)) (signArray ι) :=
  iIndepFun_infinitePi (P := fun _ ↦ Measure.infinitePi fun _ : ι ↦ rademacherMeasure)
    (X := fun _ u ↦ WithLp.toLp 2 u) fun _ ↦ by fun_prop

private theorem integral_row {ι : Type*} [Fintype ι] : (signArray ι)[row 0] = 0 := by
  ext i
  have hint (j : ι) : Integrable (row 0 · j) (signArray ι) :=
    (hasLaw_signArray 0 j).integrable_comp_rademacherMeasure id
  rw [eval_integral_piLp hint i]
  simpa using (hasLaw_signArray 0 i).integral_rademacherMeasure

private theorem memLp_signArray {ι : Type*} (l : ℕ) (i : ι) :
    MemLp (fun ω : ℕ → ι → ℝ ↦ ω l i) 2 (signArray ι) :=
  (memLp_two_iff_integrable_sq (hasLaw_signArray l i).aemeasurable.aestronglyMeasurable).2
    ((hasLaw_signArray l i).integrable_comp_rademacherMeasure fun t ↦ t ^ 2)

private theorem covariance_row {ι : Type*} [DecidableEq ι] (i j : ι) :
    cov[(row 0 · i), (row 0 · j); signArray ι] = (1 : Matrix ι ι ℝ) i j := by
  rcases eq_or_ne i j with rfl | hij
  · rw [covariance_self (hasLaw_signArray 0 i).aemeasurable,
      (hasLaw_signArray 0 i).variance_rademacherMeasure, Matrix.one_apply_eq]
  · rw [Matrix.one_apply_ne hij]
    exact (iIndepFun_signArray.indepFun (i := (0, i)) (j := (0, j))
      (by simp [hij])).covariance_eq_zero (memLp_signArray 0 i) (memLp_signArray 0 j)

/-- The central limit theorem for the normalized row sums of the sign array. -/
private theorem tendstoInDistribution_rowSum {ι : Type*} [Fintype ι] :
    TendstoInDistribution rowSum atTop id (fun _ ↦ signArray ι)
      (stdGaussian (EuclideanSpace ℝ ι)) := by
  classical
  exact tendstoInDistribution_inv_sqrt_smul_sum_stdGaussian HasLaw.id integral_row
    covariance_row iIndepFun_row fun l ↦
      (Measure.identDistrib_eval_infinitePi (Measure.infinitePi fun _ : ι ↦ rademacherMeasure)
        l 0).comp (by fun_prop : Measurable (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι))

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Block sums -/

/-- The Gaussian sum of `x` evaluated at a normalized row sum is the Rademacher sum of the block
family with the signs of the array. -/
private theorem gaussianSumCLM_rowSum (x : ι → E) (n : ℕ) (ω : ℕ → ι → ℝ) :
    gaussianSumCLM x (rowSum n ω) =
      ∑ j : ι × Fin n, ω j.2 j.1 • ((√(n : ℝ))⁻¹ • x j.1) := by
  simp only [rowSum, row, map_smul, map_sum, gaussianSumCLM_apply,
    Fintype.sum_prod_type, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Fin.sum_univ_eq_sum_range (fun l ↦ (√(n : ℝ))⁻¹ • ω l i • x i) n]
  exact Finset.sum_congr rfl fun l _ ↦ smul_comm _ _ _

/-- The moments of the Gaussian sum of `x` at the normalized row sums are the Rademacher moments
of the block family. -/
private theorem eLpNorm_rowSum [DecidableEq ι] (x : ι → E) (n : ℕ) {q : ℝ} (hq : 0 < q) :
    eLpNorm (fun ω ↦ gaussianSumCLM x (rowSum n ω)) (.ofReal q) (signArray ι) =
      ENNReal.ofReal (rademacherMoment q fun j : ι × Fin n ↦ (√(n : ℝ))⁻¹ • x j.1) := by
  simp_rw [gaussianSumCLM_rowSum]
  have hinj : Function.Injective fun j : ι × Fin n ↦ ((j.2 : ℕ), j.1) := by
    intro a b h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.2 (Fin.ext h.1)
  exact (iIndepFun_signArray.precomp hinj).eLpNorm_sum_smul_eq_ofReal_rademacherMoment
    (fun j ↦ hasLaw_signArray _ _) hq _

/-- The Rademacher moments of the block families are bounded uniformly in the block length. -/
private theorem rademacherMoment_block_le [DecidableEq ι] (x : ι → E) (n : ℕ) {q : ℝ}
    (hq : 0 < q) :
    rademacherMoment q (fun j : ι × Fin n ↦ (√(n : ℝ))⁻¹ • x j.1) ≤
      kahaneConst 2 q * (‖gaussianSumCLM x‖ * √(Fintype.card ι)) := by
  refine (rademacherMoment_le_kahaneConst_mul two_pos hq _).trans ?_
  gcongr
  have hblock : (fun j : ι × Fin n ↦ (√(n : ℝ))⁻¹ • x j.1) =
      fun j ↦ gaussianSumCLM x ((√(n : ℝ))⁻¹ • EuclideanSpace.basisFun ι ℝ j.1) := by
    ext j
    rw [map_smul, gaussianSumCLM_basisFun]
  rw [rademacherMoment_two, hblock]
  refine (rademacherSecondMoment_map_le (gaussianSumCLM x)
    (gaussianSumCLM x).le_opNorm _).trans ?_
  gcongr
  rw [rademacherSecondMoment_eq_norm_toLp_two ℝ, PiLp.norm_eq_of_L2]
  refine Real.sqrt_le_sqrt ?_
  simp only [norm_smul, (EuclideanSpace.basisFun ι ℝ).orthonormal.1, mul_one, norm_inv,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (Nat.cast_nonneg n),
    Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_mul]
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · rw [mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]

/-! ### Convergence of moments -/

/-- **Gaussian sums as limits of Rademacher block sums.** Replacing each coefficient of a finite
family `x` by `n` independent signs divided by `√n`, the `p`-th Rademacher moment of the block
family `(i, l) ↦ n ^ (-1/2) • x i` tends to the `p`-th moment of the Gaussian sum of `x`, for every
`0 < p < ∞`. -/
theorem tendsto_ofReal_rademacherMoment_inv_sqrt_smul [DecidableEq ι] (x : ι → E) {p : ℝ}
    (hp : 0 < p) :
    Tendsto (fun n : ℕ ↦
        ENNReal.ofReal (rademacherMoment p fun j : ι × Fin n ↦ (√(n : ℝ))⁻¹ • x j.1)) atTop
      (𝓝 (eLpNorm (gaussianSumCLM x) (.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)))) := by
  set R : ℝ → ℕ → ℝ := fun q n ↦
    rademacherMoment q fun j : ι × Fin n ↦ (√(n : ℝ))⁻¹ • x j.1
  have hG : Continuous fun v ↦ ‖gaussianSumCLM x v‖ₑ := (gaussianSumCLM x).continuous.eNorm
  have hrow (n : ℕ) : Measurable (rowSum (ι := ι) n) := by fun_prop
  -- The `q`-th moments of the Gaussian sum under the laws of the row sums are Rademacher moments.
  have hlint (n : ℕ) {q : ℝ} (hq : 0 < q) :
      ∫⁻ v, ‖gaussianSumCLM x v‖ₑ ^ q ∂(signArray ι).map (rowSum n) =
        ENNReal.ofReal (R q n) ^ q := by
    have hmeas : Measurable fun v ↦ ‖gaussianSumCLM x v‖ₑ ^ q :=
      (ENNReal.continuous_rpow_const.comp hG).measurable
    rw [lintegral_map hmeas (hrow n), ← eLpNorm_rowSum x n hq,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq).ne' ENNReal.ofReal_ne_top
        ((gaussianSumCLM x).continuous.comp_aestronglyMeasurable (hrow n).aestronglyMeasurable),
      ENNReal.toReal_ofReal hq.le, ← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one]
  let g : EuclideanSpace ℝ ι → ℝ≥0 := fun v ↦ ‖gaussianSumCLM x v‖₊ ^ p
  have hg : Continuous g :=
    (NNReal.continuous_rpow_const hp.le).comp (gaussianSumCLM x).continuous.nnNorm
  have hgp (v : EuclideanSpace ℝ ι) : (g v : ℝ≥0∞) = ‖gaussianSumCLM x v‖ₑ ^ p := by
    rw [ENNReal.coe_rpow_of_nonneg _ hp.le, ← eNorm_eq_nnNorm]
  -- The laws of the row sums converge weakly to the standard Gaussian measure.
  have hlaw := (ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds _).1
    (by simpa only [Measure.map_id] using (tendstoInDistribution_rowSum (ι := ι)).tendsto)
  -- The moments of order `2 p` are bounded uniformly, by Kahane's inequality.
  set M : ℝ≥0 := kahaneConst 2 (2 * p) * (‖gaussianSumCLM x‖₊ * NNReal.sqrt (Fintype.card ι))
  have hbound (n : ℕ) :
      ∫⁻ v, (g v : ℝ≥0∞) ^ (2 : ℝ) ∂(signArray ι).map (rowSum n) ≤ (M : ℝ≥0∞) ^ (2 * p) := by
    simp_rw [hgp, ← ENNReal.rpow_mul, mul_comm p 2]
    rw [hlint n (by positivity)]
    refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_of_le_toReal ?_) (by positivity)
    simpa [M, R] using rademacherMoment_block_le x n (q := 2 * p) (by positivity)
  have key := tendsto_lintegral_of_rpow_bound hg hlaw one_lt_two (C := M ^ (2 * p))
    (Eventually.of_forall fun n ↦ by
      simpa [ENNReal.coe_rpow_of_nonneg _ (by positivity : (0 : ℝ) ≤ 2 * p)] using hbound n)
  have hconv : Tendsto (fun n ↦ ENNReal.ofReal (R p n) ^ p) atTop
      (𝓝 (∫⁻ v, ‖gaussianSumCLM x v‖ₑ ^ p ∂stdGaussian (EuclideanSpace ℝ ι))) := by
    convert key using 2 with n
    · rw [← hlint n hp]
      exact lintegral_congr fun v ↦ (hgp v).symm
    · exact lintegral_congr fun v ↦ (hgp v).symm
  -- Take `p`-th roots.
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top
    (gaussianSumCLM x).continuous.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le, one_div]
  refine ((ENNReal.continuous_rpow_const (y := p⁻¹)).tendsto _ |>.comp hconv).congr fun n ↦ ?_
  exact ENNReal.rpow_rpow_inv hp.ne' _

/-! ### Transfer of moment comparisons -/

/-- **Rademacher moment comparisons transfer to Gaussian sums.** Let `0 < p`. If
`R_q(y) ≤ C R_p(y)` for every finite family `y` in `E`, then `G_q(x) ≤ C G_p(x)` for every finite
family `x` in `E`, where `R_r` and `G_r` denote the `r`-th moments of the Rademacher and Gaussian
sums. -/
theorem eLpNorm_gaussianSumCLM_le_mul_of_rademacherMoment_le {p q : ℝ} (hp : 0 < p) {C : ℝ}
    (h : ∀ (n : ℕ) (y : Fin n → E), rademacherMoment q y ≤ C * rademacherMoment p y)
    (x : ι → E) :
    eLpNorm (gaussianSumCLM x) (.ofReal q) (stdGaussian (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal C *
        eLpNorm (gaussianSumCLM x) (.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) := by
  classical
  rcases le_or_gt q 0 with hq | hq
  · rw [ENNReal.ofReal_of_nonpos hq,
      eLpNorm_exponent_zero (gaussianSumCLM x).continuous.aestronglyMeasurable]
    exact zero_le
  refine le_of_tendsto_of_tendsto' (tendsto_ofReal_rademacherMoment_inv_sqrt_smul x hq)
    (ENNReal.Tendsto.const_mul (tendsto_ofReal_rademacherMoment_inv_sqrt_smul x hp)
      (Or.inr ENNReal.ofReal_ne_top)) fun n ↦ ?_
  set y : ι × Fin n → E := fun j ↦ (√(n : ℝ))⁻¹ • x j.1
  let e := Fintype.equivFin (ι × Fin n)
  have hy := h _ (y ∘ e.symm)
  rw [rademacherMoment_comp_equiv, rademacherMoment_comp_equiv] at hy
  rcases le_or_gt 0 C with hC | hC
  · rw [← ENNReal.ofReal_mul hC]
    exact ENNReal.ofReal_le_ofReal hy
  · rw [ENNReal.ofReal_of_nonpos (hy.trans
      (mul_nonpos_of_nonpos_of_nonneg hC.le (rademacherMoment_nonneg p y)))]
    exact zero_le

/-- **The Gaussian Kahane–Khintchine inequality.** For `0 < p` and `0 < q < ∞`, the `q`-th moment of
a finite Gaussian sum in a real normed space is at most `kahaneConst p q` times its `p`-th moment,
the constant of Kahane's inequality for Rademacher sums. For `q ≤ 0` the left side is the trivial
zero-exponent seminorm. -/
theorem eLpNorm_gaussianSumCLM_le_kahaneConst_mul {p q : ℝ} (hp : 0 < p) (x : ι → E) :
    eLpNorm (gaussianSumCLM x) (.ofReal q) (stdGaussian (EuclideanSpace ℝ ι)) ≤
      kahaneConst p q *
        eLpNorm (gaussianSumCLM x) (.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) := by
  rcases le_or_gt q 0 with hq | hq
  · rw [ENNReal.ofReal_of_nonpos hq,
      eLpNorm_exponent_zero (gaussianSumCLM x).continuous.aestronglyMeasurable]
    exact zero_le
  simpa only [ENNReal.ofReal_coe_nnreal] using
    eLpNorm_gaussianSumCLM_le_mul_of_rademacherMoment_le hp
      (fun _ y ↦ rademacherMoment_le_kahaneConst_mul hp hq y) x

/-! ### Circular Gaussian sums -/

section Circular

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **Rademacher moment comparisons transfer to circular Gaussian sums.** Let `0 < p`. If
`R_q(y) ≤ C R_p(y)` for every finite family `y` in a complex normed space `F`, then the same
comparison holds with the same constant for the moments of every finite sum in `F` with
independent standard circular Gaussian coefficients. -/
theorem eLpNorm_complexGaussianSum_le_mul_of_rademacherMoment_le {p q : ℝ} (hp : 0 < p)
    {C : ℝ} (h : ∀ (n : ℕ) (y : Fin n → F), rademacherMoment q y ≤ C * rademacherMoment p y)
    (x : ι → F) :
    eLpNorm (fun z : ι → ℂ ↦ ∑ i, z i • x i) (.ofReal q)
        (Measure.pi fun _ ↦ Probability.properComplexGaussianScalar) ≤
      ENNReal.ofReal C * eLpNorm (fun z : ι → ℂ ↦ ∑ i, z i • x i) (.ofReal p)
        (Measure.pi fun _ ↦ Probability.properComplexGaussianScalar) := by
  borelize F
  -- A circular Gaussian sum is the real Gaussian sum of `circularRealFamily x`.
  rw [(identDistrib_complexGaussianSum_real x).eLpNorm_eq,
    (identDistrib_complexGaussianSum_real x).eLpNorm_eq]
  exact eLpNorm_gaussianSumCLM_le_mul_of_rademacherMoment_le hp h _

/-- **The circular Gaussian Kahane–Khintchine inequality.** For `0 < p` and `0 < q < ∞`, the
`q`-th moment of a finite sum with independent standard circular Gaussian coefficients in a
complex normed space is at most `kahaneConst p q` times its `p`-th moment. The constant depends
neither on the space nor on the number of summands. For `q ≤ 0` the left side is the trivial
zero-exponent seminorm. -/
theorem eLpNorm_complexGaussianSum_le_kahaneConst_mul {p q : ℝ} (hp : 0 < p) (x : ι → F) :
    eLpNorm (fun z : ι → ℂ ↦ ∑ i, z i • x i) (.ofReal q)
        (Measure.pi fun _ ↦ Probability.properComplexGaussianScalar) ≤
      kahaneConst p q * eLpNorm (fun z : ι → ℂ ↦ ∑ i, z i • x i) (.ofReal p)
        (Measure.pi fun _ ↦ Probability.properComplexGaussianScalar) := by
  borelize F
  rw [(identDistrib_complexGaussianSum_real x).eLpNorm_eq,
    (identDistrib_complexGaussianSum_real x).eLpNorm_eq]
  exact eLpNorm_gaussianSumCLM_le_kahaneConst_mul hp _

end Circular

end TauCeti

/-- **Gaussian sums on any realization.** For independent standard real Gaussian coefficients
`gᵢ`, every `eLpNorm` of `∑ i, gᵢ xᵢ` equals that of `TauCeti.gaussianSumCLM x` under the standard
Gaussian measure on `EuclideanSpace ℝ ι`. -/
theorem ProbabilityTheory.iIndepFun.eLpNorm_sum_smul_gaussianReal_eq_eLpNorm_gaussianSumCLM
    {Ω ι E : Type*} [MeasurableSpace Ω] [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω} {g : ι → Ω → ℝ}
    (hi : iIndepFun g μ) (hg : ∀ i, HasLaw (g i) (gaussianReal 0 1) μ) (x : ι → E)
    (r : ℝ≥0∞) :
    eLpNorm (fun ω ↦ ∑ i, g i ω • x i) r μ =
      eLpNorm (TauCeti.gaussianSumCLM x) r (stdGaussian (EuclideanSpace ℝ ι)) := by
  borelize E
  have hlaw : HasLaw (fun ω ↦ WithLp.toLp 2 (fun i ↦ g i ω))
      (stdGaussian (EuclideanSpace ℝ ι)) μ :=
    (HasLaw.mk (by fun_prop) map_pi_eq_stdGaussian).fun_comp (hi.hasLaw_pi hg)
  have hsum : (TauCeti.gaussianSumCLM x) ∘
      (fun ω ↦ WithLp.toLp 2 (fun i ↦ g i ω)) = fun ω ↦ ∑ i, g i ω • x i := by
    ext ω
    simp [TauCeti.gaussianSumCLM_apply]
  have he := ((hlaw.identDistrib HasLaw.id).comp
    (TauCeti.gaussianSumCLM x).continuous.measurable).eLpNorm_eq r
  rwa [hsum, Function.comp_id] at he

/-- **Rademacher moment comparisons transfer to Gaussian sums on any realization.** Let `0 < p`.
If `R_q(y) ≤ C R_p(y)` for every finite family `y` in `E`, then independent standard real Gaussian
coefficients `gᵢ` satisfy `‖∑ i, gᵢ xᵢ‖_q ≤ C ‖∑ i, gᵢ xᵢ‖_p` in any real normed space, without
completeness or integrability assumptions. -/
theorem ProbabilityTheory.iIndepFun.eLpNorm_sum_smul_gaussianReal_le_mul_of_rademacherMoment_le
    {Ω ι E : Type*} [MeasurableSpace Ω] [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω} {g : ι → Ω → ℝ}
    (hi : iIndepFun g μ) (hg : ∀ i, HasLaw (g i) (gaussianReal 0 1) μ)
    {p q : ℝ} (hp : 0 < p) {C : ℝ}
    (h : ∀ (n : ℕ) (y : Fin n → E), TauCeti.rademacherMoment q y ≤ C * TauCeti.rademacherMoment p y)
    (x : ι → E) :
    eLpNorm (fun ω ↦ ∑ i, g i ω • x i) (.ofReal q) μ ≤
      ENNReal.ofReal C * eLpNorm (fun ω ↦ ∑ i, g i ω • x i) (.ofReal p) μ := by
  rw [hi.eLpNorm_sum_smul_gaussianReal_eq_eLpNorm_gaussianSumCLM hg,
    hi.eLpNorm_sum_smul_gaussianReal_eq_eLpNorm_gaussianSumCLM hg]
  exact TauCeti.eLpNorm_gaussianSumCLM_le_mul_of_rademacherMoment_le hp h x

/-- **Gaussian Kahane–Khintchine on an arbitrary realization.** Independent standard real
Gaussian coefficients satisfy the finite Gaussian moment comparison in any real normed
space, without completeness or integrability assumptions. -/
theorem ProbabilityTheory.iIndepFun.eLpNorm_sum_smul_gaussianReal_le_kahaneConst_mul
    {Ω ι E : Type*} [MeasurableSpace Ω] [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω} {g : ι → Ω → ℝ}
    (hi : iIndepFun g μ) (hg : ∀ i, HasLaw (g i) (gaussianReal 0 1) μ)
    {p q : ℝ} (hp : 0 < p) (x : ι → E) :
    eLpNorm (fun ω ↦ ∑ i, g i ω • x i) (.ofReal q) μ ≤
      TauCeti.kahaneConst p q * eLpNorm (fun ω ↦ ∑ i, g i ω • x i) (.ofReal p) μ := by
  rw [hi.eLpNorm_sum_smul_gaussianReal_eq_eLpNorm_gaussianSumCLM hg,
    hi.eLpNorm_sum_smul_gaussianReal_eq_eLpNorm_gaussianSumCLM hg]
  exact TauCeti.eLpNorm_gaussianSumCLM_le_kahaneConst_mul hp x
