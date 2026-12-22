/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Probability.LargeDeviations.Weak
public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Eigenvalues
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.SpecialFunctions.Log.ENNRealLog.Basic
import TauCeti.Analysis.SpecialFunctions.Log.ENNRealLog.LargestTerm
import TauCeti.LinearAlgebra.Matrix.Triangular.StrictPart
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.LayerCake
import TauCeti.Probability.Moments.SubGaussian.Matrix

/-!
# The operator norm of the GOE and GUE and exponential tightness of the largest eigenvalue

For an array `g` of independent coordinates, sub-Gaussian with variance proxy `K²`, the matrix
`TauCeti.Probability.gaussianEnsemble β N g` has Euclidean operator norm of order one with
exponentially high probability at speed `N`: `P(‖H‖ > 32 K (2 + s)) ≤ 4 exp (-N s²)` for every
`s ≥ 0`, and it is integrable with mean bounded uniformly in `N`. Consequently its largest
eigenvalue is exponentially tight at speed `N`: for every level `L` there is a compact interval `C`
with `limsup N⁻¹ log P(λ_max ∉ C) ≤ -L`. When the coordinates are independent standard Gaussians
(`K = 1`), the matrix is the GOE for `β = 1` and the GUE otherwise, and this is the exponential
tightness required by the largest-eigenvalue large deviation principle
(Anderson–Guionnet–Zeitouni, Theorem 2.6.6), whose rate
`TauCeti.Probability.gaussianLargestEigenvalueRate` with parameter `1` for the GOE and `2` for the
GUE grows quadratically.

The proof writes `√N H = W + Wᵀ` for `β = 1` and `√N H = (X + Xᴴ) / √2` with `X = W + I V`
otherwise, where the real upper-triangular matrix `W` carries the coordinates `g (i, j)`, `i < j`,
and `g (i, i) / √2`, and the real strictly upper-triangular matrix `V` carries the coordinates
`g (j, i)`, `i < j`. The entries of these two real triangular matrices are coordinates of `g`
times weights of absolute value at most `1`, so by the sub-Gaussian net bound
`ProbabilityTheory.iIndepFun.measureReal_weighted_matrix_l2_opNorm_gt_le` (Vershynin, Theorem
4.4.5), for every `t ≥ 0` each of the two norms separately exceeds `8 K (2 √N + t)` with
probability at most `2 exp (-t²)`. A union bound gives the joint failure probability
`4 exp (-t²)`.

## Main results

* `ProbabilityTheory.iIndepFun.measureReal_lt_l2_opNorm_gaussianEnsemble_le`: the operator-norm
  tail `P(32 K (2 + s) < ‖gaussianEnsemble β N G‖) ≤ 4 exp (-N s²)`.
* `TauCeti.Probability.integrable_l2_opNorm_gaussianEnsemble`: the operator norm is integrable.
* `ProbabilityTheory.iIndepFun.integral_l2_opNorm_gaussianEnsemble_le`: the mean operator norm is
  at most `K (64 + 64 √(π / N))`.
* `ProbabilityTheory.iIndepFun.measureReal_lt_abs_iSup_eigenvalues_gaussianEnsemble_le`: the same
  tail for the absolute value of the largest eigenvalue.
* `TauCeti.Probability.isExponentiallyTight_map_iSup_eigenvalues_gaussianEnsemble`: the laws of
  the largest eigenvalues of `gaussianEnsemble β (n + 1)` are exponentially tight at inverse speed
  `(n + 1)⁻¹`.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2010), Theorem 2.6.6.
* R. Vershynin, *High-Dimensional Probability*, Cambridge University Press (2018),
  Theorem 4.4.5.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Topology Matrix
open scoped ENNReal NNReal Matrix.Norms.L2Operator

namespace TauCeti.Probability

variable {β n : ℕ}

/-! ### A triangular decomposition -/

/-- The real upper-triangular matrix with entries `g (i, j)` above the diagonal and
`g (i, i) / √2` on it. -/
private def upperPart (g : Fin n × Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ if i < j then g (i, j) else if i = j then (√2)⁻¹ * g (i, j) else 0

/-- The real strictly upper-triangular matrix with entries `g (j, i)` above the diagonal: the
strictly upper-triangular part of the transposed array. -/
private def lowerPart (g : Fin n × Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  strictUpperPart (Matrix.of fun i j ↦ g (j, i))

/-- The upper-triangular part as a weighted array: its `(i, j)` entry is `g (i, j)` times the
weight `1`, `(√2)⁻¹` or `0`. -/
private theorem upperPart_eq_of (g : Fin n × Fin n → ℝ) : upperPart g = Matrix.of fun i j ↦
    (if i < j then 1 else if i = j then (√2)⁻¹ else 0) * g (id (i, j)) := by
  ext i j
  simp only [upperPart, of_apply, id]
  split_ifs <;> simp

/-- The strictly upper-triangular part as a weighted, reindexed array: its `(i, j)` entry is
`g (j, i)` times the weight `1` or `0`. -/
private theorem lowerPart_eq_of (g : Fin n × Fin n → ℝ) : lowerPart g = Matrix.of fun i j ↦
    (if i < j then 1 else 0) * g (Prod.swap (i, j)) := by
  ext i j
  simp only [lowerPart, strictUpperPart_apply, of_apply, Prod.swap_prod_mk]
  split_ifs <;> simp

/-- The GOE matrix is `(W + Wᵀ) / √N` for the upper-triangular part `W`. -/
private theorem gaussianEnsemble_one_eq (g : Fin n × Fin n → ℝ) :
    gaussianEnsemble 1 n g =
      ((√(n : ℝ) : ℂ))⁻¹ • (upperPart g + (upperPart g)ᵀ).map ((↑) : ℝ → ℂ) := by
  ext i j
  rw [gaussianEnsemble_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.add_apply,
    Matrix.transpose_apply, smul_eq_mul]
  simp only [ite_true]
  congr 1
  rcases lt_trichotomy i j with h | rfl | h
  · simp [upperPart, h, h.ne, h.ne', h.not_gt]
  · simp only [upperPart, lt_irrefl, ite_false, ite_true]
    rw [← add_mul, ← two_mul, ← div_eq_mul_inv, Real.div_sqrt]
  · simp [upperPart, h, h.ne', h.not_gt]

/-- The GUE matrix is `(X + Xᴴ) / √(2N)` for the complex upper-triangular matrix
`X = W + I V` built from the two triangular parts. -/
private theorem gaussianEnsemble_eq_of_ne_one (hβ : β ≠ 1) (g : Fin n × Fin n → ℝ) :
    gaussianEnsemble β n g = ((√(n : ℝ) : ℂ))⁻¹ • ((√2 : ℝ) : ℂ)⁻¹ •
      ((upperPart g).map ((↑) : ℝ → ℂ) + Complex.I • (lowerPart g).map ((↑) : ℝ → ℂ) +
        ((upperPart g).map ((↑) : ℝ → ℂ) + Complex.I • (lowerPart g).map ((↑) : ℝ → ℂ))ᴴ) := by
  have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (√2 : ℝ) ≠ 0)
  ext i j
  rw [gaussianEnsemble_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  simp only [hβ, ite_false]
  congr 1
  -- Expand `X + Xᴴ` entrywise once; each case then evaluates the two triangular parts.
  simp only [conjTranspose_add, conjTranspose_smul, RCLike.star_def, Complex.conj_I, neg_smul,
    Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, conjTranspose_apply,
    map_apply, Complex.conj_ofReal]
  rcases lt_trichotomy i j with h | rfl | h
  · simp only [upperPart, lowerPart, strictUpperPart_apply, of_apply, h, h.ne, h.ne', h.not_gt,
      ite_true, ite_false, Complex.ofReal_zero, mul_zero, neg_zero, add_zero]
    field_simp
  · simp only [upperPart, lowerPart, strictUpperPart_apply, lt_irrefl, ite_true, ite_false,
      Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_zero, mul_zero, neg_zero, add_zero]
    field_simp
    rw [← Complex.ofReal_pow, Real.sq_sqrt zero_le_two]
    push_cast
    ring
  · simp only [upperPart, lowerPart, strictUpperPart_apply, of_apply, h, h.ne', h.not_gt,
      ite_true, ite_false, Complex.ofReal_zero, mul_zero, zero_add]
    field_simp
    ring

/-- The operator norm of `gaussianEnsemble β N g` is at most `2 / √N` times the sum of the
operator norms of the two real triangular parts. -/
private theorem l2_opNorm_gaussianEnsemble_le (β : ℕ) (g : Fin n × Fin n → ℝ) :
    ‖gaussianEnsemble β n g‖ ≤ 2 / √(n : ℝ) * (‖upperPart g‖ + ‖lowerPart g‖) := by
  have hn : ‖((√(n : ℝ) : ℂ))⁻¹‖ = (√(n : ℝ))⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  rw [div_eq_mul_inv, mul_comm 2, mul_assoc]
  by_cases hβ : β = 1
  · subst hβ
    rw [gaussianEnsemble_one_eq, norm_smul, hn, l2_opNorm_map_ofReal]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ‖upperPart g + (upperPart g)ᵀ‖ ≤ ‖upperPart g‖ + ‖(upperPart g)ᵀ‖ := norm_add_le _ _
      _ ≤ 2 * (‖upperPart g‖ + ‖lowerPart g‖) := by
        rw [l2_opNorm_transpose]
        linarith [norm_nonneg (lowerPart g)]
  · rw [gaussianEnsemble_eq_of_ne_one hβ, norm_smul, hn, norm_smul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    set X := (upperPart g).map ((↑) : ℝ → ℂ) + Complex.I • (lowerPart g).map ((↑) : ℝ → ℂ)
    have hX : ‖X‖ ≤ ‖upperPart g‖ + ‖lowerPart g‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Complex.norm_I, one_mul, l2_opNorm_map_ofReal, l2_opNorm_map_ofReal]
    have hXX : ‖X + Xᴴ‖ ≤ 2 * ‖X‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [l2_opNorm_conjTranspose]
      linarith
    have h2 : ‖((√2 : ℝ) : ℂ)⁻¹‖ ≤ 1 := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 one_le_two)
    calc ‖((√2 : ℝ) : ℂ)⁻¹‖ * ‖X + Xᴴ‖ ≤ 1 * (2 * ‖X‖) :=
          mul_le_mul h2 hXX (norm_nonneg _) zero_le_one
      _ ≤ 2 * (‖upperPart g‖ + ‖lowerPart g‖) := by linarith

/-! ### The operator-norm tail -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **The operator norm of the GOE and GUE is of order one with exponentially high probability.**
If the array `G` has independent coordinates, each sub-Gaussian with variance proxy `K²` (for
instance standard Gaussian with `K = 1`, by `ProbabilityTheory.HasLaw.hasSubgaussianMGF`), then for
every `s ≥ 0` the Euclidean operator norm of `gaussianEnsemble β N G` exceeds `32 K (2 + s)` with
probability at most `4 exp (-N s²)`. The constants are not optimal: for standard Gaussian
coordinates the norm tends to `2`. -/
theorem _root_.ProbabilityTheory.iIndepFun.measureReal_lt_l2_opNorm_gaussianEnsemble_le
    {G : Ω → Fin n × Fin n → ℝ} {K : ℝ≥0} (hind : iIndepFun (fun p ω ↦ G ω p) P)
    (hsub : ∀ p, HasSubgaussianMGF (fun ω ↦ G ω p) (K ^ 2) P) {s : ℝ} (hs : 0 ≤ s) :
    P.real {ω | 32 * K * (2 + s) < ‖gaussianEnsemble β n (G ω)‖} ≤ 4 * exp (-(n * s ^ 2)) := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  -- Both triangular parts are matrices `c (i, j) * G (σ (i, j))` with `|c| ≤ 1`, whose norms
  -- exceed `r = 8 K (√N + √N + s √N)` with probability at most `2 exp (-N s²)`.
  set r : ℝ := 8 * K * √(n : ℝ) * (2 + s)
  have hr : 8 * K * (√(Fintype.card (Fin n) : ℝ) + √(Fintype.card (Fin n) : ℝ) +
      s * √(n : ℝ)) = r := by
    rw [Fintype.card_fin]
    ring
  have ht : (s * √(n : ℝ)) ^ 2 = n * s ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_comm]
  have hU := hind.measureReal_weighted_matrix_l2_opNorm_gt_le hsub (σ := id)
    Function.injective_id
    (fun p : Fin n × Fin n ↦ if p.1 < p.2 then 1 else if p.1 = p.2 then (√2)⁻¹ else 0)
    (fun p ↦ by
      have h2 : (√2 : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 one_le_two)
      split_ifs <;> simp [abs_of_nonneg, h2]) (by positivity : 0 ≤ s * √(n : ℝ))
  have hV := hind.measureReal_weighted_matrix_l2_opNorm_gt_le hsub Prod.swap_injective
    (fun p : Fin n × Fin n ↦ if p.1 < p.2 then 1 else 0) (fun p ↦ by split_ifs <;> simp)
    (by positivity : 0 ≤ s * √(n : ℝ))
  rw [hr, ht] at hU hV
  simp only [← upperPart_eq_of, ← lowerPart_eq_of] at hU hV
  -- Outside both tail events the bound `‖H‖ ≤ 2 / √N (‖W‖ + ‖V‖)` gives `‖H‖ ≤ 32 K (2 + s)`.
  have hsub : {ω | 32 * K * (2 + s) < ‖gaussianEnsemble β n (G ω)‖} ⊆
      {ω | r < ‖upperPart (G ω)‖} ∪ {ω | r < ‖lowerPart (G ω)‖} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnot hω
    have hbound := l2_opNorm_gaussianEnsemble_le β (G ω)
    have hsq : 2 / √(n : ℝ) * (r + r) ≤ 32 * K * (2 + s) := by
      have hr2 : 2 / √(n : ℝ) * (r + r) = √(n : ℝ) / √(n : ℝ) * (32 * K * (2 + s)) := by
        simp only [r]
        ring
      rw [hr2]
      exact mul_le_of_le_one_left (by positivity) (div_self_le_one _)
    have hmono : 2 / √(n : ℝ) * (‖upperPart (G ω)‖ + ‖lowerPart (G ω)‖) ≤
        2 / √(n : ℝ) * (r + r) :=
      mul_le_mul_of_nonneg_left (add_le_add hnot.1 hnot.2) (by positivity)
    linarith
  calc P.real {ω | 32 * K * (2 + s) < ‖gaussianEnsemble β n (G ω)‖}
      ≤ P.real {ω | r < ‖upperPart (G ω)‖} + P.real {ω | r < ‖lowerPart (G ω)‖} :=
        (measureReal_mono hsub).trans (measureReal_union_le _ _)
    _ ≤ 4 * exp (-(n * s ^ 2)) := by linarith

/-- The excess `max (‖H‖ / (32 K) - 2) 0` of the operator norm of `H = gaussianEnsemble β N G` has
the Gaussian tail `4 exp (-N t²)`, so it is integrable with mean at most `2 √(π / N)`. -/
private theorem integrable_excess_and_integral_le {G : Ω → Fin n × Fin n → ℝ} {K : ℝ≥0}
    (hind : iIndepFun (fun p ω ↦ G ω p) P)
    (hsub : ∀ p, HasSubgaussianMGF (fun ω ↦ G ω p) (K ^ 2) P) (hK32 : (0 : ℝ) < 32 * K)
    (hXm : AEMeasurable (fun ω ↦ ‖gaussianEnsemble β n (G ω)‖) P) (hn : 0 < n) :
    Integrable (fun ω ↦ max (‖gaussianEnsemble β n (G ω)‖ / (32 * K) - 2) 0) P ∧
      ∫ ω, max (‖gaussianEnsemble β n (G ω)‖ / (32 * K) - 2) 0 ∂P ≤ 2 * √(π / n) := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  set X : Ω → ℝ := fun ω ↦ ‖gaussianEnsemble β n (G ω)‖
  set Y : Ω → ℝ := fun ω ↦ max (X ω / (32 * K) - 2) 0
  have hYm : AEMeasurable Y P := ((hXm.div_const _).sub_const 2).max aemeasurable_const
  have hY0 : 0 ≤ᵐ[P] Y := ae_of_all _ fun _ ↦ le_max_right _ _
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hgauss : Integrable (fun t : ℝ ↦ 4 * exp (-n * t ^ 2)) :=
    (integrable_exp_neg_mul_sq hnR).const_mul 4
  have hlint : ∫⁻ ω, ENNReal.ofReal (Y ω) ∂P ≤ ENNReal.ofReal (2 * √(π / n)) := by
    rw [lintegral_eq_lintegral_meas_lt P hY0 hYm]
    calc ∫⁻ t in Set.Ioi 0, P {ω | t < Y ω}
        ≤ ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (4 * exp (-n * t ^ 2)) := by
          refine setLIntegral_mono' measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
          have hYt : {ω | t < Y ω} ⊆ {ω | 32 * K * (2 + t) < ‖gaussianEnsemble β n (G ω)‖} := by
            intro ω hω
            have hω' : X ω / (32 * K) ∈ {x : ℝ | t < max (x - 2) 0} := hω
            rw [TauCeti.setOf_lt_max_sub_zero ht.le] at hω'
            exact (lt_div_iff₀' hK32).mp hω'
          refine (measure_mono hYt).trans
            ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).2 ?_)
          rw [neg_mul]
          exact hind.measureReal_lt_l2_opNorm_gaussianEnsemble_le hsub ht.le
      _ = ENNReal.ofReal (∫ t in Set.Ioi 0, 4 * exp (-n * t ^ 2)) :=
          (ofReal_integral_eq_lintegral_ofReal hgauss.integrableOn
            (ae_of_all _ fun _ ↦ by positivity)).symm
      _ = ENNReal.ofReal (2 * √(π / n)) := by
          rw [integral_const_mul, integral_gaussian_Ioi]
          ring_nf
  exact MeasureTheory.integrable_and_integral_le_of_lintegral_ofReal_le hYm.aestronglyMeasurable
    hY0 (E := ⟨2 * √(π / n), by positivity⟩) (hlint.trans_eq (ENNReal.ofReal_eq_coe_nnreal _))

/-- **The operator norm of the GOE and GUE is integrable.** If every coordinate of the array `G`
is integrable (for instance sub-Gaussian, by `ProbabilityTheory.HasSubgaussianMGF.integrable`),
then the Euclidean operator norm of `gaussianEnsemble β N G` is integrable, since the matrix is a
fixed linear combination of the coordinates. Its mean is bounded by
`ProbabilityTheory.iIndepFun.integral_l2_opNorm_gaussianEnsemble_le`. -/
theorem integrable_l2_opNorm_gaussianEnsemble {G : Ω → Fin n × Fin n → ℝ}
    (hint : ∀ p, Integrable (fun ω ↦ G ω p) P) :
    Integrable (fun ω ↦ ‖gaussianEnsemble β n (G ω)‖) P := by
  simp_rw [gaussianEnsemble_eq_sum_smul_single β n (G _)]
  exact (integrable_finsetSum _ fun p _ ↦ (hint p).smul_const _).norm

/-- **The mean operator norm of the GOE and GUE is bounded.** If the array `G` has independent
coordinates, each sub-Gaussian with variance proxy `K²`, the Euclidean operator norm of
`gaussianEnsemble β N G`, which is integrable by
`TauCeti.Probability.integrable_l2_opNorm_gaussianEnsemble`, has mean at most
`K (64 + 64 √(π / N))`, uniformly bounded in `N`. -/
theorem _root_.ProbabilityTheory.iIndepFun.integral_l2_opNorm_gaussianEnsemble_le
    {G : Ω → Fin n × Fin n → ℝ} {K : ℝ≥0} (hind : iIndepFun (fun p ω ↦ G ω p) P)
    (hsub : ∀ p, HasSubgaussianMGF (fun ω ↦ G ω p) (K ^ 2) P) :
    ∫ ω, ‖gaussianEnsemble β n (G ω)‖ ∂P ≤ K * (64 + 64 * √(π / n)) := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  -- For `K = 0` the coordinates, hence the matrices, vanish almost surely.
  rcases eq_or_ne K 0 with rfl | hK
  · have hzero : ∀ᵐ ω ∂P, G ω = 0 := by
      have hentries : ∀ᵐ ω ∂P, ∀ p, G ω p = 0 := ae_all_iff.2 fun p ↦
        (by simpa only [zero_pow two_ne_zero] using hsub p :
          HasSubgaussianMGF (fun ω ↦ G ω p) 0 P).ae_eq_zero_of_hasSubgaussianMGF_zero
      filter_upwards [hentries] with ω hω
      exact funext hω
    have h0 : (fun ω ↦ ‖gaussianEnsemble β n (G ω)‖) =ᵐ[P] fun _ ↦ (0 : ℝ) :=
      hzero.mono fun ω hω ↦ by simp only [hω, gaussianEnsemble_zero, norm_zero]
    rw [integral_congr_ae h0]
    simp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 (ω : Ω) : ‖gaussianEnsemble β 0 (G ω)‖ = 0 := norm_of_subsingleton _
    simp only [h0, integral_zero]
    positivity
  have hK32 : (0 : ℝ) < 32 * K := by have := pos_iff_ne_zero.2 hK; positivity
  have hXm : AEMeasurable (fun ω ↦ ‖gaussianEnsemble β n (G ω)‖) P :=
    (continuous_norm.comp continuous_gaussianEnsemble).measurable.comp_aemeasurable
      (AEMeasurable.of_eval fun p ↦ (hsub p).aemeasurable)
  obtain ⟨hYi, hYint⟩ := integrable_excess_and_integral_le hind hsub hK32 hXm hn
  set X : Ω → ℝ := fun ω ↦ ‖gaussianEnsemble β n (G ω)‖
  set Y : Ω → ℝ := fun ω ↦ max (X ω / (32 * K) - 2) 0
  have hXY (ω : Ω) : X ω ≤ 64 * K + 32 * K * Y ω := by
    have h := (div_le_iff₀ hK32).1 (sub_le_iff_le_add.1 (le_max_left (X ω / (32 * K) - 2) 0))
    simp only [Y]
    linarith
  have hbound : Integrable (fun ω ↦ 64 * K + 32 * K * Y ω) P :=
    (integrable_const _).add (hYi.const_mul _)
  have hXi : Integrable X P := integrable_l2_opNorm_gaussianEnsemble fun p ↦ (hsub p).integrable
  calc ∫ ω, X ω ∂P ≤ ∫ ω, (64 * K + 32 * K * Y ω) ∂P := integral_mono hXi hbound hXY
    _ = 64 * K + 32 * K * ∫ ω, Y ω ∂P := by
        rw [integral_add (integrable_const _) (hYi.const_mul _), integral_const,
          integral_const_mul, probReal_univ, one_smul]
    _ ≤ K * (64 + 64 * √(π / n)) := by
        nlinarith [K.coe_nonneg]

/-- **The tail of the largest eigenvalue of the GOE and GUE.** If the array `G` has independent
coordinates, each sub-Gaussian with variance proxy `K²`, then for every `s ≥ 0` the largest
eigenvalue of `gaussianEnsemble β N G` has absolute value larger than `32 K (2 + s)` with
probability at most `4 exp (-N s²)`. -/
theorem _root_.ProbabilityTheory.iIndepFun.measureReal_lt_abs_iSup_eigenvalues_gaussianEnsemble_le
    {G : Ω → Fin n × Fin n → ℝ} {K : ℝ≥0} (hind : iIndepFun (fun p ω ↦ G ω p) P)
    (hsub : ∀ p, HasSubgaussianMGF (fun ω ↦ G ω p) (K ^ 2) P) {s : ℝ} (hs : 0 ≤ s) :
    P.real {ω | 32 * K * (2 + s) <
        |⨆ i, (isHermitian_gaussianEnsemble β n (G ω)).eigenvalues i|} ≤
      4 * exp (-(n * s ^ 2)) := by
  have hsub' : {ω | 32 * K * (2 + s) <
      |⨆ i, (isHermitian_gaussianEnsemble β n (G ω)).eigenvalues i|} ⊆
      {ω | 32 * K * (2 + s) < ‖gaussianEnsemble β n (G ω)‖} :=
    fun ω hω ↦ lt_of_lt_of_le hω
      (isHermitian_gaussianEnsemble β n (G ω)).abs_iSup_eigenvalues_le_l2_opNorm
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  exact (measureReal_mono hsub' (measure_ne_top _ _)).trans
    (hind.measureReal_lt_l2_opNorm_gaussianEnsemble_le hsub hs)

/-- The law of the largest eigenvalue leaves `[-32 K (2 + s), 32 K (2 + s)]` with probability at
most `4 exp (-N s²)`, written with the inverse speed `N⁻¹` of
`TauCeti.Probability.isExponentiallyTight_map_iSup_eigenvalues_gaussianEnsemble`. -/
private theorem map_iSup_eigenvalues_gaussianEnsemble_compl_Icc_le
    {G : Ω → Fin (n + 1) × Fin (n + 1) → ℝ} {K : ℝ≥0} (hind : iIndepFun (fun p ω ↦ G ω p) P)
    (hsub : ∀ p, HasSubgaussianMGF (fun ω ↦ G ω p) (K ^ 2) P) {s : ℝ} (hs : 0 ≤ s) :
    (P.map fun ω ↦ ⨆ i, (isHermitian_gaussianEnsemble β (n + 1) (G ω)).eigenvalues i)
        (Set.Icc (-(32 * K * (2 + s))) (32 * K * (2 + s)))ᶜ ≤
      4 * ENNReal.ofReal (exp (-s ^ 2 / ((n + 1 : ℝ≥0)⁻¹ : ℝ≥0))) := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hmeas : AEMeasurable (fun ω ↦
      ⨆ i, (isHermitian_gaussianEnsemble β (n + 1) (G ω)).eigenvalues i) P :=
    measurable_iSup_eigenvalues_gaussianEnsemble.comp_aemeasurable
      (AEMeasurable.of_eval fun p ↦ (hsub p).aemeasurable)
  rw [Measure.map_apply_of_aemeasurable hmeas measurableSet_Icc.compl]
  have hreal := hind.measureReal_lt_abs_iSup_eigenvalues_gaussianEnsemble_le (β := β) hsub hs
  have hpre : (fun ω ↦ ⨆ i, (isHermitian_gaussianEnsemble β (n + 1) (G ω)).eigenvalues i) ⁻¹'
      (Set.Icc (-(32 * K * (2 + s))) (32 * K * (2 + s)))ᶜ ⊆ {ω | 32 * K * (2 + s) <
        |⨆ i, (isHermitian_gaussianEnsemble β (n + 1) (G ω)).eigenvalues i|} :=
    fun ω hω ↦ lt_of_not_ge fun h ↦ hω (abs_le.mp h)
  calc P _ ≤ P {ω | 32 * K * (2 + s) <
        |⨆ i, (isHermitian_gaussianEnsemble β (n + 1) (G ω)).eigenvalues i|} :=
        measure_mono hpre
    _ ≤ ENNReal.ofReal (4 * exp (-((n + 1 : ℕ) * s ^ 2))) :=
        (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).2 hreal
    _ = 4 * ENNReal.ofReal (exp (-s ^ 2 / ((n + 1 : ℝ≥0)⁻¹ : ℝ≥0))) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
        congr 3
        push_cast
        field_simp

/-- **Exponential tightness of the largest eigenvalue of the GOE and GUE at speed `N`.** If each
array `G n`, on its own probability space `(Ω n, P n)`, has independent coordinates, each
sub-Gaussian with one variance proxy `K²` (for instance standard Gaussian with `K = 1`, by
`TauCeti.Probability.hasLaw_pi_iff` and `ProbabilityTheory.HasLaw.hasSubgaussianMGF`), the laws of
the largest eigenvalues of `gaussianEnsemble β N (G n)`, `N = n + 1`, are exponentially tight at
inverse speed `N⁻¹`: for every level `L` there is a compact interval `C` with
`limsup N⁻¹ log P(λ_max ∉ C) ≤ -L`. With a weak large deviation principle this gives the full
principle (`TauCeti.Probability.HasWeakLDP.hasLDP`); it is the tightness input of the
largest-eigenvalue large deviation principle (Anderson–Guionnet–Zeitouni, Theorem 2.6.6). -/
theorem isExponentiallyTight_map_iSup_eigenvalues_gaussianEnsemble {Ω : ℕ → Type*}
    {mΩ : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)}
    {G : ∀ n : ℕ, Ω n → Fin (n + 1) × Fin (n + 1) → ℝ} {K : ℝ≥0}
    (hind : ∀ n, iIndepFun (fun p ω ↦ G n ω p) (P n))
    (hsub : ∀ n p, HasSubgaussianMGF (fun ω ↦ G n ω p) (K ^ 2) (P n)) :
    IsExponentiallyTight atTop (fun n : ℕ ↦ (n + 1 : ℝ≥0)⁻¹)
      (fun n ↦ (P n).map fun ω ↦
        ⨆ i, (isHermitian_gaussianEnsemble β (n + 1) (G n ω)).eigenvalues i) := by
  rw [isExponentiallyTight_iff]
  intro L
  set s := √(max L 0)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hsL : L ≤ s ^ 2 := by rw [Real.sq_sqrt (le_max_right _ _)]; exact le_max_left _ _
  refine ⟨Set.Icc (-(32 * K * (2 + s))) (32 * K * (2 + s)), isCompact_Icc, ?_⟩
  -- The probability of leaving the interval is at most `4 exp (-N s²)`.
  have hbound (n : ℕ) := map_iSup_eigenvalues_gaussianEnsemble_compl_Icc_le (β := β) (hind n)
    (hsub n) hs
  have hε : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ≥0)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)
  calc limsup (fun n : ℕ ↦ ((((n + 1 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) : EReal) * ENNReal.log
        (((P n).map fun ω ↦ ⨆ i, (isHermitian_gaussianEnsemble β (n + 1) (G n ω)).eigenvalues i)
          (Set.Icc (-(32 * K * (2 + s))) (32 * K * (2 + s)))ᶜ)) atTop
      ≤ limsup (fun n : ℕ ↦ ((((n + 1 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) : EReal) * ENNReal.log
          (4 * (ENNReal.ofReal (exp (-s ^ 2 / ((n + 1 : ℝ≥0)⁻¹ : ℝ≥0))) * 1))) atTop := by
        simp only [mul_one]
        exact TauCeti.ENNReal.limsup_coe_mul_log_mono (.of_forall hbound)
    _ = limsup (fun n : ℕ ↦ ((-s ^ 2 : ℝ) : EReal)) atTop := by
        rw [TauCeti.ENNReal.limsup_coe_mul_log_const_mul hε (by norm_num) (by norm_num)]
        congr 1
        funext n
        rw [TauCeti.ENNReal.coe_mul_log_ofReal_exp_div_mul (by positivity), ENNReal.log_one,
          mul_zero, add_zero]
    _ ≤ -(L : EReal) := by
        rw [limsup_const]
        exact_mod_cast neg_le_neg hsL

end TauCeti.Probability
