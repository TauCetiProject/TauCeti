/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Probability.LargeDeviations.Weak
public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Eigenvalues
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.SpecialFunctions.Log.ENNRealLog.Basic
import TauCeti.Analysis.SpecialFunctions.Log.ENNRealLog.LargestTerm
import TauCeti.Probability.Moments.SubGaussian.Basic
import TauCeti.Probability.Moments.SubGaussian.Matrix

/-!
# The operator norm of the GOE and GUE and exponential tightness of the largest eigenvalue

For an array `g` of independent coordinates, sub-Gaussian with variance proxy `K²` (for instance
standard Gaussian ones, with `K = 1`), the matrix
`TauCeti.Probability.gaussianEnsemble β N g` (the GOE for `β = 1`, the GUE otherwise) has
Euclidean operator norm of order one with exponentially high probability at speed `N`:
`P(‖H‖ > 32 K (2 + s)) ≤ 4 exp (-N s²)` for every `s ≥ 0`, and its mean is bounded uniformly in
`N`. Consequently its largest eigenvalue is
exponentially tight at speed `N`: for every level `L` it leaves a compact interval with probability
at most `exp (-L N)` for large `N`. This is the exponential tightness required by the
largest-eigenvalue large deviation principle (Anderson–Guionnet–Zeitouni, Theorem 2.6.6), whose
rate `TauCeti.Probability.gaussianLargestEigenvalueRate β` grows quadratically.

The proof writes `√N H = W + Wᵀ` for the GOE and `√N H = (X + Xᴴ) / √2` with `X = W + I V` for
the GUE, where the real upper-triangular matrix `W` carries the coordinates `g (i, j)`, `i < j`,
and `g (i, i) / √2`, and the real strictly upper-triangular matrix `V` carries the coordinates
`g (j, i)`, `i < j`. These two real triangular matrices have independent `K²`-sub-Gaussian (or
zero) entries, so the sub-Gaussian
net bound `ProbabilityTheory.iIndepFun.measureReal_matrix_l2_opNorm_gt_le` (Vershynin, Theorem
4.4.5) bounds their norms by `8 K (2 √N + t)` outside probability `2 exp (-t²)`.

## Main results

* `TauCeti.Probability.measureReal_lt_l2_opNorm_gaussianEnsemble_le`: the operator-norm tail
  `P(32 K (2 + s) < ‖gaussianEnsemble β N G‖) ≤ 4 exp (-N s²)`.
* `TauCeti.Probability.integral_l2_opNorm_gaussianEnsemble_le`: the mean operator norm is at most
  `K (64 + 64 √(π / N))`.
* `TauCeti.Probability.measureReal_lt_abs_iSup_eigenvalues_gaussianEnsemble_le`: the same tail
  for the absolute value of the largest eigenvalue.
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

/-- The real strictly upper-triangular matrix with entries `g (j, i)` above the diagonal. -/
private def lowerPart (g : Fin n × Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ if i < j then g (j, i) else 0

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
  rcases lt_trichotomy i j with h | rfl | h
  · simp only [h.ne, h, ite_false, ite_true]
    simp only [conjTranspose_add, conjTranspose_smul, RCLike.star_def, Complex.conj_I, neg_smul,
      Matrix.add_apply, map_apply, upperPart, h, ↓reduceIte, Matrix.smul_apply, lowerPart,
      smul_eq_mul, conjTranspose_apply, h.not_gt, h.ne', Complex.ofReal_zero, star_zero,
      Matrix.neg_apply, mul_zero, neg_zero, add_zero]
    field_simp
  · simp only [ite_true]
    simp only [conjTranspose_add, conjTranspose_smul, RCLike.star_def, Complex.conj_I, neg_smul,
      Matrix.add_apply, map_apply, upperPart, lt_self_iff_false, ↓reduceIte, Complex.ofReal_mul,
      Complex.ofReal_inv, Matrix.smul_apply, lowerPart, Complex.ofReal_zero, smul_eq_mul, mul_zero,
      add_zero, conjTranspose_apply, star_mul', star_inv₀, Complex.conj_ofReal, Matrix.neg_apply,
      star_zero, neg_zero]
    field_simp
    rw [← Complex.ofReal_pow, Real.sq_sqrt zero_le_two]
    push_cast
    ring
  · simp only [h.ne', h.not_gt, ite_false]
    simp only [conjTranspose_add, conjTranspose_smul, RCLike.star_def, Complex.conj_I, neg_smul,
      Matrix.add_apply, map_apply, upperPart, h.not_gt, ↓reduceIte, h.ne', Complex.ofReal_zero,
      Matrix.smul_apply, lowerPart, smul_eq_mul, mul_zero, add_zero, conjTranspose_apply, h,
      Complex.conj_ofReal, Matrix.neg_apply, zero_add]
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

/-- The norm tail of a triangular part: for `G` with independent `K²`-sub-Gaussian coordinates,
each entry is a coordinate times a factor of absolute value at most `1`. -/
private theorem measureReal_lt_l2_opNorm_part_le {G : Ω → Fin n × Fin n → ℝ} {K : ℝ≥0}
    (hind : iIndepFun (fun p ω ↦ G ω p) P)
    (hsub : ∀ p, HasSubgaussianMGF (fun ω ↦ G ω p) (K ^ 2) P)
    {σ : Fin n × Fin n → Fin n × Fin n} (hσ : σ.Injective) (c : Fin n × Fin n → ℝ)
    (hc : ∀ p, |c p| ≤ 1) {s : ℝ} (hs : 0 ≤ s) :
    P.real {ω | 8 * K * √(n : ℝ) * (2 + s) <
        ‖(Matrix.of fun i j ↦ c (i, j) * G ω (σ (i, j)))‖} ≤
      2 * exp (-(n * s ^ 2)) := by
  have hindA : iIndepFun (fun p : Fin n × Fin n ↦ fun ω ↦
      (Matrix.of fun i j ↦ c (i, j) * G ω (σ (i, j))) p.1 p.2) P :=
    (hind.precomp hσ).comp (fun p x ↦ c p * x) fun p ↦ measurable_const.mul measurable_id
  have hsubA : ∀ i j, HasSubgaussianMGF
      (fun ω ↦ (Matrix.of fun i j ↦ c (i, j) * G ω (σ (i, j))) i j) (K ^ 2) P := by
    intro i j
    refine ((hsub (σ (i, j))).const_mul (c (i, j))).mono (mul_le_of_le_one_left (by positivity) ?_)
    have hc2 : c (i, j) ^ 2 ≤ 1 := by nlinarith [abs_le.1 (hc (i, j))]
    exact hc2
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have h := hindA.measureReal_matrix_l2_opNorm_gt_le hsubA (t := s * √(n : ℝ)) (by positivity)
  rw [Fintype.card_fin, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at h
  convert h using 4
  · ring_nf
  · ring

/-- **The operator norm of the GOE and GUE is of order one with exponentially high probability.**
If the array `G` has independent coordinates, each sub-Gaussian with variance proxy `K²` (for
instance standard Gaussian with `K = 1`, by `ProbabilityTheory.HasLaw.hasSubgaussianMGF`), then for
every `s ≥ 0` the Euclidean operator norm of `gaussianEnsemble β N G` exceeds `32 K (2 + s)` with
probability at most `4 exp (-N s²)`. The constants are not optimal: for standard Gaussian
coordinates the norm tends to `2`. -/
theorem measureReal_lt_l2_opNorm_gaussianEnsemble_le {G : Ω → Fin n × Fin n → ℝ} {K : ℝ≥0}
    (hind : iIndepFun (fun p ω ↦ G ω p) P)
    (hsub : ∀ p, HasSubgaussianMGF (fun ω ↦ G ω p) (K ^ 2) P) {s : ℝ} (hs : 0 ≤ s) :
    P.real {ω | 32 * K * (2 + s) < ‖gaussianEnsemble β n (G ω)‖} ≤ 4 * exp (-(n * s ^ 2)) := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  -- Both triangular parts are matrices `c (i, j) * G (σ (i, j))` with `|c| ≤ 1`.
  have hup (g : Fin n × Fin n → ℝ) : upperPart g = Matrix.of fun i j ↦
      (if i < j then 1 else if i = j then (√2)⁻¹ else 0) * g (id (i, j)) := by
    ext i j
    simp only [upperPart, of_apply, id]
    split_ifs <;> simp
  have hlow (g : Fin n × Fin n → ℝ) : lowerPart g = Matrix.of fun i j ↦
      (if i < j then 1 else 0) * g (Prod.swap (i, j)) := by
    ext i j
    simp only [lowerPart, of_apply, Prod.swap_prod_mk]
    split_ifs <;> simp
  have hU := measureReal_lt_l2_opNorm_part_le hind hsub (σ := id) Function.injective_id
    (fun p : Fin n × Fin n ↦ if p.1 < p.2 then 1 else if p.1 = p.2 then (√2)⁻¹ else 0)
    (fun p ↦ by
      have h2 : (√2 : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 one_le_two)
      split_ifs <;> simp [abs_of_nonneg, h2]) hs
  have hV := measureReal_lt_l2_opNorm_part_le hind hsub Prod.swap_injective
    (fun p : Fin n × Fin n ↦ if p.1 < p.2 then 1 else 0) (fun p ↦ by split_ifs <;> simp) hs
  simp only [← hup, ← hlow] at hU hV
  -- Outside both tail events the bound `‖H‖ ≤ 2 / √N (‖W‖ + ‖V‖)` gives `‖H‖ ≤ 32 K (2 + s)`.
  set r : ℝ := 8 * K * √(n : ℝ) * (2 + s)
  have hsub : {ω | 32 * K * (2 + s) < ‖gaussianEnsemble β n (G ω)‖} ⊆
      {ω | r < ‖upperPart (G ω)‖} ∪ {ω | r < ‖lowerPart (G ω)‖} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnot hω
    have hbound := l2_opNorm_gaussianEnsemble_le β (G ω)
    have hsq : 2 / √(n : ℝ) * (r + r) ≤ 32 * K * (2 + s) := by
      rcases eq_or_lt_of_le (Real.sqrt_nonneg (n : ℝ)) with h0 | hpos
      · rw [← h0, div_zero, zero_mul]
        positivity
      · refine le_of_eq ?_
        simp only [r]
        field_simp
        ring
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
    (hsub : ∀ p, HasSubgaussianMGF (fun ω ↦ G ω p) (K ^ 2) P) (hK : K ≠ 0) (hn : 0 < n) :
    Integrable (fun ω ↦ max (‖gaussianEnsemble β n (G ω)‖ / (32 * K) - 2) 0) P ∧
      ∫ ω, max (‖gaussianEnsemble β n (G ω)‖ / (32 * K) - 2) 0 ∂P ≤ 2 * √(π / n) := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hK32 : (0 : ℝ) < 32 * K := by have := pos_iff_ne_zero.2 hK; positivity
  have hGm : AEMeasurable G P := AEMeasurable.of_eval fun p ↦ (hsub p).aemeasurable
  set X : Ω → ℝ := fun ω ↦ ‖gaussianEnsemble β n (G ω)‖
  have hXm : AEMeasurable X P :=
    (continuous_norm.comp continuous_gaussianEnsemble).measurable.comp_aemeasurable hGm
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
            simp only [Set.mem_ofPred_eq, Y, lt_max_iff, ht.not_gt, or_false] at hω ⊢
            have h := (lt_div_iff₀ hK32).1 (by linarith : 2 + t < X ω / (32 * K))
            simp only [X] at h
            linarith
          calc P {ω | t < Y ω} ≤ P {ω | 32 * K * (2 + t) < ‖gaussianEnsemble β n (G ω)‖} :=
                measure_mono hYt
            _ = ENNReal.ofReal (P.real {ω | 32 * K * (2 + t) < ‖gaussianEnsemble β n (G ω)‖}) :=
                (ofReal_measureReal (measure_ne_top _ _)).symm
            _ ≤ ENNReal.ofReal (4 * exp (-n * t ^ 2)) := by
                refine ENNReal.ofReal_le_ofReal ?_
                rw [neg_mul]
                exact measureReal_lt_l2_opNorm_gaussianEnsemble_le hind hsub ht.le
      _ = ENNReal.ofReal (∫ t in Set.Ioi 0, 4 * exp (-n * t ^ 2)) :=
          (ofReal_integral_eq_lintegral_ofReal hgauss.integrableOn
            (ae_of_all _ fun _ ↦ by positivity)).symm
      _ = ENNReal.ofReal (2 * √(π / n)) := by
          rw [integral_const_mul, integral_gaussian_Ioi]
          ring_nf
  have hYi : Integrable Y P := by
    refine ⟨hYm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hY0]
    exact hlint.trans_lt ENNReal.ofReal_lt_top
  have hYint : ∫ ω, Y ω ∂P ≤ 2 * √(π / n) := by
    rw [integral_eq_lintegral_of_nonneg_ae hY0 hYm.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hlint
  exact ⟨hYi, hYint⟩

/-- **The mean operator norm of the GOE and GUE is bounded.** If the array `G` has independent
coordinates, each sub-Gaussian with variance proxy `K²`, the Euclidean operator norm of
`gaussianEnsemble β N G` has mean at most `K (64 + 64 √(π / N))`, uniformly bounded in `N`. The
proof integrates the tail `TauCeti.Probability.measureReal_lt_l2_opNorm_gaussianEnsemble_le`
(layer-cake formula), which also shows that the norm is integrable. -/
theorem integral_l2_opNorm_gaussianEnsemble_le {G : Ω → Fin n × Fin n → ℝ} {K : ℝ≥0}
    (hind : iIndepFun (fun p ω ↦ G ω p) P)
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
  · have h0 (ω : Ω) : ‖gaussianEnsemble β 0 (G ω)‖ = 0 := by
      rw [Subsingleton.elim (gaussianEnsemble β 0 (G ω)) 0, norm_zero]
    simp only [h0, integral_zero]
    positivity
  have hK32 : (0 : ℝ) < 32 * K := by have := pos_iff_ne_zero.2 hK; positivity
  have hGm : AEMeasurable G P := AEMeasurable.of_eval fun p ↦ (hsub p).aemeasurable
  set X : Ω → ℝ := fun ω ↦ ‖gaussianEnsemble β n (G ω)‖
  have hXm : AEMeasurable X P :=
    (continuous_norm.comp continuous_gaussianEnsemble).measurable.comp_aemeasurable hGm
  set Y : Ω → ℝ := fun ω ↦ max (X ω / (32 * K) - 2) 0
  have hXY (ω : Ω) : X ω ≤ 64 * K + 32 * K * Y ω := by
    have h := (div_le_iff₀ hK32).1 (sub_le_iff_le_add.1 (le_max_left (X ω / (32 * K) - 2) 0))
    simp only [Y]
    linarith
  obtain ⟨hYi, hYint⟩ := integrable_excess_and_integral_le (β := β) hind hsub hK hn
  have hbound : Integrable (fun ω ↦ 64 * K + 32 * K * Y ω) P :=
    (integrable_const _).add (hYi.const_mul _)
  have hXi : Integrable X P :=
    hbound.mono' hXm.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hXY ω)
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
theorem measureReal_lt_abs_iSup_eigenvalues_gaussianEnsemble_le
    {G : Ω → Fin (n + 1) × Fin (n + 1) → ℝ} {K : ℝ≥0} (hind : iIndepFun (fun p ω ↦ G ω p) P)
    (hsub : ∀ p, HasSubgaussianMGF (fun ω ↦ G ω p) (K ^ 2) P) {s : ℝ} (hs : 0 ≤ s) :
    P.real {ω | 32 * K * (2 + s) <
        |⨆ i, (isHermitian_gaussianEnsemble β (n + 1) (G ω)).eigenvalues i|} ≤
      4 * exp (-((n + 1 : ℕ) * s ^ 2)) := by
  have hsub' : {ω | 32 * K * (2 + s) <
      |⨆ i, (isHermitian_gaussianEnsemble β (n + 1) (G ω)).eigenvalues i|} ⊆
      {ω | 32 * K * (2 + s) < ‖gaussianEnsemble β (n + 1) (G ω)‖} :=
    fun ω hω ↦ lt_of_lt_of_le hω
      (isHermitian_gaussianEnsemble β (n + 1) (G ω)).abs_iSup_eigenvalues_le_l2_opNorm
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  exact (measureReal_mono hsub' (measure_ne_top _ _)).trans
    (measureReal_lt_l2_opNorm_gaussianEnsemble_le hind hsub hs)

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
  have hreal := measureReal_lt_abs_iSup_eigenvalues_gaussianEnsemble_le (β := β) hind hsub hs
  have hpre : (fun ω ↦ ⨆ i, (isHermitian_gaussianEnsemble β (n + 1) (G ω)).eigenvalues i) ⁻¹'
      (Set.Icc (-(32 * K * (2 + s))) (32 * K * (2 + s)))ᶜ ⊆ {ω | 32 * K * (2 + s) <
        |⨆ i, (isHermitian_gaussianEnsemble β (n + 1) (G ω)).eigenvalues i|} := by
    intro ω hω
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hω
    simp only [Set.mem_ofPred_eq, lt_abs]
    rcases hω with h | h
    · exact .inr (by linarith)
    · exact .inl h
  calc P _ ≤ P {ω | 32 * K * (2 + s) <
        |⨆ i, (isHermitian_gaussianEnsemble β (n + 1) (G ω)).eigenvalues i|} :=
        measure_mono hpre
    _ = ENNReal.ofReal (P.real {ω | 32 * K * (2 + s) <
        |⨆ i, (isHermitian_gaussianEnsemble β (n + 1) (G ω)).eigenvalues i|}) :=
        (ofReal_measureReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal (4 * exp (-((n + 1 : ℕ) * s ^ 2))) := ENNReal.ofReal_le_ofReal hreal
    _ = 4 * ENNReal.ofReal (exp (-s ^ 2 / ((n + 1 : ℝ≥0)⁻¹ : ℝ≥0))) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
        congr 3
        push_cast
        field_simp

/-- **Exponential tightness of the largest eigenvalue of the GOE and GUE at speed `N`.** If each
array `G n` has independent coordinates, each sub-Gaussian with one variance proxy `K²` (for
instance standard Gaussian with `K = 1`, by `TauCeti.Probability.hasLaw_pi_iff` and
`ProbabilityTheory.HasLaw.hasSubgaussianMGF`), the laws of the largest eigenvalues of
`gaussianEnsemble β N (G n)`, `N = n + 1`, are exponentially tight at inverse speed `N⁻¹`: for
every level `L` a compact interval is left with probability at most `exp (-L N)` for large `N`.
With a weak large deviation principle this gives the full principle
(`TauCeti.Probability.HasWeakLDP.hasLDP`); it is the tightness input of the largest-eigenvalue
large deviation principle (Anderson–Guionnet–Zeitouni, Theorem 2.6.6). -/
theorem isExponentiallyTight_map_iSup_eigenvalues_gaussianEnsemble
    {G : ∀ n : ℕ, Ω → Fin (n + 1) × Fin (n + 1) → ℝ} {K : ℝ≥0}
    (hind : ∀ n, iIndepFun (fun p ω ↦ G n ω p) P)
    (hsub : ∀ n p, HasSubgaussianMGF (fun ω ↦ G n ω p) (K ^ 2) P) :
    IsExponentiallyTight atTop (fun n : ℕ ↦ (n + 1 : ℝ≥0)⁻¹)
      (fun n ↦ P.map fun ω ↦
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
        ((P.map fun ω ↦ ⨆ i, (isHermitian_gaussianEnsemble β (n + 1) (G n ω)).eigenvalues i)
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
