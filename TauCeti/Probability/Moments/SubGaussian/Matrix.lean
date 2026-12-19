/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nickrobbins95, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Probability.Moments.SubGaussian.Basic
import TauCeti.Probability.Moments.SubGaussian.Net
import TauCeti.Analysis.InnerProductSpace.BilinearNet
import TauCeti.Analysis.Normed.Module.CoveringNumber
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Operator norms of matrices with independent sub-Gaussian entries

If the entries of a real rectangular random matrix are independent and have sub-Gaussian
moment-generating functions with variance proxy `K²`, then for every `t ≥ 0` its Euclidean
operator norm exceeds `8 K (√(card m) + √(card n) + t)` with probability at most `2 exp(-t²)`.
The same bound holds when the entries are coordinates of an independent sub-Gaussian array,
reindexed by an injective map and multiplied by weights of absolute value at most one.

The proof evaluates the matrix on two quarter-nets of unit spheres and applies the scalar
sub-Gaussian tail bound and a finite union bound. The nets, their cardinality estimates, and
the deterministic operator-norm reduction use the existing covering APIs. Empty row or column
index types and the zero variance proxy are allowed.

## Provenance

prove2me-import: the net and union-bound argument is adapted from Nickrobbins95's accepted
Prove2Me solution `d2ecdbeb-62c5-49cf-a7d1-91479ac18e8b` for
`HighDimProb.RandomMatrices.norm_of_subgaussian_matrix_v2`, exported in
`prove2me/formalpedia` at revision `483b17acc03144d875bd376cffb4e6d96aca8971`.
The source uses an Orlicz norm; here the hypotheses use Mathlib's `HasSubgaussianMGF` directly.

* https://prove2.me/submissions/d2ecdbeb-62c5-49cf-a7d1-91479ac18e8b
* R. Vershynin, *High-Dimensional Probability* (2018), Theorem 4.4.5.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped Matrix.Norms.L2Operator NNReal

namespace ProbabilityTheory

/-- The scalar form used to evaluate a rectangular matrix on two unit vectors. -/
private def matrixBilinear {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m) : ℝ :=
  ∑ p : m × n, (y p.1 * x p.2) * A p.1 p.2

private lemma inner_toEuclideanLin_eq_matrixBilinear {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m) :
    Inner.inner ℝ y ((LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)) x) =
      matrixBilinear A x y := by
  rw [real_inner_comm]
  simp only [matrixBilinear, Fintype.sum_prod_type, LinearMap.coe_toContinuousLinearMap',
    Matrix.toLpLin_apply, PiLp.inner_apply, Matrix.mulVec, dotProduct,
    RCLike.inner_apply, conj_trivial, Finset.mul_sum, mul_assoc, mul_comm]

section RandomMatrix

variable {Ω m n : Type*} [MeasurableSpace Ω] [Fintype m] [Fintype n]
  {μ : Measure Ω} {A : Ω → Matrix m n ℝ}

omit [Fintype m] [Fintype n] in
/-- Zero variance proxy forces every entry, hence the matrix, to vanish almost everywhere. -/
private lemma ae_matrix_eq_zero_of_hasSubgaussianMGF_zero [Finite m] [Finite n]
    (hA : ∀ i j, HasSubgaussianMGF (fun ω ↦ A ω i j) 0 μ) :
    ∀ᵐ ω ∂μ, A ω = 0 := by
  have hentries : ∀ᵐ ω ∂μ, ∀ i j, A ω i j = 0 :=
    ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦
      (hA i j).ae_eq_zero_of_hasSubgaussianMGF_zero
  filter_upwards [hentries] with ω hω
  ext i j
  exact hω i j

/-- Unit vectors preserve the entrywise variance proxy in the bilinear matrix form. -/
private lemma hasSubgaussianMGF_matrixBilinear
    (hindep : iIndepFun (fun p : m × n ↦ fun ω ↦ A ω p.1 p.2) μ)
    {K : ℝ≥0} (hA : ∀ i j, HasSubgaussianMGF (fun ω ↦ A ω i j) (K ^ 2) μ)
    {x : EuclideanSpace ℝ n} {y : EuclideanSpace ℝ m} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    HasSubgaussianMGF (fun ω ↦ matrixBilinear (A ω) x y) (K ^ 2) μ := by
  classical
  have hxs : ∑ j, x j ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, hx, one_pow]
  have hys : ∑ i, y i ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, hy, one_pow]
  let c : m × n → ℝ≥0 := fun p ↦ NNReal.mk ((y p.1 * x p.2) ^ 2) (sq_nonneg _) * K ^ 2
  have hind : iIndepFun (fun (p : m × n) ω ↦ (y p.1 * x p.2) * A ω p.1 p.2) μ :=
    hindep.comp (fun p a ↦ (y p.1 * x p.2) * a)
      (fun _ ↦ measurable_const.mul measurable_id)
  have hsub : ∀ p ∈ (Finset.univ : Finset (m × n)),
      HasSubgaussianMGF (fun ω ↦ (y p.1 * x p.2) * A ω p.1 p.2) (c p) μ := by
    intro p _
    simpa only [c, NNReal.mk] using (hA p.1 p.2).const_mul _
  have hc : ∑ p, c p = K ^ 2 := by
    apply NNReal.coe_injective
    simp only [NNReal.coe_sum, c, NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_pow]
    rw [← Finset.sum_mul]
    simp_rw [mul_pow, Fintype.sum_prod_type, ← Finset.sum_mul_sum]
    rw [hxs, hys, one_mul, one_mul]
  simpa only [hc, matrixBilinear] using HasSubgaussianMGF.sum_of_iIndepFun hind hsub

/-- A unit bilinear form has a two-sided Gaussian tail at the scale used by the net argument. -/
private lemma measureReal_matrixBilinear_abs_ge_le
    (hindep : iIndepFun (fun p : m × n ↦ fun ω ↦ A ω p.1 p.2) μ)
    {K : ℝ≥0} (hA : ∀ i j, HasSubgaussianMGF (fun ω ↦ A ω i j) (K ^ 2) μ)
    (hK : (0 : ℝ) < K) {x : EuclideanSpace ℝ n} {y : EuclideanSpace ℝ m}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) {s : ℝ} (hs : 0 ≤ s) :
    μ.real {ω | 4 * K * s ≤ |matrixBilinear (A ω) x y|} ≤ 2 * exp (-(4 * s ^ 2)) := by
  have hsum := hasSubgaussianMGF_matrixBilinear hindep hA hx hy
  have hu : 0 ≤ 4 * (K : ℝ) * s := by positivity
  have hright := hsum.measure_ge_le hu
  have hleft := hsum.neg.measure_ge_le hu
  have hexponent : exp (-(4 * (K : ℝ) * s) ^ 2 / (2 * (K ^ 2 : ℝ≥0))) =
      exp (-(8 * s ^ 2)) := by
    congr 1
    rw [NNReal.coe_pow]
    field_simp [ne_of_gt hK]
    ring
  rw [hexponent] at hright hleft
  have hsplit : {ω | 4 * K * s ≤ |matrixBilinear (A ω) x y|} =
      {ω | 4 * K * s ≤ matrixBilinear (A ω) x y} ∪
        {ω | 4 * K * s ≤ -matrixBilinear (A ω) x y} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, le_abs]
  rw [hsplit]
  calc
    μ.real ({ω | 4 * K * s ≤ matrixBilinear (A ω) x y} ∪
        {ω | 4 * K * s ≤ -matrixBilinear (A ω) x y}) ≤
        μ.real {ω | 4 * K * s ≤ matrixBilinear (A ω) x y} +
          μ.real {ω | 4 * K * s ≤ -matrixBilinear (A ω) x y} := measureReal_union_le _ _
    _ ≤ exp (-(8 * s ^ 2)) + exp (-(8 * s ^ 2)) := add_le_add hright hleft
    _ ≤ 2 * exp (-(4 * s ^ 2)) := by
      have he : exp (-(8 * s ^ 2)) ≤ exp (-(4 * s ^ 2)) :=
        exp_le_exp.2 (by nlinarith [sq_nonneg s])
      linarith

omit [MeasurableSpace Ω] in
/-- An unusually large matrix norm is witnessed by one pair of points in the two quarter-nets. -/
private lemma matrix_l2_opNorm_gt_subset_bilinear_net_events [DecidableEq n]
    {N : Finset (EuclideanSpace ℝ n)} {M : Finset (EuclideanSpace ℝ m)}
    (hMs : (M : Set (EuclideanSpace ℝ m)) ⊆ Metric.sphere 0 1)
    (hNcover : Metric.IsCover (1 / 4) (Metric.sphere (0 : EuclideanSpace ℝ n) 1) N)
    (hMcover : Metric.IsCover (1 / 4) (Metric.sphere (0 : EuclideanSpace ℝ m) 1) M)
    {u : ℝ} (hu : 0 ≤ u) :
    {ω | 2 * u < ‖A ω‖} ⊆
      ⋃ x ∈ N, ⋃ y ∈ M, {ω | u ≤ |matrixBilinear (A ω) x y|} := by
  intro ω hω
  by_contra hcon
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hcon
  have hbound :=
    (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (A ω))).opNorm_le_of_isCover_sphere
      (η := (1 / 4 : ℝ≥0)) (by norm_num) hu
      (hMs.trans Metric.sphere_subset_closedBall)
      (fun x hx y hy ↦ by
        rw [inner_toEuclideanLin_eq_matrixBilinear]
        exact (hcon x hx y hy).le) hNcover hMcover
  have hfactor : (1 - 2 * ((1 / 4 : ℝ≥0) : ℝ))⁻¹ = 2 := by norm_num
  rw [hfactor] at hbound
  have hnorm : ‖A ω‖ ≤ 2 * u := by
    rw [Matrix.l2_opNorm_def, LinearEquiv.trans_apply]
    exact hbound
  exact (not_lt_of_ge hnorm) hω

/-- The Euclidean operator norm of a real random matrix with independent sub-Gaussian entries
has a Gaussian tail above the dimension-dependent scale. Each entry has variance proxy `K²`
in Mathlib's MGF convention. The matrix norm is the Euclidean operator norm supplied by
`Matrix.Norms.L2Operator`; no positivity assumptions on the dimensions or `K` are needed. -/
theorem iIndepFun.measureReal_matrix_l2_opNorm_gt_le [DecidableEq n] [IsProbabilityMeasure μ]
    (hindep : iIndepFun (fun p : m × n ↦ fun ω ↦ A ω p.1 p.2) μ)
    {K : ℝ≥0} (hA : ∀ i j, HasSubgaussianMGF (fun ω ↦ A ω i j) (K ^ 2) μ)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | 8 * K * (√(Fintype.card m) + √(Fintype.card n) + t) < ‖A ω‖} ≤
      2 * exp (-(t ^ 2)) := by
  classical
  -- Zero proxy forces the matrix to vanish almost everywhere.
  by_cases hK : K = 0
  · subst K
    have hzero := ae_matrix_eq_zero_of_hasSubgaussianMGF_zero
      (by simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using hA)
    have hnull : μ {ω | 0 < ‖A ω‖} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hzero] with ω hω
      simp [hω]
    simp only [NNReal.coe_zero, mul_zero, zero_mul, Measure.real, hnull, ENNReal.toReal_zero]
    positivity
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (pos_iff_ne_zero.mpr hK)
  let s := √(Fintype.card m) + √(Fintype.card n) + t
  have hs : 0 ≤ s := by dsimp [s]; positivity
  -- Choose quarter-nets on both unit spheres; each has at most nine to the dimension points.
  obtain ⟨N, hNs, hNcover, hNc⟩ :=
    TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℝ n)
      (η := (1 / 4 : ℝ≥0)) (by norm_num)
  obtain ⟨M, hMs, hMcover, hMc⟩ :=
    TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℝ m)
      (η := (1 / 4 : ℝ≥0)) (by norm_num)
  have hNc' : (N.card : ℝ) ≤ 9 ^ Fintype.card n := by norm_num at hNc; exact hNc
  have hMc' : (M.card : ℝ) ≤ 9 ^ Fintype.card m := by norm_num at hMc; exact hMc
  have htail : ∀ x ∈ N, ∀ y ∈ M,
      μ.real {ω | 4 * K * s ≤ |matrixBilinear (A ω) x y|} ≤ 2 * exp (-(4 * s ^ 2)) :=
    fun x hx y hy ↦ measureReal_matrixBilinear_abs_ge_le hindep hA hKpos
      (mem_sphere_zero_iff_norm.mp (hNs hx)) (mem_sphere_zero_iff_norm.mp (hMs hy)) hs
  have hbad : {ω | 8 * (K : ℝ) * s < ‖A ω‖} ⊆
      ⋃ x ∈ N, ⋃ y ∈ M, {ω | 4 * K * s ≤ |matrixBilinear (A ω) x y|} := by
    have hscale : 2 * (4 * (K : ℝ) * s) = 8 * K * s := by ring
    simpa only [hscale] using
      matrix_l2_opNorm_gt_subset_bilinear_net_events hMs hNcover hMcover
        (show 0 ≤ 4 * (K : ℝ) * s by positivity)
  -- Sum the scalar tail over the net pairs, then absorb the cardinality cost in the exponent.
  calc
    μ.real {ω | 8 * K * (√(Fintype.card m) + √(Fintype.card n) + t) < ‖A ω‖}
        ≤ μ.real (⋃ x ∈ N, ⋃ y ∈ M,
            {ω | 4 * K * s ≤ |matrixBilinear (A ω) x y|}) :=
      measureReal_mono hbad (measure_ne_top _ _)
    _ ≤ ∑ x ∈ N, μ.real (⋃ y ∈ M,
        {ω | 4 * K * s ≤ |matrixBilinear (A ω) x y|}) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ x ∈ N, ∑ y ∈ M,
        μ.real {ω | 4 * K * s ≤ |matrixBilinear (A ω) x y|} :=
      Finset.sum_le_sum fun _ _ ↦ measureReal_biUnion_finset_le _ _
    _ ≤ ∑ x ∈ N, ∑ y ∈ M, 2 * exp (-(4 * s ^ 2)) :=
      Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun y hy ↦ htail x hx y hy
    _ = 2 * ((N.card : ℝ) * M.card * exp (-(4 * s ^ 2))) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≤ 2 * exp (-(t ^ 2)) :=
      mul_le_mul_of_nonneg_left
        (TauCeti.net_card_mul_exp_le hNc' hMc'
          (Nat.cast_nonneg _) ht) (by norm_num)

/-- The operator-norm tail of `ProbabilityTheory.iIndepFun.measureReal_matrix_l2_opNorm_gt_le`
for a matrix whose entries are reindexed and weighted coordinates of an array `G` of independent
random variables, each sub-Gaussian with variance proxy `K²`: the `(i, j)` entry is
`c (i, j) * G (σ (i, j))` for an injective reindexing `σ` and weights `c` of absolute value at
most `1`. The matrix is real. For instance, a symmetric or Hermitian random matrix built from one
independent array is assembled from real triangular matrices of this form, which carry, up to
scaling, the real and the imaginary parts of its upper-triangular entries. -/
theorem iIndepFun.measureReal_weighted_matrix_l2_opNorm_gt_le [DecidableEq n] {ι : Type*}
    {G : Ω → ι → ℝ} (hind : iIndepFun (fun p ω ↦ G ω p) μ) {K : ℝ≥0}
    (hsub : ∀ p, HasSubgaussianMGF (fun ω ↦ G ω p) (K ^ 2) μ) {σ : m × n → ι}
    (hσ : σ.Injective) (c : m × n → ℝ) (hc : ∀ p, |c p| ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | 8 * K * (√(Fintype.card m) + √(Fintype.card n) + t) <
        ‖Matrix.of fun i j ↦ c (i, j) * G ω (σ (i, j))‖} ≤ 2 * exp (-(t ^ 2)) := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  have hindA : iIndepFun (fun p : m × n ↦ fun ω ↦
      (Matrix.of fun i j ↦ c (i, j) * G ω (σ (i, j))) p.1 p.2) μ :=
    (hind.precomp hσ).comp (fun p x ↦ c p * x) fun p ↦ measurable_const.mul measurable_id
  refine hindA.measureReal_matrix_l2_opNorm_gt_le (fun i j ↦ ?_) ht
  -- The weight `c (i, j)` turns the proxy `K²` into `c (i, j)² K² ≤ K²`.
  refine ((hsub (σ (i, j))).const_mul (c (i, j))).mono (mul_le_of_le_one_left (by positivity) ?_)
  exact NNReal.coe_le_one.1 ((sq_le_one_iff_abs_le_one _).2 (hc (i, j)))

/-- For a matrix with at least half as many rows as columns and independent sub-Gaussian
entries of variance proxy `L²`, the probability that its Euclidean operator norm exceeds
`28 L √(card m)` is at most `2 exp(-card m)`. -/
theorem iIndepFun.measureReal_l2_opNorm_gt_le_of_card_le_two_mul [DecidableEq n]
    (hind : iIndepFun (fun ij : m × n ↦ fun ω ↦ A ω ij.1 ij.2) μ)
    {L : ℝ≥0} (hA : ∀ i j, HasSubgaussianMGF (fun ω ↦ A ω i j) (L ^ 2) μ)
    (hdim : Fintype.card n ≤ 2 * Fintype.card m) :
    μ.real {ω | 28 * (L : ℝ) * Real.sqrt (Fintype.card m) < ‖A ω‖} ≤
      2 * Real.exp (-(Fintype.card m : ℝ)) := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  let d : ℝ := Fintype.card m
  have hd_nonneg : 0 ≤ d := by positivity
  have hnorm := hind.measureReal_matrix_l2_opNorm_gt_le hA (t := Real.sqrt d) (by positivity)
  rw [Real.sq_sqrt hd_nonneg] at hnorm
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans hnorm
  intro ω hω
  have hcard : (Fintype.card n : ℝ) ≤ 2 * d := by dsimp only [d]; exact_mod_cast hdim
  -- `√(card n) ≤ (3 / 2) √(card m)`, since `card n ≤ 2 card m ≤ (3 / 2)² card m`.
  have hsqrt : Real.sqrt (Fintype.card n) ≤ 3 / 2 * Real.sqrt d := by
    refine (Real.sqrt_le_left (by positivity)).2 ?_
    rw [mul_pow, Real.sq_sqrt hd_nonneg]
    linarith
  have hthreshold : 8 * (L : ℝ) * (Real.sqrt d + Real.sqrt (Fintype.card n) +
      Real.sqrt d) ≤ 28 * (L : ℝ) * Real.sqrt d := by
    have hh := mul_nonneg L.coe_nonneg (sub_nonneg.mpr hsqrt)
    nlinarith only [hh]
  exact hthreshold.trans_lt hω

end RandomMatrix

end ProbabilityTheory

namespace TauCeti.Probability

/-- For every positive probability tolerance, square matrices of bounded size with independent
sub-Gaussian entries admit a uniform Euclidean operator-norm cutoff. -/
theorem exists_measureReal_l2_opNorm_gt_le_of_card_le (K : ℝ≥0) (N : ℕ)
    {p : ℝ} (hp : 0 < p) :
    ∃ R : ℝ, 1 ≤ R ∧
      ∀ {Ω n : Type*} [MeasurableSpace Ω] [Fintype n] [DecidableEq n] {P : Measure Ω}
        {A : Ω → Matrix n n ℝ},
        iIndepFun (fun ij : n × n ↦ fun ω ↦ A ω ij.1 ij.2) P →
        (∀ i j, HasSubgaussianMGF (fun ω ↦ A ω i j) K P) →
        Fintype.card n ≤ N → P.real {ω | R < ‖A ω‖} ≤ p := by
  let q := min p 1
  have hq : 0 < q := lt_min hp zero_lt_one
  let t := √(log (2 / q))
  have ht₂ : t ^ 2 = log (2 / q) := by
    apply sq_sqrt (log_nonneg ((le_div_iff₀ hq).2 ?_))
    rw [one_mul]
    exact (min_le_right p 1).trans (by norm_num)
  have htail : 2 * exp (-(t ^ 2)) = q := by
    rw [ht₂, exp_neg, exp_log (by positivity)]
    field_simp
  let R := max 1 (8 * ((K : ℝ) + 1) * (√N + √N + t))
  refine ⟨R, le_max_left _ _, ?_⟩
  intro Ω n _ _ _ P A hind hA hN
  have := hind.isProbabilityMeasure
  have hKReal : (K : ℝ) ≤ ((K : ℝ) + 1) ^ 2 := by nlinarith [K.coe_nonneg]
  have hK : K ≤ (K + 1) ^ 2 := by exact_mod_cast hKReal
  have hdN : √(Fintype.card n : ℝ) ≤ √N := sqrt_le_sqrt (by exact_mod_cast hN)
  have hR : 8 * ((K : ℝ) + 1) * (√(Fintype.card n) + √(Fintype.card n) + t) ≤ R := by
    calc
      _ ≤ 8 * ((K : ℝ) + 1) * (√N + √N + t) := by gcongr
      _ ≤ R := le_max_right _ _
  have hnorm := hind.measureReal_matrix_l2_opNorm_gt_le (fun i j ↦ (hA i j).mono hK)
    (t := t) (sqrt_nonneg _)
  rw [NNReal.coe_add, NNReal.coe_one, htail] at hnorm
  exact ((measureReal_mono (fun _ hω ↦ hR.trans_lt hω) (measure_ne_top _ _)).trans
    hnorm).trans (min_le_left _ _)

end TauCeti.Probability
