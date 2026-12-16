/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Concentration.Poincare.Gaussian.LogSobolev.Multivariate
public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.LargeDeviation
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Concentration of the eigenvalues of the GOE and GUE

Each entry of the matrix `TauCeti.Probability.gaussianEnsemble β N g` has squared modulus at most
`(g (i, j) ² + g (j, i) ²) / N`, so its Frobenius norm is at most `√(2 / N)` times the Euclidean
norm of the array `g` (`TauCeti.Probability.frobenius_norm_gaussianEnsemble_sq_le`). By Weyl's
perturbation bound, every ordered eigenvalue and the largest eigenvalue `λ_max` of a Hermitian
matrix move by at most the Euclidean operator norm of a Hermitian perturbation
(`Matrix.IsHermitian.abs_eigenvalues₀_sub_le_norm` and
`Matrix.IsHermitian.abs_iSup_eigenvalues_sub_le_norm`), which is at most its Frobenius norm
(`Matrix.l2_opNorm_le_frobenius_norm`), so each of them is a `√2 / √N`-Lipschitz function
of `g` (`TauCeti.Probability.lipschitzWith_eigenvalues₀_gaussianEnsemble` and
`TauCeti.Probability.lipschitzWith_iSup_eigenvalues_gaussianEnsemble`). When `g` has independent
standard Gaussian coordinates, the dimension-free Gaussian concentration inequality
(`ProbabilityTheory.HasLaw.measureReal_abs_sub_integral_ge_le_of_lipschitzWith_pi`) shows
that each of them deviates from its mean by at least `t` with probability at most
`2 exp (-N t² / 4)`: the eigenvalues fluctuate on the scale `N^(-1/2)` at most, with tails at
the speed `N` of the largest-eigenvalue large deviation principle (Anderson, Guionnet and
Zeitouni, §2.3 and Theorem 2.6.6). The same bound holds for every `β`, since `gaussianEnsemble β`
is the GOE for `β = 1` and the GUE otherwise.

Combined with the left tail of `λ_max` at speed `N²`
(`TauCeti.Probability.exists_eventually_map_iSup_eigenvalues_gaussianEnsemble_Iic_le`), the
concentration places the mean of `λ_max` above every `x < 2` for all large `N`: if the mean
were at most `x`, then `λ_max` would exceed `(x + 2) / 2` with probability at most
`2 exp (-N (2 - x)² / 16)`, while it is at most `(x + 2) / 2` with probability at most
`exp (-c N²)`, and the two probabilities add up to at least `1`.

The tails at speed `N` are summable in `N`, so by the Borel–Cantelli lemma every sequence of
functions of the arrays that are Lipschitz at the scale `N^(-1/2)` is almost surely asymptotic to
its mean, whatever the coupling of the arrays across `N`.

## Main results

* `ProbabilityTheory.HasLaw.measureReal_abs_sub_integral_ge_le_of_lipschitzWith_sqrt_two_div`:
  every `√2 / √N`-Lipschitz function of an array of independent standard Gaussians has tail
  `2 exp (-N t² / 4)`.
* `ProbabilityTheory.HasLaw.measureReal_abs_eigenvalues₀_gaussianEnsemble_sub_integral_ge_le` and
  `ProbabilityTheory.HasLaw.measureReal_abs_iSup_eigenvalues_gaussianEnsemble_sub_integral_ge_le`:
  Gaussian concentration of the ordered eigenvalues and of `λ_max` about their means, with
  tail `2 exp (-N t² / 4)`.
* `TauCeti.Probability.ae_tendsto_sub_integral_of_lipschitzWith`: for arrays of independent
  standard Gaussians, with any coupling across `n`, a sequence of `c / √(n + 1)`-Lipschitz
  functions of the arrays is almost surely asymptotic to its mean;
  `TauCeti.Probability.ae_tendsto_sub_integral_of_lipschitzWith_complex` is the same for complex
  functions.
* `TauCeti.Probability.eventually_lt_integral_iSup_eigenvalues_gaussianEnsemble`: for `x < 2`
  the mean of `λ_max` eventually exceeds `x`, so it is asymptotically at least the edge `2`.

## References

* G. W. Anderson, A. Guionnet and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2010), §2.3 and §2.6.2.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Topology Matrix
open scoped NNReal

namespace ProbabilityTheory.HasLaw

open TauCeti.Probability

variable {β n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Gaussian concentration at the scale of the GOE and GUE.** Let the array `G`, indexed by a
finite type `ι`, have independent standard Gaussian coordinates, and let `F` be
`√2 / √n`-Lipschitz for the Euclidean norm. Then `F` evaluated at `G` deviates from its mean by
at least `t ≥ 0` with probability at most `2 exp (-n t² / 4)`. For `ι = Fin n × Fin n`, every
ordered eigenvalue of `gaussianEnsemble β n` is such an `F`
(`TauCeti.Probability.lipschitzWith_eigenvalues₀_gaussianEnsemble`). -/
theorem measureReal_abs_sub_integral_ge_le_of_lipschitzWith_sqrt_two_div {ι : Type*} [Fintype ι]
    {G : Ω → ι → ℝ} (hG : HasLaw G (Measure.pi fun _ ↦ gaussianReal 0 1) P)
    {F : EuclideanSpace ℝ ι → ℝ}
    (hF : LipschitzWith (NNReal.sqrt 2 / NNReal.sqrt n) F) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |F (WithLp.toLp 2 (G ω)) - ∫ ω', F (WithLp.toLp 2 (G ω')) ∂P|} ≤
      2 * Real.exp (-(n * t ^ 2) / 4) := by
  refine (hG.measureReal_abs_sub_integral_ge_le_of_lipschitzWith_pi hF ht).trans_eq ?_
  congr 2
  push_cast
  rw [div_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (Nat.cast_nonneg n), ← mul_div_assoc,
    div_div_eq_mul_div]
  ring

/-- **Concentration of the ordered eigenvalues of the GOE and GUE.** If the array `G` has
independent standard Gaussian coordinates, then each ordered eigenvalue of `gaussianEnsemble β n G`
deviates from its mean by at least `t ≥ 0` with probability at most `2 exp (-n t² / 4)`. -/
theorem measureReal_abs_eigenvalues₀_gaussianEnsemble_sub_integral_ge_le
    {G : Ω → Fin n × Fin n → ℝ} (hG : HasLaw G (Measure.pi fun _ ↦ gaussianReal 0 1) P)
    (k : Fin (Fintype.card (Fin n))) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |(isHermitian_gaussianEnsemble β n (G ω)).eigenvalues₀ k -
        ∫ ω', (isHermitian_gaussianEnsemble β n (G ω')).eigenvalues₀ k ∂P|} ≤
      2 * Real.exp (-(n * t ^ 2) / 4) :=
  hG.measureReal_abs_sub_integral_ge_le_of_lipschitzWith_sqrt_two_div
    (lipschitzWith_eigenvalues₀_gaussianEnsemble β n k) ht

/-- **Concentration of the largest eigenvalue of the GOE and GUE.** If the array `G` has
independent standard Gaussian coordinates, then the largest eigenvalue `λ_max` of
`gaussianEnsemble β n G` deviates from its mean by at least `t ≥ 0` with probability at most
`2 exp (-n t² / 4)`. -/
theorem measureReal_abs_iSup_eigenvalues_gaussianEnsemble_sub_integral_ge_le
    {G : Ω → Fin n × Fin n → ℝ} (hG : HasLaw G (Measure.pi fun _ ↦ gaussianReal 0 1) P)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |(⨆ i, (isHermitian_gaussianEnsemble β n (G ω)).eigenvalues i) -
        ∫ ω', ⨆ i, (isHermitian_gaussianEnsemble β n (G ω')).eigenvalues i ∂P|} ≤
      2 * Real.exp (-(n * t ^ 2) / 4) :=
  hG.measureReal_abs_sub_integral_ge_le_of_lipschitzWith_sqrt_two_div
    (lipschitzWith_iSup_eigenvalues_gaussianEnsemble β n) ht

end ProbabilityTheory.HasLaw

namespace TauCeti.Probability

variable {β : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Almost sure concentration at the scale of the GOE and GUE.** Let each array `G n`, indexed
by a finite type `ι n`, have independent standard Gaussian coordinates, with any coupling across
`n`, and let each `F n` be `c / √(n + 1)`-Lipschitz for the Euclidean norm. Then almost surely
`F n (G n)` minus its mean tends to `0`. -/
theorem ae_tendsto_sub_integral_of_lipschitzWith {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {G : ∀ n, Ω → ι n → ℝ} (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) P)
    {c : ℝ≥0} {F : ∀ n, EuclideanSpace ℝ (ι n) → ℝ}
    (hF : ∀ n : ℕ, LipschitzWith (c / NNReal.sqrt (n + 1)) (F n)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ F n (WithLp.toLp 2 (G n ω)) -
      ∫ ω', F n (WithLp.toLp 2 (G n ω')) ∂P) atTop (𝓝 0) := by
  have := (hG 0).isProbabilityMeasure
  refine TauCeti.MeasureTheory.ae_tendsto_of_tsum_dist_ge_ne_top (g := 0) fun ε hε ↦ ?_
  set a : ℝ := ε ^ 2 / (2 * ((c : ℝ) + 1) ^ 2) with ha_def
  have ha : 0 < a := by positivity
  -- With the Lipschitz constants weakened to `(c + 1) / √(n + 1)`, Gaussian concentration bounds
  -- the `n`-th deviation probability by `2 exp (-a (n + 1))`, a geometric sequence.
  have hbound (n : ℕ) : P {ω | ε ≤ dist (F n (WithLp.toLp 2 (G n ω)) -
      ∫ ω', F n (WithLp.toLp 2 (G n ω')) ∂P) ((0 : Ω → ℝ) ω)} ≤
      ENNReal.ofReal (2 * Real.exp (-a) * Real.exp (-a) ^ n) := by
    have hK : LipschitzWith ((c + 1) / NNReal.sqrt (n + 1)) (F n) :=
      (hF n).weaken (by gcongr; exact le_self_add)
    have h := (hG n).measureReal_abs_sub_integral_ge_le_of_lipschitzWith_pi hK hε.le
    simp only [Pi.zero_apply, Real.dist_eq, sub_zero]
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal (h.trans_eq ?_)
    rw [mul_assoc, ← Real.exp_natCast_mul, ← Real.exp_add]
    congr 2
    push_cast
    rw [div_pow, Real.sq_sqrt (by positivity), ha_def]
    field_simp
    ring
  refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hbound)
  exact ((summable_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.2 (neg_lt_zero.2 ha))).mul_left _).tsum_ofReal_ne_top

/-- The complex-valued form of `TauCeti.Probability.ae_tendsto_sub_integral_of_lipschitzWith`: if
each `F n` is a `c / √(n + 1)`-Lipschitz complex function on the Euclidean space of the array `G n`
of independent standard Gaussian coordinates, with any coupling across `n`, then almost surely
`F n (G n)` minus its mean tends to `0`. -/
theorem ae_tendsto_sub_integral_of_lipschitzWith_complex {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {G : ∀ n, Ω → ι n → ℝ} (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) P)
    {c : ℝ≥0} {F : ∀ n, EuclideanSpace ℝ (ι n) → ℂ}
    (hF : ∀ n : ℕ, LipschitzWith (c / NNReal.sqrt (n + 1)) (F n)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ F n (WithLp.toLp 2 (G n ω)) -
      ∫ ω', F n (WithLp.toLp 2 (G n ω')) ∂P) atTop (𝓝 0) := by
  -- A Lipschitz function grows at most linearly, so it is integrable under a Gaussian law.
  have hint (n : ℕ) : Integrable (fun ω ↦ F n (WithLp.toLp 2 (G n ω))) P := by
    refine (HasLaw.comp ⟨by fun_prop, map_pi_eq_stdGaussian⟩ (hG n)).integrable_comp
      (Integrable.mono' ((integrable_const ‖F n 0‖).add
        ((IsGaussian.integrable_id (μ := stdGaussian _)).norm.const_mul
          (c / NNReal.sqrt (n + 1) : ℝ≥0)))
        (hF n).continuous.aestronglyMeasurable (.of_forall fun x ↦ ?_))
    have h := lipschitzWith_iff_norm_sub_le.1 (hF n) x 0
    have h' := norm_le_norm_add_norm_sub' (F n x) (F n 0)
    rw [sub_zero] at h
    simp only [Pi.add_apply, id_eq]
    linarith
  have hre := ae_tendsto_sub_integral_of_lipschitzWith hG (F := fun n x ↦ (F n x).re)
    fun n ↦ lipschitzWith_iff_norm_sub_le.2 fun x y ↦ by
      rw [← Complex.sub_re]
      exact (Complex.abs_re_le_norm _).trans (lipschitzWith_iff_norm_sub_le.1 (hF n) x y)
  have him := ae_tendsto_sub_integral_of_lipschitzWith hG (F := fun n x ↦ (F n x).im)
    fun n ↦ lipschitzWith_iff_norm_sub_le.2 fun x y ↦ by
      rw [← Complex.sub_im]
      exact (Complex.abs_im_le_norm _).trans (lipschitzWith_iff_norm_sub_le.1 (hF n) x y)
  filter_upwards [hre, him] with ω hr hi
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ Complex.norm_le_abs_re_add_abs_im _) ?_
  simpa only [← RCLike.re_to_complex, ← RCLike.im_to_complex, map_sub, integral_re (hint _),
    integral_im (hint _), abs_zero, add_zero] using hr.abs.add hi.abs

/-- The two tail bounds combined in
`TauCeti.Probability.eventually_lt_integral_iSup_eigenvalues_gaussianEnsemble` tend to `0`. -/
private lemma tendsto_exp_neg_mul_sq_add_two_mul_exp_neg {c a : ℝ} (hc : 0 < c) (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ Real.exp (-c * ((n + 1 : ℝ) ^ 2)) +
      2 * Real.exp (-((n + 1 : ℕ) * a) / 4)) atTop (𝓝 0) := by
  have hN : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have h1 := (Real.tendsto_const_mul_exp_neg_mul_atTop 1 hc).comp
    ((tendsto_pow_atTop two_ne_zero).comp hN)
  have h2 := (Real.tendsto_const_mul_exp_neg_mul_atTop 2 (div_pos ha four_pos)).comp hN
  refine (zero_add (0 : ℝ)) ▸ (h1.add h2).congr fun n ↦ ?_
  simp only [Function.comp_apply]
  push_cast
  ring_nf

/-- **The mean of the GOE and GUE largest eigenvalue is asymptotically at least the edge `2`.**
Let each array `G n` have independent standard Gaussian coordinates. For every `x < 2`, the mean
of the largest eigenvalue of `gaussianEnsemble β N (G n)`, `N = n + 1`, eventually exceeds `x`:
the left tail of `λ_max` at speed `N²` and its concentration at speed `N` leave no room for a mean
at most `x`. This holds for every `β`, since `gaussianEnsemble β` is the GOE for `β = 1` and the
GUE otherwise. -/
theorem eventually_lt_integral_iSup_eigenvalues_gaussianEnsemble
    {G : ∀ n : ℕ, Ω → Fin (n + 1) × Fin (n + 1) → ℝ}
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) P) {x : ℝ} (hx : x < 2) :
    ∀ᶠ n : ℕ in atTop,
      x < ∫ ω, ⨆ i, (isHermitian_gaussianEnsemble β (n + 1) (G n ω)).eigenvalues i ∂P := by
  have := (hG 0).isProbabilityMeasure
  obtain ⟨y, hxy, hy⟩ := exists_between hx
  obtain ⟨c, hc, hleft⟩ :=
    exists_eventually_map_iSup_eigenvalues_gaussianEnsemble_Iic_le (β := β) hG hy
  -- The two tail bounds tend to `0`, so their sum is eventually less than `1`.
  have hlim := tendsto_exp_neg_mul_sq_add_two_mul_exp_neg hc (pow_pos (sub_pos.2 hxy) 2)
  filter_upwards [hleft, hlim.eventually (gt_mem_nhds one_pos)] with n hn hsum
  by_contra hmean
  rw [not_lt] at hmean
  set f : Ω → ℝ := fun ω ↦ ⨆ i, (isHermitian_gaussianEnsemble β (n + 1) (G n ω)).eigenvalues i
  have hf : AEMeasurable f P :=
    measurable_iSup_eigenvalues_gaussianEnsemble.comp_aemeasurable (hG n).aemeasurable
  -- The left tail: `λ_max ≤ y` with probability at most `exp (-c N²)`.
  have hlow : P.real {ω | f ω ≤ y} ≤ Real.exp (-c * ((n + 1 : ℝ) ^ 2)) := by
    rw [Measure.map_apply_of_aemeasurable hf measurableSet_Iic] at hn
    exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le hn
  -- Concentration: `λ_max > y ≥ mean + (y - x)` with probability at most `2 exp (-N (y-x)² / 4)`.
  have hhigh : P.real {ω | y < f ω} ≤ 2 * Real.exp (-((n + 1 : ℕ) * (y - x) ^ 2) / 4) := by
    refine (measureReal_mono (s₁ := {ω | y < f ω}) fun ω hω ↦ ?_).trans
      ((hG n).measureReal_abs_iSup_eigenvalues_gaussianEnsemble_sub_integral_ge_le (β := β)
        (t := y - x) (sub_nonneg.2 hxy.le))
    rw [Set.mem_ofPred_eq] at hω ⊢
    exact (by linarith : y - x ≤ f ω - ∫ ω', f ω' ∂P).trans (le_abs_self _)
  have hone : P.real Set.univ ≤ P.real {ω | f ω ≤ y} + P.real {ω | y < f ω} :=
    (measureReal_mono fun ω _ ↦ (le_or_gt (f ω) y).imp id id).trans (measureReal_union_le _ _)
  rw [probReal_univ] at hone
  linarith

end TauCeti.Probability
