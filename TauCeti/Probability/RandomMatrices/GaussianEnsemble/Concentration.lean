/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Probability.Concentration.Poincare.Gaussian.LogSobolev.Multivariate
public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.LargeDeviation
import TauCeti.Analysis.Matrix.HoffmanWielandt
import TauCeti.Topology.MetricSpace.Lipschitz.Basic

/-!
# Concentration of the eigenvalues of the GOE and GUE

Each entry of the matrix `TauCeti.Probability.gaussianEnsemble β N g` has squared modulus at most
`(g (i, j) ² + g (j, i) ²) / N`, so its Frobenius norm is at most `√(2 / N)` times the Euclidean
norm of the array `g`. By the Hoffman–Wielandt inequality every ordered eigenvalue, and the
largest eigenvalue `λ_max`, is therefore a `√2 / √N`-Lipschitz function of `g`. When `g` has
independent standard Gaussian coordinates, the dimension-free Gaussian concentration inequality
(`TauCeti.Probability.measureReal_abs_sub_integral_ge_le_of_lipschitzWith_of_hasLaw_pi`) shows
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

## Main results

* `TauCeti.Probability.frobenius_norm_gaussianEnsemble_sq_le`: the Frobenius norm bound
  `‖gaussianEnsemble β N g‖² ≤ (2 / N) ∑ g²`.
* `TauCeti.Probability.lipschitzWith_eigenvalues₀_gaussianEnsemble` and
  `TauCeti.Probability.lipschitzWith_iSup_eigenvalues_gaussianEnsemble`: the ordered eigenvalues
  and the largest eigenvalue are `√2 / √N`-Lipschitz in the Euclidean coordinates `g`.
* `TauCeti.Probability.measureReal_abs_sub_integral_ge_le_of_lipschitzWith_sqrt_two_div`: every
  `√2 / √N`-Lipschitz function of a standard Gaussian array has tail `2 exp (-N t² / 4)`.
* `TauCeti.Probability.measureReal_abs_eigenvalues₀_gaussianEnsemble_sub_integral_ge_le` and
  `TauCeti.Probability.measureReal_abs_iSup_eigenvalues_gaussianEnsemble_sub_integral_ge_le`:
  Gaussian concentration of the ordered eigenvalues and of `λ_max` about their means, with
  tail `2 exp (-N t² / 4)`.
* `TauCeti.Probability.eventually_lt_integral_iSup_eigenvalues_gaussianEnsemble`: for `x < 2`
  the mean of `λ_max` eventually exceeds `x`.

## References

* G. W. Anderson, A. Guionnet and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2010), §2.3 and §2.6.2.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Topology Matrix
open scoped NNReal Matrix.Norms.Frobenius

namespace TauCeti.Probability

variable {β n : ℕ}

/-- Each entry of `gaussianEnsemble β n g` has squared modulus at most
`(g (i, j) ² + g (j, i) ²) / n`. Equality holds on the diagonal for `β = 1`, where the entry is
`√2 g (i, i) / √n`. For `β ≠ 1` the squared modulus is exactly half the bound, both on and off
the diagonal: off it the entry is `(g (i, j) + I * g (j, i)) / √(2 n)` up to conjugation. -/
theorem norm_gaussianEnsemble_apply_sq_le (g : Fin n × Fin n → ℝ) (i j : Fin n) :
    ‖gaussianEnsemble β n g i j‖ ^ 2 ≤ (g (i, j) ^ 2 + g (j, i) ^ 2) / n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast i.pos
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  rw [gaussianEnsemble_apply, norm_mul, mul_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hn.le, inv_mul_eq_div]
  gcongr
  have ha := sq_nonneg (g (i, j))
  have hb := sq_nonneg (g (j, i))
  split_ifs <;> (try subst_vars) <;>
    simp only [norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, h2,
      Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im] <;>
    nlinarith

/-- The Frobenius norm of `gaussianEnsemble β n g` is at most `√(2 / n)` times the Euclidean norm
of the array `g`. -/
theorem frobenius_norm_gaussianEnsemble_sq_le (g : Fin n × Fin n → ℝ) :
    ‖gaussianEnsemble β n g‖ ^ 2 ≤ 2 / n * ∑ p, g p ^ 2 := by
  rw [Matrix.frobenius_norm_sq_eq_sum_norm_sq]
  calc ∑ i, ∑ j, ‖gaussianEnsemble β n g i j‖ ^ 2
      ≤ ∑ i, ∑ j, (g (i, j) ^ 2 + g (j, i) ^ 2) / n := by
        gcongr with i _ j _
        exact norm_gaussianEnsemble_apply_sq_le g i j
    _ = 2 / n * ∑ p, g p ^ 2 := by
      simp only [← Finset.sum_div, Finset.sum_add_distrib, Fintype.sum_prod_type]
      rw [Finset.sum_comm (f := fun i j ↦ g (j, i) ^ 2)]
      ring

/-- In the Euclidean coordinates of the array `g`, the matrix `gaussianEnsemble β n g` is
`√2 / √n`-Lipschitz for the Frobenius norm. -/
theorem lipschitzWith_gaussianEnsemble (β n : ℕ) :
    LipschitzWith (NNReal.sqrt 2 / NNReal.sqrt n)
      (fun x : EuclideanSpace ℝ (Fin n × Fin n) ↦ gaussianEnsemble β n x.ofLp) := by
  refine lipschitzWith_iff_norm_sub_le.mpr fun x y ↦ le_of_sq_le_sq ?_ (by positivity)
  rw [← gaussianEnsemble_sub, ← WithLp.ofLp_sub]
  refine (frobenius_norm_gaussianEnsemble_sq_le _).trans_eq ?_
  push_cast
  rw [mul_pow, div_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (Nat.cast_nonneg n),
    EuclideanSpace.real_norm_sq_eq]

/-- Every ordered eigenvalue of `gaussianEnsemble β n g` is a `√2 / √n`-Lipschitz function of the
Euclidean coordinates `g`. -/
theorem lipschitzWith_eigenvalues₀_gaussianEnsemble (β n : ℕ)
    (k : Fin (Fintype.card (Fin n))) :
    LipschitzWith (NNReal.sqrt 2 / NNReal.sqrt n)
      (fun x : EuclideanSpace ℝ (Fin n × Fin n) ↦
        (isHermitian_gaussianEnsemble β n x.ofLp).eigenvalues₀ k) := by
  refine lipschitzWith_iff_norm_sub_le.mpr fun x y ↦ le_of_sq_le_sq ?_ (by positivity)
  rw [Real.norm_eq_abs, sq_abs]
  calc _ ≤ ∑ i, ((isHermitian_gaussianEnsemble β n x.ofLp).eigenvalues₀ i -
        (isHermitian_gaussianEnsemble β n y.ofLp).eigenvalues₀ i) ^ 2 :=
        Finset.single_le_sum (fun i _ ↦ sq_nonneg _) (Finset.mem_univ k)
    _ ≤ ‖gaussianEnsemble β n x.ofLp - gaussianEnsemble β n y.ofLp‖ ^ 2 :=
        (isHermitian_gaussianEnsemble β n x.ofLp).sum_sq_eigenvalues₀_sub_le_frobenius_norm_sub_sq
          (isHermitian_gaussianEnsemble β n y.ofLp)
    _ ≤ _ := by
        gcongr
        exact lipschitzWith_iff_norm_sub_le.mp (lipschitzWith_gaussianEnsemble β n) x y

/-- The largest eigenvalue `⨆ i, λᵢ` of `gaussianEnsemble β n g` is a `√2 / √n`-Lipschitz function
of the Euclidean coordinates `g`. -/
theorem lipschitzWith_iSup_eigenvalues_gaussianEnsemble (β n : ℕ) :
    LipschitzWith (NNReal.sqrt 2 / NNReal.sqrt n)
      (fun x : EuclideanSpace ℝ (Fin n × Fin n) ↦
        ⨆ i, (isHermitian_gaussianEnsemble β n x.ofLp).eigenvalues i) := by
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · simpa only [Real.iSup_of_isEmpty] using LipschitzWith.const' 0
  have h := lipschitzWith_finset_sup'_apply Finset.univ_nonempty
    (K := fun _ ↦ NNReal.sqrt 2 / NNReal.sqrt n)
    (f := fun i (x : EuclideanSpace ℝ (Fin n × Fin n)) ↦
      (isHermitian_gaussianEnsemble β n x.ofLp).eigenvalues i) fun i _ ↦ ?_
  · simpa only [Finset.sup_const Finset.univ_nonempty, Finset.sup'_univ_eq_ciSup] using h
  -- Each eigenvalue is an ordered eigenvalue, which is Lipschitz.
  obtain ⟨k, rfl⟩ :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).surjective i
  simpa only [Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq] using
    lipschitzWith_eigenvalues₀_gaussianEnsemble β n k

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Gaussian concentration at the scale of the GOE and GUE.** Let the array `G` have independent
standard Gaussian coordinates, and let `F` be `√2 / √n`-Lipschitz for the Euclidean norm, as every
ordered eigenvalue of `gaussianEnsemble β n` is
(`TauCeti.Probability.lipschitzWith_eigenvalues₀_gaussianEnsemble`). Then `F` evaluated at `G`
deviates from its mean by at least `t ≥ 0` with probability at most `2 exp (-n t² / 4)`. -/
theorem measureReal_abs_sub_integral_ge_le_of_lipschitzWith_sqrt_two_div
    {G : Ω → Fin n × Fin n → ℝ} (hG : HasLaw G (Measure.pi fun _ ↦ gaussianReal 0 1) P)
    {F : EuclideanSpace ℝ (Fin n × Fin n) → ℝ}
    (hF : LipschitzWith (NNReal.sqrt 2 / NNReal.sqrt n) F) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |F (WithLp.toLp 2 (G ω)) - ∫ ω', F (WithLp.toLp 2 (G ω')) ∂P|} ≤
      2 * Real.exp (-(n * t ^ 2) / 4) := by
  refine (measureReal_abs_sub_integral_ge_le_of_lipschitzWith_of_hasLaw_pi hG hF ht).trans_eq ?_
  congr 2
  push_cast
  rw [div_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (Nat.cast_nonneg n)]
  rcases eq_or_ne (n : ℝ) 0 with hn | hn
  · simp [hn]
  · field_simp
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
  measureReal_abs_sub_integral_ge_le_of_lipschitzWith_sqrt_two_div hG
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
  measureReal_abs_sub_integral_ge_le_of_lipschitzWith_sqrt_two_div hG
    (lipschitzWith_iSup_eigenvalues_gaussianEnsemble β n) ht

/-- The two tail bounds combined in
`TauCeti.Probability.eventually_lt_integral_iSup_eigenvalues_gaussianEnsemble` tend to `0`. -/
private lemma tendsto_exp_neg_mul_sq_add_two_mul_exp_neg {c a : ℝ} (hc : 0 < c) (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ Real.exp (-c * ((n + 1 : ℝ) ^ 2)) +
      2 * Real.exp (-((n + 1 : ℕ) * a) / 4)) atTop (𝓝 0) := by
  have hN : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have h1 : Tendsto (fun n : ℕ ↦ Real.exp (-c * ((n + 1 : ℝ) ^ 2))) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    refine tendsto_atBot_mono' atTop (.of_forall fun n ↦ ?_)
      ((tendsto_pow_atTop two_ne_zero).comp hN |>.const_mul_atTop_of_neg (neg_lt_zero.2 hc))
    simp
  have h2 := (Real.tendsto_exp_atBot.comp
    (hN.const_mul_atTop_of_neg (neg_lt_zero.2 (div_pos ha four_pos)))).const_mul 2
  rw [mul_zero] at h2
  refine (zero_add (0 : ℝ)) ▸ h1.add (h2.congr fun n ↦ ?_)
  simp only [Function.comp_apply]
  congr 2
  ring

/-- **The mean of the GOE and GUE largest eigenvalue reaches the edge.** Let each array `G n` have
independent standard Gaussian coordinates. For every `x < 2`, the mean of the largest eigenvalue
of `gaussianEnsemble β N (G n)`, `N = n + 1`, eventually exceeds `x`: the left tail of `λ_max` at
speed `N²` and its concentration at speed `N` leave no room for a mean at most `x`. This holds
for every `β`, since `gaussianEnsemble β` is the GOE for `β = 1` and the GUE otherwise. -/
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
      (measureReal_abs_iSup_eigenvalues_gaussianEnsemble_sub_integral_ge_le (β := β) (hG n)
        (t := y - x) (sub_nonneg.2 hxy.le))
    have hω : y < f ω := hω
    have hdev : y - x ≤ |f ω - ∫ ω', f ω' ∂P| :=
      (by linarith : y - x ≤ f ω - ∫ ω', f ω' ∂P).trans (le_abs_self _)
    exact hdev
  have hone : P.real Set.univ ≤ P.real {ω | f ω ≤ y} + P.real {ω | y < f ω} :=
    (measureReal_mono fun ω _ ↦ (le_or_gt (f ω) y).imp id id).trans (measureReal_union_le _ _)
  rw [probReal_univ] at hone
  linarith

end TauCeti.Probability
