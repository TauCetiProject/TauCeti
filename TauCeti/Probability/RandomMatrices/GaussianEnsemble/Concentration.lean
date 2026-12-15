/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Probability.Concentration.Poincare.Gaussian.LogSobolev.Multivariate
public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.LargeDeviation
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Analysis.SpecialFunctions.Exp.Limits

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
of `g`. When `g` has independent standard Gaussian coordinates, the dimension-free Gaussian
concentration inequality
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

## Main results

* `TauCeti.Probability.lipschitzWith_eigenvalues₀_gaussianEnsemble` and
  `TauCeti.Probability.lipschitzWith_iSup_eigenvalues_gaussianEnsemble`: the ordered eigenvalues
  and the largest eigenvalue are `√2 / √N`-Lipschitz in the Euclidean coordinates `g`.
* `ProbabilityTheory.HasLaw.measureReal_abs_sub_integral_ge_le_of_lipschitzWith_sqrt_two_div`:
  every `√2 / √N`-Lipschitz function of an array of independent standard Gaussians has tail
  `2 exp (-N t² / 4)`.
* `ProbabilityTheory.HasLaw.measureReal_abs_eigenvalues₀_gaussianEnsemble_sub_integral_ge_le` and
  `ProbabilityTheory.HasLaw.measureReal_abs_iSup_eigenvalues_gaussianEnsemble_sub_integral_ge_le`:
  Gaussian concentration of the ordered eigenvalues and of `λ_max` about their means, with
  tail `2 exp (-N t² / 4)`.
* `TauCeti.Probability.eventually_lt_integral_iSup_eigenvalues_gaussianEnsemble`: for `x < 2`
  the mean of `λ_max` eventually exceeds `x`, so it is asymptotically at least the edge `2`.

## References

* G. W. Anderson, A. Guionnet and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2010), §2.3 and §2.6.2.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Topology Matrix
open scoped NNReal Matrix.Norms.Frobenius

namespace TauCeti.Probability

/-- Every ordered eigenvalue of `gaussianEnsemble β n g` is a `√2 / √n`-Lipschitz function of the
Euclidean coordinates `g`. -/
theorem lipschitzWith_eigenvalues₀_gaussianEnsemble (β n : ℕ)
    (k : Fin (Fintype.card (Fin n))) :
    LipschitzWith (NNReal.sqrt 2 / NNReal.sqrt n)
      (fun x : EuclideanSpace ℝ (Fin n × Fin n) ↦
        (isHermitian_gaussianEnsemble β n x.ofLp).eigenvalues₀ k) :=
  lipschitzWith_iff_norm_sub_le.mpr fun x y ↦
    ((isHermitian_gaussianEnsemble β n x.ofLp).abs_eigenvalues₀_sub_le_norm
      (isHermitian_gaussianEnsemble β n y.ofLp) k).trans <| (l2_opNorm_le_frobenius_norm _).trans
      (lipschitzWith_iff_norm_sub_le.mp (lipschitzWith_gaussianEnsemble β n) x y)

/-- The largest eigenvalue `⨆ i, λᵢ` of `gaussianEnsemble β n g` is a `√2 / √n`-Lipschitz function
of the Euclidean coordinates `g`. -/
theorem lipschitzWith_iSup_eigenvalues_gaussianEnsemble (β n : ℕ) :
    LipschitzWith (NNReal.sqrt 2 / NNReal.sqrt n)
      (fun x : EuclideanSpace ℝ (Fin n × Fin n) ↦
        ⨆ i, (isHermitian_gaussianEnsemble β n x.ofLp).eigenvalues i) :=
  lipschitzWith_iff_norm_sub_le.mpr fun x y ↦
    ((isHermitian_gaussianEnsemble β n x.ofLp).abs_iSup_eigenvalues_sub_le_norm
      (isHermitian_gaussianEnsemble β n y.ofLp)).trans <| (l2_opNorm_le_frobenius_norm _).trans
      (lipschitzWith_iff_norm_sub_le.mp (lipschitzWith_gaussianEnsemble β n) x y)

end TauCeti.Probability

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
