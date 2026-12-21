/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.CDF
public import TauCeti.Probability.Determinantal.JointCountLaw
public import TauCeti.Probability.Determinantal.TracyWidom
public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.LocalScaling
import TauCeti.MeasureTheory.Integral.Exp.TailL2
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Determinantal.SecondMoment
import TauCeti.Probability.RandomMatrices.GaussianEnsemble.AiryLimit

/-!
# The Tracy–Widom limit of the largest GUE eigenvalue

Rescale the eigenvalues `λᵢ` of the GUE of size `N` at the soft edge, `λ ↦ N^{2/3} (λ - 2)`. This
file proves that the gap probabilities of the rescaled eigenvalues converge to Fredholm
determinants of the Airy kernel `K_Ai = TauCeti.airyKernel`, on every measurable set bounded
below, and in particular the Tracy–Widom limit of the largest eigenvalue
(Anderson–Guionnet–Zeitouni, Theorem 3.1.4):

`P(N^{2/3} (λ_max - 2) ≤ s) → F₂(s) = det(I - K_Ai)` on `L²(s, ∞)`.

The gap probability of a measurable set `B` at finite `N` is the Fredholm determinant on `L²(B)`
of the rescaled Hermite kernel
(`TauCeti.Probability.RandomMatrices.GaussianEnsemble.LocalScaling`). The rescaled kernels converge
pointwise to `K_Ai` (`TauCeti.Probability.tendsto_hermiteKernel_edge`) and, when `B ⊆ [s, ∞)`,
are dominated by `C e^{-x/2} e^{-y/2}` uniformly in large `N`
(`TauCeti.Probability.exists_abs_hermiteKernel_edge_le`). The weight `e^{-x/2}` is square
integrable on `[s, ∞)`, so the Fredholm determinants converge
(`TauCeti.tendsto_fredholmDet_of_norm_le_mul`). On bounded windows the convergence is uniform, and
the convergence criterion for joint count laws (`TauCeti.IsJointCountLaw`) gives the joint count
laws of the Airy kernel as limits of those of the rescaled eigenvalues.

The limit identifies `F₂` as a distribution function (Anderson–Guionnet–Zeitouni, Theorem 3.1.5).
Being a limit of distribution functions, `F₂` is nondecreasing with values in `[0, 1]`, and it is
continuous with `F₂(s) → 1` as `s → ∞` (`TauCeti.continuous_tracyWidomTwo`,
`TauCeti.tendsto_tracyWidomTwo_atTop`). For `F₂(s) → 0` as `s → -∞`, the counts of a
determinantal process are sub-Poissonian, so by Chebyshev's inequality a bounded window `B` is
empty with probability at most `1 / 𝔼 N(B)`
(`TauCeti.IsDeterminantal.measureReal_count_eq_zero_mul_integral_le_one`). An eigenvalue-free
`(s, ∞)` leaves every window `B ⊆ (s, ∞)` empty, and the mean counts converge to
`∫_B K_Ai(x, x) dx`, so `F₂(s) ∫_B K_Ai(x, x) dx ≤ 1`. Since `K_Ai(x, x)` is positive and
decreasing (`TauCeti.antitone_airyKernel_self`), `∫_{(s, 0]} K_Ai(x, x) dx ≥ -s K_Ai(0, 0)`, so
`F₂(s) ≤ 1 / (-s K_Ai(0, 0)) → 0`. Hence `F₂` is the distribution function of a probability
measure on `ℝ`, the Tracy–Widom law `TauCeti.tracyWidomTwoMeasure`, and the rescaled largest
eigenvalue converges to it in distribution. Markov's inequality for the count of `(s, ∞)` gives the
upper tail bound `1 - F₂(s) ≤ ∫_s^∞ K_Ai(x, x) dx`.

## Main definitions

* `TauCeti.tracyWidomTwoMeasure`: the GUE Tracy–Widom law, the probability measure on `ℝ` with
  distribution function `F₂`.

## Main results

* `TauCeti.Probability.tendsto_measureReal_gueMeasure_particleCount_edge_eq_zero`: the gap
  probabilities of edge-rescaled GUE eigenvalues on a measurable set bounded below converge to the
  Fredholm determinant of the Airy kernel.
* `TauCeti.Probability.exists_isJointCountLaw_airyKernel_tendsto_gueMeasure`: the joint count
  laws of edge-rescaled GUE eigenvalues on bounded windows converge to joint count laws of the Airy
  kernel.
* `tendsto_measureReal_gueMeasure_forall_mul_sub_orderedEigenvalues_le_tracyWidomTwo`: the
  Tracy–Widom limit `P(N^{2/3} (λ_max - 2) ≤ s) → F₂(s)` for the GUE measure, and
  `tendsto_measureReal_mul_iSup_eigenvalues_gaussianEnsemble_sub_le_tracyWidomTwo` for GUE
  matrices in Gaussian coordinates (both in `TauCeti.Probability`).
* `tendstoInDistribution_mul_iSup_eigenvalues_gaussianEnsemble_sub_tracyWidomTwoMeasure`: the
  rescaled largest eigenvalue converges in distribution to the Tracy–Widom law.
* `TauCeti.monotone_tracyWidomTwo`, `TauCeti.tracyWidomTwo_nonneg`, `TauCeti.tracyWidomTwo_le_one`:
  `F₂` is nondecreasing with values in `[0, 1]`.
* `TauCeti.tracyWidomTwo_mul_setIntegral_airyKernel_self_le_one`: `F₂(s) ∫_B K_Ai(x, x) dx ≤ 1`
  for measurable `B ⊆ (s, ∞)`.
* `TauCeti.tendsto_tracyWidomTwo_atBot`: `F₂(s) → 0` as `s → -∞`.
* `TauCeti.one_sub_tracyWidomTwo_le_setIntegral_airyKernel_self`: `1 - F₂(s) ≤ ∫_s^∞ K_Ai(x, x) dx`.
* `TauCeti.cdf_tracyWidomTwoMeasure`: the distribution function of the Tracy–Widom law is `F₂`.

## References

* C. A. Tracy and H. Widom, *Level-spacing distributions and the Airy kernel*, Comm. Math. Phys.
  159 (1994), 151–174.
* G. W. Anderson, A. Guionnet and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press, 2010, Theorems 3.1.4 and 3.1.5 and §3.7.
* A. Soshnikov, *Determinantal random point fields*, Russian Math. Surveys 55 (2000), Theorem 2.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Function selfAdjoint
open scoped Topology ENNReal NNReal

namespace TauCeti.Probability

/-- The soft-edge scale `N^{2/3}` of the GUE of size `N = n + 1` is positive. -/
private theorem edgeRate_pos (n : ℕ) : 0 < ((n : ℝ) + 1) ^ (2 / 3 : ℝ) := by positivity

/-- The correlation kernel `N^{-2/3} K_N(2 + N^{-2/3} x, 2 + N^{-2/3} y)` of the edge-rescaled
eigenvalues `N^{2/3} (λᵢ - 2)` of the GUE of size `N = n + 1`. Its body is the rescaled kernel
`c⁻¹ K_N(a + c⁻¹ x, a + c⁻¹ y)` of the finite-`N` gap formulas at `c = N^{2/3}`, `a = 2`, so those
results apply to it by unfolding. -/
private def edgeKernel (n : ℕ) (x y : ℝ) : ℝ :=
  (((n : ℝ) + 1) ^ (2 / 3 : ℝ))⁻¹ * hermiteKernel (n + 1)
    (2 + (((n : ℝ) + 1) ^ (2 / 3 : ℝ))⁻¹ * x) (2 + (((n : ℝ) + 1) ^ (2 / 3 : ℝ))⁻¹ * y)

/-- The edge kernel in the form of `TauCeti.Probability.tendsto_hermiteKernel_edge`. -/
private theorem edgeKernel_eq (n : ℕ) (x y : ℝ) :
    edgeKernel n x y = ((n + 1 : ℕ) : ℝ) ^ (-(2 / 3 : ℝ)) * hermiteKernel (n + 1)
      (2 + x * ((n + 1 : ℕ) : ℝ) ^ (-(2 / 3 : ℝ)))
      (2 + y * ((n + 1 : ℕ) : ℝ) ^ (-(2 / 3 : ℝ))) := by
  rw [edgeKernel, Nat.cast_succ, ← Real.rpow_neg (by positivity), mul_comm x, mul_comm y]

private theorem continuous_edgeKernel (n : ℕ) : Continuous (uncurry (edgeKernel n)) := by
  unfold edgeKernel
  simp only [hermiteKernel_eq_sum]
  fun_prop

private theorem edgeKernel_self_nonneg (n : ℕ) (x : ℝ) : 0 ≤ edgeKernel n x x :=
  mul_nonneg (inv_nonneg.2 (edgeRate_pos n).le) (hermiteKernel_self_nonneg _ _)

/-- The edge-rescaled eigenvalues form a determinantal point process with the edge kernel. -/
private theorem isDeterminantal_edgeKernel (n : ℕ) :
    IsDeterminantal (gueMeasure (n + 1)) (fun H ↦ PointMeasure.ofTuple fun i ↦
      ((n : ℝ) + 1) ^ (2 / 3 : ℝ) * (orderedEigenvalues H i - 2)) (edgeKernel n) volume := by
  have h := isDeterminantal_ofTuple_mul_sub_orderedEigenvalues_gueMeasure (n := n + 1)
    (edgeRate_pos n).ne' 2
  rw [abs_of_pos (edgeRate_pos n)] at h
  exact h

private theorem isAEPSDKernel_edgeKernel (n : ℕ) : IsAEPSDKernel (edgeKernel n) volume := by
  have h := isAEPSDKernel_mul_hermiteKernel (n := n + 1) (μ := volume)
    (((n : ℝ) + 1) ^ (2 / 3 : ℝ)) 2
  rw [abs_of_pos (edgeRate_pos n)] at h
  exact h

/-- The edge kernels converge pointwise to the Airy kernel. -/
private theorem tendsto_edgeKernel (x y : ℝ) :
    Tendsto (fun n ↦ edgeKernel n x y) atTop (𝓝 (airyKernel x y)) := by
  have h := (tendsto_hermiteKernel_edge x y).comp
    ((tendsto_add_atTop_nat 1).prodMk (tendsto_const_nhds (x := (x, y))))
  simp only [Function.comp_def] at h
  exact h.congr fun n ↦ (edgeKernel_eq n x y).symm

/-- The uniform bound `|K'ₙ(x, y)| ≤ C e^{-x/2} e^{-y/2}` on `[s, ∞)²` for large `n`. -/
private theorem exists_abs_edgeKernel_le (s : ℝ) :
    ∃ C : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ x y : ℝ, s ≤ x → s ≤ y →
      |edgeKernel n x y| ≤ C * Real.exp (-(x / 2)) * Real.exp (-(y / 2)) := by
  obtain ⟨C, N, hC⟩ := exists_abs_hermiteKernel_edge_le s
  exact ⟨C, N, fun n hn x y hx hy ↦ by
    rw [edgeKernel_eq]
    exact hC (n + 1) (by omega) x y hx hy⟩

/-- On a measurable set bounded below, the Fredholm determinants of the edge kernels converge to
that of the Airy kernel, by domination with the weight `e^{-x/2}`. -/
private theorem tendsto_fredholmDet_edgeKernel {B : Set ℝ} (hB : MeasurableSet B)
    (hBb : BddBelow B) :
    Tendsto (fun n ↦ fredholmDet (edgeKernel n) (volume.restrict B)) atTop
      (𝓝 (fredholmDet airyKernel (volume.restrict B))) := by
  obtain ⟨s, hs⟩ := hBb
  obtain ⟨C, N, hC⟩ := exists_abs_edgeKernel_le s
  have hw2 : ∫⁻ x in B, ((Real.exp (-(1 / 2) * x)).toNNReal : ℝ≥0∞) ^ 2 ≠ ∞ :=
    ne_top_of_le_ne_top (lintegral_Ioi_toNNReal_exp_neg_mul_sq_ne_top one_half_pos (s - 1))
      (lintegral_mono_set fun x hx ↦ show s - 1 < x by linarith [hs hx])
  have he (t : ℝ) : ((Real.exp (-(1 / 2) * t)).toNNReal : ℝ) = Real.exp (-(t / 2)) := by
    rw [Real.coe_toNNReal _ (Real.exp_pos _).le, neg_mul, one_div_mul_eq_div]
  refine tendsto_fredholmDet_of_norm_le_mul (c := C) (s := Ici s)
    (w := fun x ↦ (Real.exp (-(1 / 2) * x)).toNNReal) (by fun_prop) hw2
    (ae_restrict_of_forall_mem hB fun x hx ↦ hs hx)
    (.of_forall fun n ↦ (continuous_edgeKernel n).measurable)
    ((eventually_ge_atTop N).mono fun n hn x hx y hy ↦ ?_) fun x _ y _ ↦ tendsto_edgeKernel x y
  rw [Real.norm_eq_abs, he, he]
  exact hC n hn x y hx hy

/-- **Gap probabilities at the soft edge of the GUE** (Anderson–Guionnet–Zeitouni, Theorem 3.1.4
and §3.7): for a measurable set `B` bounded below, the probability that no eigenvalue of the GUE
of size `N = n + 1`, rescaled at the edge by `λ ↦ N^{2/3} (λ - 2)`, lies in `B` tends to the
Fredholm determinant `det(I - K_Ai)` on `L²(B)` of the Airy kernel, Fredholm's series
`∑ₖ (-1)ᵏ / k! ∫_{Bᵏ} det [K_Ai(xᵢ, xⱼ)] dx`. -/
theorem tendsto_measureReal_gueMeasure_particleCount_edge_eq_zero {B : Set ℝ}
    (hB : MeasurableSet B) (hBb : BddBelow B) :
    Tendsto (fun n : ℕ ↦ (gueMeasure (n + 1)).real {H | particleCount
      (fun i ↦ ((n : ℝ) + 1) ^ (2 / 3 : ℝ) * (orderedEigenvalues H i - 2)) B = 0})
      atTop (𝓝 (fredholmDet airyKernel (volume.restrict B))) := by
  refine (tendsto_fredholmDet_edgeKernel hB hBb).congr fun n ↦ ?_
  rw [measureReal_gueMeasure_particleCount_mul_sub_orderedEigenvalues_eq_zero_eq_fredholmDet hB
    (edgeRate_pos n).ne', abs_of_pos (edgeRate_pos n)]
  -- The rescaled kernel is `edgeKernel n` by definition.
  rfl

/-- **The Tracy–Widom limit of the largest GUE eigenvalue** (Tracy–Widom;
Anderson–Guionnet–Zeitouni, Theorem 3.1.4): the probability that every eigenvalue `λᵢ` of the
GUE of size `N = n + 1` satisfies `N^{2/3} (λᵢ - 2) ≤ s`, that is, that
`N^{2/3} (λ_max - 2) ≤ s`, tends to the Tracy–Widom distribution function
`F₂(s) = det(I - K_Ai)` on `L²(s, ∞)`. -/
theorem tendsto_measureReal_gueMeasure_forall_mul_sub_orderedEigenvalues_le_tracyWidomTwo
    (s : ℝ) :
    Tendsto (fun n : ℕ ↦ (gueMeasure (n + 1)).real
      {H | ∀ i, ((n : ℝ) + 1) ^ (2 / 3 : ℝ) * (orderedEigenvalues H i - 2) ≤ s})
      atTop (𝓝 (tracyWidomTwo s)) := by
  rw [tracyWidomTwo_def]
  exact (tendsto_fredholmDet_edgeKernel measurableSet_Ioi bddBelow_Ioi).congr fun n ↦
    (measureReal_gueMeasure_forall_mul_sub_orderedEigenvalues_le_eq_fredholmDet
      (edgeRate_pos n) 2 s).symm

/-- **The Tracy–Widom limit of the largest GUE eigenvalue, in Gaussian coordinates** (Tracy–Widom;
Anderson–Guionnet–Zeitouni, Theorem 3.1.4). Let `G n`, on a probability space `Ω n` that may
depend on `n`, have independent standard Gaussian coordinates, so that
`gaussianEnsemble 2 (n + 1) (G n)` is a GUE matrix of size `N = n + 1`. Then
`P(N^{2/3} (λ_max - 2) ≤ s) → F₂(s)` for every `s`. -/
theorem tendsto_measureReal_mul_iSup_eigenvalues_gaussianEnsemble_sub_le_tracyWidomTwo
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {G : ∀ n : ℕ, Ω n → Fin (n + 1) × Fin (n + 1) → ℝ}
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) (P n)) (s : ℝ) :
    Tendsto (fun n : ℕ ↦ (P n).real {ω | ((n : ℝ) + 1) ^ (2 / 3 : ℝ) *
        ((⨆ i, (isHermitian_gaussianEnsemble 2 (n + 1) (G n ω)).eigenvalues i) - 2) ≤ s})
      atTop (𝓝 (tracyWidomTwo s)) := by
  rw [tracyWidomTwo_def]
  exact (tendsto_fredholmDet_edgeKernel measurableSet_Ioi bddBelow_Ioi).congr fun n ↦
    ((hG n).measureReal_mul_iSup_eigenvalues_gaussianEnsemble_sub_le_eq_fredholmDet
      (edgeRate_pos n) 2 s).symm

/-- On a measurable set bounded below, the mean numbers of edge-rescaled eigenvalues
`∫_B K'ₙ(x, x) dx` converge to `∫_B K_Ai(x, x) dx`, by dominated convergence with `C e^{-x}`. -/
private theorem tendsto_setIntegral_edgeKernel_self {B : Set ℝ} (hB : MeasurableSet B)
    (hBb : BddBelow B) :
    Tendsto (fun n ↦ ∫ x in B, edgeKernel n x x) atTop (𝓝 (∫ x in B, airyKernel x x)) := by
  obtain ⟨s, hs⟩ := hBb
  obtain ⟨C, N, hC⟩ := exists_abs_edgeKernel_le s
  have hint : IntegrableOn (fun x ↦ C * Real.exp (-1 * x)) (Ioi (s - 1)) :=
    (exp_neg_integrableOn_Ioi (s - 1) one_pos).const_mul C
  refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ C * Real.exp (-1 * x))
    (.of_forall fun n ↦ ((continuous_edgeKernel n).comp
      (continuous_id.prodMk continuous_id)).aestronglyMeasurable)
    ((eventually_ge_atTop N).mono fun n hn ↦ ae_restrict_of_forall_mem hB fun x hx ↦ ?_)
    (hint.mono_set fun x hx ↦ show s - 1 < x by linarith [hs hx])
    (ae_of_all _ fun x ↦ tendsto_edgeKernel x x)
  have h := hC n hn x x (hs hx) (hs hx)
  rwa [mul_assoc, ← Real.exp_add, ← neg_add, add_halves, ← neg_one_mul, ← Real.norm_eq_abs] at h

/-- The diagonal of the edge kernel is integrable. -/
private theorem integrable_edgeKernel_self (n : ℕ) : Integrable fun x ↦ edgeKernel n x x :=
  (((integrable_hermiteKernel_self (n + 1)).comp_add_left 2).comp_mul_left'
    (inv_ne_zero (edgeRate_pos n).ne')).const_mul _

/-- At finite `n`, some edge-rescaled eigenvalue exceeds `s` with probability at most the mean
count `∫_s^∞ K'ₙ(x, x) dx`. -/
private theorem one_sub_measureReal_forall_edge_le (n : ℕ) (s : ℝ) :
    1 - (gueMeasure (n + 1)).real
      {H | ∀ i, ((n : ℝ) + 1) ^ (2 / 3 : ℝ) * (orderedEigenvalues H i - 2) ≤ s} ≤
      ∫ x in Ioi s, edgeKernel n x x := by
  classical
  set A : Set (selfAdjoint.submodule ℝ (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) :=
    {H | ∀ i, ((n : ℝ) + 1) ^ (2 / 3 : ℝ) * (orderedEigenvalues H i - 2) ≤ s}
  have hA : 1 ≤ (gueMeasure (n + 1)).real A + (gueMeasure (n + 1)).real Aᶜ := by
    simpa only [union_compl_self, probReal_univ] using
      measureReal_union_le (μ := gueMeasure (n + 1)) A Aᶜ
  -- Outside `A`, some rescaled eigenvalue lies in `(s, ∞)`.
  have hsub : Aᶜ ⊆ {H | (PointMeasure.ofTuple fun i ↦
      ((n : ℝ) + 1) ^ (2 / 3 : ℝ) * (orderedEigenvalues H i - 2)).count (Ioi s) ≠ 0} :=
    fun H hH ↦ by
      simp only [A, mem_compl_iff, mem_ofPred_eq, not_forall, not_le] at hH ⊢
      obtain ⟨i, hi⟩ := hH
      rw [PointMeasure.count_ofTuple _ measurableSet_Ioi, Nat.cast_ne_zero, ← particleCount_def,
        Ne, particleCount_eq_zero_iff]
      exact fun h ↦ h i hi
  have hle := (measure_mono hsub).trans
    ((isDeterminantal_edgeKernel n).measure_count_ne_zero_le measurableSet_Ioi)
  simp only [RCLike.re_to_real] at hle
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦ edgeKernel_self_nonneg n x)
    (integrable_edgeKernel_self n).aestronglyMeasurable.restrict]
  exact (sub_le_iff_le_add'.2 hA).trans (ENNReal.toReal_mono
    (integrable_edgeKernel_self n).restrict.lintegral_lt_top.ne hle)

/-- At finite `n`, a bounded window holds no edge-rescaled eigenvalue with probability at most
the inverse of the mean count `∫_B K'ₙ(x, x) dx`. -/
private theorem measureReal_particleCount_edge_eq_zero_mul_le_one (n : ℕ) {B : Set ℝ}
    (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) :
    (gueMeasure (n + 1)).real {H | particleCount
      (fun i ↦ ((n : ℝ) + 1) ^ (2 / 3 : ℝ) * (orderedEigenvalues H i - 2)) B = 0} *
      ∫ x in B, edgeKernel n x x ≤ 1 := by
  classical
  have h := (isDeterminantal_edgeKernel n).measureReal_count_eq_zero_mul_integral_le_one
    (isAEPSDKernel_edgeKernel n) hB hBb.isCompact_closure
    (((continuous_edgeKernel n).comp (continuous_id.prodMk continuous_id)).continuousOn
      |>.integrableOn_compact hBb.isCompact_closure |>.mono_set subset_closure)
  simpa only [RCLike.re_to_real, PointMeasure.count_ofTuple _ hB, Nat.cast_eq_zero,
    particleCount_def] using h

/-- **Joint count laws at the soft edge of the GUE** (Anderson–Guionnet–Zeitouni, Theorem 3.1.4
and §3.7; Soshnikov, Theorem 2). For pairwise disjoint bounded measurable windows
`B 0, …, B (m - 1)`, the Airy kernel has a joint count law `Q` on the windows
(`TauCeti.IsJointCountLaw`), and the probability that the numbers of eigenvalues of the GUE of size
`N = n + 1`, rescaled at the edge by `λ ↦ N^{2/3} (λ - 2)`, in the windows are
`a 0, …, a (m - 1)` tends to `Q {a}`, for every count vector `a`. -/
theorem exists_isJointCountLaw_airyKernel_tendsto_gueMeasure {m : ℕ} {B : Fin m → Set ℝ}
    (hB : ∀ j, MeasurableSet (B j)) (hBb : ∀ j, Bornology.IsBounded (B j))
    (hd : Pairwise (Disjoint on B)) :
    ∃ Q, IsJointCountLaw airyKernel volume B Q ∧ ∀ a, Tendsto (fun n : ℕ ↦
      (gueMeasure (n + 1)).real {H | (fun j ↦ ((PointMeasure.ofTuple fun i ↦
        ((n : ℝ) + 1) ^ (2 / 3 : ℝ) * (orderedEigenvalues H i - 2)).count (B j)).toNat) = a})
      atTop (𝓝 (Q.real {a})) := by
  have hW : Bornology.IsBounded (⋃ j, B j) := Bornology.isBounded_iUnion.2 hBb
  have hs : IsCompact (closure (⋃ j, B j)) := hW.isCompact_closure
  have : IsFiniteMeasure (volume.restrict (⋃ j, B j)) :=
    isFiniteMeasure_restrict.2 (hW.measure_lt_top (μ := volume)).ne
  obtain ⟨c, hc⟩ := (hs.prod hs).exists_bound_of_continuousOn continuous_airyKernel.continuousOn
  -- The kernel limit is uniform on the compact square, also along the sizes `N = n + 1`.
  have hu := (tendstoLocallyUniformly_iff_forall_isCompact.1
    tendstoLocallyUniformly_hermiteKernel_edge) _ (hs.prod hs)
  -- Uniform convergence is eventual in the size, so it transfers along `n ↦ n + 1`.
  have hu₁ : TendstoUniformlyOn (fun n : ℕ ↦ uncurry fun σ σ' : ℝ ↦
      ((n + 1 : ℕ) : ℝ) ^ (-(2 / 3 : ℝ)) * hermiteKernel (n + 1)
        (2 + σ * ((n + 1 : ℕ) : ℝ) ^ (-(2 / 3 : ℝ))) (2 + σ' * ((n + 1 : ℕ) : ℝ) ^ (-(2 / 3 : ℝ))))
      (uncurry airyKernel) atTop (closure (⋃ j, B j) ×ˢ closure (⋃ j, B j)) :=
    fun u hu₀ ↦ (tendsto_add_atTop_nat 1).eventually (hu u hu₀)
  have hu' : TendstoUniformlyOn (fun n ↦ uncurry (edgeKernel n)) (uncurry airyKernel) atTop
      (closure (⋃ j, B j) ×ˢ closure (⋃ j, B j)) :=
    hu₁.congr (.of_forall fun n p _ ↦ (edgeKernel_eq n p.1 p.2).symm)
  exact IsDeterminantal.exists_isJointCountLaw_tendsto_measureReal (c := c)
    isDeterminantal_edgeKernel isAEPSDKernel_edgeKernel hB (fun j ↦ (hBb j).isCompact_closure) hd
    (ae_restrict_of_forall_mem (MeasurableSet.iUnion hB) fun x hx ↦ subset_closure hx) hu'
    continuous_airyKernel.measurable fun x hx y hy ↦ hc (x, y) ⟨hx, hy⟩

end TauCeti.Probability

namespace TauCeti

open TauCeti.Probability

/-- The Tracy–Widom distribution function is nonnegative. -/
theorem tracyWidomTwo_nonneg (s : ℝ) : 0 ≤ tracyWidomTwo s :=
  ge_of_tendsto' (tendsto_measureReal_gueMeasure_forall_mul_sub_orderedEigenvalues_le_tracyWidomTwo
    s) fun _ ↦ measureReal_nonneg

/-- The Tracy–Widom distribution function is at most `1`. -/
theorem tracyWidomTwo_le_one (s : ℝ) : tracyWidomTwo s ≤ 1 :=
  le_of_tendsto' (tendsto_measureReal_gueMeasure_forall_mul_sub_orderedEigenvalues_le_tracyWidomTwo
    s) fun _ ↦ measureReal_le_one

/-- **The Tracy–Widom distribution function is nondecreasing**, as a pointwise limit of the
distribution functions of the edge-rescaled largest GUE eigenvalues. -/
theorem monotone_tracyWidomTwo : Monotone tracyWidomTwo := fun s t hst ↦
  le_of_tendsto_of_tendsto'
    (tendsto_measureReal_gueMeasure_forall_mul_sub_orderedEigenvalues_le_tracyWidomTwo s)
    (tendsto_measureReal_gueMeasure_forall_mul_sub_orderedEigenvalues_le_tracyWidomTwo t)
    fun _ ↦ measureReal_mono fun _ hH i ↦ (hH i).trans hst

/-- `F₂(s) ∫_B K_Ai(x, x) dx ≤ 1` for a bounded measurable window `B ⊆ (s, ∞)`: the limit of the
finite-`N` Chebyshev bounds. -/
private theorem tracyWidomTwo_mul_setIntegral_le_one_of_isBounded {s : ℝ} {B : Set ℝ}
    (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) (hBs : B ⊆ Ioi s) :
    tracyWidomTwo s * ∫ x in B, airyKernel x x ≤ 1 := by
  refine le_of_tendsto'
    ((tendsto_measureReal_gueMeasure_forall_mul_sub_orderedEigenvalues_le_tracyWidomTwo s).mul
      (tendsto_setIntegral_edgeKernel_self hB hBb.bddBelow)) fun n ↦ ?_
  refine (mul_le_mul_of_nonneg_right (measureReal_mono fun H hH ↦ ?_)
    (setIntegral_nonneg hB fun x _ ↦ edgeKernel_self_nonneg n x)).trans
      (measureReal_particleCount_edge_eq_zero_mul_le_one n hB hBb)
  -- If every rescaled eigenvalue is at most `s`, none lies in `B ⊆ (s, ∞)`.
  exact (particleCount_eq_zero_iff _ _).2 fun i hi ↦ not_lt.2 (hH i) (hBs hi)

/-- **The lower tail of `F₂` is controlled by the Airy kernel**: for a measurable `B ⊆ (s, ∞)`,
`F₂(s) ∫_B K_Ai(x, x) dx ≤ 1`, so `F₂(s)` is at most the inverse of the mean number of points of
the Airy process in `B`. -/
theorem tracyWidomTwo_mul_setIntegral_airyKernel_self_le_one {s : ℝ} {B : Set ℝ}
    (hB : MeasurableSet B) (hBs : B ⊆ Ioi s) :
    tracyWidomTwo s * ∫ x in B, airyKernel x x ≤ 1 := by
  -- Exhaust `B` by the bounded windows `B ∩ (-∞, R]`.
  have hU : ⋃ R : ℕ, B ∩ Iic (R : ℝ) = B :=
    Subset.antisymm (iUnion_subset fun _ ↦ inter_subset_left) fun x hx ↦
      mem_iUnion.2 ⟨⌈x⌉₊, hx, Nat.le_ceil x⟩
  have h := tendsto_setIntegral_of_monotone (μ := volume) (f := fun x ↦ airyKernel x x)
    (fun R : ℕ ↦ hB.inter measurableSet_Iic)
    (fun R R' hR ↦ inter_subset_inter_right B (Iic_subset_Iic.2 (Nat.cast_le.2 hR)))
    (by rw [hU]; exact (integrableOn_airyKernel_self_Ioi s).mono_set hBs)
  rw [hU] at h
  exact le_of_tendsto' (h.const_mul _) fun R ↦ tracyWidomTwo_mul_setIntegral_le_one_of_isBounded
    (hB.inter measurableSet_Iic) ((Metric.isBounded_Icc s R).subset fun x hx ↦
      ⟨(hBs hx.1).le, hx.2⟩) (inter_subset_left.trans hBs)

/-- **The upper tail of `F₂` is controlled by the Airy kernel**: `1 - F₂(s) ≤ ∫_s^∞ K_Ai(x, x) dx`,
the mean number of points of the Airy process in `(s, ∞)`, since at finite `N` an edge-rescaled
eigenvalue exceeds `s` with probability at most the mean number of such eigenvalues. -/
theorem one_sub_tracyWidomTwo_le_setIntegral_airyKernel_self (s : ℝ) :
    1 - tracyWidomTwo s ≤ ∫ x in Ioi s, airyKernel x x :=
  le_of_tendsto_of_tendsto' (tendsto_const_nhds.sub
    (tendsto_measureReal_gueMeasure_forall_mul_sub_orderedEigenvalues_le_tracyWidomTwo s))
    (tendsto_setIntegral_edgeKernel_self measurableSet_Ioi bddBelow_Ioi)
    fun n ↦ one_sub_measureReal_forall_edge_le n s

/-- **The Tracy–Widom distribution function tends to `0` at `-∞`** (Anderson–Guionnet–Zeitouni,
Theorem 3.1.5): `F₂(s) → 0` as `s → -∞`. For `s < 0`, `F₂(s) ≤ 1 / (-s K_Ai(0, 0))`. -/
theorem tendsto_tracyWidomTwo_atBot : Tendsto tracyWidomTwo atBot (𝓝 0) := by
  have hK0 := airyKernel_self_pos 0
  have hle (s : ℝ) (hs : s < 0) : tracyWidomTwo s ≤ (-s * airyKernel 0 0)⁻¹ := by
    have hpos : 0 < -s * airyKernel 0 0 := mul_pos (neg_pos.2 hs) hK0
    -- Since `K_Ai(x, x)` decreases, its integral over `(s, 0]` is at least `-s K_Ai(0, 0)`.
    have hint : -s * airyKernel 0 0 ≤ ∫ x in Ioc s 0, airyKernel x x := by
      have h0 : ∫ _ in Ioc s 0, airyKernel 0 0 = -s * airyKernel 0 0 := by
        rw [setIntegral_const, Real.volume_real_Ioc_of_le hs.le, smul_eq_mul, zero_sub]
      rw [← h0]
      exact setIntegral_mono_on (integrableOn_const (by simp)) ((continuous_airyKernel.comp
        (continuous_id.prodMk continuous_id)).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        measurableSet_Ioc fun x hx ↦ antitone_airyKernel_self hx.2
    have h := tracyWidomTwo_mul_setIntegral_airyKernel_self_le_one (B := Ioc s 0)
      measurableSet_Ioc Ioc_subset_Ioi_self
    rw [← one_div, le_div_iff₀ hpos]
    exact (mul_le_mul_of_nonneg_left hint (tracyWidomTwo_nonneg s)).trans h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_inv_atTop_zero.comp (tendsto_neg_atBot_atTop.atTop_mul_const hK0))
    (.of_forall tracyWidomTwo_nonneg) ((eventually_lt_atBot 0).mono hle)

/-- **The GUE Tracy–Widom law**: the probability measure on `ℝ` whose distribution function is the
Tracy–Widom distribution function `F₂` (`TauCeti.cdf_tracyWidomTwoMeasure`). It is the limit in
distribution of the edge-rescaled largest GUE eigenvalue `N^{2/3} (λ_max - 2)`. -/
def tracyWidomTwoMeasure : Measure ℝ :=
  (⟨tracyWidomTwo, monotone_tracyWidomTwo, fun _ ↦ continuous_tracyWidomTwo.continuousWithinAt⟩ :
    StieltjesFunction ℝ).measure

/-- **The distribution function of the Tracy–Widom law is `F₂`.** -/
@[simp]
theorem cdf_tracyWidomTwoMeasure (s : ℝ) : cdf tracyWidomTwoMeasure s = tracyWidomTwo s :=
  congr_fun (congr_arg _ (cdf_measure_stieltjesFunction _ tendsto_tracyWidomTwo_atBot
    tendsto_tracyWidomTwo_atTop)) s

instance isProbabilityMeasure_tracyWidomTwoMeasure : IsProbabilityMeasure tracyWidomTwoMeasure :=
  ⟨by rw [tracyWidomTwoMeasure, StieltjesFunction.measure_univ _ tendsto_tracyWidomTwo_atBot
    tendsto_tracyWidomTwo_atTop, sub_zero, ENNReal.ofReal_one]⟩

end TauCeti

namespace TauCeti.Probability

/-- **The largest GUE eigenvalue converges in distribution to the Tracy–Widom law** (Tracy–Widom;
Anderson–Guionnet–Zeitouni, Theorems 3.1.4 and 3.1.5). Let `G n`, on a probability space `Ω n`
that may depend on `n`, have independent standard Gaussian coordinates, so that
`gaussianEnsemble 2 (n + 1) (G n)` is a GUE matrix of size `N = n + 1`. Then
`N^{2/3} (λ_max - 2)` converges in distribution to `TauCeti.tracyWidomTwoMeasure`. -/
theorem tendstoInDistribution_mul_iSup_eigenvalues_gaussianEnsemble_sub_tracyWidomTwoMeasure
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {G : ∀ n : ℕ, Ω n → Fin (n + 1) × Fin (n + 1) → ℝ}
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) (P n)) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ ((n : ℝ) + 1) ^ (2 / 3 : ℝ) *
        ((⨆ i, (isHermitian_gaussianEnsemble 2 (n + 1) (G n ω)).eigenvalues i) - 2))
      atTop id P tracyWidomTwoMeasure := by
  have hX (n : ℕ) : AEMeasurable (fun ω ↦ ((n : ℝ) + 1) ^ (2 / 3 : ℝ) *
      ((⨆ i, (isHermitian_gaussianEnsemble 2 (n + 1) (G n ω)).eigenvalues i) - 2)) (P n) :=
    ((measurable_iSup_eigenvalues_gaussianEnsemble.comp_aemeasurable
      (hG n).aemeasurable).sub_const 2).const_mul _
  refine (tendstoInDistribution_iff_forall_continuousAt_tendsto_cdf hX aemeasurable_id).2
    fun s _ ↦ ?_
  rw [Measure.map_id, cdf_tracyWidomTwoMeasure]
  refine (tendsto_measureReal_mul_iSup_eigenvalues_gaussianEnsemble_sub_le_tracyWidomTwo hG
    s).congr fun n ↦ ?_
  rw [cdf_eq_real, measureReal_def, measureReal_def,
    Measure.map_apply_of_aemeasurable (hX n) measurableSet_Iic]
  -- The preimage of `Iic s` is the sublevel set `{ω | X ω ≤ s}` by definition.
  rfl

end TauCeti.Probability
