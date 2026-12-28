/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.CDF
public import TauCeti.Analysis.SpecialFunctions.Airy.HastingsMcLeod.Basic
public import TauCeti.Probability.Determinantal.TracyWidom
public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Eigenvalues
import TauCeti.Analysis.SpecialFunctions.Airy.HastingsMcLeod.Uniqueness
import TauCeti.Analysis.SpecialFunctions.Airy.Recessive
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Edge
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Order.Filter.AtTopBot.Parity
import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Corner
import TauCeti.Probability.RandomMatrices.GaussianEnsemble.LargestEigenvalue.Orthogonal.EvenSize
import TauCeti.Topology.Order.Monotone.JointContinuity

/-!
# The Tracy–Widom limit of the largest GOE eigenvalue

The GOE Tracy–Widom distribution function is `F₁(s) = √F₂(s) exp(-½ ∫ₛ^∞ q(x) dx)`
(`TauCeti.tracyWidomOne`), where `F₂ = TauCeti.tracyWidomTwo` and `q` is the Hastings–McLeod
solution of the Painlevé II equation `q'' = x q + 2 q³`. This file proves the limit theorem of Tracy
and Widom for the largest eigenvalue of the GOE of size `N`,

`P(N^{2/3} (λ_max - 2) ≤ s) → F₁(s)`,

along all sizes `N`, and convergence in distribution to the law with distribution function `F₁`.

Along the even sizes, the squares of the distribution functions converge to `F₁(s)²`
(`TauCeti.Probability.tendsto_sq_measureReal_hermiteBetaEnsemble_one_even_forall_mul_sub_le`). For
an odd size `N`, the distribution function of `√N λ_max` lies between those of the sizes `N + 1` and
`N - 1`, since a GOE matrix is, up to the normalization, a principal submatrix of one of larger size
(`TauCeti.Probability.measureReal_sqrt_mul_iSup_eigenvalues_gaussianEnsemble_le_of_le`). In the
edge scaling this compares `s` with thresholds that tend to `s`
(`TauCeti.tendsto_edgeShift_add_one`), and the convergence of the monotone distribution functions to
the continuous `F₁` also holds with converging thresholds.

As a limit of distribution functions, `F₁` is nondecreasing, so its logarithmic derivative
`½ (r + q)`, for `r(s) = ∫ₛ^∞ q²`, is nonnegative. With `r' = -q²` this gives the lower tail bound
`F₁(s) ≤ F₁(0) exp(¼ + r(0) s / 4)` for `s ≤ 0`, and so `F₁(s) → 0` as `s → -∞`.

## Main definitions

* `TauCeti.tracyWidomOne`: the GOE Tracy–Widom distribution function `F₁`.
* `TauCeti.tracyWidomOneMeasure`: the GOE Tracy–Widom law, the probability measure on `ℝ` with
  distribution function `F₁`.

## Main results

* `TauCeti.tracyWidomOne_sq`, `TauCeti.tracyWidomOne_eq_exp`: `F₁² = F₂ exp(-∫ₛ^∞ q)`, and the
  representation `F₁(s) = exp(-½ ∫ₛ^∞ (q(x) + (x - s) q(x)²) dx)`.
* `tendsto_measureReal_goeMeasure_forall_mul_sub_orderedEigenvalues_le_tracyWidomOne`: the
  Tracy–Widom limit for the GOE measure (this and the next three are in `TauCeti.Probability`).
* `tendsto_measureReal_mul_iSup_eigenvalues_gaussianEnsemble_sub_le_tracyWidomOne`: the limit for
  GOE matrices in Gaussian coordinates.
* `tendsto_measureReal_mul_iSup_eigenvalues_gaussianEnsemble_sub_le_of_painleveII`: the same limit,
  for any solution `q` of the Painlevé II equation with `q(x) / Ai(x) → 1`.
* `tendstoInDistribution_mul_iSup_eigenvalues_gaussianEnsemble_sub_tracyWidomOneMeasure`:
  convergence in distribution to the GOE Tracy–Widom law.
* `TauCeti.cdf_tracyWidomOneMeasure`: `F₁` is a distribution function.
* `TauCeti.tracyWidomOne_le_mul_exp`: `F₁(s)` decays at least exponentially as `s → -∞`.

## References

* C. A. Tracy and H. Widom, *On orthogonal and symplectic matrix ensembles*, Comm. Math. Phys. 177
  (1996), 727–754.
* G. W. Anderson, A. Guionnet and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press, 2010, Theorem 3.1.7, (3.1.13) and §3.9.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set selfAdjoint
open scoped Topology

namespace TauCeti

/-! ### The distribution function `F₁` -/

/-- The **GOE Tracy–Widom distribution function** `F₁(s) = √F₂(s) exp(-½ ∫ₛ^∞ q(x) dx)`, where `F₂`
is the GUE Tracy–Widom distribution function and `q` is the Hastings–McLeod solution of the
Painlevé II equation (Anderson–Guionnet–Zeitouni, (3.1.13)). -/
def tracyWidomOne (s : ℝ) : ℝ :=
  √(tracyWidomTwo s) * Real.exp (-(1 / 2) * ∫ x in Ioi s, hastingsMcLeod x)

/-- The defining formula of `tracyWidomOne`. -/
theorem tracyWidomOne_def (s : ℝ) : tracyWidomOne s =
    √(tracyWidomTwo s) * Real.exp (-(1 / 2) * ∫ x in Ioi s, hastingsMcLeod x) := (rfl)

/-- `F₁(s)² = F₂(s) exp(-∫ₛ^∞ q(x) dx)`. -/
theorem tracyWidomOne_sq (s : ℝ) :
    tracyWidomOne s ^ 2 = tracyWidomTwo s * Real.exp (-∫ x in Ioi s, hastingsMcLeod x) := by
  rw [tracyWidomOne, mul_pow, Real.sq_sqrt (tracyWidomTwo_pos s).le, ← Real.exp_natCast_mul]
  congr 2
  push_cast
  ring

/-- **The Painlevé II representation of `F₁`** (Tracy–Widom): `F₁` is the exponential of
`-½ ∫ₛ^∞ (q(x) + (x - s) q(x)²) dx`, for the Hastings–McLeod solution `q`. -/
theorem tracyWidomOne_eq_exp (s : ℝ) : tracyWidomOne s = Real.exp
    (-(1 / 2) * ∫ x in Ioi s, (hastingsMcLeod x + (x - s) * hastingsMcLeod x ^ 2)) := by
  rw [integral_add (superexponentialDecay_hastingsMcLeod.integrableOn_Ioi s)
    (integrableOn_sub_mul_hastingsMcLeod_sq s), tracyWidomOne, tracyWidomTwo_eq_exp,
    Real.sqrt_eq_rpow, ← Real.exp_mul, ← Real.exp_add]
  congr 1
  ring

/-- The GOE Tracy–Widom distribution function is everywhere positive. -/
theorem tracyWidomOne_pos (s : ℝ) : 0 < tracyWidomOne s :=
  mul_pos (Real.sqrt_pos.2 (tracyWidomTwo_pos s)) (Real.exp_pos _)

/-- The logarithmic derivative of `F₁` is `½ (∫ₛ^∞ q(x)² dx + q(s))`. -/
theorem hasDerivAt_log_tracyWidomOne (s : ℝ) : HasDerivAt (fun s ↦ Real.log (tracyWidomOne s))
    ((airyResolventDiag s + hastingsMcLeod s) / 2) s := by
  have h : (fun s ↦ Real.log (tracyWidomOne s)) = fun s ↦
      Real.log (tracyWidomTwo s) / 2 + -(1 / 2) * ∫ x in Ioi s, hastingsMcLeod x := by
    funext s
    rw [tracyWidomOne, Real.log_mul (Real.sqrt_pos.2 (tracyWidomTwo_pos s)).ne'
      (Real.exp_pos _).ne', Real.log_exp, Real.log_sqrt (tracyWidomTwo_pos s).le]
  rw [h]
  exact (((hasDerivAt_log_tracyWidomTwo s).div_const 2).add
    ((hasDerivAt_integral_hastingsMcLeod s).const_mul _)).congr_deriv (by ring)

/-- The GOE Tracy–Widom distribution function has the density
`F₁'(s) = ½ F₁(s) (∫ₛ^∞ q(x)² dx + q(s))`. -/
theorem hasDerivAt_tracyWidomOne (s : ℝ) : HasDerivAt tracyWidomOne
    (tracyWidomOne s * (((∫ x in Ioi s, hastingsMcLeod x ^ 2) + hastingsMcLeod s) / 2)) s := by
  have h := (hasDerivAt_log_tracyWidomOne s).exp
  simp only [Real.exp_log (tracyWidomOne_pos _), airyResolventDiag_eq_integral] at h
  exact h

/-- The GOE Tracy–Widom distribution function is continuous. -/
theorem continuous_tracyWidomOne : Continuous tracyWidomOne :=
  continuous_iff_continuousAt.2 fun s ↦ (hasDerivAt_tracyWidomOne s).continuousAt

/-- `F₁(s) → 1` as `s → ∞`. -/
theorem tendsto_tracyWidomOne_atTop : Tendsto tracyWidomOne atTop (𝓝 1) := by
  have h := tendsto_tracyWidomTwo_atTop.sqrt.mul ((Real.continuous_exp.tendsto _).comp
    (superexponentialDecay_hastingsMcLeod.integral_Ioi.tendsto_zero.const_mul (-(1 / 2))))
  simp only [Function.comp_def, ← tracyWidomOne_def] at h
  simpa using h

end TauCeti

namespace TauCeti.Probability

/-! ### The limit theorem -/

/-- The distribution function at `s` of `N^{2/3} (λ_max - 2)` for the GOE of size `N`. -/
private def edgeDistribution (N : ℕ) (s : ℝ) : ℝ :=
  (Measure.pi fun _ : Fin N × Fin N ↦ gaussianReal 0 1).real {g | (N : ℝ) ^ (2 / 3 : ℝ) *
    ((⨆ i, (isHermitian_gaussianEnsemble 1 N g).eigenvalues i) - 2) ≤ s}

/-- The events of `edgeDistribution` are measurable. -/
private theorem measurableSet_edge (N : ℕ) (s : ℝ) :
    MeasurableSet {g : Fin N × Fin N → ℝ | (N : ℝ) ^ (2 / 3 : ℝ) *
      ((⨆ i, (isHermitian_gaussianEnsemble 1 N g).eigenvalues i) - 2) ≤ s} :=
  measurableSet_le ((measurable_iSup_eigenvalues_gaussianEnsemble.sub_const 2).const_mul _)
    measurable_const

private theorem monotone_edgeDistribution (N : ℕ) : Monotone (edgeDistribution N) :=
  fun _ _ h ↦ measureReal_mono fun _ hg ↦ le_trans hg h

/-- `N^{2/3} (λ - 2) ≤ s` is the event `√N λ ≤ 2 √N + N^{-1/6} s`. -/
private theorem edge_le_iff {N : ℕ} (hN : N ≠ 0) (l s : ℝ) :
    (N : ℝ) ^ (2 / 3 : ℝ) * (l - 2) ≤ s ↔
      √(N : ℝ) * l ≤ 2 * √(N : ℝ) + ((N : ℝ) ^ (1 / 6 : ℝ))⁻¹ * s := by
  have hN' : (0 : ℝ) < N := by positivity
  have h6 : 0 < (N : ℝ) ^ (1 / 6 : ℝ) := by positivity
  have h : (N : ℝ) ^ (2 / 3 : ℝ) = (N : ℝ) ^ (1 / 6 : ℝ) * √(N : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hN']
    norm_num
  rw [h, ← sub_le_iff_le_add', inv_mul_eq_div, le_div_iff₀ h6]
  exact iff_of_eq (by ring_nf)

/-- Comparison of the sizes `M ≤ N`: the distribution function of size `N` at `s` is at most that
of size `M` at the matching threshold. -/
private theorem edgeDistribution_le {M N : ℕ} (hM : M ≠ 0) (hMN : M ≤ N) (s : ℝ) :
    edgeDistribution N s ≤ edgeDistribution M (edgeShift M N s) ∧
      edgeDistribution N (edgeShift N M s) ≤ edgeDistribution M s := by
  have : NeZero M := ⟨hM⟩
  have hN : N ≠ 0 := by omega
  have key := measureReal_sqrt_mul_iSup_eigenvalues_gaussianEnsemble_le_of_le 1 hMN
    (HasLaw.id (μ := Measure.pi fun _ : Fin M × Fin M ↦ gaussianReal 0 1))
    (HasLaw.id (μ := Measure.pi fun _ : Fin N × Fin N ↦ gaussianReal 0 1))
  simp only [edgeDistribution, edge_le_iff hM, edge_le_iff hN, two_mul_sqrt_add_inv_mul_edgeShift
    (Nat.cast_pos.2 (Nat.pos_of_ne_zero hM) : (0 : ℝ) < M), two_mul_sqrt_add_inv_mul_edgeShift
    (Nat.cast_pos.2 (Nat.pos_of_ne_zero hN) : (0 : ℝ) < N)]
  exact ⟨key _, key _⟩

/-- The distribution function in terms of the Hermite beta ensemble. -/
private theorem edgeDistribution_eq {N : ℕ} (hN : N ≠ 0) (s : ℝ) :
    edgeDistribution N s = (hermiteBetaEnsemble 1 N).real
      {x | ∀ i, (N : ℝ) ^ (2 / 3 : ℝ) * (x i - 2) ≤ s} := by
  have : NeZero N := ⟨hN⟩
  have hc : 0 < (N : ℝ) ^ (2 / 3 : ℝ) := by positivity
  have hS : Measurable fun x : Fin N → ℝ ↦ ⨆ i, x i := .iSup measurable_pi_apply
  have ht : MeasurableSet {x : ℝ | (N : ℝ) ^ (2 / 3 : ℝ) * (x - 2) ≤ s} :=
    measurableSet_le (by fun_prop) measurable_const
  have h := (hasLaw_iSup_eigenvalues_gaussianEnsemble (.inl rfl)
    (HasLaw.id (μ := Measure.pi fun _ : Fin N × Fin N ↦ gaussianReal 0 1))).measureReal_eq
      (p := fun x ↦ (N : ℝ) ^ (2 / 3 : ℝ) * (x - 2) ≤ s) ht
  rw [betaGasMeasure_quadratic_eq_hermite, Nat.cast_one, map_measureReal_apply hS ht] at h
  refine Eq.trans h (congrArg _ (Set.ext fun x ↦ ?_))
  simp only [mem_preimage, mem_ofPred_eq, ← le_div_iff₀' hc, sub_le_iff_le_add]
  exact ciSup_le_iff (Finite.bddAbove_range _)

/-- The limit along the even sizes, from the limit of the squares. -/
private theorem tendsto_edgeDistribution_even (s : ℝ) :
    Tendsto (fun k : ℕ ↦ edgeDistribution (2 * (k + 1)) s) atTop (𝓝 (tracyWidomOne s)) := by
  have h := (tendsto_sq_measureReal_hermiteBetaEnsemble_one_even_forall_mul_sub_le s).sqrt
  rw [← tracyWidomOne_sq, Real.sqrt_sq (tracyWidomOne_pos s).le] at h
  refine h.congr fun k ↦ ?_
  rw [Real.sqrt_sq measureReal_nonneg, edgeDistribution_eq (by omega)]

/-- Along the even sizes the convergence holds with converging thresholds. -/
private theorem tendsto_edgeDistribution_even_of_tendsto {s : ℝ} {u : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝 s)) :
    Tendsto (fun k : ℕ ↦ edgeDistribution (2 * (k + 1)) (u k)) atTop (𝓝 (tracyWidomOne s)) :=
  (Eventually.tendsto_prod_nhds_of_monotone (F := fun k : ℕ ↦ edgeDistribution (2 * (k + 1)))
    (.of_forall fun _ ↦ monotone_edgeDistribution _) tendsto_edgeDistribution_even
    continuous_tracyWidomOne.continuousAt).comp (tendsto_id.prodMk hu)

/-- Along the odd sizes the distribution function lies between those of the two neighbouring even
sizes, at thresholds that converge to `s`. -/
private theorem tendsto_edgeDistribution_odd (s : ℝ) :
    Tendsto (fun k : ℕ ↦ edgeDistribution (2 * k + 1) s) atTop (𝓝 (tracyWidomOne s)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have hx (a : ℕ) : Tendsto (fun k : ℕ ↦ (((2 * k + a : ℕ) : ℝ), s)) atTop (atTop ×ˢ 𝓝 s) :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono
      (fun k ↦ by simp only [id]; omega) tendsto_id)).prodMk tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    ((tendsto_edgeDistribution_even_of_tendsto
      ((tendsto_edgeShift_add_one_left s).comp (hx 1))).comp (tendsto_add_atTop_nat 1))
    (tendsto_edgeDistribution_even_of_tendsto ((tendsto_edgeShift_add_one s).comp (hx 2)))
    (fun k ↦ ?_) fun k ↦ ?_
  · have h := (edgeDistribution_le (2 * (k + 1)).succ_ne_zero (Nat.le_succ _) s).2
    rwa [Nat.cast_succ (2 * (k + 1)).succ] at h
  · have h := (edgeDistribution_le (M := 2 * (k + 1)) (by omega) (Nat.le_succ _) s).1
    rwa [Nat.cast_succ (2 * (k + 1))] at h

/-- The limit along all sizes. -/
private theorem tendsto_edgeDistribution (s : ℝ) :
    Tendsto (fun n : ℕ ↦ edgeDistribution (n + 1) s) atTop (𝓝 (tracyWidomOne s)) :=
  tendsto_of_tendsto_two_mul_of_tendsto_two_mul_add_one (tendsto_edgeDistribution_odd s)
    (tendsto_edgeDistribution_even s)

/-- **The Tracy–Widom limit of the largest GOE eigenvalue** (Tracy–Widom;
Anderson–Guionnet–Zeitouni, Theorem 3.1.7). The probability that every eigenvalue `λᵢ` of the GOE
of size `N = n + 1` satisfies `N^{2/3} (λᵢ - 2) ≤ s` tends to `F₁(s)`. -/
theorem tendsto_measureReal_goeMeasure_forall_mul_sub_orderedEigenvalues_le_tracyWidomOne
    (s : ℝ) :
    Tendsto (fun n : ℕ ↦ (goeMeasure (n + 1)).real
      {H | ∀ i, ((n : ℝ) + 1) ^ (2 / 3 : ℝ) * (orderedEigenvalues H i - 2) ≤ s})
      atTop (𝓝 (tracyWidomOne s)) := by
  refine (tendsto_edgeDistribution s).congr fun n ↦ ?_
  have hc : 0 < ((n : ℝ) + 1) ^ (2 / 3 : ℝ) := by positivity
  rw [edgeDistribution_eq n.succ_ne_zero, Nat.cast_succ]
  -- Both events say that no eigenvalue lies in `(s / N^{2/3} + 2, ∞)`.
  have h := (identDistrib_particleCount_orderedEigenvalues_goeMeasure (n := n + 1)
    (measurableSet_Ioi (a := s / ((n : ℝ) + 1) ^ (2 / 3 : ℝ) + 2))).measure_mem_eq
      (measurableSet_singleton 0)
  simp only [preimage, mem_singleton_iff, particleCount_eq_zero_iff, mem_Ioi, not_lt] at h
  simp only [← le_div_iff₀' hc, sub_le_iff_le_add]
  exact congrArg ENNReal.toReal h.symm

/-- **The Tracy–Widom limit of the largest GOE eigenvalue, in Gaussian coordinates** (Tracy–Widom;
Anderson–Guionnet–Zeitouni, Theorem 3.1.7). Let `G n`, on a probability space `Ω n` that may
depend on `n`, have independent standard Gaussian coordinates, so that
`gaussianEnsemble 1 (n + 1) (G n)` is a GOE matrix of size `N = n + 1`. Then
`P(N^{2/3} (λ_max - 2) ≤ s) → F₁(s)` for every `s`. -/
theorem tendsto_measureReal_mul_iSup_eigenvalues_gaussianEnsemble_sub_le_tracyWidomOne
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {G : ∀ n : ℕ, Ω n → Fin (n + 1) × Fin (n + 1) → ℝ}
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) (P n)) (s : ℝ) :
    Tendsto (fun n : ℕ ↦ (P n).real {ω | ((n : ℝ) + 1) ^ (2 / 3 : ℝ) *
        ((⨆ i, (isHermitian_gaussianEnsemble 1 (n + 1) (G n ω)).eigenvalues i) - 2) ≤ s})
      atTop (𝓝 (tracyWidomOne s)) := by
  refine (tendsto_edgeDistribution s).congr fun n ↦ ?_
  have h := (hG n).measureReal_eq (measurableSet_edge (n + 1) s)
  rw [Nat.cast_succ] at h
  rw [edgeDistribution, Nat.cast_succ]
  exact h.symm

/-- **The Tracy–Widom limit of the largest GOE eigenvalue, for a solution of the Painlevé II
equation** (Anderson–Guionnet–Zeitouni, Theorem 3.1.7). Let `q` solve `q'' = x q + 2 q³` with
`q(x) / Ai(x) → 1` as `x → ∞`. Then the largest eigenvalue of the GOE of size `N = n + 1` satisfies
`P(N^{2/3} (λ_max - 2) ≤ s) → √F₂(s) exp(-½ ∫ₛ^∞ q(x) dx)`. Such a `q` is the Hastings–McLeod
function (`TauCeti.eqOn_hastingsMcLeod`). -/
theorem tendsto_measureReal_mul_iSup_eigenvalues_gaussianEnsemble_sub_le_of_painleveII
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {G : ∀ n : ℕ, Ω n → Fin (n + 1) × Fin (n + 1) → ℝ}
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) (P n)) {q : ℝ → ℝ}
    (hq : ContDiff ℝ 2 q) (hPII : ∀ x, deriv (deriv q) x = x * q x + 2 * q x ^ 3)
    (hAi : Tendsto (fun x ↦ q x / Real.airyAi x) atTop (𝓝 1)) (s : ℝ) :
    Tendsto (fun n : ℕ ↦ (P n).real {ω | ((n : ℝ) + 1) ^ (2 / 3 : ℝ) *
        ((⨆ i, (isHermitian_gaussianEnsemble 1 (n + 1) (G n ω)).eigenvalues i) - 2) ≤ s})
      atTop (𝓝 (√(tracyWidomTwo s) * Real.exp (-(1 / 2) * ∫ x in Ioi s, q x))) := by
  have h2 : Differentiable ℝ (deriv q) :=
    (hq.iterate_deriv' 1 1).differentiable one_ne_zero
  have hq' : EqOn q hastingsMcLeod (Ioi s) :=
    eqOn_hastingsMcLeod (fun x _ ↦ hq.differentiable two_ne_zero x)
      (fun x _ ↦ hPII x ▸ (h2 x).hasDerivAt)
      ((Asymptotics.isEquivalent_iff_tendsto_one ((eventually_ge_atTop 0).mono fun _ hx ↦
        (Real.airyAi_pos hx).ne')).2 hAi)
  rw [setIntegral_congr_fun measurableSet_Ioi hq', ← tracyWidomOne_def]
  exact tendsto_measureReal_mul_iSup_eigenvalues_gaussianEnsemble_sub_le_tracyWidomOne hG s

end TauCeti.Probability

namespace TauCeti

open TauCeti.Probability

/-! ### The Tracy–Widom law of the GOE -/

/-- The GOE Tracy–Widom distribution function is nondecreasing, as a limit of distribution
functions. -/
theorem monotone_tracyWidomOne : Monotone tracyWidomOne := fun s t h ↦
  le_of_tendsto_of_tendsto' (tendsto_edgeDistribution s) (tendsto_edgeDistribution t)
    fun _ ↦ monotone_edgeDistribution _ h

/-- The GOE Tracy–Widom distribution function is at most `1`. -/
theorem tracyWidomOne_le_one (s : ℝ) : tracyWidomOne s ≤ 1 :=
  monotone_tracyWidomOne.ge_of_tendsto tendsto_tracyWidomOne_atTop s

/-- `∫ₛ^∞ q(x)² dx + q(s) ≥ 0`, as this is twice the logarithmic derivative of `F₁`. -/
theorem airyResolventDiag_add_hastingsMcLeod_nonneg (s : ℝ) :
    0 ≤ airyResolventDiag s + hastingsMcLeod s := by
  have h := monotone_tracyWidomOne.deriv_nonneg (x := s)
  rw [(hasDerivAt_tracyWidomOne s).deriv, ← airyResolventDiag_eq_integral] at h
  linarith [(mul_nonneg_iff_of_pos_left (tracyWidomOne_pos s)).1 h]

/-- An exponential bound for the lower tail of `F₁`: for `s ≤ 0` and `r = ∫₀^∞ q(x)² dx`,
`F₁(s) ≤ F₁(0) exp(¼ + r s / 4)`. -/
theorem tracyWidomOne_le_mul_exp {s : ℝ} (hs : s ≤ 0) :
    tracyWidomOne s ≤ tracyWidomOne 0 * Real.exp (1 / 4 + airyResolventDiag 0 * s / 4) := by
  set r := airyResolventDiag
  have hr (x : ℝ) : 0 < r x := airyResolventDiag_pos x
  have hanti : Antitone r :=
    antitone_of_hasDerivAt_nonpos hasDerivAt_airyResolventDiag fun s ↦ neg_nonpos.2 (sq_nonneg _)
  -- `1 / r(x) - x + (4 / r(0)) log F₁(x)` is nondecreasing on `(-∞, 0]`.
  let g : ℝ → ℝ := fun x ↦ (r x)⁻¹ - x + 4 / r 0 * Real.log (tracyWidomOne x)
  have hg (x : ℝ) : HasDerivAt g (hastingsMcLeod x ^ 2 / r x ^ 2 - 1 +
      4 / r 0 * ((r x + hastingsMcLeod x) / 2)) x :=
    ((((hasDerivAt_airyResolventDiag x).inv (hr x).ne').sub (hasDerivAt_id x)).add
      ((hasDerivAt_log_tracyWidomOne x).const_mul _)).congr_deriv (by ring)
  have hmono : MonotoneOn g (Iic 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Iic 0)
      (fun x _ ↦ (hg x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hg x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
    rw [interior_Iic] at hx
    rw [(hg x).deriv]
    -- The derivative is at least `((r + q) / r)² ≥ 0`, since `0 ≤ r + q` and `r(0) ≤ r(x)`.
    have h1 : 2 * (r x + hastingsMcLeod x) / r x ≤ 2 * (r x + hastingsMcLeod x) / r 0 :=
      div_le_div_of_nonneg_left (mul_nonneg zero_le_two
        (airyResolventDiag_add_hastingsMcLeod_nonneg x)) (hr 0) (hanti hx.le)
    have h2 : hastingsMcLeod x ^ 2 / r x ^ 2 - 1 + 2 * (r x + hastingsMcLeod x) / r x =
        ((r x + hastingsMcLeod x) / r x) ^ 2 := by
      have := (hr x).ne'
      field_simp
      ring
    rw [show 4 / r 0 * ((r x + hastingsMcLeod x) / 2) = 2 * (r x + hastingsMcLeod x) / r 0 by ring]
    linarith [sq_nonneg ((r x + hastingsMcLeod x) / r x)]
  have h := hmono hs self_mem_Iic hs
  have h0 : 0 < (r s)⁻¹ := inv_pos.2 (hr s)
  simp only [g, sub_zero] at h
  rw [← Real.log_le_log_iff (tracyWidomOne_pos s) (mul_pos (tracyWidomOne_pos 0) (Real.exp_pos _)),
    Real.log_mul (tracyWidomOne_pos 0).ne' (Real.exp_pos _).ne', Real.log_exp]
  have h4 := mul_le_mul_of_nonneg_left h (by linarith [hr 0] : 0 ≤ r 0 / 4)
  have h5 (L : ℝ) : r 0 / 4 * (4 / r 0 * L) = L := by
    rw [← mul_assoc, div_mul_div_cancel₀ four_ne_zero, div_self (hr 0).ne', one_mul]
  have h6 : r 0 / 4 * (r 0)⁻¹ = 1 / 4 := by
    rw [div_mul_eq_mul_div, mul_inv_cancel₀ (hr 0).ne']
  rw [mul_add, mul_add, h5, h5, h6, mul_sub] at h4
  linarith [mul_pos (hr 0) h0]

/-- **The GOE Tracy–Widom distribution function tends to `0` at `-∞`.** -/
theorem tendsto_tracyWidomOne_atBot : Tendsto tracyWidomOne atBot (𝓝 0) := by
  have h : Tendsto (fun s ↦ tracyWidomOne 0 *
      Real.exp (1 / 4 + airyResolventDiag 0 * s / 4)) atBot (𝓝 (tracyWidomOne 0 * 0)) :=
    (Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_left _ _
      ((tendsto_id.const_mul_atBot (airyResolventDiag_pos 0)).atBot_div_const
        (by norm_num)))).const_mul _
  rw [mul_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (.of_forall fun s ↦ (tracyWidomOne_pos s).le)
    ((eventually_le_atBot 0).mono fun _ ↦ tracyWidomOne_le_mul_exp)

/-- **The GOE Tracy–Widom law**: the probability measure on `ℝ` whose distribution function is
`F₁` (`TauCeti.cdf_tracyWidomOneMeasure`). It is the limit in distribution of the edge-rescaled
largest GOE eigenvalue `N^{2/3} (λ_max - 2)`. -/
def tracyWidomOneMeasure : Measure ℝ :=
  (⟨tracyWidomOne, monotone_tracyWidomOne,
    fun _ ↦ continuous_tracyWidomOne.continuousWithinAt⟩ : StieltjesFunction ℝ).measure

/-- **The distribution function of the GOE Tracy–Widom law is `F₁`.** -/
@[simp]
theorem cdf_tracyWidomOneMeasure (s : ℝ) : cdf tracyWidomOneMeasure s = tracyWidomOne s :=
  congr_fun (congr_arg _ (cdf_measure_stieltjesFunction _ tendsto_tracyWidomOne_atBot
    tendsto_tracyWidomOne_atTop)) s

instance isProbabilityMeasure_tracyWidomOneMeasure : IsProbabilityMeasure tracyWidomOneMeasure :=
  StieltjesFunction.isProbabilityMeasure _ tendsto_tracyWidomOne_atBot tendsto_tracyWidomOne_atTop

end TauCeti

namespace TauCeti.Probability

/-- **The largest GOE eigenvalue converges in distribution to the Tracy–Widom law** (Tracy–Widom;
Anderson–Guionnet–Zeitouni, Theorem 3.1.7). Let `G n`, on a probability space `Ω n` that may
depend on `n`, have independent standard Gaussian coordinates, so that
`gaussianEnsemble 1 (n + 1) (G n)` is a GOE matrix of size `N = n + 1`. Then
`N^{2/3} (λ_max - 2)` converges in distribution to `TauCeti.tracyWidomOneMeasure`. -/
theorem tendstoInDistribution_mul_iSup_eigenvalues_gaussianEnsemble_sub_tracyWidomOneMeasure
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {G : ∀ n : ℕ, Ω n → Fin (n + 1) × Fin (n + 1) → ℝ}
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) (P n)) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ ((n : ℝ) + 1) ^ (2 / 3 : ℝ) *
        ((⨆ i, (isHermitian_gaussianEnsemble 1 (n + 1) (G n ω)).eigenvalues i) - 2))
      atTop id P tracyWidomOneMeasure := by
  have hX (n : ℕ) : AEMeasurable (fun ω ↦ ((n : ℝ) + 1) ^ (2 / 3 : ℝ) *
      ((⨆ i, (isHermitian_gaussianEnsemble 1 (n + 1) (G n ω)).eigenvalues i) - 2)) (P n) :=
    ((measurable_iSup_eigenvalues_gaussianEnsemble.comp_aemeasurable
      (hG n).aemeasurable).sub_const 2).const_mul _
  refine TendstoInDistribution.of_tendsto_cdf hX aemeasurable_id fun s ↦ ?_
  rw [Measure.map_id, cdf_tracyWidomOneMeasure]
  exact (tendsto_measureReal_mul_iSup_eigenvalues_gaussianEnsemble_sub_le_tracyWidomOne hG
    s).congr fun n ↦ (Measure.cdf_map (P n) _ (hX n) s).symm

end TauCeti.Probability
