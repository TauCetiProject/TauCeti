/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Determinantal.PointProcess
public import TauCeti.Probability.Determinantal.Spectral.Form
import TauCeti.Probability.Determinantal.Spectral.Count
import TauCeti.Probability.Distributions.PoissonBinomial.InfiniteCentralLimit

/-!
# The central limit theorem for counts of determinantal point processes

Let `N` be a determinantal point process with kernel `K`, and let `Wₙ` be bounded measurable windows
on each of which `K` has a spectral form (`TauCeti.SpectralForm`). If `Var N(Wₙ) → ∞`, then

`(N(Wₙ) − 𝔼 N(Wₙ)) / √Var N(Wₙ) → N(0, 1)` in distribution.

Nothing else is assumed: neither a relation between the windows, nor a bound on the mean, nor
σ-finiteness of the reference measure. The ground space, process, kernel, reference measure and
probability space may also vary with the window.

By `TauCeti.IsDeterminantal.integral_pow_count_eq_tprod` the count `N(W)` has the generating
function `∏ₖ (1 − (1 − z) λₖ)` of a sum of independent Bernoulli variables with means `λₖ`, the
eigenvalues of the spectral form, countably many in general. The theorem is therefore the case of
such sums in the central limit theorem
`ProbabilityTheory.HasLaw.tendstoInDistribution_of_charFun_eq_tprod`.

## Main results

* `TauCeti.IsDeterminantal.tendstoInDistribution_count_of_forall`: the row-wise version.
* `TauCeti.IsDeterminantal.tendstoInDistribution_count`: the central limit theorem for counts.

## References

* J. B. Hough, M. Krishnapur, Y. Peres and B. Virág, *Zeros of Gaussian Analytic Functions and
  Determinantal Point Processes*, AMS University Lecture Series 51 (2009), Theorem 4.6.1 (p. 72).
* G. W. Anderson, A. Guionnet and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2010), Theorem 4.2.25.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory

namespace TauCeti.IsDeterminantal

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The normalized counts of a sequence of determinantal processes converge in law to a
standard Gaussian if the count variances tend to infinity. Each row may have its own ground space,
kernel, reference measure, window and probability space. -/
theorem tendstoInDistribution_count_of_forall {S : ℕ → Type*}
    [∀ n, TopologicalSpace (S n)] [∀ n, MeasurableSpace (S n)]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {N : (n : ℕ) → Ω n → PointMeasure (S n)} {K : (n : ℕ) → S n → S n → 𝕜}
    {μ : (n : ℕ) → Measure (S n)}
    {W : (n : ℕ) → Set (S n)}
    (h : ∀ n, IsDeterminantal (P n) (N n) (K n) (μ n))
    (hW : ∀ n, MeasurableSet (W n))
    (hWc : ∀ n, IsCompact (closure (W n))) (hF : ∀ n, Nonempty (SpectralForm (K n) (μ n) (W n)))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Y : Ω' → ℝ} (hY : HasLaw Y (gaussianReal 0 1) P')
    (hvar : Tendsto (fun n ↦ variance (fun ω ↦ (((N n ω).count (W n)).toNat : ℝ)) (P n))
      atTop atTop) :
    TendstoInDistribution
      (fun n ω ↦ ((((N n ω).count (W n)).toNat : ℝ) -
        ∫ ω', (((N n ω').count (W n)).toNat : ℝ) ∂P n) /
        √(variance (fun ω' ↦ (((N n ω').count (W n)).toNat : ℝ)) (P n)))
      atTop Y P P' := by
  let F (n : ℕ) := (hF n).some
  let p (n k : ℕ) : unitInterval := ⟨(F n).eigenvalue k, (F n).eigenvalue_nonneg k,
    (h n).eigenvalue_le_one (hW n) (hWc n) (F n) k⟩
  simp only [fun n ↦ (h n).integral_count_eq_tsum (hW n) (hWc n) (F n),
    fun n ↦ (h n).variance_count_eq_tsum (hW n) (hWc n) (F n)] at hvar ⊢
  exact hY.tendstoInDistribution_of_charFun_eq_tprod (p := p) (fun n ↦ hasLaw_map
    ((PointMeasure.measurable_comp_toNat_count (hW n) (Nat.cast : ℕ → ℝ)).comp
      (h n).measurable).aemeasurable) (fun n ↦ (F n).summable_eigenvalue)
    (fun n ↦ (h n).charFun_count_eq_tprod (hW n) (hWc n) (F n)) hvar

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → PointMeasure S}
  {K : S → S → 𝕜} {μ : Measure S}

/-- **The central limit theorem for counts of a determinantal point process**: along bounded
windows `Wₙ` on each of which the kernel has a spectral form and for which `Var N(Wₙ) → ∞`, the
normalized count `(N(Wₙ) − 𝔼 N(Wₙ)) / √Var N(Wₙ)` converges in distribution to `N(0, 1)`. -/
theorem tendstoInDistribution_count [IsProbabilityMeasure P] {W : ℕ → Set S}
    (h : IsDeterminantal P N K μ) (hW : ∀ n, MeasurableSet (W n))
    (hWc : ∀ n, IsCompact (closure (W n))) (hF : ∀ n, Nonempty (SpectralForm K μ (W n)))
    (hvar : Tendsto (fun n ↦ variance (fun ω ↦ (((N ω).count (W n)).toNat : ℝ)) P) atTop atTop) :
    TendstoInDistribution
      (fun n ω ↦ ((((N ω).count (W n)).toNat : ℝ) - ∫ ω', (((N ω').count (W n)).toNat : ℝ) ∂P) /
        √(variance (fun ω' ↦ (((N ω').count (W n)).toNat : ℝ)) P))
      atTop id (fun _ ↦ P) (gaussianReal 0 1) := by
  exact tendstoInDistribution_count_of_forall (S := fun _ ↦ S) (Ω := fun _ ↦ Ω)
    (N := fun _ ↦ N)
    (K := fun _ ↦ K) (μ := fun _ ↦ μ) (fun _ ↦ h) hW hWc hF HasLaw.id hvar

end TauCeti.IsDeterminantal
