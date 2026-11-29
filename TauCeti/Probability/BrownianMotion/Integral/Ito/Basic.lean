/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Process.Indistinguishable
public import TauCeti.Probability.BrownianMotion.Filtered
public import TauCeti.Probability.BrownianMotion.Integral.Integrable
public import TauCeti.Probability.Finance.SimpleStrategy.Basic
public import TauCeti.Probability.Process.TimeMeasure
public import TauCeti.Probability.StochasticIntegral.Elementary
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.Probability.BrownianMotion.Integral.Energy.Bound
import TauCeti.Probability.Finance.SimpleStrategy.Refinement
import TauCeti.Probability.Process.ContinuousAE

/-!
# Itô integrals against Brownian motion: specification, algebra, and uniqueness

`TauCeti.Probability.IsItoIntegral ℱ P W H I` says that `I` is an Itô integral of the integrand
`H` against `W`. The integrand is predictable and the paths of `I` are almost surely continuous.
Moreover, for every time `t` some simple holdings on nondecreasing deterministic grids (allowing
repeated dates), with heights known at the left endpoints of their intervals, approximate `H` on
`(0,t]` in square energy in probability, while their elementary integrals at `t` converge in
probability to `I t`. Square energy is a lower Lebesgue integral, so an infinite energy is never
read as the default value zero of a divergent Bochner integral. The heights need not be bounded;
bounded approximants are a special case.

Against a pre-Brownian motion relative to the filtration, the elementary integrals of any simple
holdings on nondecreasing deterministic grids (allowing repeated dates) with left-measurable heights
approximating the integrand on `(0,t]` in square energy in probability converge in probability to
the Itô integral at `t` (`TauCeti.Probability.IsItoIntegral.tendstoInMeasure_simpleGains`), and
also at every earlier time (`TauCeti.Probability.IsItoIntegral.tendstoInMeasure_simpleGains_of_le`);
so any limit in probability of them agrees almost surely with the Itô integral at `t`
(`TauCeti.Probability.IsItoIntegral.ae_eq_of_tendstoInMeasure`). Such approximants and the ones
witnessing the Itô integral are compared on one common grid. Their difference has square energy
converging to zero in probability, so its elementary integral at `t` converges to zero in
probability by the energy estimate
`TauCeti.Probability.IsFilteredPreBrownianReal.tendstoInMeasure_simpleGains_of_energy`. Hence
the predicate determines the integral up to indistinguishability
(`TauCeti.Probability.isItoIntegral_unique`): two integrals agree almost surely at each time,
and continuity of their paths makes them indistinguishable. Neither path continuity of `W` nor
usual conditions on the filtration are needed. Conversely, the predicate is invariant under
indistinguishability (`TauCeti.Probability.IsItoIntegral.congr`), so it determines its
integrals exactly up to indistinguishability (`TauCeti.Probability.isItoIntegral_iff_indist`).

Against an adapted integrator the Itô integral is almost everywhere strongly measurable at each
time (`TauCeti.Probability.IsItoIntegral.aestronglyMeasurable`).

The elementary integral of a simple holding on a nondecreasing grid with left-measurable heights
is its Itô integral against every process with almost surely continuous paths
(`TauCeti.Probability.isItoIntegral_simpleGains`). This file also establishes linearity,
bounded initial and post-`u` multipliers, `(dt × P)`-a.e. integrand congruence for an `SFinite`
measure `P` (`TauCeti.Probability.IsItoIntegral.congr_integrand`), and gains convergence in measure
for arbitrary approximating sequences against a filtered pre-Brownian motion. Against a filtered
pre-Brownian integrator with almost surely continuous paths, existence of the integral is proved in
`TauCeti.Probability.BrownianMotion.Integral.Ito.Isometry` for square-integrable integrands and in
`TauCeti.Probability.BrownianMotion.Integral.Ito.Local` for localized integrands.

The predicate transfers to an absolutely continuous finite measure with the same driver
and approximants; this does not assert that the driver is still Brownian.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §3.2.D.
-/

public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open Finset hiding Iic mem_Iic
open scoped ENNReal NNReal Topology

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {W B H K I J : ℝ≥0 → Ω → ℝ}

/-- `I` is an **Itô integral** of the integrand `H` against `W`. The integrand is predictable,
almost every path of `I` is continuous, and at every time `t` there are simple holdings on
nondecreasing deterministic grids (repeated dates are allowed) with heights known at the left
endpoints of their intervals such that `∫_(0,t] |Kₖ - H|² ds → 0` in probability while their
elementary integrals at `t` converge to `I t` in probability. The square energy is a lower Lebesgue
integral, so it is infinite rather than zero when the square error is not integrable. -/
structure IsItoIntegral (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (W H I : ℝ≥0 → Ω → ℝ) :
    Prop where
  /-- The integrand is predictable, so its square errors are measurable in time. -/
  isStronglyPredictable : IsStronglyPredictable ℱ H
  /-- Almost every path of the integral is continuous. -/
  ae_continuous : ∀ᵐ ω ∂P, Continuous fun t ↦ I t ω
  /-- At each time `t`, simple holdings on nondecreasing deterministic grids (repeated dates are
  allowed) with left-measurable heights approximate the integrand on `(0,t]` in square energy in
  probability, and their elementary integrals at `t` converge to `I t` in probability. -/
  exists_approx : ∀ t : ℝ≥0, ∃ (n : ℕ → ℕ) (τ : ℕ → ℕ → ℝ≥0) (a : ℕ → ℕ → Ω → ℝ),
    (∀ k, MonotoneOn (τ k) (Iic (n k))) ∧
    (∀ k j, j < n k → StronglyMeasurable[ℱ (τ k j)] (a k j)) ∧
    (∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun k ↦ P {ω | ε ≤
      ∫⁻ s, ‖Finance.simpleHolding (τ k) (n k) (a k) s ω - H s ω‖ₑ ^ 2 ∂timeMeasure t})
        atTop (𝓝 0)) ∧
    TendstoInMeasure P (fun k ↦ Finance.simpleGains (τ k) (n k) (a k) W t) atTop (I t)

/-- An Itô integral with respect to a fixed driver is still an Itô integral under an
absolutely continuous finite measure. The same simple holdings witness the approximation. -/
theorem IsItoIntegral.mono_ac {Q : Measure Ω} [IsFiniteMeasure Q]
    (hI : IsItoIntegral ℱ P W H I) (hQP : Q ≪ P) : IsItoIntegral ℱ Q W H I where
  isStronglyPredictable := hI.isStronglyPredictable
  ae_continuous := hQP.ae_le hI.ae_continuous
  exists_approx t := by
    obtain ⟨n, τ, a, hτ, ha, hE, hG⟩ := hI.exists_approx t
    exact ⟨n, τ, a, hτ, ha, fun ε hε ↦ hQP.tendsto_measure_zero (hE ε hε), hG.mono_ac hQP⟩

/-- **Convergence to the Itô integral.** Against a pre-Brownian motion relative to the
filtration, if simple holdings with heights known at the left endpoints of their intervals
approximate the integrand on `(0,t]` in square energy in probability, then their elementary
integrals at `t` converge in probability to the Itô integral at `t`. -/
theorem IsItoIntegral.tendstoInMeasure_simpleGains (hW : IsFilteredPreBrownianReal ℱ W P)
    (hI : IsItoIntegral ℱ P W H I) {t : ℝ≥0} {m : ℕ → ℕ} {σ : ℕ → ℕ → ℝ≥0}
    {b : ℕ → ℕ → Ω → ℝ} (hσ : ∀ k, MonotoneOn (σ k) (Iic (m k)))
    (hb : ∀ k j, j < m k → StronglyMeasurable[ℱ (σ k j)] (b k j))
    (hLH : ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun k ↦ P {ω | ε ≤
      ∫⁻ s, ‖Finance.simpleHolding (σ k) (m k) (b k) s ω - H s ω‖ₑ ^ 2 ∂timeMeasure t})
        atTop (𝓝 0)) :
    TendstoInMeasure P (fun k ↦ Finance.simpleGains (σ k) (m k) (b k) W t) atTop (I t) := by
  obtain ⟨n, τ, a, hτ, ha, hKH, hKI⟩ := hI.exists_approx t
  choose N ρ c _ hρ hc hhold hgain using fun k ↦
    Finance.exists_simpleHolding_simpleGains_eq_sub ℱ (hτ k) (hσ k) (ha k) (hb k)
  -- On a common grid, the difference of the approximations has vanishing elementary integral.
  have hdiff : TendstoInMeasure P (fun k ω ↦ Finance.simpleGains (τ k) (n k) (a k) W t ω -
      Finance.simpleGains (σ k) (m k) (b k) W t ω) atTop (fun _ ↦ 0) := by
    have henergy : ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun k ↦ P {ω | ε ≤
        ∫⁻ s, ‖Finance.simpleHolding (ρ k) (N k) (c k) s ω‖ₑ ^ 2 ∂timeMeasure t})
          atTop (𝓝 0) := by
      simp_rw [hhold]
      intro ε hε
      simpa only [sub_add_sub_cancel] using MeasureTheory.tendsto_measure_lintegral_enorm_add_sq
        (f := fun k s ω ↦ Finance.simpleHolding (τ k) (n k) (a k) s ω - H s ω)
        (g := fun k s ω ↦ H s ω - Finance.simpleHolding (σ k) (m k) (b k) s ω)
        (.of_forall fun k ω ↦
          (IsStronglyPredictable.measurable_enorm_sq_path
            (H := fun s ω ↦ Finance.simpleHolding (τ k) (n k) (a k) s ω - H s ω)
            ((Finance.isStronglyPredictable_simpleHolding (ha k)).sub
              hI.isStronglyPredictable)).aemeasurable)
        hKH (fun δ hδ ↦ by simpa only [eNorm_sub_rev] using hLH δ hδ) hε
    exact (hW.tendstoInMeasure_simpleGains_of_energy (fun k ↦ (hρ k).monotoneOn) hc t
      henergy).congr_left fun k ↦ ae_of_all _ fun ω ↦ hgain k W t ω
  simpa using hKI.sub hdiff

/-- **Identification of the Itô integral at a time.** Against a pre-Brownian motion relative
to the filtration, if simple holdings with heights known at the left endpoints of their
intervals approximate the integrand on `(0,t]` in square energy in probability, then every
limit in probability of their elementary integrals at `t` agrees almost surely with the Itô
integral at `t`. -/
theorem IsItoIntegral.ae_eq_of_tendstoInMeasure (hW : IsFilteredPreBrownianReal ℱ W P)
    (hI : IsItoIntegral ℱ P W H I) {t : ℝ≥0} {m : ℕ → ℕ} {σ : ℕ → ℕ → ℝ≥0}
    {b : ℕ → ℕ → Ω → ℝ} {X : Ω → ℝ} (hσ : ∀ k, MonotoneOn (σ k) (Iic (m k)))
    (hb : ∀ k j, j < m k → StronglyMeasurable[ℱ (σ k j)] (b k j))
    (hLH : ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun k ↦ P {ω | ε ≤
      ∫⁻ s, ‖Finance.simpleHolding (σ k) (m k) (b k) s ω - H s ω‖ₑ ^ 2 ∂timeMeasure t})
        atTop (𝓝 0))
    (hLX : TendstoInMeasure P (fun k ↦ Finance.simpleGains (σ k) (m k) (b k) W t) atTop X) :
    I t =ᵐ[P] X :=
  tendstoInMeasure_ae_unique (hI.tendstoInMeasure_simpleGains hW hσ hb hLH) hLX

/-- Simple holdings approximating the integrand on `(0,t]` in square energy in probability
also approximate it on `(0,s]` for every `s ≤ t`. So, against a pre-Brownian motion relative to
the filtration, their elementary integrals at `s` converge in probability to the Itô integral
at `s`. -/
theorem IsItoIntegral.tendstoInMeasure_simpleGains_of_le (hW : IsFilteredPreBrownianReal ℱ W P)
    (hI : IsItoIntegral ℱ P W H I) {s t : ℝ≥0} (hst : s ≤ t) {m : ℕ → ℕ}
    {σ : ℕ → ℕ → ℝ≥0} {b : ℕ → ℕ → Ω → ℝ} (hσ : ∀ k, MonotoneOn (σ k) (Iic (m k)))
    (hb : ∀ k j, j < m k → StronglyMeasurable[ℱ (σ k j)] (b k j))
    (hLH : ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun k ↦ P {ω | ε ≤
      ∫⁻ u, ‖Finance.simpleHolding (σ k) (m k) (b k) u ω - H u ω‖ₑ ^ 2 ∂timeMeasure t})
        atTop (𝓝 0)) :
    TendstoInMeasure P (fun k ↦ Finance.simpleGains (σ k) (m k) (b k) W s) atTop (I s) :=
  hI.tendstoInMeasure_simpleGains hW hσ hb fun ε hε ↦
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hLH ε hε) (fun _ ↦ zero_le)
      fun k ↦ measure_mono fun ω hω ↦ by
        simp only [mem_ofPred_eq] at hω ⊢
        exact hω.trans (lintegral_mono' (timeMeasure_mono hst) le_rfl)

/-- Against an adapted integrator, an Itô integral is almost everywhere strongly measurable at
each time, as a limit in probability of elementary integrals. -/
theorem IsItoIntegral.aestronglyMeasurable (hW : Adapted ℱ W) (hI : IsItoIntegral ℱ P W H I)
    (t : ℝ≥0) : AEStronglyMeasurable (I t) P := by
  obtain ⟨n, τ, a, hτ, ha, -, hKI⟩ := hI.exists_approx t
  exact hKI.aestronglyMeasurable fun k ↦ ((Finance.stronglyAdapted_simpleGains (hτ k) (ha k)
    hW.stronglyAdapted t).mono (ℱ.le t)).aestronglyMeasurable

/-- **Uniqueness of the Itô integral.** Against a pre-Brownian motion relative to the
filtration, two Itô integrals of the same integrand are indistinguishable. Neither path
continuity of the integrator nor usual conditions on the filtration are needed. -/
theorem isItoIntegral_unique (hW : IsFilteredPreBrownianReal ℱ W P)
    (hI : IsItoIntegral ℱ P W H I) (hJ : IsItoIntegral ℱ P W H J) : I ≡ᵐ[P] J := by
  refine indist_of_forall_ae_eq hI.ae_continuous hJ.ae_continuous fun t ↦ ?_
  obtain ⟨m, σ, b, hσ, hb, hLH, hLJ⟩ := hJ.exists_approx t
  exact hI.ae_eq_of_tendstoInMeasure hW hσ hb hLH hLJ

/-- An Itô integral may be replaced by any indistinguishable process. -/
theorem IsItoIntegral.congr (hI : IsItoIntegral ℱ P W H I) (hIJ : I ≡ᵐ[P] J) :
    IsItoIntegral ℱ P W H J where
  isStronglyPredictable := hI.isStronglyPredictable
  ae_continuous := by
    filter_upwards [hI.ae_continuous, hIJ] with ω hω hIJω
    exact hω.congr hIJω
  exists_approx t := by
    obtain ⟨n, τ, a, hτ, ha, hE, hG⟩ := hI.exists_approx t
    exact ⟨n, τ, a, hτ, ha, hE, hG.congr_right (hIJ.ae_eq_eval t)⟩

/-- The elementary integral of a simple holding on a nondecreasing grid with heights known at the
left endpoints of its intervals is its Itô integral against every process with almost surely
continuous paths. -/
theorem isItoIntegral_simpleGains {τ : ℕ → ℝ≥0} {n : ℕ} {a : ℕ → Ω → ℝ}
    (hW : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω) (hτ : MonotoneOn τ (Iic n))
    (ha : ∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j)) :
    IsItoIntegral ℱ P W (Finance.simpleHolding τ n a) (Finance.simpleGains τ n a W) where
  isStronglyPredictable := Finance.isStronglyPredictable_simpleHolding ha
  ae_continuous := by
    filter_upwards [hW] with ω hω
    exact Finance.continuous_simpleGains hω
  exists_approx t := ⟨fun _ ↦ n, fun _ ↦ τ, fun _ ↦ a, fun _ ↦ hτ, fun _ ↦ ha,
    fun ε hε ↦ by simp [hε.ne'], fun ε hε ↦ by simp [hε.ne']⟩

/-- The elementary integral of a canonical `ElementaryProcess` is an Itô integral of its
represented process against every process with almost surely continuous paths. -/
theorem isItoIntegral_elementaryProcess (K : ElementaryProcess ℱ)
    (hW : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω) :
    IsItoIntegral ℱ P W K.toProcess (K.integral W) := by
  obtain ⟨n, τ, a, hτ, ha, -, hhold, hgain⟩ := K.exists_simpleHolding_eq
  rw [hhold, hgain W]
  exact isItoIntegral_simpleGains hW hτ ha

/-- **Convergence to the Itô integral for `ElementaryProcess` sequences.** Against a pre-Brownian
motion relative to the filtration, if the represented processes of `ElementaryProcess`es
approximate the integrand on `(0, t]` in square energy in probability, then their elementary
integrals at `t` converge in probability to the Itô integral at `t`. -/
theorem IsItoIntegral.tendstoInMeasure_elementaryProcess
    (hW : IsFilteredPreBrownianReal ℱ W P) (hI : IsItoIntegral ℱ P W H I) {t : ℝ≥0}
    {K : ℕ → ElementaryProcess ℱ}
    (hKH : ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun k ↦ P {ω | ε ≤
      ∫⁻ s, ‖(K k).toProcess s ω - H s ω‖ₑ ^ 2 ∂timeMeasure t}) atTop (𝓝 0)) :
    TendstoInMeasure P (fun k ↦ (K k).integral W t) atTop (I t) := by
  choose n τ a hτ ha _ hhold hgain using fun k ↦ (K k).exists_simpleHolding_eq
  simpa only [hgain] using
    hI.tendstoInMeasure_simpleGains hW hτ ha (by simpa only [← hhold] using hKH)

/-- `ElementaryProcess` sequences approximating the integrand on `(0, t]` in square energy in
probability also approximate it on `(0, s]` for every `s ≤ t`. So, against a pre-Brownian motion
relative to the filtration, their elementary integrals at `s` converge in probability to the Itô
integral at `s`. -/
theorem IsItoIntegral.tendstoInMeasure_elementaryProcess_of_le
    (hW : IsFilteredPreBrownianReal ℱ W P) (hI : IsItoIntegral ℱ P W H I)
    {s t : ℝ≥0} (hst : s ≤ t) {K : ℕ → ElementaryProcess ℱ}
    (hKH : ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun k ↦ P {ω | ε ≤
      ∫⁻ u, ‖(K k).toProcess u ω - H u ω‖ₑ ^ 2 ∂timeMeasure t}) atTop (𝓝 0)) :
    TendstoInMeasure P (fun k ↦ (K k).integral W s) atTop (I s) :=
  hI.tendstoInMeasure_elementaryProcess hW fun ε hε ↦
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hKH ε hε) (fun _ ↦ zero_le)
      fun k ↦ measure_mono fun ω hω ↦ by
        simp only [mem_ofPred_eq] at hω ⊢
        exact hω.trans (lintegral_mono' (timeMeasure_mono hst) le_rfl)

/-- **Identification of the Itô integral for `ElementaryProcess` sequences.** Against a
pre-Brownian motion relative to the filtration, if the represented processes of
`ElementaryProcess`es approximate the integrand on `(0, t]` in square energy in probability,
then every limit in probability of their elementary integrals at `t` agrees almost surely with
the Itô integral at `t`. -/
theorem IsItoIntegral.ae_eq_of_tendstoInMeasure_elementaryProcess
    (hW : IsFilteredPreBrownianReal ℱ W P) (hI : IsItoIntegral ℱ P W H I) {t : ℝ≥0}
    {K : ℕ → ElementaryProcess ℱ} {X : Ω → ℝ}
    (hKH : ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun k ↦ P {ω | ε ≤
      ∫⁻ s, ‖(K k).toProcess s ω - H s ω‖ₑ ^ 2 ∂timeMeasure t}) atTop (𝓝 0))
    (hKX : TendstoInMeasure P (fun k ↦ (K k).integral W t) atTop X) :
    I t =ᵐ[P] X :=
  tendstoInMeasure_ae_unique (hI.tendstoInMeasure_elementaryProcess hW hKH) hKX

/-- **Constructing an Itô integral from `ElementaryProcess` approximants.** A predictable
integrand `H` and almost surely path-continuous process `I` form an Itô integral if at each time
`t` a sequence of canonical `ElementaryProcess`es approximates `H` on `(0, t]` in square energy
in probability while its elementary integrals converge in probability to `I t`. No finiteness
assumption on `P` is needed. -/
theorem isItoIntegral_of_elementaryProcess
    (hHp : IsStronglyPredictable ℱ H)
    (hIc : ∀ᵐ ω ∂P, Continuous fun t ↦ I t ω)
    (hK : ∀ t : ℝ≥0, ∃ K : ℕ → ElementaryProcess ℱ,
      (∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun k ↦ P {ω | ε ≤
        ∫⁻ s, ‖(K k).toProcess s ω - H s ω‖ₑ ^ 2 ∂timeMeasure t}) atTop (𝓝 0)) ∧
      TendstoInMeasure P (fun k ↦ (K k).integral W t) atTop (I t)) :
    IsItoIntegral ℱ P W H I := by
  refine ⟨hHp, hIc, fun t ↦ ?_⟩
  obtain ⟨K, hKE, hKI⟩ := hK t
  choose n τ a hτ ha _ hhold hgain using fun k ↦ (K k).exists_simpleHolding_eq
  refine ⟨n, τ, a, hτ, ha, ?_, ?_⟩
  · simpa only [← hhold] using hKE
  · simpa only [← hgain] using hKI

/-- On a finite measure space, `IsItoIntegral ℱ P W H I` is equivalent to predictability of `H`,
almost sure path continuity of `I`, and per-horizon approximation by sequences of canonical
bounded `ElementaryProcess`es in square energy in probability and elementary-integral convergence
in probability. -/
theorem isItoIntegral_iff_elementaryProcess [IsFiniteMeasure P] :
    IsItoIntegral ℱ P W H I ↔
      IsStronglyPredictable ℱ H ∧
      (∀ᵐ ω ∂P, Continuous fun t ↦ I t ω) ∧
      ∀ t : ℝ≥0, ∃ K : ℕ → ElementaryProcess ℱ,
        (∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun k ↦ P {ω | ε ≤
          ∫⁻ s, ‖(K k).toProcess s ω - H s ω‖ₑ ^ 2 ∂timeMeasure t}) atTop (𝓝 0)) ∧
        TendstoInMeasure P (fun k ↦ (K k).integral W t) atTop (I t) := by
  constructor
  · intro hI
    refine ⟨hI.isStronglyPredictable, hI.ae_continuous, fun t ↦ ?_⟩
    obtain ⟨n, τ, a, hτ, ha, hE, hG⟩ := hI.exists_approx t
    let M (k : ℕ) (ω : Ω) : ℝ := ∑ j ∈ Finset.range (n k), |a k j ω|
    have hM_meas (k : ℕ) : Measurable (M k) :=
      Finset.measurable_sum _ fun j hj ↦ by
        simpa only [← Real.norm_eq_abs] using
          ((ha k j (Finset.mem_range.mp hj)).mono (ℱ.le _)).measurable.norm
    have hM_tendsto (k : ℕ) :
        Tendsto (fun R : ℕ ↦ P {ω | (R : ℝ) < M k ω}) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        ((MeasureTheory.tendsto_measure_dist_ge_atTop (hM_meas k).aestronglyMeasurable 0).comp
          tendsto_natCast_atTop_atTop)
        (fun _ ↦ zero_le) fun R ↦ measure_mono fun ω (hω : (R : ℝ) < M k ω) ↦ by
          simpa only [mem_ofPred_eq, Real.dist_eq, sub_zero] using hω.le.trans (le_abs_self _)
    choose R hR using fun k : ℕ ↦ ((hM_tendsto k).eventually
      (gt_mem_nhds (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top (k + 1))))).exists
    let b (k j : ℕ) (ω : Ω) : ℝ := if |a k j ω| ≤ (R k : ℝ) then a k j ω else 0
    have hb_meas (k j : ℕ) (hj : j < n k) : StronglyMeasurable[ℱ (τ k j)] (b k j) :=
      StronglyMeasurable.ite
        ((by simpa only [Real.norm_eq_abs] using (ha k j hj).norm.measurable :
          Measurable[ℱ (τ k j)] (fun ω ↦ |a k j ω|)) measurableSet_Iic)
        (ha k j hj) stronglyMeasurable_const
    have hb_bdd (k j : ℕ) (_ : j < n k) : ∃ C : ℝ, ∀ ω, |b k j ω| ≤ C :=
      ⟨R k, fun ω ↦ by
        dsimp only [b]
        split_ifs with h
        · exact h
        · simp⟩
    let K (k : ℕ) : ElementaryProcess ℱ :=
      ElementaryProcess.ofSimpleHolding (hτ k) (hb_meas k) (hb_bdd k)
    have h_eq_hold (k : ℕ) {ω : Ω} (hω : M k ω ≤ (R k : ℝ)) (s : ℝ≥0) :
        (K k).toProcess s ω = Finance.simpleHolding (τ k) (n k) (a k) s ω := by
      rw [ElementaryProcess.toProcess_ofSimpleHolding, Finance.simpleHolding_def,
        Finance.simpleHolding_def]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hle : |a k j ω| ≤ (R k : ℝ) :=
        (Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) hj).trans hω
      simp [b, hle]
    have h_eq_gain (k : ℕ) {ω : Ω} (hω : M k ω ≤ (R k : ℝ)) :
        (K k).integral W t ω = Finance.simpleGains (τ k) (n k) (a k) W t ω := by
      rw [ElementaryProcess.integral_ofSimpleHolding, Finance.simpleGains_def,
        Finance.simpleGains_def]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hle : |a k j ω| ≤ (R k : ℝ) :=
        (Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) hj).trans hω
      simp [b, hle]
    have hR_zero : Tendsto (fun k ↦ P {ω | (R k : ℝ) < M k ω}) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1))
        (fun _ ↦ zero_le) fun k ↦ (hR k).le
    refine ⟨K, fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa only [add_zero] using hR_zero.add (hE ε hε)) (fun _ ↦ zero_le) fun k ↦ ?_
      refine (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
      by_cases hM : (R k : ℝ) < M k ω
      · exact Or.inl hM
      · refine Or.inr ?_
        simp only [mem_ofPred_eq] at hω ⊢
        refine hω.trans_eq (lintegral_congr fun s ↦ ?_)
        rw [h_eq_hold k (not_lt.mp hM) s]
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa only [add_zero] using hR_zero.add (hG ε hε)) (fun _ ↦ zero_le) fun k ↦ ?_
      refine (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
      by_cases hM : (R k : ℝ) < M k ω
      · exact Or.inl hM
      · refine Or.inr ?_
        simp only [mem_ofPred_eq] at hω ⊢
        rwa [← h_eq_gain k (not_lt.mp hM)]
  · rintro ⟨hHp, hIc, hK⟩
    exact isItoIntegral_of_elementaryProcess hHp hIc hK

namespace IsItoIntegral

/-! ### Congruence, filtration enlargement, initial value, and pathwise domain -/

/-- Replacing the integrator by a modification preserves `IsItoIntegral`. -/
theorem congr_integrator (hI : IsItoIntegral ℱ P W H I) (hWB : ∀ s, W s =ᵐ[P] B s) :
    IsItoIntegral ℱ P B H I where
  isStronglyPredictable := hI.isStronglyPredictable
  ae_continuous := hI.ae_continuous
  exists_approx t := by
    obtain ⟨n, τ, a, hτ, ha, henergy, hgains⟩ := hI.exists_approx t
    refine ⟨n, τ, a, hτ, ha, henergy, hgains.congr_left fun k ↦ ?_⟩
    exact ((ae_ball_iff (finite_Iic (n k)).countable).2 fun j _ ↦ hWB (min (τ k j) t)).mono
      Finance.simpleGains_congr_price

/-- For an `SFinite` measure `P`, replacing the integrand by a predictable process agreeing
`(dt × P)`-a.e. on each finite horizon preserves `IsItoIntegral`. -/
theorem congr_integrand [SFinite P] (hI : IsItoIntegral ℱ P W H I)
    (hK : IsStronglyPredictable ℱ K)
    (hHK : ∀ t : ℝ≥0, Function.uncurry H =ᵐ[(timeMeasure t).prod P]
      Function.uncurry K) :
    IsItoIntegral ℱ P W K I where
  isStronglyPredictable := hK
  ae_continuous := hI.ae_continuous
  exists_approx t := by
    obtain ⟨n, τ, a, hτ, ha, henergy, hgains⟩ := hI.exists_approx t
    have hsec : ∀ᵐ ω ∂P, (fun s ↦ H s ω) =ᵐ[timeMeasure t] fun s ↦ K s ω :=
      Measure.ae_ae_of_ae_prod <| (Measure.measurePreserving_swap (μ := P)
        (ν := timeMeasure t)).quasiMeasurePreserving.ae_eq_comp (hHK t)
    refine ⟨n, τ, a, hτ, ha, fun ε hε ↦ (henergy ε hε).congr fun k ↦ measure_congr ?_, hgains⟩
    filter_upwards [hsec] with ω hω
    rw [lintegral_congr_ae (hω.mono fun s hs ↦
      congrArg (‖Finance.simpleHolding (τ k) (n k) (a k) s ω - ·‖ₑ ^ 2) hs)]

/-- Enlarging the filtration preserves `IsItoIntegral`. -/
theorem mono_filtration {𝒢 : Filtration ℝ≥0 mΩ} (hI : IsItoIntegral ℱ P W H I) (hle : ℱ ≤ 𝒢) :
    IsItoIntegral 𝒢 P W H I where
  isStronglyPredictable := hI.isStronglyPredictable.mono (Filtration.predictable_mono hle)
  ae_continuous := hI.ae_continuous
  exists_approx t := by
    obtain ⟨n, τ, a, hτ, ha, henergy, hgains⟩ := hI.exists_approx t
    exact ⟨n, τ, a, hτ, fun k i hi ↦ (ha k i hi).mono (hle (τ k i)), henergy, hgains⟩

/-- Every Itô integral vanishes almost surely at time `0`. -/
theorem eval_zero_ae_eq_zero (hI : IsItoIntegral ℱ P W H I) : I 0 =ᵐ[P] 0 := by
  obtain ⟨n, τ, a, hτ, -, -, hgains⟩ := hI.exists_approx 0
  exact tendstoInMeasure_ae_unique
    (hgains.congr_left fun k ↦ .of_forall fun ω ↦ Finance.simpleGains_of_le (hτ k) bot_le W ω)
    (tendstoInMeasure_const 0)

/-- Every integrand admitting an `IsItoIntegral` belongs to `LocallyBrownianIntegrable ℱ P`,
with no finiteness assumption on `P` or Brownian assumption on `W`. -/
theorem locallyBrownianIntegrable (hI : IsItoIntegral ℱ P W H I) :
    LocallyBrownianIntegrable ℱ P H := by
  refine locallyBrownianIntegrable_iff_nat.2 ⟨hI.isStronglyPredictable, fun N ↦ ?_⟩
  obtain ⟨n, τ, a, -, ha, henergy, -⟩ := hI.exists_approx N
  let E (k : ℕ) (ω : Ω) : ℝ≥0∞ :=
    ∫⁻ s, ‖Finance.simpleHolding (τ k) (n k) (a k) s ω - H s ω‖ₑ ^ 2 ∂timeMeasure N
  have hnull : P {ω | ∀ k, 1 ≤ E k ω} = 0 :=
    nonpos_iff_eq_zero.mp <| ge_of_tendsto' (henergy 1 zero_lt_one) fun k ↦
      measure_mono (s := {ω | ∀ k, 1 ≤ E k ω}) fun _ hω ↦ hω k
  have hae : ∀ᵐ ω ∂P, ∃ k, E k ω < 1 := by
    rw [ae_iff]
    simpa [not_exists, not_lt] using hnull
  filter_upwards [hae] with ω ⟨k, hk⟩
  rw [← NNReal.coe_natCast N, NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
  have hpred := Finance.isStronglyPredictable_simpleHolding (ha k)
  have hL : MemLp (fun s ↦ Finance.simpleHolding (τ k) (n k) (a k) s ω) 2 (timeMeasure N) :=
    MemLp.of_bound hpred.stronglyMeasurable_path.aestronglyMeasurable
      (∑ i ∈ range (n k), ‖a k i ω‖) (.of_forall fun s ↦ by
        rw [Finance.simpleHolding_def]
        exact (norm_sum_le _ _).trans (sum_le_sum fun _ _ ↦ norm_indicator_le_norm_self _ _))
  have hdiff : MemLp (fun s ↦ Finance.simpleHolding (τ k) (n k) (a k) s ω - H s ω) 2
      (timeMeasure N) :=
    ((hpred.stronglyMeasurable_path.sub
        hI.isStronglyPredictable.stronglyMeasurable_path).aestronglyMeasurable
      |>.memLp_two_iff_lintegral_enorm_sq_lt_top).mpr (lt_trans hk ENNReal.one_lt_top)
  exact (hL.sub hdiff).ae_eq (.of_forall fun _ ↦ sub_sub_cancel _ _)

/-! ### Elementary and constant integrands -/

/-- The zero process is an Itô integral of the zero integrand. -/
@[simp]
theorem zero : IsItoIntegral ℱ P W 0 0 where
  isStronglyPredictable := stronglyMeasurable_const
  ae_continuous := .of_forall fun _ ↦ continuous_const
  exists_approx _ :=
    ⟨fun _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ _ _ _ _ ↦ le_rfl,
      fun _ _ hi ↦ (Nat.not_lt_zero _ hi).elim,
      fun _ hε ↦ by simp [Finance.simpleHolding_def, hε.not_ge],
      (tendstoInMeasure_const 0).congr_left fun _ ↦ .of_forall fun _ ↦ by
        simp [Finance.simpleGains_def]⟩

/-- An `ℱ u`-measurable `ξ` held on `(u, v]` (`u ≤ v`) has clipped increment gains
`ξ * (W (v ⊓ t) - W (u ⊓ t))` as its Itô integral when `W` is `P`-a.s. continuous. -/
theorem indicator_Ioc {u v : ℝ≥0} {ξ : Ω → ℝ} (huv : u ≤ v)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hξ : StronglyMeasurable[ℱ u] ξ) :
    IsItoIntegral ℱ P W (fun t ω ↦ (Ioc u v).indicator (fun _ ↦ ξ ω) t)
      (fun t ω ↦ ξ ω * (W (min v t) ω - W (min u t) ω)) := by
  let τ : ℕ → ℝ≥0 := fun i ↦ if i = 0 then u else v
  have hτ : MonotoneOn τ (Iic 1) := fun i _ j _ hij ↦ by
    dsimp [τ]; split_ifs <;> first | exact le_rfl | exact huv | omega
  convert isItoIntegral_simpleGains (ℱ := ℱ) (P := P) (n := 1) (τ := τ) (a := fun _ ↦ ξ)
    hcont hτ (fun i hi ↦ by obtain rfl : i = 0 := (by omega); exact hξ) using 1 <;>
    (ext t ω; simp [Finance.simpleHolding_def, Finance.simpleGains_def, τ])

/-- A time-constant `ℱ 0`-measurable `ξ` has `t ↦ ξ * (W t - W 0)` as an Itô integral when `W`
is `P`-a.s. continuous, with no finiteness assumption on `P`, moment assumption on `ξ`, or
`W 0 = 0`. -/
theorem const_sub_initial {ξ : Ω → ℝ}
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hξ : StronglyMeasurable[ℱ 0] ξ) :
    IsItoIntegral ℱ P W (fun _ ω ↦ ξ ω) (fun t ω ↦ ξ ω * (W t ω - W 0 ω)) where
  isStronglyPredictable :=
    ((locallyBrownianIntegrable_const_iff (P := P)).2 hξ).isStronglyPredictable
  ae_continuous := hcont.mono fun _ hω ↦ by fun_prop
  exists_approx t := by
    obtain ⟨n, τ, a, hτ, ha, henergy, hgains⟩ :=
      (indicator_Ioc (P := P) (zero_le : (0 : ℝ≥0) ≤ t) hcont hξ).exists_approx t
    refine ⟨n, τ, a, hτ, ha, fun ε hε ↦ (henergy ε hε).congr fun k ↦ by
      congr 1; ext ω; simp only [Set.mem_ofPred_eq]
      rw [lintegral_congr_ae ((ae_mem_Ioc_timeMeasure t).mono fun _ hs ↦ by
        rw [indicator_of_mem hs])],
      by simpa only [min_self, min_eq_left (zero_le : (0 : ℝ≥0) ≤ t)] using hgains⟩

/-- When `W` is `P`-a.s. continuous with `W 0 =ᵐ[P] 0`, a time-constant `ℱ 0`-measurable `ξ` has
`t ↦ ξ * W t` as a continuous Itô integral. -/
theorem const {ξ : Ω → ℝ} (hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hW₀ : W 0 =ᵐ[P] 0) (hξ : StronglyMeasurable[ℱ 0] ξ) :
    IsItoIntegral ℱ P W (fun _ ω ↦ ξ ω) (fun t ω ↦ ξ ω * W t ω) :=
  (const_sub_initial hcont hξ).congr (hW₀.mono fun _ hω _ ↦ by simp [hω])

/-- For an almost surely continuous process starting at zero almost surely, `W` itself is an Itô
integral of the constant integrand `1`. -/
theorem const_one (hcont : ∀ᵐ ω ∂P, Continuous (W · ω)) (h0 : ∀ᵐ ω ∂P, W 0 ω = 0) :
    IsItoIntegral ℱ P W (fun _ _ ↦ 1) W := by
  simpa only [one_mul] using const (ℱ := ℱ) (ξ := fun _ ↦ 1) hcont h0 stronglyMeasurable_const

/-! ### Linearity and bounded initial multipliers -/

/-- Multiplying an integrand by a bounded `ℱ 0`-measurable random variable `ξ` multiplies its Itô
integral by `ξ`, on any measure `P` and for any integrator `W`. -/
theorem bdd_mul (hI : IsItoIntegral ℱ P W H I) {ξ : Ω → ℝ}
    (hξ : StronglyMeasurable[ℱ 0] ξ) (hb : ∃ C : ℝ, ∀ ω, ‖ξ ω‖ ≤ C) :
    IsItoIntegral ℱ P W (fun t ω ↦ ξ ω * H t ω) (fun t ω ↦ ξ ω * I t ω) := by
  obtain ⟨Cξ, hCξ⟩ := hb
  refine ⟨(((locallyBrownianIntegrable_const_iff (P := P)).2 hξ).isStronglyPredictable).mul
    hI.isStronglyPredictable, hI.ae_continuous.mono fun _ hω ↦ continuous_const.mul hω,
    fun t ↦ ?_⟩
  obtain ⟨n, τ, a, hτ, ha, henergy, hgains⟩ := hI.exists_approx t
  refine ⟨n, τ, fun k i ω ↦ ξ ω * a k i ω, hτ,
    fun k i hi ↦ (hξ.mono (ℱ.mono bot_le)).mul (ha k i hi),
    fun _ hε ↦ MeasureTheory.tendsto_measure_lintegral_enorm_sq_bdd_mul
      (μ := timeMeasure t) (ν := P) hCξ henergy (fun k s ω ↦ ?_) hε,
    (hgains.bdd_smul hCξ).congr (fun k ↦ .of_forall fun ω ↦ by
      rw [Finance.simpleGains_mul_left, smul_eq_mul]) .rfl⟩
  rw [Finance.simpleHolding_mul_left, ← mul_sub, eNorm_mul]

/-- Scaling an integrand by a constant scales its Itô integral. -/
theorem smul (hI : IsItoIntegral ℱ P W H I) (c : ℝ) :
    IsItoIntegral ℱ P W (c • H) (c • I) :=
  hI.bdd_mul stronglyMeasurable_const ⟨‖c‖, fun _ ↦ le_rfl⟩

/-- Negating an integrand negates its Itô integral. -/
theorem neg (hI : IsItoIntegral ℱ P W H I) :
    IsItoIntegral ℱ P W (-H) (-I) := by
  simpa [neg_one_smul] using hI.smul (-1 : ℝ)

/-- Adding two integrands adds their Itô integrals. -/
theorem add (hI : IsItoIntegral ℱ P W H I) (hJ : IsItoIntegral ℱ P W K J) :
    IsItoIntegral ℱ P W (H + K) (I + J) where
  isStronglyPredictable := hI.isStronglyPredictable.add hJ.isStronglyPredictable
  ae_continuous := hI.ae_continuous.mp <| hJ.ae_continuous.mono fun _ hJω hIω ↦ hIω.add hJω
  exists_approx t := by
    obtain ⟨n₁, τ₁, a₁, hτ₁, ha₁, he₁, hg₁⟩ := hI.exists_approx t
    obtain ⟨n₂, τ₂, a₂, hτ₂, ha₂, he₂, hg₂⟩ := hJ.exists_approx t
    choose n τ b _ hτ hbm _ hhold hgains using fun k ↦
      Finance.exists_simpleHolding_simpleGains_eq_add ℱ (hτ₁ k) (hτ₂ k) (ha₁ k) (ha₂ k)
    refine ⟨n, τ, b, fun k ↦ (hτ k).monotoneOn, hbm, fun ε hε ↦ ?_,
      (hg₁.add hg₂).congr (fun k ↦ .of_forall fun ω ↦ (hgains k W t ω).symm) .rfl⟩
    simp_rw [hhold, Pi.add_apply, add_sub_add_comm]
    exact MeasureTheory.tendsto_measure_lintegral_enorm_add_sq
      (.of_forall fun k ω ↦
        (IsStronglyPredictable.measurable_enorm_sq_path
          (H := fun s ω ↦ Finance.simpleHolding (τ₁ k) (n₁ k) (a₁ k) s ω - H s ω)
          ((Finance.isStronglyPredictable_simpleHolding (ha₁ k)).sub
            hI.isStronglyPredictable)).aemeasurable)
      he₁ he₂ hε

/-- Subtracting two integrands subtracts their Itô integrals. -/
theorem sub (hI : IsItoIntegral ℱ P W H I) (hJ : IsItoIntegral ℱ P W K J) :
    IsItoIntegral ℱ P W (H - K) (I - J) := by
  simpa only [sub_eq_add_neg] using hI.add hJ.neg

/-! ### Uniqueness, congruence, and post-`u` multipliers -/

end IsItoIntegral

/-- Against a pre-Brownian motion relative to the filtration, the Itô integrals of an integrand
are exactly the processes indistinguishable from one of them. -/
theorem isItoIntegral_iff_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hI : IsItoIntegral ℱ P W H I) : IsItoIntegral ℱ P W H J ↔ I ≡ᵐ[P] J :=
  ⟨isItoIntegral_unique hW hI, hI.congr⟩

namespace IsItoIntegral

/-- **Integrand congruence**: predictable integrands agreeing `(dt × P)`-a.e. on every finite
horizon have `P`-indistinguishable continuous Itô integrals against `W`. -/
theorem indist_of_ae_eq (hW : IsFilteredPreBrownianReal ℱ W P)
    (hHK : ∀ t : ℝ≥0, Function.uncurry H =ᵐ[(timeMeasure t).prod P]
      Function.uncurry K)
    (hI : IsItoIntegral ℱ P W H I) (hJ : IsItoIntegral ℱ P W K J) :
    I ≡ᵐ[P] J := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  exact isItoIntegral_unique hW (hI.congr_integrand hJ.isStronglyPredictable hHK) hJ

/-- Multiplying an integrand after time `u` by a bounded `ℱ u`-measurable `ξ` yields the post-`u`
Itô integral `t ↦ ξ * (I t - I (min u t))`, without assuming path continuity of `W`. -/
theorem indicator_Ioi_bdd_mul (hW : IsFilteredPreBrownianReal ℱ W P)
    (hI : IsItoIntegral ℱ P W H I) {u : ℝ≥0} {ξ : Ω → ℝ}
    (hξ : StronglyMeasurable[ℱ u] ξ) (hb : ∃ C : ℝ, ∀ ω, ‖ξ ω‖ ≤ C) :
    IsItoIntegral ℱ P W (fun t ω ↦ (Ioi u).indicator (fun s ↦ ξ ω * H s ω) t)
      (fun t ω ↦ ξ ω * (I t ω - I (min u t) ω)) := by
  obtain ⟨Cξ, hCξ⟩ := hb
  refine ⟨hI.isStronglyPredictable.indicator_Ioi_mul hξ,
    hI.ae_continuous.mono fun _ hω ↦ by fun_prop, fun t ↦ ?_⟩
  obtain ⟨n, τ, a, hτ, ha, henergy, hgains⟩ := hI.exists_approx t
  have hgains_min := hI.tendstoInMeasure_simpleGains (t := min u t) hW hτ ha fun ε hε ↦
    MeasureTheory.tendsto_measure_lintegral_mono (timeMeasure_mono (min_le_right u t)) henergy hε
  refine ⟨n, fun k i ↦ max (τ k i) u, fun k i ω ↦ ξ ω * a k i ω,
    fun k _ hi _ hj hij ↦ max_le_max_right u (hτ k hi hj hij),
    fun k i hi ↦ (hξ.mono (ℱ.mono (le_max_right _ _))).mul
      ((ha k i hi).mono (ℱ.mono (le_max_left _ _))),
    fun _ hε ↦ MeasureTheory.tendsto_measure_lintegral_enorm_sq_bdd_mul
      (μ := timeMeasure t) (ν := P) hCξ henergy (fun k s ω ↦ by
        rw [Finance.simpleHolding_mul_left, Finance.simpleHolding_max_eq]
        by_cases hs : u < s
        · simp [Set.mem_Ioi.mpr hs, ← mul_sub, eNorm_mul]
        · simp [Set.mem_Ioi, hs]) hε,
    ((hgains.sub hgains_min).bdd_smul hCξ).congr (fun k ↦ .of_forall fun ω ↦ by
      rw [Finance.simpleGains_mul_left, Finance.simpleGains_max_eq, smul_eq_mul]) .rfl⟩

/-- Restricting an integrand to `(u, ∞)` yields the post-`u` Itô integral
`t ↦ I t - I (min u t)`, without assuming path continuity of `W`. -/
theorem indicator_Ioi (hW : IsFilteredPreBrownianReal ℱ W P)
    (hI : IsItoIntegral ℱ P W H I) (u : ℝ≥0) :
    IsItoIntegral ℱ P W (fun t ω ↦ (Ioi u).indicator (H · ω) t)
      (fun t ω ↦ I t ω - I (min u t) ω) := by
  simpa only [one_mul] using hI.indicator_Ioi_bdd_mul hW (u := u) (ξ := fun _ ↦ 1)
    stronglyMeasurable_const ⟨1, fun _ ↦ by norm_num⟩

end IsItoIntegral

/-- Every canonical bounded elementary process is `BrownianIntegrable` on any finite measure
space. -/
theorem _root_.TauCeti.ElementaryProcess.brownianIntegrable
    (K : ElementaryProcess ℱ) [IsFiniteMeasure P] :
    BrownianIntegrable ℱ P K.toProcess := by
  obtain ⟨C, hC⟩ := K.exists_bound_toProcess
  refine ⟨K.isStronglyPredictable, fun T ↦ MemLp.of_bound
    ((K.isStronglyPredictable.mono ℱ.predictable_le_prod).aestronglyMeasurable) C
    (Eventually.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hC p.1 p.2)⟩

end TauCeti.Probability
