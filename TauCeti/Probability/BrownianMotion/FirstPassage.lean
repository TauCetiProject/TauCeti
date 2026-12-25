/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.BrownianMotion.Basic
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import TauCeti.Probability.Distributions.Levy.Basic
public import TauCeti.Probability.Process.SkorokhodSpace.FirstPassage

import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.BrownianMotion.LevelHit
import TauCeti.Probability.BrownianMotion.Reflection

/-!
# First-passage times and running maxima of random paths with a Brownian limit

Let `B` be a real Brownian motion and let `Z` be a random càdlàg path that is almost surely the path
`t ↦ σ B t`. This file describes the first-passage time `TauCeti.Cadlag.firstPassage a` above a
level `a` and the running supremum `TauCeti.Cadlag.runningSup` at a fixed time, evaluated at `Z`,
and transports convergence in law to `Z` for the J1 topology through the first of them.

The first-passage time is not a continuous functional on the Skorokhod space. It is continuous at a
continuous path exactly when the path exceeds the level immediately after it first reaches it
(`TauCeti.Cadlag.continuousAt_firstPassage_iff_eq_hittingAfter_Ici`). Brownian motion almost surely
does, so the mapping theorem applies: if random càdlàg paths converge in law to `σ B` along a
countably generated filter, then their first-passage times above `a` converge in law to that of
`σ B`. The case `σ = a = 0` is excluded: the limit is then the zero path, at which the first-passage
time above `0` is not continuous. For `σ ≠ 0` and `a > 0` the limit has the Lévy law of scale
`(a / σ) ^ 2`.

The corresponding statement for the running supremum at time `t` needs no crossing property and is
`MeasureTheory.TendstoInDistribution.cadlag_runningSup_apply`; here the limit has the law of
`|σ B t|`, by the reflection principle.

## Main declarations

In the namespace `ProbabilityTheory.IsBrownianReal`:

* `ae_continuousAt_firstPassage`: the first-passage time above `a` is almost surely J1-continuous at
  `σ B`, unless `σ = a = 0`.
* `firstPassage_ae_eq_hittingAfter_singleton`: for `σ ≠ 0` and `a ≥ 0`, the first-passage time of
  `σ B` above `a` is almost surely the hitting time of `a / σ` by `B`.
* `ae_firstPassage_ne_top`: for `σ ≠ 0`, it is almost surely finite, for every level `a`.
* `tendstoInDistribution_firstPassage`: convergence in law of first-passage times.
* `tendsto_measureReal_firstPassage_le`: the probability of passing above `a ≥ 0` by time `t ≠ 0`
  converges to `erfc (a / (|σ| √(2 t)))`, for `σ ≠ 0`.
* `hasLaw_toReal_firstPassage`: the Lévy law of the first-passage time of `σ B` above `a > 0`, for
  `σ ≠ 0`.
* `hasLaw_runningSup_apply`: the law of the running supremum of `σ B` at a fixed time.

## References

* P. Billingsley, *Convergence of Probability Measures*, 2nd ed., Wiley, 1999, Theorem 2.7, p. 21,
  for the mapping theorem.
* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Springer, 1991,
  §2.8, for the passage times of Brownian motion.
-/

public section

open Filter MeasureTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.IsBrownianReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {Z : Ω → Cadlag ℝ} {σ a : ℝ}

/-! ### The limit -/

/-- Almost surely, the first-passage time above `a` is J1-continuous at the path `t ↦ σ B t` of a
multiple of Brownian motion. The case `σ = a = 0` is excluded: the first-passage time above `0` is
not continuous at the zero path. -/
theorem ae_continuousAt_firstPassage (hB : IsBrownianReal B P) (h : σ ≠ 0 ∨ a ≠ 0)
    (hZ : ∀ᵐ ω ∂P, ∀ t, Z ω t = σ * B t ω) :
    ∀ᵐ ω ∂P, ContinuousAt (Cadlag.firstPassage a) (Z ω) := by
  filter_upwards [hB.hittingAfter_const_mul_Ioi_ae_eq_Ici h, hB.cont, hZ] with ω hω hc hZω
  have hZω' : ⇑(Z ω) = fun t ↦ σ * B t ω := funext hZω
  have hcont : Continuous (Z ω) := by rw [hZω']; fun_prop
  rw [Cadlag.continuousAt_firstPassage_iff_eq_hittingAfter_Ici fun _ ↦
    hcont.continuousWithinAt.leftLim_eq.le, Cadlag.firstPassage_def, hZω', hω]

/-- For `σ ≠ 0` and `a ≥ 0`, the first-passage time of `σ B` above `a` is almost surely the hitting
time of the point `a / σ` by `B`. -/
theorem firstPassage_ae_eq_hittingAfter_singleton (hB : IsBrownianReal B P) (hσ : σ ≠ 0)
    (ha : 0 ≤ a) (hZ : ∀ᵐ ω ∂P, ∀ t, Z ω t = σ * B t ω) :
    (fun ω ↦ (Z ω).firstPassage a) =ᵐ[P] fun ω ↦ Function.hittingAfter (B · ω) {a / σ} 0 := by
  filter_upwards [hB.hittingAfter_const_mul_Ioi_ae_eq_singleton hσ ha, hZ] with ω hω hZω
  rw [Cadlag.firstPassage_def, funext hZω, hω]

/-- For `σ ≠ 0`, the path `σ B` almost surely passes above every given level `a` at a finite
time. -/
theorem ae_firstPassage_ne_top (hB : IsBrownianReal B P) (hσ : σ ≠ 0) (a : ℝ)
    (hZ : ∀ᵐ ω ∂P, ∀ t, Z ω t = σ * B t ω) : ∀ᵐ ω ∂P, (Z ω).firstPassage a ≠ ⊤ := by
  have hfin := hB.ae_hittingAfter_singleton_ne_top 0 (max a 0 / σ)
  simp only [zero_add] at hfin
  filter_upwards [hB.firstPassage_ae_eq_hittingAfter_singleton hσ (le_max_right a 0) hZ, hfin]
    with ω hω htop
  exact ne_top_of_le_ne_top (hω.trans_ne htop)
    (Cadlag.monotone_firstPassage (Z ω) (le_max_left a 0))

/-- For `σ ≠ 0` and `a > 0`, the first-passage time of `σ B` above `a` has the Lévy law
`levyMeasure 0 ((a / σ) ^ 2)`. The time is almost surely finite (`ae_firstPassage_ne_top`), so
reading it as a real number loses nothing. -/
theorem hasLaw_toReal_firstPassage (hB : IsBrownianReal B P) (hσ : σ ≠ 0) (ha : 0 < a)
    (hZ : ∀ᵐ ω ∂P, ∀ t, Z ω t = σ * B t ω) :
    HasLaw (fun ω ↦ ((Z ω).firstPassage a).toReal) (levyMeasure 0 ((a / σ) ^ 2)) P := by
  have hlaw := hB.hasLaw_hittingAfter_singleton (x := 0) (div_ne_zero ha.ne' hσ).symm
  simp only [zero_add, sub_zero] at hlaw
  refine hlaw.congr ?_
  filter_upwards [hB.firstPassage_ae_eq_hittingAfter_singleton hσ ha.le hZ,
    hB.ae_firstPassage_ne_top hσ a hZ] with ω hω htop
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ≥0, (τ : ℝ≥0∞) = (Z ω).firstPassage a := ⟨_, ENNReal.coe_toNNReal htop⟩
  -- `hω` compares a time in `ℝ≥0∞` with one in `WithTop ℝ≥0`, which is `ℝ≥0∞` by definition.
  have hBτ : Function.hittingAfter (B · ω) {a / σ} 0 = (τ : WithTop ℝ≥0) := (hτ.trans hω).symm
  rw [← hτ, hBτ, ENNReal.coe_toReal, WithTop.untopA_eq_untop WithTop.coe_ne_top,
    WithTop.untop_coe]

/-- The running supremum of `σ B` at time `t` has the law of `|σ B t|`. This includes `σ = 0` and
`t = 0`, where both are `0`. -/
theorem hasLaw_runningSup_apply (hB : IsBrownianReal B P)
    (hZ : ∀ᵐ ω ∂P, ∀ t, Z ω t = σ * B t ω) (t : ℝ≥0) :
    HasLaw (fun ω ↦ (Z ω).runningSup t) ((gaussianReal 0 t).map fun x ↦ |σ * x|) P := by
  wlog hσ : 0 ≤ σ generalizing σ B
  · simpa using this hB.neg (σ := -σ) (hZ.mono fun ω hω t ↦ by simp [hω t])
      (neg_nonneg.2 (le_of_not_ge hσ))
  have hlaw := (hasLaw_map (measurable_const_mul σ).aemeasurable).comp
    (hB.hasLaw_iSup_Iic_map_abs t)
  rw [Measure.map_map (by fun_prop) (by fun_prop)] at hlaw
  simp only [abs_mul, abs_of_nonneg hσ]
  refine hlaw.congr (hZ.mono fun ω hω ↦ ?_)
  simp [Cadlag.runningSup_apply, sSup_image', hω, Real.mul_iSup_of_nonneg hσ]

/-! ### Convergence in law -/

variable {ι : Type*} {Ω' : ι → Type*} {m : ∀ i, MeasurableSpace (Ω' i)} {μ : ∀ i, Measure (Ω' i)}
  [∀ i, IsProbabilityMeasure (μ i)] [IsProbabilityMeasure P] {l : Filter ι}
  [l.IsCountablyGenerated] {X : ∀ i, Ω' i → Cadlag ℝ}

/-- **Convergence in law of first-passage times to those of Brownian motion.** If random càdlàg
paths converge in law to `σ B` for the J1 topology, along a countably generated filter, then their
first-passage times above `a` converge in law, in `[0, ∞]`, to the first-passage time of `σ B`,
unless `σ = a = 0`. -/
theorem tendstoInDistribution_firstPassage (hB : IsBrownianReal B P) (h : σ ≠ 0 ∨ a ≠ 0)
    (hZ : ∀ᵐ ω ∂P, ∀ t, Z ω t = σ * B t ω) (hX : TendstoInDistribution X l Z μ P) :
    TendstoInDistribution (fun i ω ↦ (X i ω).firstPassage a) l (fun ω ↦ (Z ω).firstPassage a)
      μ P :=
  hX.firstPassage ((hB.ae_continuousAt_firstPassage h hZ).mono fun _ ↦
    Cadlag.continuousAt_firstPassage_iff.1)

/-- For `σ ≠ 0`, `a ≥ 0` and `t ≠ 0`, if random càdlàg paths converge in law to `σ B` along a
countably generated filter, then the probability that their first-passage time above `a` is at most
`t` converges to `erfc (a / (|σ| √(2 t)))`.

For `t = 0` or `σ = 0` the formula reads `erfc 0 = 1`, by the convention `a / 0 = 0`. This is wrong
for `a > 0`, since the limit path then stays below `a` up to time `t`, and it can fail for `a = 0`:
the paths `σ B - 1 / n` converge to `σ B` and are not above `0` at time `0`, nor at any time if
`σ = 0`. -/
theorem tendsto_measureReal_firstPassage_le (hB : IsBrownianReal B P) (hσ : σ ≠ 0) (ha : 0 ≤ a)
    (hZ : ∀ᵐ ω ∂P, ∀ t, Z ω t = σ * B t ω) (hX : TendstoInDistribution X l Z μ P) {t : ℝ≥0}
    (ht : t ≠ 0) :
    Tendsto (fun i ↦ (μ i).real {ω | (X i ω).firstPassage a ≤ t}) l
      (𝓝 (Real.erfc (a / (|σ| * √(2 * t))))) := by
  have hτ := hB.firstPassage_ae_eq_hittingAfter_singleton hσ ha hZ
  -- The law of the limit does not charge the endpoint `t`.
  have hnull : P ((fun ω ↦ (Z ω).firstPassage a) ⁻¹' frontier (Iic (t : ℝ≥0∞))) = 0 := by
    have hne := hB.ae_hittingAfter_singleton_ne_coe 0 (a / σ) ht
    simp only [zero_add] at hne
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hτ, hne] with ω hω hne hmem
    -- `hω` compares a time in `ℝ≥0∞` with one in `WithTop ℝ≥0`, which is `ℝ≥0∞` by definition.
    exact hne (hω.symm.trans (by simpa using frontier_Iic_subset _ hmem))
  have hlim : P.real ((fun ω ↦ (Z ω).firstPassage a) ⁻¹' Iic (t : ℝ≥0∞)) =
      Real.erfc (a / (|σ| * √(2 * t))) := by
    have h := hB.measureReal_hittingAfter_singleton_le 0 (a / σ) ht
    simp only [zero_add, sub_zero, abs_div, abs_of_nonneg ha, div_div] at h
    rw [← h]
    exact measureReal_congr (hτ.preimage (Iic (t : ℝ≥0∞)))
  rw [← hlim]
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    ((hB.tendstoInDistribution_firstPassage (.inl hσ) hZ
      hX).tendsto_measure_preimage_of_null_frontier hnull)

end ProbabilityTheory.IsBrownianReal
