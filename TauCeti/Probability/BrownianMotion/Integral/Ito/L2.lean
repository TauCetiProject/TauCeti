/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Integral.Ito.Isometry
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Function.LpSeminorm.SquaredNorm
import TauCeti.Probability.BrownianMotion.Integral.Process
import TauCeti.Probability.BrownianMotion.Integral.Square
import TauCeti.Probability.Finance.SimpleStrategy.Energy
import TauCeti.Probability.Martingale.LpLimit
import TauCeti.Probability.Martingale.MaximalInequality.Basic
import TauCeti.Probability.Process.AccumulatedEnergy

/-!
# L² theory of the Itô stochastic integral

For a `TauCeti.BrownianIntegrable` integrand `H` and a filtered pre-Brownian motion `W`, the
characterization in `TauCeti.Probability.BrownianMotion.Integral.Ito.Isometry` identifies any Itô
integral `I` satisfying `TauCeti.Probability.IsItoIntegral ℱ P W H I` almost surely at each finite
horizon `T` with the terminal `L²` integral `hW.l2Integral T` (under finite-horizon square
integrability). Extending `TauCeti.Probability.BrownianMotion.Integral.Ito.Isometry`, this module
establishes:

* `TauCeti.Probability.IsItoIntegral.continuous_toLp` and
  `TauCeti.Probability.IsItoIntegral.tendsto_eLpNorm_sub`: `L²(P)` time continuity of the integral
  process.
* `TauCeti.Probability.IsItoIntegral.integral_eq_zero`: zero expectation at every square-integrable
  horizon.
* `TauCeti.Probability.IsFilteredPreBrownianReal.tendsto_measure_exists_le_simpleGains_sub_lt`:
  Doob uniform approximation on `[0, T]` by elementary gains.
* `TauCeti.Probability.IsItoIntegral.martingale_sq_sub`: square compensation on the raw
  filtration.

Except where path continuity of `W` is required for Doob uniform approximation, none of these
results assume path continuity of `W` or usual conditions on `ℱ`.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §3.2.B.
* D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, third edition,
  Springer, 1999, Chapter IV, §2.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {W H I : ℝ≥0 → Ω → ℝ}

/-! ### `L²(P)` continuity and zero expectation -/

namespace IsItoIntegral

/-- **`L²(P)` time continuity**: the `L²(P)` class
`t ↦ (hI.memLp hW (hH.memLp_timeMeasure t)).toLp (I t)` of a continuous Itô integral of a
`BrownianIntegrable` integrand varies continuously in `t`, without assuming path continuity of
`W`. -/
theorem continuous_toLp (hW : IsFilteredPreBrownianReal ℱ W P)
    (hH : BrownianIntegrable ℱ P H) (hI : IsItoIntegral ℱ P W H I) :
    Continuous fun t : ℝ≥0 ↦ (hI.memLp hW (hH.memLp_timeMeasure t)).toLp (I t) := by
  let := (hW.hasLaw_eval 0).isProbabilityMeasure
  refine continuous_iff_continuousAt.2 fun t₀ ↦ tendsto_iff_edist_tendsto_0.2 ?_
  have hne_fst : ∀ᵐ t ∂timeMeasure (t₀ + 1), t ≠ t₀ := by
    simp only [ae_iff, ne_eq, not_not, ofPred_eq_eq_singleton,
      timeMeasure_apply _ (measurableSet_singleton t₀)]
    by_cases h0 : t₀ ∈ Ioc 0 (t₀ + 1) <;> simp [h0]
  have hne : ∀ᵐ p ∂(timeMeasure (t₀ + 1)).prod P, p.1 ≠ t₀ :=
    (Measure.quasiMeasurePreserving_fst (μ := timeMeasure (t₀ + 1)) (ν := P)).ae hne_fst
  have hlim : Tendsto (fun t ↦ eLpNorm
      (fun p : ℝ≥0 × Ω ↦ (uIoc t₀ t).indicator (H · p.2) p.1 - 0) 2
        ((timeMeasure (t₀ + 1)).prod P)) (𝓝 t₀) (𝓝 0) := by
    refine tendsto_eLpNorm_sub_of_ae_tendsto (C := 1) (by norm_num)
      (.of_forall fun t ↦ (hH.memLp_timeMeasure (t₀ + 1)).aestronglyMeasurable.indicator
        ((measurableSet_uIoc (a := t₀) (b := t)).prod MeasurableSet.univ) |>.congr
          (.of_forall fun p ↦ by
            by_cases hp : p.1 ∈ uIoc t₀ t <;> simp [Function.uncurry_def, hp]))
      (hH.memLp_timeMeasure (t₀ + 1))
      (.of_forall fun t ↦ .of_forall fun p ↦ by
        simpa only [Pi.zero_apply, sub_zero, ENNReal.coe_one, one_mul, Function.uncurry_def] using
          eNorm_indicator_le_eNorm_self (H · p.2) p.1)
      (hne.mono fun p hp ↦ tendsto_const_nhds.congr' <| by
        rcases lt_or_gt_of_ne hp with hlt | hgt
        · filter_upwards [eventually_gt_nhds hlt] with t ht
          rw [Set.indicator_of_notMem (by simp [Set.mem_uIoc, hlt.not_gt, ht.not_gt])]
        · filter_upwards [eventually_lt_nhds hgt] with t ht
          rw [Set.indicator_of_notMem (by simp [Set.mem_uIoc, hgt.not_ge, ht.not_ge])])
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ ↦ zero_le)
    (Eventually.mono (Iio_mem_nhds (lt_add_one t₀)) fun t (ht : t < t₀ + 1) ↦ ?_)
  rw [Lp.edist_toLp_toLp]
  simp only [sub_zero]
  rcases le_total t₀ t with hle | hle
  · rw [hI.eLpNorm_sub_eq hW hle ((hH.memLp_timeMeasure _).mono_measure Measure.restrict_le_self),
      uIoc_of_le hle]
    exact eLpNorm_mono_measure _ (Measure.prod_mono (timeMeasure_mono ht.le) le_rfl)
  · rw [← eLpNorm_neg, neg_sub,
      hI.eLpNorm_sub_eq hW hle ((hH.memLp_timeMeasure _).mono_measure Measure.restrict_le_self),
      uIoc_of_ge hle]
    exact eLpNorm_mono_measure _ (Measure.prod_mono (timeMeasure_mono le_self_add) le_rfl)

/-- Every continuous Itô integral has expectation zero at every horizon `T` through which the
integrand is square integrable, without assuming path continuity of `W` or adaptation of `I`. -/
theorem integral_eq_zero (hW : IsFilteredPreBrownianReal ℱ W P)
    (hI : IsItoIntegral ℱ P W H I) {T : ℝ≥0}
    (hH : MemLp (Function.uncurry H) 2 ((timeMeasure T).prod P)) :
    ∫ ω, I T ω ∂P = 0 :=
  (integral_congr_ae (hI.ae_eq_l2Integral hW hH)).trans (hW.integral_l2Integral T _)

end IsItoIntegral

/-- **L² time continuity of the Itô integral.** Against a pre-Brownian motion, every Itô integral
of a Brownian-integrable integrand is continuous in `L²(P)` as a function of time. -/
theorem IsItoIntegral.tendsto_eLpNorm_sub (hI : IsItoIntegral ℱ P W H I)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hH : BrownianIntegrable ℱ P H) (t : ℝ≥0) :
    Tendsto (fun s ↦ eLpNorm (I s - I t) 2 P) (𝓝 t) (𝓝 0) :=
  (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun s ↦ hI.memLp hW (hH.memLp_timeMeasure s)) _
    (hI.memLp hW (hH.memLp_timeMeasure t))).mp
    ((IsItoIntegral.continuous_toLp hW hH hI).continuousAt (x := t)).tendsto

/-! ### Doob uniform approximation -/

/-- **Doob uniform approximation for elementary gains.** If simple holdings with square-integrable
left-measurable heights converge in `L²` on `(0, T] × Ω` to a Brownian-integrable integrand `H`,
then against an almost surely continuous pre-Brownian motion their elementary gains converge
uniformly on `[0, T]` in outer probability to any Itô integral of `H`. -/
theorem IsFilteredPreBrownianReal.tendsto_measure_exists_le_simpleGains_sub_lt
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    (hH : BrownianIntegrable ℱ P H) (hI : IsItoIntegral ℱ P W H I)
    {n : ℕ → ℕ} {τ : ℕ → ℕ → ℝ≥0} {a : ℕ → ℕ → Ω → ℝ}
    (hτ : ∀ k, MonotoneOn (τ k) (Iic (n k)))
    (ha : ∀ k j, j < n k → StronglyMeasurable[ℱ (τ k j)] (a k j))
    (ha₂ : ∀ k j, j < n k → MemLp (a k j) 2 P)
    {T ε : ℝ≥0} (hε : 0 < ε)
    (hlim : Tendsto (fun k ↦ eLpNorm (Function.uncurry (Finance.simpleHolding (τ k) (n k) (a k)) -
      Function.uncurry H) 2 ((timeMeasure T).prod P)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ P {ω | ∃ t ≤ T, (ε : ℝ) <
      |Finance.simpleGains (τ k) (n k) (a k) W t ω - I t ω|}) atTop (𝓝 0) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨J, hJI, -, hJmart⟩ := hH.exists_isItoIntegral hW hWc
  have hIJ : I ≡ᵐ[P] J := isItoIntegral_unique hW hI hJI
  have hset_congr (k : ℕ) :
      P {ω | ∃ t ≤ T, (ε : ℝ) < |Finance.simpleGains (τ k) (n k) (a k) W t ω - I t ω|} =
      P {ω | ∃ t ≤ T, (ε : ℝ) < |Finance.simpleGains (τ k) (n k) (a k) W t ω - J t ω|} :=
    measure_congr <| hIJ.mono fun ω hω ↦ by simp [hω]
  simp_rw [hset_congr]
  have hMmart (k : ℕ) : Martingale (Finance.simpleGains (τ k) (n k) (a k) W) ℱ P :=
    hW.martingale.simpleGains (hτ k) (ha k) fun j hj t ↦
      (hW.martingale_mul_sub_min (hτ k hj.le hj (Nat.le_succ j)) (ha k j hj)
        ((ha₂ k j hj).integrable one_le_two)).integrable t
  have ha_mem (k : ℕ) :
      MemLp (Function.uncurry (Finance.simpleHolding (τ k) (n k) (a k))) 2
        ((timeMeasure T).prod P) :=
    (ℱ.memLp_predictableMeasure_iff P
      (Finance.isStronglyPredictable_simpleHolding (ha k)) T 2).mp
      (Finance.memLp_simpleHolding_predictableMeasure (ha k) (ha₂ k) T)
  have hL2 : Tendsto (fun k ↦ eLpNorm (Finance.simpleGains (τ k) (n k) (a k) W T - J T) 2 P)
      atTop (𝓝 0) := by
    refine hlim.congr fun k ↦ ?_
    simpa only [Function.uncurry_def, Pi.sub_def] using
      (hJI.eLpNorm_simpleGains_sub_eq hW (hτ k) (ha k) (ha_mem k) (hH.memLp_timeMeasure T)).symm
  have hL1 : Tendsto (fun k ↦ eLpNorm (Finance.simpleGains (τ k) (n k) (a k) W T - J T) 1 P)
      atTop (𝓝 0) :=
    _root_.TauCeti.MeasureTheory.tendsto_eLpNorm_one_of_tendsto_eLpNorm one_le_two hL2
  simpa only [Real.norm_eq_abs] using hJmart.tendsto_measure_exists_le_norm_sub_lt hMmart
    (hJI.ae_continuous.mono fun _ hω t _ ↦ hω.continuousAt.continuousWithinAt)
    (fun _ ↦ hWc.mono fun _ hω t _ ↦
      (Finance.continuous_simpleGains hω).continuousAt.continuousWithinAt)
    hL1 hε

/-! ### L² square compensation, conditional increments, and predictable measure -/

private theorem exists_martingale_sq_sub_ae_eq (hW : IsFilteredPreBrownianReal ℱ W P)
    (hH : BrownianIntegrable ℱ P H) (hI : IsItoIntegral ℱ P W H I) :
    ∃ Z : ℝ≥0 → Ω → ℝ, Martingale Z ℱ P ∧ (∀ t, Z t =ᵐ[P] I t) ∧ (∀ t, MemLp (Z t) 2 P) ∧
      Martingale (fun t ω ↦ Z t ω ^ 2 - ∫ s, H s ω ^ 2 ∂timeMeasure t) ℱ P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  -- Choose `L²`-approximating simple holdings and the `L²`-martingale `Z =ᵐ I`.
  obtain ⟨h⟩ := hW.exists_simpleHoldingApprox hH
  obtain ⟨Z, hZ, hZL, hZmem⟩ :=
    hW.exists_martingale_l2Integral fun t ↦ hH.memLp_predictableMeasure t
  have hIZ (t : ℝ≥0) : Z t =ᵐ[P] I t :=
    (hZL t).trans (hI.ae_eq_l2Integral hW (hH.memLp_timeMeasure t)).symm
  let B (k : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
    ∫ s, (h.elem k).toProcess s ω ^ 2 ∂timeMeasure t
  -- Pass the elementary square-compensated martingales `M_k^2 - B_k` to the limit in `L¹(P)`.
  refine ⟨Z, hZ, hIZ, hZmem, martingale_of_tendsto_eLpNorm_one
    (X := fun k t ω ↦ (h.elem k).integral W t ω ^ 2 - B k t ω)
    (fun k ↦ by
      simpa only [B, ElementaryIntegrand.integral_eq_simpleGains,
        ElementaryIntegrand.toProcess_eq_simpleHolding,
        ← Finance.integral_sq_simpleHolding_timeMeasure (h.strictMonoOn_dates k).monotoneOn] using
        hW.martingale_sq_simpleGains_sub (h.strictMonoOn_dates k).monotoneOn
          (h.elem k).measurable_positions fun j hj ↦ (h.elem k).memLp_positions j hj)
    (fun t ↦ (hZ.stronglyAdapted t).pow 2 |>.sub
      (hH.isStronglyPredictable.stronglyAdapted_integral_sq_timeMeasure t)) fun t ↦ ?_⟩
  have hsq_lim : Tendsto (fun k ↦ eLpNorm
      (fun ω ↦ (h.elem k).integral W t ω ^ 2 - Z t ω ^ 2) 1 P) atTop (𝓝 0) := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      tendsto_eLpNorm_norm_sq_sub (hZmem t) (h.tendsto_eLpNorm_integral_sub (hZL t))
  have henergy_lim : Tendsto (fun k ↦ eLpNorm
      (fun ω ↦ B k t ω - ∫ s, H s ω ^ 2 ∂timeMeasure t) 1 P) atTop (𝓝 0) := by
    simpa only [B, ElementaryIntegrand.toProcess_eq_simpleHolding, Real.norm_eq_abs, sq_abs] using
      TauCeti.tendsto_eLpNorm_integral_norm_sq_sub (hH.memLp_timeMeasure t) (h.tendsto_holding t)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [zero_add] using hsq_lim.add henergy_lim) (fun _ ↦ zero_le) fun k ↦ ?_
  have hsplit : ((fun ω ↦ (h.elem k).integral W t ω ^ 2 - B k t ω) -
      (fun ω ↦ Z t ω ^ 2 - ∫ s, H s ω ^ 2 ∂timeMeasure t)) =
      (fun ω ↦ (h.elem k).integral W t ω ^ 2 - Z t ω ^ 2) -
        (fun ω ↦ B k t ω - ∫ s, H s ω ^ 2 ∂timeMeasure t) := by ext ω; simp; ring
  rw [hsplit]; exact eLpNorm_sub_le le_rfl

/-- **L² Itô square compensation (quadratic variation bracket).** For a Brownian-integrable
integrand and a strongly adapted Itô integral `I`, the process
`I t ^ 2 - ∫ s, H s ^ 2 ∂timeMeasure t` is a true martingale on the raw filtration.
Path continuity of `W` is not required. -/
theorem IsItoIntegral.martingale_sq_sub (hI : IsItoIntegral ℱ P W H I)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hH : BrownianIntegrable ℱ P H)
    (hI_adapt : StronglyAdapted ℱ I) :
    Martingale (fun t ω ↦ I t ω ^ 2 - ∫ s, H s ω ^ 2 ∂timeMeasure t) ℱ P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨Z, -, hZI, -, hMZ⟩ := exists_martingale_sq_sub_ae_eq hW hH hI
  exact hMZ.congr
    (fun t ↦ (hI_adapt t).pow 2 |>.sub
      (hH.isStronglyPredictable.stronglyAdapted_integral_sq_timeMeasure t))
    fun t ↦ (hZI t).mono fun ω hω ↦ by dsimp only; rw [hω]

end TauCeti.Probability
