/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Integral.Ito.Isometry
public import TauCeti.Probability.BrownianMotion.Integral.Wiener
import Mathlib.Topology.Sequences
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Function.LpSeminorm.SquaredNorm
import TauCeti.MeasureTheory.Integral.Prod.Basic
import TauCeti.Probability.BrownianMotion.Integral.Deterministic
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
horizon `T` with the terminal `L²` integral `hW.l2Integral T`. Extending
`TauCeti.Probability.BrownianMotion.Integral.Ito.Isometry`, this module establishes:

* `TauCeti.Probability.IsItoIntegral.continuous_toLp` and
  `TauCeti.Probability.IsItoIntegral.tendsto_eLpNorm_sub`: `L²(P)` time continuity of the integral
  process.
* `TauCeti.Probability.IsItoIntegral.integral_eq_zero`: zero expectation at every horizon.
* Single-horizon `MemLp` zero expectation (`integral_eq_zero_of_memLp`), increment square
  integrability (`memLp_sub`, `memLp_sub_restrict`), unconditional, event-wise, and conditional
  increment Itô isometries (`integral_sub_sq_of_memLp`, `setIntegral_sub_sq_of_memLp`,
  `condExp_sub_sq_of_memLp`), finite-horizon `L²(P)` continuity (`continuous_toLp_of_memLp`), and
  for deterministic `L²` integrands identification with `wienerIntegral` (`ae_eq_wienerIntegral`)
  and its centered Gaussian law (`hasLaw_gaussianReal`).
* `TauCeti.Probability.IsFilteredPreBrownianReal.tendsto_measure_exists_le_simpleGains_sub_lt`:
  Doob uniform approximation on `[0, T]` by elementary gains.
* `TauCeti.Probability.IsItoIntegral.martingale_sq_sub`,
  `TauCeti.Probability.IsItoIntegral.setIntegral_sub_sq`,
  `TauCeti.Probability.IsItoIntegral.condExp_sub_sq`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.withDensity_sq_predictableMeasure_Ioc_prod`, and
  `eq_withDensity_sq_predictableMeasure_of_Ioc_prod`: square compensation, conditional square
  increments on predictable rectangles, and identification of the integral's finite-horizon
  predictable measure with `(ℱ.predictableMeasure P T).withDensity (fun p ↦ ‖H p.1 p.2‖ₑ ^ 2)`.

Except where path continuity of `W` is required for Doob uniform approximation, none of these
results assume path continuity of `W` or usual conditions on `ℱ`.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §3.2.B–C.
* D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, third edition,
  Springer, 1999, Chapter IV, §2.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open Finset hiding Iic mem_Iic
open scoped ENNReal NNReal InnerProductSpace Topology

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} {W H K I J : ℝ≥0 → Ω → ℝ}

/-! ### `L²(P)` continuity and zero expectation -/

namespace IsItoIntegral

/-- **`L²(P)` time continuity**: the `L²(P)` class `t ↦ (hI.memLp hW hH t).toLp (I t)` of a
continuous Itô integral of a `BrownianIntegrable` integrand varies continuously in `t`, without
assuming path continuity of `W`. -/
theorem continuous_toLp (hW : IsFilteredPreBrownianReal ℱ W P)
    (hH : BrownianIntegrable ℱ P H) (hI : IsItoIntegral ℱ P W H I) :
    Continuous fun t : ℝ≥0 ↦ (hI.memLp hW hH t).toLp (I t) := by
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
  · rw [hI.eLpNorm_sub_eq hW hH hle, uIoc_of_le hle]
    exact eLpNorm_mono_measure _ (Measure.prod_mono (timeMeasure_mono ht.le) le_rfl)
  · rw [← eLpNorm_neg, neg_sub, hI.eLpNorm_sub_eq hW hH hle, uIoc_of_ge hle]
    exact eLpNorm_mono_measure _ (Measure.prod_mono (timeMeasure_mono le_self_add) le_rfl)

/-- Against a filtered pre-Brownian motion, every Itô integral of a deterministic `L²` integrand
`u` agrees almost surely at horizon `t` with `hW.toIsPreBrownianReal.wienerIntegral`. -/
theorem ae_eq_wienerIntegral (hW : IsFilteredPreBrownianReal ℱ W P) {u : ℝ≥0 → ℝ}
    (hI : IsItoIntegral ℱ P W (fun s _ ↦ u s) I) {t : ℝ≥0}
    (hu : MemLp u 2 (timeMeasure t)) :
    I t =ᵐ[P] hW.toIsPreBrownianReal.wienerIntegral t (hu.toLp u) := by
  let := (hW.hasLaw_eval 0).isProbabilityMeasure
  have h := hI.ae_eq_l2Integral_of_memLp hW (hu.comp_measurePreserving measurePreserving_fst)
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  rwa [← hW.l2Integral_compMeasurePreserving_fst t (hu.toLp u),
    Lp.toLp_compMeasurePreserving hu (ℱ.measurePreserving_fst_predictableMeasure P t)]

/-- Against a filtered pre-Brownian motion, every Itô integral of a deterministic `L²` integrand
`u` is centered Gaussian at horizon `t` with variance `∫ s, u s ^ 2 ∂Probability.timeMeasure t`. -/
theorem hasLaw_gaussianReal (hW : IsFilteredPreBrownianReal ℱ W P) {u : ℝ≥0 → ℝ}
    (hI : IsItoIntegral ℱ P W (fun s _ ↦ u s) I) {t : ℝ≥0}
    (hu : MemLp u 2 (timeMeasure t)) :
    HasLaw (I t) (gaussianReal 0 (Real.toNNReal (∫ s, u s ^ 2 ∂timeMeasure t))) P := by
  have hvar : ‖hu.toLp u‖₊ ^ 2 = Real.toNNReal (∫ s, u s ^ 2 ∂timeMeasure t) :=
    NNReal.eq <| by
      simpa only [NNReal.coe_pow, coe_nnNorm, Real.norm_eq_abs, sq_abs, hu.norm_toLp_sq] using
        (Real.coe_toNNReal _ (integral_nonneg fun _ ↦ sq_nonneg _)).symm
  exact hvar ▸ (hW.toIsPreBrownianReal.hasLaw_wienerIntegral t (hu.toLp u)).congr
    (hI.ae_eq_wienerIntegral hW hu)

/-- Every Itô integral against `W` with finite expected square energy on `(0, t]` has zero mean. -/
theorem integral_eq_zero_of_memLp (hW : IsFilteredPreBrownianReal ℱ W P)
    (hI : IsItoIntegral ℱ P W H I) {t : ℝ≥0}
    (hH : MemLp (Function.uncurry H) 2 ((timeMeasure t).prod P)) : ∫ ω, I t ω ∂P = 0 :=
  (integral_congr_ae (hI.ae_eq_l2Integral_of_memLp hW hH)).trans (hW.integral_l2Integral t _)

/-- Every continuous Itô integral of a `BrownianIntegrable` integrand has expectation zero at every
horizon, without assuming path continuity of `W` or adaptation of `I`. -/
theorem integral_eq_zero (hW : IsFilteredPreBrownianReal ℱ W P)
    (hH : BrownianIntegrable ℱ P H) (hI : IsItoIntegral ℱ P W H I) (T : ℝ≥0) :
    ∫ ω, I T ω ∂P = 0 :=
  hI.integral_eq_zero_of_memLp hW (hH.memLp_timeMeasure T)

private theorem isItoIntegral_ite_lt_indicator_memLp (hW : IsFilteredPreBrownianReal ℱ W P)
    (hI : IsItoIntegral ℱ P W H I) {s t : ℝ≥0} {A : Set Ω} (hA : MeasurableSet[ℱ s] A)
    (hH : MemLp (Function.uncurry H) 2 (((timeMeasure t).prod P).restrict (Ioc s t ×ˢ A))) :
    IsItoIntegral ℱ P W (fun u ω ↦ if s < u then A.indicator (fun _ ↦ 1) ω * H u ω else 0)
        (fun u ω ↦ A.indicator (fun _ ↦ 1) ω * (I u ω - I (min s u) ω)) ∧
      MemLp (Function.uncurry (fun u ω ↦
        if s < u then A.indicator (fun _ ↦ 1) ω * H u ω else 0)) 2 ((timeMeasure t).prod P) := by
  have hξ : StronglyMeasurable[ℱ s] (A.indicator fun _ ↦ (1 : ℝ)) :=
    stronglyMeasurable_const.indicator hA
  refine ⟨hI.ite_lt_mul hW s hξ, ((memLp_indicator_iff_restrict
      (measurableSet_Ioc.prod (ℱ.le s A hA)).nullMeasurableSet).2 hH).ae_eq ?_⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae (ae_mem_Ioc_timeMeasure t)]
    with p hp
  by_cases hs : s < p.1 <;> by_cases hpA : p.2 ∈ A <;> simp [Function.uncurry, hs, hp.2, hpA]

/-- For `s ≤ t` and an event `A ∈ ℱ s`, if `H` has finite expected square energy on `(s, t] × A`,
then the increment `I t - I s` is square integrable on `A`. -/
theorem memLp_sub_restrict (hW : IsFilteredPreBrownianReal ℱ W P)
    (hI : IsItoIntegral ℱ P W H I) {s t : ℝ≥0} (hst : s ≤ t)
    {A : Set Ω} (hA : MeasurableSet[ℱ s] A)
    (hH : MemLp (Function.uncurry H) 2 (((timeMeasure t).prod P).restrict (Ioc s t ×ˢ A))) :
    MemLp (I t - I s) 2 (P.restrict A) := by
  obtain ⟨hcut, hH_mem⟩ := isItoIntegral_ite_lt_indicator_memLp hW hI hA hH
  refine (memLp_indicator_iff_restrict (ℱ.le s A hA).nullMeasurableSet).1 ?_
  convert hcut.memLp_of_memLp hW hH_mem using 1
  ext ω
  by_cases hω : ω ∈ A <;> simp [hω, min_eq_left hst]

/-- For `s ≤ t`, if `H` has finite expected square energy on `(s, t]`, then the increment
`I t - I s` is square integrable. -/
theorem memLp_sub (hW : IsFilteredPreBrownianReal ℱ W P)
    (hI : IsItoIntegral ℱ P W H I) {s t : ℝ≥0} (hst : s ≤ t)
    (hH : MemLp (Function.uncurry H) 2 (((timeMeasure t).prod P).restrict (Ioc s t ×ˢ Set.univ))) :
    MemLp (I t - I s) 2 P := by
  simpa only [Measure.restrict_univ] using
    hI.memLp_sub_restrict hW hst (MeasurableSet.univ : MeasurableSet[ℱ s] Set.univ) hH

/-- **Event-wise Itô increment `L²` isometry.** For `s ≤ t` and an event `A ∈ ℱ s`, if `H` has
finite expected square energy on `(s, t] × A`, then the squared increment integrated over `A` equals
the expected square energy of `H` over `(s, t] × A`. -/
theorem setIntegral_sub_sq_of_memLp (hW : IsFilteredPreBrownianReal ℱ W P)
    (hI : IsItoIntegral ℱ P W H I) {s t : ℝ≥0} (hst : s ≤ t)
    {A : Set Ω} (hA : MeasurableSet[ℱ s] A)
    (hH : MemLp (Function.uncurry H) 2 (((timeMeasure t).prod P).restrict (Ioc s t ×ˢ A))) :
    ∫ ω in A, (I t ω - I s ω) ^ 2 ∂P =
      ∫ p in Ioc s t ×ˢ A, H p.1 p.2 ^ 2 ∂(timeMeasure t).prod P := by
  obtain ⟨hcut, hH_mem⟩ := isItoIntegral_ite_lt_indicator_memLp hW hI hA hH
  have hsq := hcut.integral_sq_of_memLp hW hH_mem
  simp only [min_eq_left hst] at hsq
  have hAm : MeasurableSet A := ℱ.le s A hA
  have hlhs : ∫ ω, (A.indicator (fun _ ↦ (1 : ℝ)) ω * (I t ω - I s ω)) ^ 2 ∂P =
      ∫ ω in A, (I t ω - I s ω) ^ 2 ∂P := by
    rw [← integral_indicator hAm]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    by_cases hω : ω ∈ A <;> simp [hω]
  rw [hlhs] at hsq
  rw [hsq, ← integral_indicator (measurableSet_Ioc.prod hAm)]
  refine integral_congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae (ae_mem_Ioc_timeMeasure t)]
    with p hp
  by_cases hs : s < p.1 <;> by_cases hpA : p.2 ∈ A <;> simp [hs, hp.2, hpA]

/-- **Itô's increment `L²` isometry.** For `s ≤ t`, the expected squared increment
`E[(I_t - I_s)²]` equals the expected square energy of `H` over `(s, t] × Ω`. -/
theorem integral_sub_sq_of_memLp (hW : IsFilteredPreBrownianReal ℱ W P)
    (hI : IsItoIntegral ℱ P W H I) {s t : ℝ≥0} (hst : s ≤ t)
    (hH : MemLp (Function.uncurry H) 2 (((timeMeasure t).prod P).restrict (Ioc s t ×ˢ Set.univ))) :
    ∫ ω, (I t ω - I s ω) ^ 2 ∂P =
      ∫ p in Ioc s t ×ˢ Set.univ, H p.1 p.2 ^ 2 ∂(timeMeasure t).prod P := by
  simpa only [setIntegral_univ] using
    hI.setIntegral_sub_sq_of_memLp hW hst (MeasurableSet.univ : MeasurableSet[ℱ s] Set.univ) hH

/-- **`(s, t]`-increment Bochner-integral Itô isometry**: for `s ≤ t`,
`E[(I t - I s)²] = E[∫_{(s, t]} H²]`, without assuming path continuity of `W`. -/
theorem integral_sub_sq (hW : IsFilteredPreBrownianReal ℱ W P)
    (hH : BrownianIntegrable ℱ P H) (hI : IsItoIntegral ℱ P W H I) {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ ω, (I t ω - I s ω) ^ 2 ∂P =
      ∫ p, (Ioc s t).indicator (H · p.2) p.1 ^ 2 ∂(timeMeasure t).prod P := by
  rw [hI.integral_sub_sq_of_memLp hW hst
    ((hH.memLp_timeMeasure t).mono_measure Measure.restrict_le_self),
    ← integral_indicator (measurableSet_Ioc.prod MeasurableSet.univ)]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  by_cases hp : p.1 ∈ Ioc s t <;> simp [hp]

/-- **Conditional Itô increment `L²` isometry.** For `s ≤ t`, if `H` has finite expected square
energy on `(s, t]`, then the conditional second moment of `I t - I s` given `ℱ s` equals the
conditional expectation of the pathwise square energy of `H` over `(s, t]` given `ℱ s`. -/
theorem condExp_sub_sq_of_memLp (hW : IsFilteredPreBrownianReal ℱ W P)
    (hI : IsItoIntegral ℱ P W H I) {s t : ℝ≥0} (hst : s ≤ t)
    (hH : MemLp (Function.uncurry H) 2 (((timeMeasure t).prod P).restrict (Ioc s t ×ˢ Set.univ))) :
    P[fun ω ↦ (I t ω - I s ω) ^ 2 | ℱ s] =ᵐ[P]
      P[fun ω ↦ ∫ u in Ioc s t, H u ω ^ 2 ∂timeMeasure t | ℱ s] := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hsq_mem : Integrable (fun p : ℝ≥0 × Ω ↦ H p.1 p.2 ^ 2)
      (((timeMeasure t).restrict (Ioc s t)).prod P) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    simpa only [Function.uncurry_def, Real.norm_eq_abs, sq_abs] using hH.integrable_sq
  have henergy : Integrable (fun ω ↦ ∫ u in Ioc s t, H u ω ^ 2 ∂timeMeasure t) P :=
    hsq_mem.integral_prod_right
  have hsub_sq : Integrable (fun ω ↦ (I t ω - I s ω) ^ 2) P :=
    (hI.memLp_sub hW hst hH).integrable_sq
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) hsub_sq
    (fun _ _ _ ↦ integrable_condExp.integrableOn) (fun A hA _ ↦ ?_)
    stronglyMeasurable_condExp.aestronglyMeasurable).symm
  rw [setIntegral_condExp (ℱ.le s) henergy hA,
    hI.setIntegral_sub_sq_of_memLp hW hst hA
      (hH.mono_measure (Measure.restrict_mono (Set.prod_mono_right (Set.subset_univ _)) le_rfl)),
    ← Measure.prod_restrict (Ioc s t) A,
    (integral_prod_symm (fun p : ℝ≥0 × Ω ↦ H p.1 p.2 ^ 2)
      (hsq_mem.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self))).symm]

/-- Expected squared increment of an Itô integral between two times `u, t ≤ T` equals the
integral of `H²` over the time slab `(min u t, max u t] × Ω`. -/
private theorem integral_sub_sq_eq_integral_indicator_Ioc
    (hW : IsFilteredPreBrownianReal ℱ W P) (hI : IsItoIntegral ℱ P W H I)
    {T u t : ℝ≥0} (hu : u ≤ T) (ht : t ≤ T)
    (hH : MemLp (Function.uncurry H) 2 ((timeMeasure T).prod P)) :
    ∫ ω, (I u ω - I t ω) ^ 2 ∂P =
      ∫ p, (Ioc (min u t) (max u t) ×ˢ Set.univ).indicator
        (fun p ↦ H p.1 p.2 ^ 2) p ∂(timeMeasure T).prod P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hmax_le : max u t ≤ T := max_le hu ht
  have hH_max : MemLp (Function.uncurry H) 2
      (((timeMeasure (max u t)).prod P).restrict (Ioc (min u t) (max u t) ×ˢ Set.univ)) :=
    (hH.mono_measure (Measure.prod_mono (timeMeasure_mono hmax_le) le_rfl)).restrict _
  have hinc := hI.integral_sub_sq_of_memLp hW (min_le_max : min u t ≤ max u t) hH_max
  have heq_lhs : ∫ ω, (I u ω - I t ω) ^ 2 ∂P =
      ∫ ω, (I (max u t) ω - I (min u t) ω) ^ 2 ∂P :=
    integral_congr_ae (Eventually.of_forall fun ω ↦ by
      dsimp only
      rcases le_total u t with hle | hle
      · rw [max_eq_right hle, min_eq_left hle, sub_sq_comm]
      · rw [max_eq_left hle, min_eq_right hle])
  have hprod_res : (timeMeasure (max u t)).prod P =
      ((timeMeasure T).prod P).restrict (Ioc 0 (max u t) ×ˢ Set.univ) := by
    rw [← timeMeasure_restrict_of_le hmax_le, Measure.restrict_prod_eq_prod_univ]
  have hinter : (Ioc (min u t) (max u t) ×ˢ (Set.univ : Set Ω)) ∩
      (Ioc 0 (max u t) ×ˢ Set.univ) = Ioc (min u t) (max u t) ×ˢ Set.univ := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioc, Set.mem_univ, and_true,
      and_iff_left_iff_imp]
    exact fun h ↦ ⟨bot_le.trans_lt h.1, h.2⟩
  rw [heq_lhs, hinc, hprod_res,
    Measure.restrict_restrict (measurableSet_Ioc.prod MeasurableSet.univ), hinter,
    ← integral_indicator (measurableSet_Ioc.prod MeasurableSet.univ)]

/-- **Finite-horizon `L²(P)` continuity of the Itô integral.** When `H` has finite expected square
energy on `(0, T]`, the map taking `t ∈ [0, T]` to the `L²(P)` class of `I t` is continuous. -/
theorem continuous_toLp_of_memLp (hW : IsFilteredPreBrownianReal ℱ W P)
    (hI : IsItoIntegral ℱ P W H I) {T : ℝ≥0}
    (hH : MemLp (Function.uncurry H) 2 ((timeMeasure T).prod P)) :
    letI := (hW.hasLaw_eval 0).isProbabilityMeasure
    Continuous (fun t : Iic T ↦
      (hI.memLp_of_memLp hW (hH.mono_measure
        (Measure.prod_mono (timeMeasure_mono t.property) le_rfl))).toLp (I t)) := by
  let := (hW.hasLaw_eval 0).isProbabilityMeasure
  let mem (t : Iic T) : MemLp (I t) 2 P :=
    hI.memLp_of_memLp hW (hH.mono_measure (Measure.prod_mono (timeMeasure_mono t.property) le_rfl))
  rw [continuous_iff_seqContinuous]
  intro u t hu
  rw [tendsto_iff_edist_tendsto_0]
  have hmem_sq : Integrable (fun p : ℝ≥0 × Ω ↦ H p.1 p.2 ^ 2) ((timeMeasure T).prod P) := by
    simpa only [Function.uncurry_def, Real.norm_eq_abs, sq_abs] using hH.integrable_sq
  have hlim_int : Tendsto (fun n ↦ ∫ ω, (I (u n) ω - I t ω) ^ 2 ∂P) atTop (𝓝 0) := by
    simp_rw [fun n ↦ hI.integral_sub_sq_eq_integral_indicator_Ioc hW
      (u n).property t.property hH]
    exact TauCeti.tendsto_integral_indicator_Ioc_prod_univ hmem_sq
      (continuous_subtypeVal.continuousAt.tendsto.comp hu) (measure_singleton _)
  have hlim_edist : Tendsto (fun n ↦ ENNReal.ofReal √(∫ ω, (I (u n) ω - I t ω) ^ 2 ∂P))
      atTop (𝓝 0) := by
    have hcont : Tendsto (fun x ↦ ENNReal.ofReal √x) (𝓝 0) (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero, ENNReal.ofReal_zero] using
        ((ENNReal.continuous_ofReal.comp Real.continuous_sqrt).continuousAt (x := 0)).tendsto
    exact hcont.comp hlim_int
  refine hlim_edist.congr fun n ↦ ?_
  simp only [Function.comp_apply, Lp.edist_toLp_toLp]
  have hdiff_mem : MemLp (I (u n) - I t) 2 P := (mem (u n)).sub (mem t)
  simpa only [Pi.sub_apply, Real.norm_eq_abs, sq_abs] using
    (hdiff_mem.eLpNorm_two_eq_ofReal_sqrt_integral).symm

end IsItoIntegral

/-- **L² time continuity of the Itô integral.** Against a pre-Brownian motion, every Itô integral
of a Brownian-integrable integrand is continuous in `L²(P)` as a function of time. -/
theorem IsItoIntegral.tendsto_eLpNorm_sub (hI : IsItoIntegral ℱ P W H I)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hH : BrownianIntegrable ℱ P H) (t : ℝ≥0) :
    Tendsto (fun s ↦ eLpNorm (I s - I t) 2 P) (𝓝 t) (𝓝 0) :=
  (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun s ↦ hI.memLp hW hH s) _ (hI.memLp hW hH t)).mp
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
  have hL2 : Tendsto (fun k ↦ eLpNorm (Finance.simpleGains (τ k) (n k) (a k) W T - J T) 2 P)
      atTop (𝓝 0) := by
    refine hlim.congr fun k ↦ ?_
    simpa only [Function.uncurry_def, Pi.sub_def] using
      (hJI.eLpNorm_simpleGains_sub_eq hW hH (hτ k) (ha k) (ha₂ k) T).symm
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
    (hZL t).trans (hI.ae_eq_l2Integral hW hH t).symm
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

/-- **Set-integral square increment on predictable rectangles.** For any Itô integral `I` of a
Brownian-integrable integrand `H`, the second moment of `I t - I s` over an `ℱ s`-measurable
event `A` equals the integral of the elapsed square energy `∫_(s, t] H_r² dr` over `A`. Neither
strong adaptedness of `I` nor path continuity of `W` is required. -/
theorem IsItoIntegral.setIntegral_sub_sq (hI : IsItoIntegral ℱ P W H I)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hH : BrownianIntegrable ℱ P H)
    {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    ∫ ω in A, (I t ω - I s ω) ^ 2 ∂P =
      ∫ ω in A, ((∫ r, H r ω ^ 2 ∂timeMeasure t) - ∫ r, H r ω ^ 2 ∂timeMeasure s) ∂P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨Z, hZ, hZI, hZmem, hMZ⟩ := exists_martingale_sq_sub_ae_eq hW hH hI
  have hI_Z : ∫ ω in A, (I t ω - I s ω) ^ 2 ∂P = ∫ ω in A, (Z t ω - Z s ω) ^ 2 ∂P :=
    setIntegral_congr_ae (ℱ.le s A hA) <|
      (hZI t).mp <| (hZI s).mono fun ω hωs hωt _ ↦ by rw [hωt, hωs]
  have hMeq := hMZ.setIntegral_eq hst hA
  have hZt2 : IntegrableOn (fun ω ↦ Z t ω ^ 2) A P := (hZmem t).integrable_sq.integrableOn
  have hZs2 : IntegrableOn (fun ω ↦ Z s ω ^ 2) A P := (hZmem s).integrable_sq.integrableOn
  have hAt : IntegrableOn (fun ω ↦ ∫ r, H r ω ^ 2 ∂timeMeasure t) A P :=
    ((hH.memLp_timeMeasure t).integrable_sq).integral_prod_right.integrableOn
  have hAs : IntegrableOn (fun ω ↦ ∫ r, H r ω ^ 2 ∂timeMeasure s) A P :=
    ((hH.memLp_timeMeasure s).integrable_sq).integral_prod_right.integrableOn
  rw [hI_Z, hZ.setIntegral_sub_sq hst (hZmem t) hA, integral_sub hZt2 hZs2, integral_sub hAt hAs]
  rw [integral_sub hZt2 hAt, integral_sub hZs2 hAs] at hMeq
  linarith

/-- **Conditional square-increment identity.** For any Itô integral `I` of a Brownian-integrable
integrand `H`, `E[(I t - I s)² | ℱ s] = E[∫_(s, t] H_r² dr | ℱ s]` almost surely for `s ≤ t`. -/
theorem IsItoIntegral.condExp_sub_sq (hI : IsItoIntegral ℱ P W H I)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hH : BrownianIntegrable ℱ P H)
    {s t : ℝ≥0} (hst : s ≤ t) :
    P[fun ω ↦ (I t ω - I s ω) ^ 2 | ℱ s] =ᵐ[P]
      P[fun ω ↦ (∫ r, H r ω ^ 2 ∂timeMeasure t) - ∫ r, H r ω ^ 2 ∂timeMeasure s | ℱ s] := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hA_int (u : ℝ≥0) : Integrable (fun ω ↦ ∫ r, H r ω ^ 2 ∂timeMeasure u) P :=
    ((hH.memLp_timeMeasure u).integrable_sq).integral_prod_right
  have hdiff_int :
      Integrable (fun ω ↦ (∫ r, H r ω ^ 2 ∂timeMeasure t) - ∫ r, H r ω ^ 2 ∂timeMeasure s) P :=
    (hA_int t).sub (hA_int s)
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s)
    ((hI.memLp hW hH t).sub (hI.memLp hW hH s)).integrable_sq
    (fun _ _ _ ↦ integrable_condExp.integrableOn)
    (fun A hA _ ↦ ?_)
    stronglyMeasurable_condExp.aestronglyMeasurable).symm
  rw [setIntegral_condExp (ℱ.le s) hdiff_int hA]
  exact (hI.setIntegral_sub_sq hW hH hst hA).symm

/-- **Finite-horizon predictable measure on predictable rectangles.** For any Itô integral `I`
of a Brownian-integrable integrand `H` and any `T : ℝ≥0`, the squared-integrand measure
`(ℱ.predictableMeasure P T).withDensity (fun p ↦ ‖H p.1 p.2‖ₑ ^ 2)` assigns to every
predictable rectangle `Ioc s t ×ˢ A` (`s ≤ t`, `A ∈ ℱ s`) the value
`ENNReal.ofReal (∫ ω in A, (I (min t T) ω - I (min s T) ω) ^ 2 ∂P)`. -/
theorem IsFilteredPreBrownianReal.withDensity_sq_predictableMeasure_Ioc_prod
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hH : BrownianIntegrable ℱ P H) (hI : IsItoIntegral ℱ P W H I)
    (T : ℝ≥0) {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    letI : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    ((ℱ.predictableMeasure P T).withDensity fun p ↦ ‖H p.1 p.2‖ₑ ^ 2) (Ioc s t ×ˢ A) =
      ENNReal.ofReal (∫ ω in A, (I (min t T) ω - I (min s T) ω) ^ 2 ∂P) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  set ν : Measure (ℝ≥0 × Ω) := (ℱ.predictableMeasure P T).withDensity fun p ↦ ‖H p.1 p.2‖ₑ ^ 2
  have hν_ae : ∀ᵐ p ∂ν, p ∈ Ioc 0 T ×ˢ (univ : Set Ω) :=
    withDensity_absolutelyContinuous _ _ (ℱ.ae_mem_Ioc_prod_predictableMeasure P T)
  rw [← Measure.measure_inter_eq_of_ae hν_ae, Set.prod_inter_prod, univ_inter, Set.Ioc_inter_Ioc,
    max_eq_right zero_le, min_comm T t]
  rcases le_or_gt s T with hsT | hTs
  · let t' := min t T
    have hst' : s ≤ t' := le_min hst hsT
    have ht'T : t' ≤ T := min_le_right t T
    have hIeq : ∫ ω in A, (I t' ω - I s ω) ^ 2 ∂P =
        ∫ p in Ioc s t' ×ˢ A, H p.1 p.2 ^ 2 ∂ℱ.predictableMeasure P T :=
      (hI.setIntegral_sub_sq hW hH hst' hA).trans
        (hH.setIntegral_sq_timeMeasure_sub hst' ht'T hA)
    have hpred_int : Integrable (fun p : ℝ≥0 × Ω ↦ H p.1 p.2 ^ 2)
        ((ℱ.predictableMeasure P T).restrict (Ioc s t' ×ˢ A)) :=
      (hH.memLp_predictableMeasure T).integrable_sq.integrableOn
    rw [min_eq_left hsT, hIeq, withDensity_apply _ (measurableSet_predictable_Ioc_prod s t' hA)]
    simpa only [Real.norm_eq_abs, abs_sq, eNorm_pow] using
      (ofReal_integral_norm_eq_lintegral_eNorm hpred_int).symm
  · simp only [min_eq_right hTs.le, min_eq_right (hTs.le.trans hst),
      Ioc_eq_empty_of_le hTs.le, empty_prod, measure_empty, sub_self,
      zero_pow (by norm_num : 2 ≠ 0), integral_zero, ENNReal.ofReal_zero]

/-- **Uniqueness of the finite-horizon predictable measure.** Any measure on `ℱ.predictable`
vanishing on `{0} ×ˢ univ` whose value on every predictable rectangle `Ioc s t ×ˢ A` (`s ≤ t`,
`A ∈ ℱ s`) equals `ENNReal.ofReal (∫ ω in A, (I (min t T) ω - I (min s T) ω) ^ 2 ∂P)`
coincides with `(ℱ.predictableMeasure P T).withDensity (fun p ↦ ‖H p.1 p.2‖ₑ ^ 2)`. -/
theorem IsFilteredPreBrownianReal.eq_withDensity_sq_predictableMeasure_of_Ioc_prod
    (hW : IsFilteredPreBrownianReal ℱ W P) (hH : BrownianIntegrable ℱ P H)
    (hI : IsItoIntegral ℱ P W H I) (T : ℝ≥0)
    (μ : @Measure (ℝ≥0 × Ω) ℱ.predictable)
    (hzero : μ ({0} ×ˢ (univ : Set Ω)) = 0)
    (hrect : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → ∀ ⦃A : Set Ω⦄, MeasurableSet[ℱ s] A →
      μ (Ioc s t ×ˢ A) = ENNReal.ofReal (∫ ω in A, (I (min t T) ω - I (min s T) ω) ^ 2 ∂P)) :
    μ = (ℱ.predictableMeasure P T).withDensity fun p ↦ ‖H p.1 p.2‖ₑ ^ 2 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  let ν : Measure (ℝ≥0 × Ω) := (ℱ.predictableMeasure P T).withDensity fun p ↦ ‖H p.1 p.2‖ₑ ^ 2
  have hν_fin : ν univ < ∞ := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hlt := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      ENNReal.ofNat_ne_top (hH.memLp_predictableMeasure T).eLpNorm_lt_top
    simpa only [Function.uncurry_def, ENNReal.toReal_ofNat, ENNReal.rpow_two] using hlt
  obtain ⟨v, hv, hcover⟩ := ℱ.isCountablySpanning_elementarySets
  refine (Measure.ext_of_generateFrom_of_iUnion ℱ.elementarySets v
    ℱ.predictable_eq_generateFrom_elementarySets ℱ.isPiSystem_elementarySets
    hcover hv (fun n ↦ (measure_mono (subset_univ _)).trans_lt hν_fin |>.ne) fun u hu ↦ ?_).symm
  rcases (ℱ.mem_elementarySets_iff.mp hu) with ⟨A, hA, rfl⟩ | ⟨s, t, A, hA, rfl⟩
  · have hμ0 : μ ({(⊥ : ℝ≥0)} ×ˢ A) = 0 :=
      measure_mono_null (prod_mono_right (subset_univ A))
        (by simpa only [NNReal.bot_eq_zero] using hzero)
    have hν0 : ν ({(⊥ : ℝ≥0)} ×ˢ A) = 0 := by
      have h0 : ℱ.predictableMeasure P T ({(⊥ : ℝ≥0)} ×ˢ A) = 0 := by
        simpa only [NNReal.bot_eq_zero] using ℱ.predictableMeasure_singleton_zero_prod P T hA
      exact withDensity_absolutelyContinuous _ _ h0
    exact hν0.trans hμ0.symm
  · rcases le_or_gt s t with hst | hts
    · exact (hW.withDensity_sq_predictableMeasure_Ioc_prod hH hI T hst hA).trans
        (hrect hst hA).symm
    · simp only [Ioc_eq_empty_of_le hts.le, empty_prod, measure_empty]

end TauCeti.Probability
