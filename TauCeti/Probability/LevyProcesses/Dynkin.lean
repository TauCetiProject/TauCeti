/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.NNReal
public import TauCeti.Probability.LevyProcesses.Generator
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Function.DeLaValleePoussin
import TauCeti.MeasureTheory.Integral.IntervalIntegral.NNReal
import TauCeti.Probability.LevyProcesses.Martingale
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Process.Filtration.Progressive
import TauCeti.Probability.Process.TimeIntegral

/-!
# Dynkin's martingales of a Lévy process

Let `X` be a Lévy process in law, progressively measurable for a filtration `ℱ` such that every
increment `X t - X s`, `s ≤ t`, is independent of `ℱ s`. If `f` and `g` are bounded continuous
functions with values in a normed space and `t⁻¹ (E f (x + X t) - f x) → g x` as `t ↓ 0`, for every
`x`, with difference quotients bounded uniformly in `x` and in small `t`, then
`f (X t) - ∫_0^t g (X s) ds` is an `ℱ`-martingale
(`TauCeti.IsLevyProcessInLaw.martingale_comp_sub_setIntegral`). If the law of `X 1` has triplet `T`,
this applies to every Schwartz function `f` with values in a Banach space, with
`g = levyGenerator T f`
(`TauCeti.IsLevyProcessInLaw.martingale_schwartzMap_comp_sub_setIntegral_levyGenerator`).

For the natural filtration the independence is
`ProbabilityTheory.HasIndepIncrements.indep_comap_sub_natural`, and a process adapted to `ℱ` with
right-continuous paths is progressively measurable. Other functions `f` can be reached by uniform
limits of pairs `(f, g)`, by `MeasureTheory.isClosed_setOf_martingale_comp_sub_setIntegral`.

## Proof

Let `A` be an event of `ℱ s`. By the Markov property at time `r ≥ s`, the function
`r ↦ E[f (X r); A]` has right derivative `E[g (X r); A]`. Both are continuous in `r`, since `X` is
continuous in probability, so the fundamental theorem of calculus and Fubini's theorem give
`E[f (X t) - f (X s); A] = E[∫_s^t g (X r) dr; A]`.

## References

* S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley, 1986,
  Chapter 4, Proposition 1.7, for the martingales of a general Markov process.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction NNReal SchwartzMap Topology

namespace TauCeti.IsLevyProcessInLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
  {ℱ : Filtration ℝ≥0 mΩ} {T : LevyTriplet} {E : Type*} [NormedAddCommGroup E]

/-- A bounded continuous function of the value of `X` at a fixed time is integrable. -/
private theorem integrable_comp (hX : IsLevyProcessInLaw X P) (f : ℝ →ᵇ E) (t : ℝ≥0) :
    Integrable (fun ω ↦ f (X t ω)) P := by
  have := hX.isProbabilityMeasure
  exact (f.integrable _).comp_aemeasurable (hX.aemeasurable t)

variable [NormedSpace ℝ E]

/-- As `X` is continuous in probability, `t ↦ E[f (X t); A]` is continuous for bounded continuous
`f`. -/
private theorem continuous_setIntegral_comp (hX : IsLevyProcessInLaw X P) (f : ℝ →ᵇ E)
    (A : Set Ω) : Continuous fun t ↦ ∫ ω in A, f (X t ω) ∂P := by
  have := hX.isProbabilityMeasure
  refine continuous_iff_continuousAt.2 fun t ↦ ?_
  have hm (s : ℝ≥0) : AEStronglyMeasurable (fun ω ↦ f (X s ω)) (P.restrict A) :=
    (hX.integrable_comp f s).1.restrict
  refine tendsto_integral_of_integral_norm_sq_le (B := ‖f‖ ^ 2 * (P.restrict A).real univ)
    (.of_forall fun s ↦ .of_bound (hm s) ‖f‖ (ae_of_all _ fun _ ↦ f.norm_coe_le_norm _))
    (.of_forall fun s ↦ ?_) (((hX.tendstoInMeasure t).mono_ac
      Measure.restrict_le_self.absolutelyContinuous).continuous_comp f.continuous (.of_forall hm))
  refine (Real.le_norm_self _).trans (norm_integral_le_of_norm_le_const (ae_of_all _ fun ω ↦ ?_))
  rw [norm_pow, norm_norm]
  gcongr
  exact f.norm_coe_le_norm _

/-- If `E` is not complete, all expectations are `0` by convention, so the difference quotients
`t⁻¹ (E f (x + X t) - f x)` can only converge if `f = 0`, and then to `0`. -/
private theorem eq_zero_of_not_completeSpace (hE : ¬CompleteSpace E) {f g : ℝ →ᵇ E}
    (hfg : ∀ x, Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)⁻¹ • (∫ ω, f (x + X t ω) ∂P - f x)) (𝓝[>] 0)
      (𝓝 (g x))) : f = 0 ∧ g = 0 := by
  simp only [integral_of_not_completeSpace hE, zero_sub] at hfg
  have hf : f = 0 := by
    ext x
    have ht : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)) (𝓝[>] 0) (𝓝 0) :=
      (NNReal.continuous_coe.tendsto' 0 0 NNReal.coe_zero).mono_left nhdsWithin_le_nhds
    have h : Tendsto (fun _ : ℝ≥0 ↦ -f x) (𝓝[>] 0) (𝓝 0) := by
      refine (by simpa using ht.smul (hfg x) :
        Tendsto (fun t : ℝ≥0 ↦ (t : ℝ) • (t : ℝ)⁻¹ • -f x) (𝓝[>] 0) (𝓝 0)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact smul_inv_smul₀ (NNReal.coe_ne_zero.2 (mem_Ioi.1 ht).ne') _
    simpa using tendsto_nhds_unique tendsto_const_nhds h
  refine ⟨hf, ?_⟩
  ext x
  exact tendsto_nhds_unique (hfg x) (by simp [hf])

/-- For an event `A` of `ℱ r`, the right derivative at `u = r` of `u ↦ E[f (X u); A]` is
`E[g (X r); A]`, by the Markov property at time `r`. -/
private theorem hasDerivWithinAt_setIntegral (hX : IsLevyProcessInLaw X P)
    (hℱ : StronglyAdapted ℱ X)
    (hindep : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → Indep (.comap (X t - X s) inferInstance) (ℱ s) P)
    {f g : ℝ →ᵇ E}
    (hfg : ∀ x, Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)⁻¹ • (∫ ω, f (x + X t ω) ∂P - f x)) (𝓝[>] 0)
      (𝓝 (g x)))
    {C : ℝ} (hC : ∀ᶠ t : ℝ≥0 in 𝓝[>] 0, ∀ x, ‖(t : ℝ)⁻¹ • (∫ ω, f (x + X t ω) ∂P - f x)‖ ≤ C)
    {r : ℝ≥0} {A : Set Ω} (hA : MeasurableSet[ℱ r] A) :
    HasDerivWithinAt (fun u : ℝ ↦ ∫ ω in A, f (X u.toNNReal ω) ∂P) (∫ ω in A, g (X r ω) ∂P)
      (Ioi (r : ℝ)) r := by
  by_cases hE : CompleteSpace E
  swap
  · obtain ⟨rfl, rfl⟩ := eq_zero_of_not_completeSpace hE hfg
    simpa using hasDerivWithinAt_const (r : ℝ) (Ioi (r : ℝ)) (0 : E)
  have := hX.isProbabilityMeasure
  -- By the Markov property, the difference quotient of `f` is averaged over the law of `X r`.
  have hM (h : ℝ≥0) : P[fun ω ↦ f (X (r + h) ω) | ℱ r] =ᵐ[P]
      fun ω ↦ ∫ ω', f (X r ω + X h ω') ∂P := by
    simpa only [add_tsub_cancel_left] using
      hX.condExp_comp_eq_integral (le_self_add : r ≤ r + h) (hℱ r).measurable
        (hindep le_self_add) f.continuous.aestronglyMeasurable (hX.integrable_comp f _)
  have hint (h : ℝ≥0) := integrable_condExp.congr (hM h)
  have hquot (h : ℝ≥0) : (h : ℝ)⁻¹ • (∫ ω in A, f (X (r + h) ω) ∂P - ∫ ω in A, f (X r ω) ∂P) =
      ∫ ω in A, (h : ℝ)⁻¹ • (∫ ω', f (X r ω + X h ω') ∂P - f (X r ω)) ∂P := by
    rw [integral_smul, integral_sub (hint h).integrableOn (hX.integrable_comp f r).integrableOn,
      ← setIntegral_condExp (ℱ.le r) (hX.integrable_comp f _) hA,
      setIntegral_congr_ae (ℱ.le r A hA) ((hM h).mono fun _ h _ ↦ h)]
  have hlim : Tendsto (fun h : ℝ≥0 ↦ ∫ ω in A, (h : ℝ)⁻¹ •
      (∫ ω', f (X r ω + X h ω') ∂P - f (X r ω)) ∂P) (𝓝[>] 0) (𝓝 (∫ ω in A, g (X r ω) ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C)
      (.of_forall fun h ↦ (((hint h).sub (hX.integrable_comp f r)).smul _).1.restrict) ?_
      (integrable_const _) (ae_of_all _ fun ω ↦ hfg _)
    exact hC.mono fun h hh ↦ ae_of_all _ fun ω ↦ hh _
  have hsub : Tendsto (fun u : ℝ ↦ (u - r).toNNReal) (𝓝[>] (r : ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun u hu ↦ ?_⟩
    · have : Continuous fun u : ℝ ↦ (u - r).toNNReal := by fun_prop
      simpa using (this.tendsto r).mono_left nhdsWithin_le_nhds
    · simpa using hu
  rw [hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi]
  refine (hlim.comp hsub).congr' (eventually_mem_nhdsWithin.mono fun u hu ↦ ?_)
  have hu' : (r : ℝ) ≤ u := (mem_Ioi.1 hu).le
  have hadd : r + (u - r).toNNReal = u.toNNReal := by
    rw [← NNReal.coe_inj]; simp [hu', r.coe_nonneg.trans hu']
  simp only [Function.comp_apply, slope_def_module, ← hquot, hadd, Real.toNNReal_coe,
    Real.coe_toNNReal _ (sub_nonneg.2 hu')]

/-- For an event `A` of `ℱ s`, integrating the right derivative over `[s, t]` gives
`E[f (X t); A] - E[f (X s); A]`. -/
private theorem setIntegral_comp_sub (hX : IsLevyProcessInLaw X P)
    (hℱ : StronglyAdapted ℱ X)
    (hindep : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → Indep (.comap (X t - X s) inferInstance) (ℱ s) P)
    {f g : ℝ →ᵇ E}
    (hfg : ∀ x, Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)⁻¹ • (∫ ω, f (x + X t ω) ∂P - f x)) (𝓝[>] 0)
      (𝓝 (g x)))
    {C : ℝ} (hC : ∀ᶠ t : ℝ≥0 in 𝓝[>] 0, ∀ x, ‖(t : ℝ)⁻¹ • (∫ ω, f (x + X t ω) ∂P - f x)‖ ≤ C)
    {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    ∫ u in (s : ℝ)..t, ∫ ω in A, g (X u.toNNReal ω) ∂P =
      ∫ ω in A, f (X t ω) ∂P - ∫ ω in A, f (X s ω) ∂P := by
  by_cases hE : CompleteSpace E
  swap
  · simp [intervalIntegral, integral_of_not_completeSpace hE]
  have hc (h : ℝ →ᵇ E) : Continuous fun u : ℝ ↦ ∫ ω in A, h (X u.toNNReal ω) ∂P :=
    (hX.continuous_setIntegral_comp h A).comp continuous_real_toNNReal
  have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le (NNReal.coe_le_coe.2 hst)
    (hc f).continuousOn (fun u hu ↦ ?_) ((hc g).intervalIntegrable _ _)
  · simpa only [Real.toNNReal_coe] using h
  · have hsu : s ≤ u.toNNReal := NNReal.le_toNNReal_of_coe_le hu.1.le
    have hu0 : (u.toNNReal : ℝ) = u := Real.coe_toNNReal _ (s.coe_nonneg.trans hu.1.le)
    simpa only [hu0] using hX.hasDerivWithinAt_setIntegral hℱ hindep hfg hC (ℱ.mono hsu A hA)

/-- **Dynkin's martingale for a Lévy process.** Let `X` be a Lévy process in law, progressively
measurable for `ℱ`, with every increment `X t - X s`, `s ≤ t`, independent of `ℱ s`. If `f` and `g`
are bounded continuous functions with values in a normed space and the difference quotients
`t⁻¹ (E f (x + X t) - f x)` tend to `g x` as `t ↓ 0` for every `x`, and are bounded uniformly in `x`
for small `t`, then `f (X t) - ∫_0^t g (X s) ds` is an `ℱ`-martingale. In particular, this holds if
they converge uniformly in `x`. If the space is not complete, the convergence forces `f = g = 0`, as
its integrals are `0` by convention. -/
theorem martingale_comp_sub_setIntegral (hX : IsLevyProcessInLaw X P)
    (hℱ : IsStronglyProgressive ℱ X)
    (hindep : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → Indep (.comap (X t - X s) inferInstance) (ℱ s) P)
    {f g : ℝ →ᵇ E}
    (hfg : ∀ x, Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)⁻¹ • (∫ ω, f (x + X t ω) ∂P - f x)) (𝓝[>] 0)
      (𝓝 (g x)))
    {C : ℝ} (hC : ∀ᶠ t : ℝ≥0 in 𝓝[>] 0, ∀ x, ‖(t : ℝ)⁻¹ • (∫ ω, f (x + X t ω) ∂P - f x)‖ ≤ C) :
    Martingale (fun t ω ↦ f (X t ω) - ∫ s in Iic t, g (X s ω) ∂nnvolume) ℱ P := by
  by_cases hE : CompleteSpace E
  swap
  · obtain ⟨rfl, rfl⟩ := eq_zero_of_not_completeSpace hE hfg
    simpa [Pi.zero_def] using martingale_zero E ℱ P
  have := hX.isProbabilityMeasure
  have hgX : IsStronglyProgressive ℱ fun t ω ↦ g (X t ω) := fun t ↦
    g.continuous.comp_stronglyMeasurable (hℱ t)
  have hgu : StronglyMeasurable (Function.uncurry fun t ω ↦ g (X t ω)) :=
    hgX.stronglyMeasurable_uncurry
  have hfin (t : ℝ≥0) : IsFiniteMeasure (nnvolume.restrict (Iic t)) :=
    ⟨by simp [ENNReal.coe_lt_top]⟩
  have hprod (t : ℝ≥0) (A : Set Ω) : Integrable (Function.uncurry fun ω s ↦ g (X s ω))
      ((P.restrict A).prod (nnvolume.restrict (Iic t))) :=
    .of_bound (hgu.comp_measurable measurable_swap).aestronglyMeasurable ‖g‖
      (ae_of_all _ fun _ ↦ g.norm_coe_le_norm _)
  have hint (t : ℝ≥0) : Integrable (fun ω ↦ ∫ s in Iic t, g (X s ω) ∂nnvolume) P := by
    simpa using (hprod t univ).integral_prod_left
  -- By Fubini's theorem, the drift is integrated in time.
  have hfub (t : ℝ≥0) (A : Set Ω) : ∫ ω in A, ∫ s in Iic t, g (X s ω) ∂nnvolume ∂P =
      ∫ u in (0 : ℝ)..t, ∫ ω in A, g (X u.toNNReal ω) ∂P := by
    rw [integral_integral_swap (hprod t A), setIntegral_Iic_nnvolume]
  have hadapted : StronglyAdapted ℱ fun t ω ↦ f (X t ω) - ∫ s in Iic t, g (X s ω) ∂nnvolume :=
    fun t ↦ (f.continuous.comp_stronglyMeasurable (hℱ.stronglyAdapted t)).sub
      ((hgX.integral_Iic nnvolume).stronglyAdapted t)
  refine (hadapted.martingale_iff_setIntegral_eq fun t ↦ (hX.integrable_comp f t).sub (hint t)).2
    fun s t hst A hA ↦ ?_
  have hii (a b : ℝ) : IntervalIntegrable (fun u ↦ ∫ ω in A, g (X u.toNNReal ω) ∂P) volume a b :=
    ((hX.continuous_setIntegral_comp g A).comp continuous_real_toNNReal).intervalIntegrable a b
  have h : ∫ ω in A, f (X s ω) ∂P - ∫ ω in A, f (X t ω) ∂P =
      (∫ u in (0 : ℝ)..s, ∫ ω in A, g (X u.toNNReal ω) ∂P) -
        ∫ u in (0 : ℝ)..t, ∫ ω in A, g (X u.toNNReal ω) ∂P := by
    rw [intervalIntegral.integral_interval_sub_left (hii 0 s) (hii 0 t),
      intervalIntegral.integral_symm, hX.setIntegral_comp_sub hℱ.stronglyAdapted hindep hfg hC hst
        hA, neg_sub]
  rw [integral_sub (hX.integrable_comp f s).integrableOn (hint s).integrableOn,
    integral_sub (hX.integrable_comp f t).integrableOn (hint t).integrableOn, hfub, hfub]
  exact sub_eq_sub_iff_sub_eq_sub.2 h

/-- **Dynkin's martingale for the Lévy generator.** Let `X` be a Lévy process in law whose law at
time `1` has triplet `T`, progressively measurable for `ℱ`, with every increment `X t - X s`,
`s ≤ t`, independent of `ℱ s`. For every Schwartz function `f` with values in a Banach space,
`f (X t) - ∫_0^t levyGenerator T f (X s) ds` is an `ℱ`-martingale. -/
theorem martingale_schwartzMap_comp_sub_setIntegral_levyGenerator [CompleteSpace E]
    (hX : IsLevyProcessInLaw X P) (hT : HasLevyTriplet (P.map (X 1)) T)
    (hℱ : IsStronglyProgressive ℱ X)
    (hindep : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → Indep (.comap (X t - X s) inferInstance) (ℱ s) P)
    (f : 𝓢(ℝ, E)) :
    Martingale (fun t ω ↦ f (X t ω) - ∫ s in Iic t, levyGenerator T f (X s ω) ∂nnvolume) ℱ P := by
  obtain ⟨C, hC⟩ := exists_forall_norm_levyGenerator_schwartzMap_le T f
  have hlim := hX.tendstoUniformly_generator hT f
  -- The uniform limit is bounded, so the difference quotients are too.
  have hbound : ∀ᶠ t : ℝ≥0 in 𝓝[>] 0, ∀ x,
      ‖(t : ℝ)⁻¹ • (∫ ω, f (x + X t ω) ∂P - f x)‖ ≤ C + 1 := by
    filter_upwards [Metric.tendstoUniformly_iff.1 hlim 1 one_pos] with t ht x
    exact (norm_le_norm_add_norm_sub _ _).trans
      (add_le_add (hC x) (by simpa only [dist_eq_norm] using (ht x).le))
  exact hX.martingale_comp_sub_setIntegral hℱ hindep (f := f.toBoundedContinuousFunction)
    (g := .ofNormedAddCommGroup _ (continuous_levyGenerator_schwartzMap T f) C hC)
    hlim.tendsto_at hbound

end TauCeti.IsLevyProcessInLaw
