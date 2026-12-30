/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.Action.Basic
public import TauCeti.Dynamics.Entropy.Pressure.Flow.Equilibrium.Basic
public import TauCeti.Dynamics.Entropy.Pressure.Flow.LowerGibbs
public import TauCeti.Dynamics.Expansive.Flow.Basic
public import TauCeti.Dynamics.Flow.BowenProperty
import Mathlib.Dynamics.Ergodic.RadonNikodym
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Dynamics.BirkhoffSum.Integrable
import TauCeti.Dynamics.Entropy.Pressure.Flow.Equilibrium.Convex
import TauCeti.Dynamics.Entropy.Pressure.Flow.Equilibrium.Expansive
import TauCeti.Dynamics.Entropy.Pressure.Flow.Specification
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Goodwyn
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Iterate
import TauCeti.Dynamics.Expansive.Flow.BowenBall
import TauCeti.Dynamics.Expansive.Flow.Entropy
import TauCeti.Dynamics.TopologicalEntropy.AdaptedLabel
import TauCeti.InformationTheory.LabelEntropy.Weighted
import TauCeti.InformationTheory.PartitionEntropy.Finite
import TauCeti.MeasureTheory.Group.ErgodicExtreme
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.MeasureTheory.Measure.Regular

/-!
# Equilibrium states are absolutely continuous with respect to a lower Gibbs measure

Let `g` be a Bowen–Walters expansive continuous flow on a compact metric space, `F` a continuous
potential with the flow Bowen property, and `μ` a flow-invariant probability satisfying the lower
Gibbs property at a sufficiently small scale `r > 0`. Every flow-invariant probability `ν` singular
to `μ` has free energy strictly below the flow topological pressure
(`TauCeti.IsExpansiveFlow.exists_forall_measureEntropy_add_integral_lt_of_hasLowerGibbsProperty`).

The proof separates `ν` and `μ` by a strictly `g`-invariant measurable set `E` (built by integrating
the indicator of a separating set along orbits), approximates `E` from inside by a compact set `K`
carrying at least half of `ν`, thickens `K` along `[-1, 1]` to a compact set `K' ⊆ E` with
`μ K' = 0`, and encloses `K'` in an open set `U` of tiny `μ`-mass. For an adapted label of length
`n = 2 m + 1` in `Flow.dynamicalPseudoMetricSpace g 1`, the fibers meeting `g m ⁻¹' K` lie in
`g m ⁻¹' U` by expansivity. The entropy of the label is at least `n h_ν(g 1)`, the Bowen property
controls the orbit integrals on each fiber, and the lower Gibbs bound controls the weights by `μ`,
yielding a contradiction through `TauCeti.labelEntropy_add_integral_le_log_add_mul_log`.

Consequently every flow equilibrium state is absolutely continuous with respect to `μ`
(`TauCeti.IsExpansiveFlow.exists_forall_absolutelyContinuous_of_hasLowerGibbsProperty`). If `μ` is
moreover ergodic for the flow, it is the unique flow equilibrium state
(`TauCeti.IsExpansiveFlow.exists_forall_isFlowEquilibriumState_iff_eq_of_hasLowerGibbsProperty`).

## References

* V. Climenhaga and D. J. Thompson, *Unique equilibrium states for flows and homeomorphisms with
  non-uniform structure*, Adv. Math. 303 (2016), arXiv:1505.03803, Section 4 (proof of Theorem A).
* R. Bowen and D. Ruelle, *The ergodic theory of Axiom A flows*, Invent. Math. 29 (1975),
  181–202.
-/

public section

open Dynamics Filter Flow MeasureTheory Real Set
open scoped ENNReal

namespace TauCeti

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

private theorem measure_compl_eq_zero_of_measure_zero {g : Flow ℝ X} {ν : Measure X}
    [IsProbabilityMeasure ν] (hν : ∀ t, MeasurePreserving (g t) ν ν)
    {B : Set X} (hB : MeasurableSet B) (hνB : ν B = 0) :
    ν {x | ∫⁻ t : ℝ, B.indicator (1 : X → ℝ≥0∞) (g t x) ∂volume = 0}ᶜ = 0 := by
  let f (x : X) : ℝ≥0∞ := ∫⁻ t : ℝ, B.indicator 1 (g t x) ∂volume
  have hfm : Measurable f :=
    (show Measurable (Function.uncurry fun (t : ℝ) (x : X) ↦ B.indicator (1 : X → ℝ≥0∞) (g t x))
      from (measurable_const.indicator hB).comp g.cont'.measurable).lintegral_prod_left
  have hzero : ∫⁻ x, f x ∂ν = 0 := by
    have hswap : ∫⁻ x, f x ∂ν = ∫⁻ t : ℝ, ∫⁻ x, B.indicator (1 : X → ℝ≥0∞) (g t x) ∂ν ∂volume :=
      lintegral_lintegral_swap (show AEMeasurable
        (Function.uncurry fun (x : X) (t : ℝ) ↦ B.indicator (1 : X → ℝ≥0∞) (g t x))
        (ν.prod volume) from ((measurable_const.indicator hB).comp
          (g.cont'.measurable.comp measurable_swap)).aemeasurable)
    rw [hswap]
    refine (lintegral_eq_zero_iff' (((measurable_const.indicator hB).comp
      g.cont'.measurable).lintegral_prod_right'.aemeasurable)).2 (.of_forall fun t ↦ ?_)
    have hcomp : (fun x : X ↦ B.indicator (1 : X → ℝ≥0∞) (g t x)) =
        (g t ⁻¹' B).indicator (1 : X → ℝ≥0∞) := by
      ext x; by_cases hx : g t x ∈ B <;> simp [Set.indicator, hx]
    change ∫⁻ x, B.indicator (1 : X → ℝ≥0∞) (g t x) ∂ν = 0
    rw [hcomp, lintegral_indicator_one ((g.continuous_toFun t).measurable hB),
      (hν t).measure_preimage hB.nullMeasurableSet, hνB]
  exact (lintegral_eq_zero_iff hfm).1 hzero

private theorem measure_eq_zero_of_measure_compl_zero {g : Flow ℝ X} {μ : Measure X}
    [IsProbabilityMeasure μ] (hμ : ∀ t, MeasurePreserving (g t) μ μ)
    {B : Set X} (hB : MeasurableSet B) (hμB : μ Bᶜ = 0) :
    μ {x | ∫⁻ t : ℝ, B.indicator (1 : X → ℝ≥0∞) (g t x) ∂volume = 0} = 0 := by
  let E : Set X := {x | ∫⁻ t : ℝ, B.indicator (1 : X → ℝ≥0∞) (g t x) ∂volume = 0}
  have hE : MeasurableSet E :=
    ((show Measurable (Function.uncurry fun (t : ℝ) (x : X) ↦ B.indicator (1 : X → ℝ≥0∞) (g t x))
      from (measurable_const.indicator hB).comp g.cont'.measurable).lintegral_prod_left)
      (measurableSet_singleton 0)
  have hsub (x : X) (hx : x ∈ E) :
      1 ≤ ∫⁻ t in Icc (0 : ℝ) 1, Bᶜ.indicator (1 : X → ℝ≥0∞) (g t x) ∂volume := by
    have hf0 : ∫⁻ t in Icc (0 : ℝ) 1, B.indicator (1 : X → ℝ≥0∞) (g t x) ∂volume = 0 :=
      nonpos_iff_eq_zero.1 ((setLIntegral_le_lintegral _ _).trans hx.le)
    have hae : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), g t x ∈ Bᶜ := by
      have h0 := (lintegral_eq_zero_iff ((measurable_const.indicator hB).comp
        (g.continuous continuous_id continuous_const).measurable)).1 hf0
      exact h0.mono fun _ ht htB ↦ by simp [htB] at ht
    have heq : ∫⁻ t in Icc (0 : ℝ) 1, Bᶜ.indicator (1 : X → ℝ≥0∞) (g t x) ∂volume =
        ∫⁻ _ in Icc (0 : ℝ) 1, (1 : ℝ≥0∞) ∂volume :=
      lintegral_congr_ae (hae.mono fun _ ht ↦ Set.indicator_of_mem ht _)
    rw [heq, setLIntegral_one, Real.volume_Icc]; norm_num
  have htot :
      ∫⁻ x, (∫⁻ t in Icc (0 : ℝ) 1, Bᶜ.indicator (1 : X → ℝ≥0∞) (g t x) ∂volume) ∂μ = 0 := by
    have hswap : ∫⁻ x, (∫⁻ t in Icc (0 : ℝ) 1, Bᶜ.indicator (1 : X → ℝ≥0∞) (g t x) ∂volume) ∂μ =
        ∫⁻ t in Icc (0 : ℝ) 1, ∫⁻ x, Bᶜ.indicator (1 : X → ℝ≥0∞) (g t x) ∂μ ∂volume :=
      lintegral_lintegral_swap (show AEMeasurable
        (Function.uncurry fun (x : X) (t : ℝ) ↦ Bᶜ.indicator (1 : X → ℝ≥0∞) (g t x))
        (μ.prod (volume.restrict (Icc (0 : ℝ) 1))) from ((measurable_const.indicator hB.compl).comp
          (g.cont'.measurable.comp measurable_swap)).aemeasurable)
    rw [hswap]
    refine (lintegral_eq_zero_iff' (((measurable_const.indicator hB.compl).comp
      g.cont'.measurable).lintegral_prod_right'.aemeasurable)).2 (.of_forall fun t ↦ ?_)
    have hcomp : (fun x : X ↦ Bᶜ.indicator (1 : X → ℝ≥0∞) (g t x)) =
        (g t ⁻¹' Bᶜ).indicator (1 : X → ℝ≥0∞) := by
      ext x; by_cases hx : g t x ∈ B <;> simp [Set.indicator, hx]
    change ∫⁻ x, Bᶜ.indicator (1 : X → ℝ≥0∞) (g t x) ∂μ = 0
    rw [hcomp, lintegral_indicator_one ((g.continuous_toFun t).measurable hB.compl),
      (hμ t).measure_preimage hB.compl.nullMeasurableSet, hμB]
  exact nonpos_iff_eq_zero.1 <| calc
    μ E = ∫⁻ _ in E, (1 : ℝ≥0∞) ∂μ := (setLIntegral_one E).symm
    _ ≤ ∫⁻ x in E, ∫⁻ t in Icc (0 : ℝ) 1, Bᶜ.indicator 1 (g t x) ∂volume ∂μ :=
        setLIntegral_mono' hE hsub
    _ ≤ ∫⁻ x, ∫⁻ t in Icc (0 : ℝ) 1, Bᶜ.indicator 1 (g t x) ∂volume ∂μ :=
        setLIntegral_le_lintegral _ _
    _ = 0 := htot

/-- Two mutually singular flow-invariant probabilities are separated by a strictly flow-invariant
measurable set. -/
theorem exists_isInvariant_separating_of_mutuallySingular {g : Flow ℝ X}
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ t, MeasurePreserving (g t) μ μ) (hν : ∀ t, MeasurePreserving (g t) ν ν)
    (hνμ : ν ⟂ₘ μ) :
    ∃ E : Set X, MeasurableSet E ∧ (∀ t : ℝ, g t ⁻¹' E = E) ∧ ν Eᶜ = 0 ∧ μ E = 0 := by
  obtain ⟨B, hB, hνB, hμB⟩ := hνμ
  let f (x : X) : ℝ≥0∞ := ∫⁻ t : ℝ, B.indicator 1 (g t x) ∂volume
  have hfm : Measurable f :=
    (show Measurable (Function.uncurry fun (t : ℝ) (x : X) ↦ B.indicator (1 : X → ℝ≥0∞) (g t x))
      from (measurable_const.indicator hB).comp g.cont'.measurable).lintegral_prod_left
  refine ⟨{x | f x = 0}, hfm (measurableSet_singleton 0), fun t ↦ ?_,
    measure_compl_eq_zero_of_measure_zero hν hB hνB,
    measure_eq_zero_of_measure_compl_zero hμ hB hμB⟩
  ext x; simp only [mem_preimage, mem_ofPred_eq, f]
  have : (fun s : ℝ ↦ B.indicator (1 : X → ℝ≥0∞) (g s (g t x))) =
      fun s : ℝ ↦ B.indicator 1 (g (s + t) x) := funext fun s ↦ by rw [← g.map_add]
  rw [this, lintegral_add_right_eq_self (fun s ↦ B.indicator (1 : X → ℝ≥0∞) (g s x)) t]

omit [CompactSpace X] [BorelSpace X] in
private theorem natCast_mul_entropy_le_labelEntropy_unique {g : Flow ℝ X} {ν : ProbabilityMeasure X}
    (hν : ν ∈ flowInvariantProbabilities g) {εent r : ℝ}
    (hent : ∀ (t : ℝ) (η : Measure X) [IsZeroOrProbabilityMeasure η],
      MeasurePreserving (g t) η η → ∀ {κ : Type} [Countable κ] [MeasurableSpace κ]
      [MeasurableSingletonClass κ] (a : X → κ), Measurable a →
      countablePartitionEntropy η a ≠ ∞ →
      (∀ x y, a x = a y → g.dynamicalDistance |t| x y ≤ εent) →
        measureEntropy η (g t) = partitionEntropyRate η (g t) a)
    (hr : 0 < r) (hr_ent : 4 * r ≤ εent) {n N : ℕ} (hn : 1 ≤ n) {x : Fin N → X} {ℓ : X → Fin N}
    (hℓ : Measurable ℓ)
    (hmem : ∀ y, y ∈ (@dynEntourage X (g 1)
      {p | g.dynamicalDistance 1 p.1 p.2 < 2 * r} n).ball (x (ℓ y))) :
    n * (measureEntropy (ν : Measure X) (g 1)).toReal ≤ labelEntropy (ν : Measure X) ℓ := by
  have hν1 := mem_flowInvariantProbabilities.1 hν 1
  have hνn := mem_flowInvariantProbabilities.1 hν n
  have hsmall (y z : X) (hyz : ℓ y = ℓ z) : g.dynamicalDistance |(n : ℝ)| y z ≤ εent := by
    rw [abs_of_nonneg n.cast_nonneg, g.dynamicalDistance_le_iff (by linarith)]
    intro s hs
    have hmem_e : (y, z) ∈ flowBowenEntourage g {p | dist p.1 p.2 < 4 * r} n := by
      rw [g.flowBowenEntourage_natCast_eq_dynEntourage_lt (by positivity) hn]
      refine mem_dynEntourage.2 fun k hk ↦ ?_
      have hy := mem_dynEntourage.1 (SetRel.mem_ball.1 (hmem y)) k hk
      have hz := mem_dynEntourage.1 (SetRel.mem_ball.1 (hyz ▸ hmem z)) k hk
      simp only [mem_ofPred_eq] at hy hz ⊢
      have htri := g.dynamicalDistance_triangle 1 ((g 1)^[k] y) ((g 1)^[k] (x (ℓ y))) ((g 1)^[k] z)
      rw [g.dynamicalDistance_comm 1 ((g 1)^[k] (x (ℓ y))) ((g 1)^[k] z)] at htri
      linarith
    exact (g.mem_flowBowenEntourage_iff.1 hmem_e s hs).le.trans hr_ent
  have hH : n * measureEntropy (ν : Measure X) (g 1) ≤
      countablePartitionEntropy (ν : Measure X) ℓ := by
    have hiter : (g 1)^[n] = g n := by rw [← g.map_nsmul, nsmul_eq_mul, mul_one]
    calc n * measureEntropy (ν : Measure X) (g 1)
        = measureEntropy (ν : Measure X) (g n) := by rw [← hiter, measureEntropy_iterate hν1]
      _ = partitionEntropyRate (ν : Measure X) (g n) ℓ :=
          hent n (ν : Measure X) hνn ℓ hℓ (countablePartitionEntropy_ne_top _ _) hsmall
      _ ≤ countablePartitionEntropy (ν : Measure X) ℓ := partitionEntropyRate_le _ _ _
  have htop := countablePartitionEntropy_ne_top (ν : Measure X) ℓ
  rw [countablePartitionEntropy_eq_ofReal_labelEntropy] at hH htop
  have := ENNReal.toReal_mono htop hH
  rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (labelEntropy_nonneg ℓ)] at this

/-- **Bowen's estimate along an adapted label for a flow.** For an expansive flow, an invariant
probability `ν`, a lower Gibbs probability `μ` at scale `r` with constant `K_G`, and an adapted
label `ℓ` for `(g 1, d₁)` of length `n ≥ 1` squeezing fibers between `B_n(x i, r)` and
`B_n(x i, 2 * r)`, `n (h_ν(g 1) + ∫ F dν) ≤ n P + K_B + log (2 K_G) + ν(C) log μ(C)`. -/
private theorem natCast_mul_flow_measureEntropy_add_integral_le {g : Flow ℝ X}
    (F : C(X, ℝ)) {ν μ : ProbabilityMeasure X}
    (hν : ν ∈ flowInvariantProbabilities g)
    {εent εB r KB KG : ℝ}
    (hent : ∀ (t : ℝ) (η : Measure X) [IsZeroOrProbabilityMeasure η],
      MeasurePreserving (g t) η η → ∀ {κ : Type} [Countable κ] [MeasurableSpace κ]
      [MeasurableSingletonClass κ] (a : X → κ), Measurable a →
      countablePartitionEntropy η a ≠ ∞ →
      (∀ x y, a x = a y → g.dynamicalDistance |t| x y ≤ εent) →
        measureEntropy η (g t) = partitionEntropyRate η (g t) a)
    (hB : ∀ ⦃T : ℝ⦄, 0 ≤ T → ∀ ⦃x y : X⦄, (∀ t ∈ Icc 0 T, dist (g t x) (g t y) ≤ εB) →
      |(∫ t in (0 : ℝ)..T, F (g t x)) - ∫ t in (0 : ℝ)..T, F (g t y)| ≤ KB)
    (hG : HasLowerGibbsProperty g F μ r KG) (hr : 0 < r) (hr_ent : 4 * r ≤ εent)
    (hrB : 2 * r ≤ εB) {n N : ℕ} (hn : 1 ≤ n) {x : Fin N → X} {ℓ : X → Fin N}
    (hℓ : Measurable ℓ)
    (hsub : ∀ i, (@dynEntourage X (g 1) {p | g.dynamicalDistance 1 p.1 p.2 < r} n).ball (x i) ⊆
      ℓ ⁻¹' {i})
    (hmem : ∀ y, y ∈ (@dynEntourage X (g 1)
      {p | g.dynamicalDistance 1 p.1 p.2 < 2 * r} n).ball (x (ℓ y)))
    (J : Finset (Fin N)) :
    n * ((measureEntropy (ν : Measure X) (g 1)).toReal + ∫ y, F y ∂(ν : Measure X)) ≤
      n * (flowTopologicalPressure g F).toReal + KB + log (2 * KG) +
        (ν : Measure X).real (ℓ ⁻¹' J) * log ((μ : Measure X).real (ℓ ⁻¹' J)) := by
  have hν1 := mem_flowInvariantProbabilities.1 hν 1
  have hHr := natCast_mul_entropy_le_labelEntropy_unique hν hent hr hr_ent hn hℓ hmem
  set P := (flowTopologicalPressure g F).toReal
  set a : Fin N → ℝ := fun i ↦ (∫ t in (0 : ℝ)..n, F (g t (x i))) - n * P
  have haint : Integrable (fun y ↦ a (ℓ y)) (ν : Measure X) :=
    Integrable.of_bound ((measurable_of_finite a).comp hℓ).aestronglyMeasurable
      (∑ i, ‖a i‖) (.of_forall fun _ ↦
        Finset.single_le_sum (f := fun i ↦ ‖a i‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ _))
  have hF1 : Integrable (flowTimeOnePotential g F) (ν : Measure X) :=
    (continuous_flowTimeOnePotential g F).integrable_of_compactSpace
  have hF1_int : ∫ y, flowTimeOnePotential g F y ∂(ν : Measure X) = ∫ y, F y ∂(ν : Measure X) := by
    have h := g.integral_flowAverage_eq_integral_intervalIntegral F ν
    rw [g.flowAverage_eq_self_of_mem hν] at h; simpa only [flowTimeOnePotential_def] using h.symm
  have hS : n * ∫ y, F y ∂(ν : Measure X) ≤ ∫ y, a (ℓ y) ∂(ν : Measure X) + n * P + KB := by
    have hconst : ∫ y, (a (ℓ y) + n * P + KB) ∂(ν : Measure X) =
        ∫ y, a (ℓ y) ∂(ν : Measure X) + n * P + KB := by
      have h₁ := integral_add (μ := (ν : Measure X))
        (f := fun y ↦ a (ℓ y) + n * P) (g := fun _ ↦ KB)
        (haint.add (integrable_const _)) (integrable_const _)
      have h₂ := integral_add (μ := (ν : Measure X))
        (f := fun y ↦ a (ℓ y)) (g := fun _ ↦ n * P) haint (integrable_const _)
      simp only [integral_const, probReal_univ, one_smul] at h₁ h₂
      linarith
    rw [← hconst, ← hF1_int, ← nsmul_eq_mul, ← hν1.integral_birkhoffSum hF1 n]
    refine integral_mono (integrable_birkhoffSum hν1 hF1)
      ((haint.add (integrable_const _)).add (integrable_const _)) fun y ↦ ?_
    rw [birkhoffSum_flowTimeOnePotential]
    have hclose : (x (ℓ y), y) ∈ flowBowenEntourage g {p | dist p.1 p.2 < 2 * r} n := by
      rw [g.flowBowenEntourage_natCast_eq_dynEntourage_lt (by positivity) hn]
      exact mem_dynEntourage.2 fun k hk ↦ by
        have hk' := mem_dynEntourage.1 (SetRel.mem_ball.1 (hmem y)) k hk
        simp only [mem_ofPred_eq] at hk' ⊢; rwa [g.dynamicalDistance_comm]
    dsimp only [a]; linarith [(abs_le.1 (hB n.cast_nonneg fun s hs ↦
      (g.mem_flowBowenEntourage_iff.1 hclose s hs).le.trans hrB)).1]
  have ha (i : Fin N) : exp (a i) ≤ KG * (μ : Measure X).real (ℓ ⁻¹' {i}) := by
    have hball : (μ : Measure X).real
        (SetRel.ball (flowBowenEntourage g {p | dist p.1 p.2 < r} n) (x i)) ≤
        (μ : Measure X).real (ℓ ⁻¹' {i}) :=
      measureReal_mono (by rw [g.flowBowenEntourage_natCast_eq_dynEntourage_lt hr hn]; exact hsub i)
    have hmul : KG⁻¹ ≤ (μ : Measure X).real (ℓ ⁻¹' {i}) * exp (-a i) :=
      (hG.inv_le (x i) n n.cast_nonneg).trans (by
        rw [show n * P - ∫ s in (0 : ℝ)..n, F (g s (x i)) = -a i by dsimp [a]; ring]; gcongr)
    rw [exp_neg, le_mul_inv_iff₀ (exp_pos (a i)), inv_mul_le_iff₀ hG.const_pos] at hmul; exact hmul
  linarith [hHr, hS, labelEntropy_add_integral_le_log_add_mul_log (ν := (ν : Measure X)) hℓ ha J]

private theorem exists_adapted_label_d1 {g : Flow ℝ X} {r : ℝ} (hr : 0 < r) (n : ℕ) :
    ∃ (N : ℕ) (x : Fin N → X) (ℓ : X → Fin N), Measurable ℓ ∧
      (∀ i, (@dynEntourage X (g 1) {p | g.dynamicalDistance 1 p.1 p.2 < r} n).ball (x i) ⊆
        ℓ ⁻¹' {i}) ∧
      ∀ y, y ∈ (@dynEntourage X (g 1)
        {p | g.dynamicalDistance 1 p.1 p.2 < 2 * r} n).ball (x (ℓ y)) := by
  obtain ⟨N, x, ℓ, hℓ, hs, hm⟩ :=
    @exists_measurable_label_ball_dynEntourage X (g.dynamicalPseudoMetricSpace 1) (g 1)
      inferInstance inferInstance inferInstance (g.continuous_toFun 1) r hr n
  exact ⟨N, x, ℓ, hℓ,
    fun i ↦ by simpa only [g.dist_dynamicalPseudoMetricSpace, abs_one] using hs i,
    fun y ↦ by simpa only [g.dist_dynamicalPseudoMetricSpace, abs_one] using hm y⟩

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
private theorem preimage_label_filter_subset_preimage_open {g : Flow ℝ X} {r εorb : ℝ}
    {m n N : ℕ} (hr : 0 < r) (hr_orb : 4 * r ≤ εorb) (hn : n = 2 * m + 1)
    {K U : Set X} {x : Fin N → X} {ℓ : X → Fin N}
    (hmem : ∀ y, y ∈ (@dynEntourage X (g 1)
      {p | g.dynamicalDistance 1 p.1 p.2 < 2 * r} n).ball (x (ℓ y)))
    (hm : ∀ k ≥ m, ∀ l, 2 * k < l → ∀ p q : X,
      (∀ t ∈ Icc (0 : ℝ) l, dist (g t p) (g t q) ≤ εorb) → g k p ∈ K → g k q ∈ U)
    [DecidablePred fun i : Fin N ↦ (ℓ ⁻¹' {i} ∩ g m ⁻¹' K).Nonempty] :
    ℓ ⁻¹' ((Finset.univ.filter fun i : Fin N ↦ (ℓ ⁻¹' {i} ∩ g m ⁻¹' K).Nonempty) : Set (Fin N)) ⊆
      g m ⁻¹' U := by
  intro y hy
  obtain ⟨z, hzy, hzK⟩ := (Finset.mem_filter.1 (mem_preimage.1 hy)).2
  have hclose : (z, y) ∈ flowBowenEntourage g {p | dist p.1 p.2 < 4 * r} n := by
    rw [g.flowBowenEntourage_natCast_eq_dynEntourage_lt (by positivity) (by omega)]
    refine mem_dynEntourage.2 fun k hk ↦ ?_
    have hzk := mem_dynEntourage.1 (SetRel.mem_ball.1 (hmem z)) k hk
    have hyk := mem_dynEntourage.1 (SetRel.mem_ball.1 (hmem y)) k hk
    simp only [mem_ofPred_eq] at hzk hyk ⊢
    rw [show ℓ z = ℓ y from hzy] at hzk
    have htri := g.dynamicalDistance_triangle 1 ((g 1)^[k] z) ((g 1)^[k] (x (ℓ y))) ((g 1)^[k] y)
    rw [g.dynamicalDistance_comm 1 ((g 1)^[k] (x (ℓ y))) ((g 1)^[k] y)] at htri
    linarith
  exact hm m le_rfl n (by omega) z y
    (fun t ht ↦ (g.mem_flowBowenEntourage_iff.1 hclose t ht).le.trans hr_orb) hzK

/-- **Bowen's inequality for singular measures (flows).** For an expansive flow on a compact metric
space and a continuous potential with the flow Bowen property, there is `r₀ > 0` such that if `μ`
satisfies the lower Gibbs property at a scale `r ∈ (0, r₀]`, then every flow-invariant probability
`ν` singular to `μ` has free energy strictly below the flow topological pressure. -/
theorem IsExpansiveFlow.exists_forall_measureEntropy_add_integral_lt_of_hasLowerGibbsProperty
    {g : Flow ℝ X} (h : IsExpansiveFlow g) (F : C(X, ℝ)) (hF : HasFlowBowenProperty g F) :
    ∃ r₀ > 0, ∀ r, 0 < r → r ≤ r₀ → ∀ (K : ℝ) (μ ν : ProbabilityMeasure X),
      HasLowerGibbsProperty g F μ r K → ν ∈ flowInvariantProbabilities g →
      (ν : Measure X) ⟂ₘ (μ : Measure X) →
      (measureEntropy (ν : Measure X) (g 1) : EReal) + ∫ x, F x ∂(ν : Measure X) <
        flowTopologicalPressure g F := by
  obtain ⟨εent, hεent, hent⟩ := h.exists_measureEntropy_eq_partitionEntropyRate
  obtain ⟨εB, hεB, KB, hKB, hB⟩ := hasFlowBowenProperty_iff.1 hF
  obtain ⟨εorb, hεorb, horb⟩ := h.exists_twoSidedBowenBall_subset one_pos
  refine ⟨min (εent / 4) (min (εB / 2) (εorb / 4)), by positivity,
    fun r hr hle KG μ ν hG hν hνμ ↦ ?_⟩
  have hr_ent : 4 * r ≤ εent := by linarith [min_le_left (εent / 4) (min (εB / 2) (εorb / 4))]
  have hrB : 2 * r ≤ εB := by
    linarith [min_le_left (εB / 2) (εorb / 4), min_le_right (εent / 4) (min (εB / 2) (εorb / 4))]
  have hr_orb : 4 * r ≤ εorb := by
    linarith [min_le_right (εB / 2) (εorb / 4), min_le_right (εent / 4) (min (εB / 2) (εorb / 4))]
  have : Nonempty X := (μ : Measure X).nonempty_of_neZero
  have hνH := measureEntropy_ne_top_of_coverEntropy_lt_top
    (mem_flowInvariantProbabilities.1 hν 1) (h.coverEntropy_lt_top 1)
  rw [← EReal.coe_ennreal_toReal hνH,
    ← EReal.coe_toReal hG.pressure_ne_top (flowTopologicalPressure_ne_bot g F),
    ← EReal.coe_add, EReal.coe_lt_coe_iff]
  refine lt_of_not_ge fun hge ↦ ?_
  set L := KB + log (2 * KG)
  have hL : 0 < L := by have := log_pos (by linarith [hG.one_le] : (1 : ℝ) < 2 * KG); linarith
  obtain ⟨E, hE, hEinv, hνE, hμE⟩ := exists_isInvariant_separating_of_mutuallySingular
    (mem_flowInvariantProbabilities.1 hG.mem_flowInvariantProbabilities)
    (mem_flowInvariantProbabilities.1 hν) hνμ
  obtain ⟨K, hKE, hKc, hνK⟩ := hE.exists_isCompact_lt_add (μ := (ν : Measure X))
    (measure_ne_top _ _) (ε := (2⁻¹ : ℝ≥0∞)) (by norm_num)
  have hνKr : 2⁻¹ ≤ (ν : Measure X).real K := by
    rw [(prob_compl_eq_zero_iff hE).1 hνE, ← ENNReal.inv_two_add_inv_two,
      ENNReal.add_lt_add_iff_right (by simp)] at hνK
    simpa [measureReal_def] using ENNReal.toReal_mono (measure_ne_top (ν : Measure X) K) hνK.le
  set K' := Function.uncurry g.toFun '' (Icc (-1 : ℝ) 1 ×ˢ K)
  have hK'E : K' ⊆ E := by
    rintro _ ⟨⟨t, x⟩, ⟨-, hx⟩, rfl⟩; change g t x ∈ E; rw [← mem_preimage, hEinv t]; exact hKE hx
  obtain ⟨U, hK'U, hUo, hμU⟩ := K'.exists_isOpen_lt_of_lt (μ := (μ : Measure X))
    (ENNReal.ofReal (exp (-(2 * (L + 1)))))
    ((measure_mono_null hK'E hμE).trans_lt (ENNReal.ofReal_pos.2 (exp_pos _)))
  obtain ⟨m, hm⟩ := g.exists_forall_mem_isOpen_of_twoSidedBowenBall_subset horb hKc hUo hK'U
  set n := 2 * m + 1
  obtain ⟨N, x, ℓ, hℓ, hsub', hmem'⟩ := exists_adapted_label_d1 (g := g) hr n
  classical
  set J : Finset (Fin N) := Finset.univ.filter fun i ↦ (ℓ ⁻¹' {i} ∩ g m ⁻¹' K).Nonempty
  have hKJ : g m ⁻¹' K ⊆ ℓ ⁻¹' (J : Set (Fin N)) := fun y hy ↦ by
    simp only [mem_preimage, J, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨y, rfl, hy⟩
  have hJU := preimage_label_filter_subset_preimage_open hr hr_orb rfl hmem' hm
  have hνJ : 2⁻¹ ≤ (ν : Measure X).real (ℓ ⁻¹' (J : Set (Fin N))) := by
    have h1 := (mem_flowInvariantProbabilities.1 hν m).measureReal_preimage
      hKc.measurableSet.nullMeasurableSet
    linarith [measureReal_mono (μ := (ν : Measure X)) hKJ]
  have hμJ : (μ : Measure X).real (ℓ ⁻¹' (J : Set (Fin N))) ≤ exp (-(2 * (L + 1))) := by
    refine (measureReal_mono hJU).trans ?_
    rw [(mem_flowInvariantProbabilities.1 hG.mem_flowInvariantProbabilities m).measureReal_preimage
      hUo.measurableSet.nullMeasurableSet]
    exact ENNReal.toReal_le_of_le_ofReal (exp_pos _).le hμU.le
  have hμJ0 : 0 < (μ : Measure X).real (ℓ ⁻¹' (J : Set (Fin N))) := by
    obtain ⟨y, hy⟩ : (g m ⁻¹' K).Nonempty := nonempty_of_measure_ne_zero fun h0 ↦ by
      have h1 := (mem_flowInvariantProbabilities.1 hν m).measureReal_preimage
        hKc.measurableSet.nullMeasurableSet
      rw [measureReal_def, h0, ENNReal.toReal_zero] at h1; linarith
    have hball_sub : SetRel.ball (flowBowenEntourage g {p | dist p.1 p.2 < r} n) (x (ℓ y)) ⊆
        ℓ ⁻¹' (J : Set (Fin N)) := by
      rw [g.flowBowenEntourage_natCast_eq_dynEntourage_lt hr (by omega)]
      exact (hsub' (ℓ y)).trans (preimage_mono (singleton_subset_iff.2 (mem_preimage.1 (hKJ hy))))
    exact (hG.measureReal_ball_flowBowenEntourage_pos (x (ℓ y)) n.cast_nonneg).trans_le
      (measureReal_mono hball_sub)
  have key := natCast_mul_flow_measureEntropy_add_integral_le F hν hent hB hG hr hr_ent hrB
    (show 1 ≤ n by omega) hℓ hsub' hmem' J
  have hlog : log ((μ : Measure X).real (ℓ ⁻¹' J)) ≤ -(2 * (L + 1)) := by
    simpa using log_le_log hμJ0 hμJ
  nlinarith [mul_le_mul_of_nonneg_left hge (Nat.cast_nonneg n)]

/-- **Flow equilibrium states are absolutely continuous with respect to a lower Gibbs measure.** -/
theorem IsExpansiveFlow.exists_forall_absolutelyContinuous_of_hasLowerGibbsProperty
    {g : Flow ℝ X} (h : IsExpansiveFlow g) (F : C(X, ℝ)) (hF : HasFlowBowenProperty g F) :
    ∃ r₀ > 0, ∀ r, 0 < r → r ≤ r₀ → ∀ (K : ℝ) (μ ν : ProbabilityMeasure X),
      HasLowerGibbsProperty g F μ r K → IsFlowEquilibriumState g F ν →
      (ν : Measure X) ≪ (μ : Measure X) := by
  obtain ⟨r₀, hr₀, hsing⟩ :=
    h.exists_forall_measureEntropy_add_integral_lt_of_hasLowerGibbsProperty F hF
  refine ⟨r₀, hr₀, fun r hr hle K μ ν hG hν ↦ ?_⟩
  set νs := (ν : Measure X).singularPart (μ : Measure X)
  have hdec : (ν : Measure X) = νs + (μ : Measure X).withDensity ((ν : Measure X).rnDeriv μ) :=
    Measure.haveLebesgueDecomposition_add _ _
  refine (eq_or_ne νs 0).elim (fun h0 ↦ by
    rw [hdec, h0, zero_add]; exact withDensity_absolutelyContinuous _ _) fun h0 ↦ ?_
  have : NeZero νs := ⟨h0⟩
  have hνs_inv (t : ℝ) : MeasurePreserving (g t) νs νs :=
    (mem_flowInvariantProbabilities.1 hν.mem_flowInvariantProbabilities t).singularPart
      (mem_flowInvariantProbabilities.1 hG.mem_flowInvariantProbabilities t)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ProbabilityMeasure X, (ρ : Measure X) = (νs univ)⁻¹ • νs :=
    ⟨⟨_, inferInstance⟩, rfl⟩
  have hρe := hν.of_eq_add (h.coverEntropy_lt_top 1) hνs_inv hdec hρ
  have hρs : (ρ : Measure X) ⟂ₘ (μ : Measure X) :=
    hρ ▸ (Measure.mutuallySingular_singularPart _ _).smul _
  exact ((hsing r hr hle K μ ρ hG hρe.mem_flowInvariantProbabilities hρs).ne
    hρe.pressure_eq.symm).elim

/-- **An ergodic lower Gibbs measure is the only flow equilibrium state.** -/
theorem IsExpansiveFlow.exists_forall_isFlowEquilibriumState_iff_eq_of_hasLowerGibbsProperty
    {g : Flow ℝ X} (h : IsExpansiveFlow g) (F : C(X, ℝ)) (hF : HasFlowBowenProperty g F) :
    ∃ r₀ > 0, ∀ r, 0 < r → r ≤ r₀ → ∀ (K : ℝ) (μ : ProbabilityMeasure X),
      HasLowerGibbsProperty g F μ r K →
      @ErgodicVAdd ℝ X g.toAddAction.toVAdd _ (μ : Measure X) →
      ∀ ν, IsFlowEquilibriumState g F ν ↔ ν = μ := by
  obtain ⟨r₀, hr₀, hac⟩ :=
    h.exists_forall_absolutelyContinuous_of_hasLowerGibbsProperty F hF
  refine ⟨r₀, hr₀, fun r hr hle K μ hG herg ↦ ?_⟩
  let : AddAction ℝ X := g.toAddAction
  let : MeasurableConstSMul (Multiplicative ℝ) X :=
    ⟨fun t ↦ (g.continuous_toFun t.toAdd).measurable⟩
  have : ErgodicSMul (Multiplicative ℝ) X (μ : Measure X) :=
    let : SMulInvariantMeasure (Multiplicative ℝ) X (μ : Measure X) :=
      ⟨fun t _ hs ↦ (mem_flowInvariantProbabilities.1
        hG.mem_flowInvariantProbabilities t.toAdd).measure_preimage hs.nullMeasurableSet⟩
    ⟨fun hs ht ↦ herg.aeconst_of_forall_preimage_vadd_ae_eq hs
      fun t ↦ ht (Multiplicative.ofAdd t)⟩
  have heq {ν : ProbabilityMeasure X} (hν : IsFlowEquilibriumState g F ν) : ν = μ := by
    let : SMulInvariantMeasure (Multiplicative ℝ) X (ν : Measure X) :=
      ⟨fun t _ hs ↦ (mem_flowInvariantProbabilities.1
        hν.mem_flowInvariantProbabilities t.toAdd).measure_preimage hs.nullMeasurableSet⟩
    exact ProbabilityMeasure.toMeasure_injective
      (ErgodicSMul.eq_of_absolutelyContinuous (Multiplicative ℝ) (hac r hr hle K μ ν hG hν))
  have : Nonempty X := (μ : Measure X).nonempty_of_neZero
  obtain ⟨η, hη⟩ := h.exists_isFlowEquilibriumState F
  exact fun ν ↦ ⟨heq, fun hνμ ↦ hνμ ▸ heq hη ▸ hη⟩

end TauCeti
