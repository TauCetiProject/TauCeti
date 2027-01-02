/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.Predictable.Measure
public import TauCeti.MeasureTheory.Function.Lp.Iterated
public import TauCeti.Probability.Finance.SimpleStrategy.Basic
public import TauCeti.Probability.Process.TimeMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.Order.Interval.Set.LinearOrder
import TauCeti.Probability.Finance.SimpleStrategy.Energy

/-!
# Expected and pathwise square-energy domains

`TauCeti.BrownianIntegrable` is the predictable, locally-in-time expected-square-energy
integrand domain. `TauCeti.LocallyBrownianIntegrable` instead requires finite square energy
pathwise, on every finite horizon outside one common null set. These are domains for Brownian
stochastic integration, not assertions that a stochastic integral has already been constructed.

For s-finite `P`, the expected-energy domain embeds into the pathwise-energy domain by Tonelli
and a countable cofinal family of horizons, and integrating elapsed square energy over an event
known at `s` reduces to the predictable-measure set integral over `(s,t] × A`
(`TauCeti.BrownianIntegrable.setIntegral_sq_timeMeasure_sub`). Both are closed under addition,
scaling and restriction to predictable sets. The expected-energy domain is also closed under
multiplication by predictable processes that are essentially bounded on each finite horizon.
Product-almost-everywhere replacement by predictable processes preserves the expected-energy
domain, and, for s-finite `P`, the pathwise-energy domain. A finite initial-measurable random
variable, held constant in time, belongs to the pathwise domain without any moment assumption,
while on any finite deterministic grid, left-measurable `L²` heights belong to `BrownianIntegrable`
for s-finite `P` (`TauCeti.BrownianIntegrable.simpleHolding`), and so does a predictable version of
a process with second moments bounded on every finite horizon
(`MeasureTheory.IsStronglyPredictable.brownianIntegrable_of_ae_eq_of_lintegral_sq_le`), and bounded
left-measurable heights
belong to `BrownianIntegrable` for finite `P` (`TauCeti.BrownianIntegrable.simpleHolding_of_bdd`).
For finite `P` every bounded predictable process belongs to `BrownianIntegrable`
(`MeasureTheory.IsStronglyPredictable.brownianIntegrable_of_bound`), and so does a bounded Borel
function of a predictable process.
The pathwise domain transfers to an absolutely continuous measure and is unchanged under
an equivalent measure on the same filtration. This does not assert preservation of expected
square energy or that the original driver remains Brownian.

Time measure on `(0,T]` is written as the pullback of restricted real Lebesgue measure under
`ℝ≥0 → ℝ`. By the native measurable-embedding restriction identity this is also the restriction
of the pullback Lebesgue measure to `(0,T]`, that is `TauCeti.Probability.timeMeasure T`
(`TauCeti.BrownianIntegrable.memLp_timeMeasure` and its converse
`MeasureTheory.IsStronglyPredictable.brownianIntegrable_of_memLp_timeMeasure`; pathwise,
`TauCeti.LocallyBrownianIntegrable.ae_memLp_timeMeasure` and its converse
`MeasureTheory.IsStronglyPredictable.locallyBrownianIntegrable_of_ae_memLp_timeMeasure`).
Pathwise membership uses native
`MemLp`, so square energy means a finite nonnegative lower integral, never the default value of a
divergent Bochner integral.

If a predictable process with values in a real inner-product space has finite expected square
energy, then its pairing with a fixed vector belongs to the expected-energy domain
(`MeasureTheory.IsStronglyPredictable.brownianIntegrable_const_inner`).

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  §§3.2 and 3.5.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} {H K : ℝ≥0 → Ω → ℝ}

/-- Predictable Brownian integrands with finite expected square energy on every finite
horizon. No Brownian motion or usual-filtration assumption is needed to define the domain. -/
structure BrownianIntegrable (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (H : ℝ≥0 → Ω → ℝ) : Prop where
  /-- The integrand is literally predictable for the declared filtration. -/
  isStronglyPredictable : IsStronglyPredictable ℱ H
  /-- Finite expected square energy on each finite horizon. -/
  memLp : ∀ T : ℝ≥0, MemLp (Function.uncurry H) 2
    (((volume.restrict (Ioc 0 (T : ℝ))).comap ((↑) : ℝ≥0 → ℝ)).prod P)

/-- Predictable Brownian integrands with finite pathwise square energy on every finite
horizon outside one common null set. This does not require finite expected energy. -/
structure LocallyBrownianIntegrable (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (H : ℝ≥0 → Ω → ℝ) : Prop where
  /-- The integrand is literally predictable for the declared filtration. -/
  isStronglyPredictable : IsStronglyPredictable ℱ H
  /-- Almost every path is square integrable on every finite horizon. -/
  ae_memLp : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, MemLp (fun t ↦ H t ω) 2
    ((volume.restrict (Ioc 0 (T : ℝ))).comap ((↑) : ℝ≥0 → ℝ))

/-- Finite pathwise Brownian energy on all horizons survives an absolutely continuous
change of measure, on the same filtration. No moment or probability hypothesis is needed. -/
theorem LocallyBrownianIntegrable.mono_ac {Q : Measure Ω}
    (hH : LocallyBrownianIntegrable ℱ P H) (hQP : Q ≪ P) : LocallyBrownianIntegrable ℱ Q H :=
  ⟨hH.isStronglyPredictable, hQP.ae_le hH.ae_memLp⟩

/-- Equivalent measures have the same predictable pathwise-square-energy domain. Unlike
expected-square-energy membership, this needs no bound on either Radon–Nikodym density. -/
theorem locallyBrownianIntegrable_iff_of_mutuallyAbsolutelyContinuous {Q : Measure Ω}
    (hPQ : P ≪ Q) (hQP : Q ≪ P) :
    LocallyBrownianIntegrable ℱ P H ↔ LocallyBrownianIntegrable ℱ Q H :=
  ⟨fun h ↦ h.mono_ac hQP, fun h ↦ h.mono_ac hPQ⟩

/-- A single a.e. statement for all finite horizons is equivalent to a separate a.e.
statement for each integer horizon, together with predictability. -/
theorem locallyBrownianIntegrable_iff_nat : LocallyBrownianIntegrable ℱ P H ↔
    IsStronglyPredictable ℱ H ∧ ∀ n : ℕ, ∀ᵐ ω ∂P,
      MemLp (fun t ↦ H t ω) 2
        ((volume.restrict (Ioc 0 (n : ℝ))).comap ((↑) : ℝ≥0 → ℝ)) := by
  constructor
  · intro h
    exact ⟨h.isStronglyPredictable, fun n ↦ h.ae_memLp.mono fun ω hω ↦ hω n⟩
  · rintro ⟨hp, hn⟩
    refine ⟨hp, ?_⟩
    filter_upwards [ae_all_iff.2 hn] with ω hω
    intro T
    obtain ⟨n, hn⟩ := exists_nat_ge (T : ℝ)
    have hmeasure :
        (volume.restrict (Ioc 0 (T : ℝ))).comap ((↑) : ℝ≥0 → ℝ) ≤
          (volume.restrict (Ioc 0 (n : ℝ))).comap ((↑) : ℝ≥0 → ℝ) := by
      rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc,
        ← NNReal.coe_natCast n, Measure.comap_coe_nnreal_restrict_Ioc]
      exact Measure.restrict_mono_set _ (Ioc_subset_Ioc_right (by exact_mod_cast hn))
    exact (hω n).mono_measure hmeasure

/-- The finite expected square energy of a Brownian-integrable integrand, for Lebesgue time
`TauCeti.Probability.timeMeasure T` on `(0,T]` times `P`. -/
theorem BrownianIntegrable.memLp_timeMeasure (h : BrownianIntegrable ℱ P H) (T : ℝ≥0) :
    MemLp (Function.uncurry H) 2 ((Probability.timeMeasure T).prod P) := by
  simpa only [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc,
    Probability.timeMeasure_def] using h.memLp T

/-- A predictable integrand with finite expected square energy for Lebesgue time
`TauCeti.Probability.timeMeasure T` on `(0,T]` times `P`, on every finite horizon, is
Brownian-integrable. -/
theorem _root_.MeasureTheory.IsStronglyPredictable.brownianIntegrable_of_memLp_timeMeasure
    (hH : IsStronglyPredictable ℱ H)
    (hH₂ : ∀ T : ℝ≥0, MemLp (Function.uncurry H) 2 ((Probability.timeMeasure T).prod P)) :
    BrownianIntegrable ℱ P H where
  isStronglyPredictable := hH
  memLp T := by
    simpa only [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc,
      Probability.timeMeasure_def] using hH₂ T

/-- For Brownian-integrable `H` and `K`, the time integral `∫_(0,t] H K` of their product is
integrable for `P`. -/
theorem BrownianIntegrable.integrable_integral_mul_timeMeasure [SFinite P]
    (hH : BrownianIntegrable ℱ P H) (hK : BrownianIntegrable ℱ P K) (t : ℝ≥0) :
    Integrable (fun ω ↦ ∫ r, H r ω * K r ω ∂Probability.timeMeasure t) P :=
  ((hH.memLp_timeMeasure t).integrable_mul (hK.memLp_timeMeasure t)).integral_prod_right

/-- Almost every path of a locally Brownian-integrable integrand is square integrable for
`TauCeti.Probability.timeMeasure T` on every finite horizon. -/
theorem LocallyBrownianIntegrable.ae_memLp_timeMeasure
    (h : LocallyBrownianIntegrable ℱ P H) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, MemLp (fun t ↦ H t ω) 2 (Probability.timeMeasure T) := by
  filter_upwards [h.ae_memLp] with ω hω T
  simpa only [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc,
    Probability.timeMeasure_def] using hω T

/-- A predictable integrand almost every path of which is square integrable for
`TauCeti.Probability.timeMeasure T` on every finite horizon is locally Brownian-integrable. -/
theorem _root_.MeasureTheory.IsStronglyPredictable.locallyBrownianIntegrable_of_ae_memLp_timeMeasure
    (hH : IsStronglyPredictable ℱ H)
    (hH₂ : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, MemLp (fun t ↦ H t ω) 2 (Probability.timeMeasure T)) :
    LocallyBrownianIntegrable ℱ P H where
  isStronglyPredictable := hH
  ae_memLp := by
    filter_upwards [hH₂] with ω hω T
    simpa only [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc,
      Probability.timeMeasure_def] using hω T

/-- Finite expected energy on every finite horizon gives finite pathwise energy on all
finite horizons simultaneously. -/
theorem BrownianIntegrable.locallyBrownianIntegrable [SFinite P]
    (h : BrownianIntegrable ℱ P H) :
    LocallyBrownianIntegrable ℱ P H := by
  refine locallyBrownianIntegrable_iff_nat.2 ⟨h.isStronglyPredictable, fun n ↦ ?_⟩
  exact ((h.memLp n).comp_measurePreserving
    (Measure.measurePreserving_swap (μ := P) (ν := _))).ae_memLp_prod_right

/-- `BrownianIntegrable` expressed as `L²` membership for the trimmed predictable measure
`ℱ.predictableMeasure P T`. -/
theorem BrownianIntegrable.memLp_predictableMeasure (h : BrownianIntegrable ℱ P H) (T : ℝ≥0) :
    MemLp (Function.uncurry H) 2 (ℱ.predictableMeasure P T) :=
  (ℱ.memLp_predictableMeasure_iff P h.isStronglyPredictable T 2).mpr (h.memLp_timeMeasure T)

/-- An integrand is `BrownianIntegrable` exactly when it is predictable and square integrable for
the trimmed predictable measure `ℱ.predictableMeasure P T` on every finite horizon `T`. -/
theorem brownianIntegrable_iff_memLp_predictableMeasure :
    BrownianIntegrable ℱ P H ↔ IsStronglyPredictable ℱ H ∧
      ∀ T : ℝ≥0, MemLp (Function.uncurry H) 2 (ℱ.predictableMeasure P T) := by
  exact ⟨fun h ↦ ⟨h.isStronglyPredictable, h.memLp_predictableMeasure⟩,
    fun ⟨hp, h⟩ ↦ hp.brownianIntegrable_of_memLp_timeMeasure fun T ↦
      (ℱ.memLp_predictableMeasure_iff P hp T 2).mp (h T)⟩

/-- For a Brownian-integrable integrand, integrating the elapsed square energy over `(s, t]`
and an `ℱ s`-measurable event `A` equals the predictable-measure set integral over `Ioc s t ×ˢ A`
at any horizon `T ≥ t`. -/
theorem BrownianIntegrable.setIntegral_sq_timeMeasure_sub [SFinite P]
    (hH : BrownianIntegrable ℱ P H) {s t T : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T)
    {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    ∫ ω in A, ((∫ r, H r ω ^ 2 ∂Probability.timeMeasure t) -
      ∫ r, H r ω ^ 2 ∂Probability.timeMeasure s) ∂P =
      ∫ p in Ioc s t ×ˢ A, H p.fst p.snd ^ 2 ∂ℱ.predictableMeasure P T := by
  have hsT : s ≤ T := hst.trans htT
  have hsec : ∀ᵐ ω ∂P,
      ((∫ r, H r ω ^ 2 ∂Probability.timeMeasure t) -
        ∫ r, H r ω ^ 2 ∂Probability.timeMeasure s) =
        ∫ r in Ioc s t, H r ω ^ 2 ∂Probability.timeMeasure T := by
    filter_upwards [hH.locallyBrownianIntegrable.ae_memLp_timeMeasure] with ω hω
    have hHT : IntegrableOn (fun r ↦ H r ω ^ 2) (Ioc 0 t) (Probability.timeMeasure T) := by
      have h : Integrable (fun r ↦ H r ω ^ 2) (Probability.timeMeasure t) := (hω t).integrable_sq
      rwa [← Probability.timeMeasure_restrict_of_le htT] at h
    rw [← Probability.timeMeasure_restrict_of_le htT,
      ← Probability.timeMeasure_restrict_of_le hsT,
      ← setIntegral_sdiff measurableSet_Ioc hHT (Ioc_subset_Ioc_right hst),
      Set.Ioc_sdiff_Ioc_of_le zero_le]
  have hprod_int : IntegrableOn (fun z : Ω × ℝ≥0 ↦ H z.2 z.1 ^ 2)
      (A ×ˢ Ioc s t) (P.prod (Probability.timeMeasure T)) :=
    ((hH.memLp_timeMeasure T).comp_measurePreserving
      (Measure.measurePreserving_swap (μ := P) (ν := Probability.timeMeasure T))).integrable_sq
      |>.integrableOn
  have hmeas_ind : StronglyMeasurable[ℱ.predictable]
      ((Ioc s t ×ˢ A).indicator (fun p : ℝ≥0 × Ω ↦ H p.1 p.2 ^ 2)) :=
    (hH.isStronglyPredictable.pow 2).indicator (measurableSet_predictable_Ioc_prod s t hA)
  calc
    ∫ ω in A, ((∫ r, H r ω ^ 2 ∂Probability.timeMeasure t) -
        ∫ r, H r ω ^ 2 ∂Probability.timeMeasure s) ∂P
      = ∫ ω in A, ∫ r in Ioc s t, H r ω ^ 2 ∂Probability.timeMeasure T ∂P :=
        setIntegral_congr_ae (ℱ.le s A hA) (hsec.mono fun _ hω _ ↦ hω)
    _ = ∫ z in A ×ˢ Ioc s t, H z.snd z.fst ^ 2 ∂P.prod (Probability.timeMeasure T) :=
        (setIntegral_prod (fun z : Ω × ℝ≥0 ↦ H z.2 z.1 ^ 2) hprod_int).symm
    _ = ∫ p in Ioc s t ×ˢ A, H p.fst p.snd ^ 2 ∂(Probability.timeMeasure T).prod P :=
        setIntegral_prod_swap (Ioc s t) A (fun p : ℝ≥0 × Ω ↦ H p.1 p.2 ^ 2)
    _ = ∫ p in Ioc s t ×ˢ A, H p.fst p.snd ^ 2 ∂ℱ.predictableMeasure P T := by
        rw [← integral_indicator (measurableSet_Ioc.prod (ℱ.le s A hA)),
          ← ℱ.integral_predictableMeasure P hmeas_ind T,
          integral_indicator (measurableSet_predictable_Ioc_prod s t hA)]

/-- The expected-energy domain is closed under addition. -/
theorem BrownianIntegrable.add (hH : BrownianIntegrable ℱ P H)
    (hK : BrownianIntegrable ℱ P K) :
    BrownianIntegrable ℱ P (fun t ω ↦ H t ω + K t ω) :=
  ⟨hH.isStronglyPredictable.add hK.isStronglyPredictable,
    fun T ↦ (hH.memLp T).add (hK.memLp T)⟩

/-- The pathwise-energy domain is closed under addition. -/
theorem LocallyBrownianIntegrable.add (hH : LocallyBrownianIntegrable ℱ P H)
    (hK : LocallyBrownianIntegrable ℱ P K) :
    LocallyBrownianIntegrable ℱ P (fun t ω ↦ H t ω + K t ω) := by
  refine ⟨hH.isStronglyPredictable.add hK.isStronglyPredictable, ?_⟩
  filter_upwards [hH.ae_memLp, hK.ae_memLp] with ω hω kω
  exact fun T ↦ (hω T).add (kω T)

/-- Scaling preserves finite expected square energy. -/
theorem BrownianIntegrable.const_mul (h : BrownianIntegrable ℱ P H) (c : ℝ) :
    BrownianIntegrable ℱ P (fun t ω ↦ c * H t ω) :=
  ⟨h.isStronglyPredictable.const_mul c, fun T ↦ (h.memLp T).const_mul c⟩

/-- Multiplication by a predictable process that is essentially bounded on every finite
horizon preserves finite expected square energy. -/
theorem BrownianIntegrable.mul (hH : BrownianIntegrable ℱ P H)
    (hK : IsStronglyPredictable ℱ K)
    (hb : ∀ T : ℝ≥0, MemLp (Function.uncurry K) ∞
      (((volume.restrict (Ioc 0 (T : ℝ))).comap ((↑) : ℝ≥0 → ℝ)).prod P)) :
    BrownianIntegrable ℱ P (fun t ω ↦ H t ω * K t ω) :=
  ⟨hH.isStronglyPredictable.mul hK, fun T ↦ (hH.memLp T).mul (hb T)⟩

/-- Multiplication by a uniformly bounded predictable process preserves finite expected
square energy. -/
theorem BrownianIntegrable.mul_of_bound (hH : BrownianIntegrable ℱ P H)
    (hK : IsStronglyPredictable ℱ K) (C : ℝ) (hb : ∀ t ω, ‖K t ω‖ ≤ C) :
    BrownianIntegrable ℱ P (fun t ω ↦ H t ω * K t ω) :=
  hH.mul hK fun _ ↦ memLp_top_of_bound
    (hK.mono ℱ.predictable_le_prod).aestronglyMeasurable C
    (Eventually.of_forall fun z ↦ hb z.1 z.2)

/-- Scaling preserves finite pathwise square energy. -/
theorem LocallyBrownianIntegrable.const_mul (h : LocallyBrownianIntegrable ℱ P H) (c : ℝ) :
    LocallyBrownianIntegrable ℱ P (fun t ω ↦ c * H t ω) :=
  ⟨h.isStronglyPredictable.const_mul c,
    h.ae_memLp.mono fun _ hω T ↦ (hω T).const_mul c⟩

/-- Restriction to a predictable set preserves finite expected square energy. -/
theorem BrownianIntegrable.indicator (hH : BrownianIntegrable ℱ P H)
    {A : Set (ℝ≥0 × Ω)} (hA : MeasurableSet[ℱ.predictable] A) :
    BrownianIntegrable ℱ P (fun t ω ↦ A.indicator (Function.uncurry H) (t, ω)) := by
  refine ⟨hH.isStronglyPredictable.indicator hA, fun T ↦ ?_⟩
  exact (hH.memLp T).indicator (ℱ.predictable_le_prod A hA).nullMeasurableSet

/-- Restricting an integrand to `(s, ∞)` preserves finite expected square energy. -/
theorem BrownianIntegrable.indicator_Ioi (hH : BrownianIntegrable ℱ P H) (s : ℝ≥0) :
    BrownianIntegrable ℱ P (fun u ω ↦ (Ioi s).indicator (H · ω) u) := by
  have heq : (fun u ω ↦ (Ioi s).indicator (H · ω) u) =
      fun u ω ↦ ((Ioi s ×ˢ (univ : Set Ω)).indicator (Function.uncurry H)) (u, ω) := by
    ext u ω
    by_cases hu : s < u <;> simp [hu]
  rw [heq]
  exact hH.indicator (measurableSet_predictable_Ioi_prod (i := s) MeasurableSet.univ)

/-- Restriction to a predictable set preserves finite pathwise square energy. -/
theorem LocallyBrownianIntegrable.indicator (hH : LocallyBrownianIntegrable ℱ P H)
    {A : Set (ℝ≥0 × Ω)} (hA : MeasurableSet[ℱ.predictable] A) :
    LocallyBrownianIntegrable ℱ P (fun t ω ↦ A.indicator (Function.uncurry H) (t, ω)) := by
  refine ⟨hH.isStronglyPredictable.indicator hA, ?_⟩
  filter_upwards [hH.ae_memLp] with ω hω
  intro T
  exact (hω T).indicator ((ℱ.predictable_le_prod A hA).preimage
    (measurable_id.prodMk measurable_const)).nullMeasurableSet

/-- Product-a.e. replacement preserves the expected-energy domain, provided the new
representative is predictable. -/
theorem BrownianIntegrable.congr (h : BrownianIntegrable ℱ P H)
    (hK : IsStronglyPredictable ℱ K)
    (heq : ∀ T : ℝ≥0, Function.uncurry H =ᵐ[
      ((volume.restrict (Ioc 0 (T : ℝ))).comap ((↑) : ℝ≥0 → ℝ)).prod P]
        Function.uncurry K) : BrownianIntegrable ℱ P K :=
  ⟨hK, fun T ↦ (h.memLp T).ae_eq (heq T)⟩

/-- A.e.-in-time replacement on almost every path preserves the pathwise-energy domain,
provided the new representative is predictable. No s-finiteness assumption is needed. -/
theorem LocallyBrownianIntegrable.congr (h : LocallyBrownianIntegrable ℱ P H)
    (hK : IsStronglyPredictable ℱ K)
    (heq : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, (fun t ↦ H t ω) =ᵐ[
      (volume.restrict (Ioc 0 (T : ℝ))).comap ((↑) : ℝ≥0 → ℝ)] (fun t ↦ K t ω)) :
    LocallyBrownianIntegrable ℱ P K := by
  refine ⟨hK, ?_⟩
  filter_upwards [h.ae_memLp, heq] with ω hω heqω
  exact fun T ↦ (hω T).ae_eq (heqω T)

/-- For s-finite `P`, product-a.e. replacement preserves the pathwise-energy domain,
provided the new representative is predictable. -/
theorem LocallyBrownianIntegrable.congr_prod [SFinite P] (h : LocallyBrownianIntegrable ℱ P H)
    (hK : IsStronglyPredictable ℱ K)
    (heq : ∀ T : ℝ≥0, Function.uncurry H =ᵐ[
      ((volume.restrict (Ioc 0 (T : ℝ))).comap ((↑) : ℝ≥0 → ℝ)).prod P]
        Function.uncurry K) : LocallyBrownianIntegrable ℱ P K := by
  refine locallyBrownianIntegrable_iff_nat.2 ⟨hK, fun n ↦ ?_⟩
  have heq' := Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := P) (ν := _)).quasiMeasurePreserving.ae_eq_comp
      (heq n))
  filter_upwards [h.ae_memLp, heq'] with ω hω heqω
  exact (hω n).ae_eq heqω

/-- A time-constant finite random variable belongs to the pathwise domain exactly when it
is initial-measurable. No moment assumption is required. -/
@[simp]
theorem locallyBrownianIntegrable_const_iff {ξ : Ω → ℝ} :
    LocallyBrownianIntegrable ℱ P (fun _ ω ↦ ξ ω) ↔ StronglyMeasurable[ℱ 0] ξ := by
  constructor
  · intro h
    exact h.isStronglyPredictable.stronglyAdapted 0
  · intro hξ
    refine ⟨?_, Eventually.of_forall fun ω T ↦ memLp_const (ξ ω)⟩
    have ha : StronglyAdapted ℱ (fun _ ω ↦ ξ ω) :=
      fun t ↦ hξ.mono (ℱ.mono (bot_le : 0 ≤ t))
    exact ha.isStronglyPredictable_of_continuous (fun _ ↦ continuous_const)

/-- A time-constant random variable belongs to the expected-energy domain exactly when it
is initial-measurable and square integrable. Compared with `locallyBrownianIntegrable_const_iff`,
this adds the moment condition `MemLp ξ 2 P`.

Not a `simp` lemma: on the right-hand side, `simp` tries `MeasureTheory.MemLp.of_discrete`, whose
`DiscreteMeasurableSpace Ω` instance search times out for a general `Ω`. -/
theorem brownianIntegrable_const_iff [SFinite P] {ξ : Ω → ℝ} :
    BrownianIntegrable ℱ P (fun _ ω ↦ ξ ω) ↔
      StronglyMeasurable[ℱ 0] ξ ∧ MemLp ξ 2 P := by
  constructor
  · intro h
    refine ⟨h.isStronglyPredictable.stronglyAdapted 0, ?_⟩
    -- A unit time interval has positive mass, so an a.e. square-integrable section exists.
    have hmass : (volume.restrict (Ioc 0 (1 : ℝ))).comap
        ((↑) : ℝ≥0 → ℝ) univ = 1 := by
      rw [← NNReal.coe_zero, ← NNReal.coe_one, Measure.comap_coe_nnreal_restrict_Ioc,
        Measure.restrict_apply_univ, ← TauCeti.nnvolume_def]
      simp
    have : NeZero ((volume.restrict (Ioc 0 (1 : ℝ))).comap ((↑) : ℝ≥0 → ℝ)) :=
      ⟨fun hz ↦ by simp [hz] at hmass⟩
    have hsec : ∀ᵐ _ ∂(volume.restrict (Ioc 0 (1 : ℝ))).comap
        ((↑) : ℝ≥0 → ℝ), MemLp ξ 2 P := by
      simpa only [NNReal.coe_one, Function.uncurry_apply_pair] using
        (h.memLp 1).ae_memLp_prod_right
    obtain ⟨_, hξ⟩ := hsec.exists
    exact hξ
  · rintro ⟨hξ, hξ₂⟩
    exact ⟨((locallyBrownianIntegrable_const_iff (P := P)).2 hξ).isStronglyPredictable,
      fun _ ↦ hξ₂.comp_snd _⟩

/-- An indicator on `(s, u]` with an `ℱ s`-measurable, square-integrable height belongs to
the expected-energy domain. -/
theorem brownianIntegrable_indicator_Ioc [SFinite P] {s u : ℝ≥0} {ξ : Ω → ℝ}
    (hξ : StronglyMeasurable[ℱ s] ξ) (hξ₂ : MemLp ξ 2 P) :
    BrownianIntegrable ℱ P (fun t ω ↦ (Ioc s u).indicator (fun _ ↦ ξ ω) t) :=
  IsStronglyPredictable.brownianIntegrable_of_memLp_timeMeasure
    (ℱ.stronglyMeasurable_indicator_Ioc_predictable s u hξ) fun T ↦
      (ℱ.memLp_predictableMeasure_iff P
        (ℱ.stronglyMeasurable_indicator_Ioc_predictable s u hξ) T 2).mp
        (ℱ.memLp_indicator_Ioc_predictableMeasure T s u hξ hξ₂)

/-- A deterministic measurable function that is square integrable on every finite horizon belongs
to the expected-energy domain. -/
theorem brownianIntegrable_fst [IsFiniteMeasure P] {h : ℝ≥0 → ℝ}
    (hm : Measurable h) (hLp : ∀ T : ℝ≥0, MemLp h 2 (Probability.timeMeasure T)) :
    BrownianIntegrable ℱ P (fun t _ ↦ h t) := by
  refine IsStronglyPredictable.brownianIntegrable_of_memLp_timeMeasure ?_ fun T ↦ ?_
  · simpa only [IsStronglyPredictable, Function.uncurry_def, Function.comp_def] using
      hm.stronglyMeasurable.comp_measurable ℱ.measurable_fst_predictable
  · simpa only [Function.uncurry_def] using (hLp T).comp_fst P

open scoped InnerProductSpace in
/-- If a predictable process `X` with values in a real inner-product space has finite expected
square energy on every finite horizon, then its pairing `⟪v, X⟫` with a fixed vector `v` is
Brownian-integrable. -/
theorem _root_.MeasureTheory.IsStronglyPredictable.brownianIntegrable_const_inner {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {X : ℝ≥0 → Ω → E}
    (hX : IsStronglyPredictable ℱ X)
    (hX₂ : ∀ T : ℝ≥0, MemLp (Function.uncurry X) 2 ((Probability.timeMeasure T).prod P)) (v : E) :
    BrownianIntegrable ℱ P fun t ω ↦ ⟪v, X t ω⟫_ℝ :=
  IsStronglyPredictable.brownianIntegrable_of_memLp_timeMeasure
    (hX.continuous_comp (continuous_const.inner continuous_id)) fun T ↦ (hX₂ T).const_inner v

/-- Left-measurable `L²` heights on any finite deterministic grid produce an integrand in the
expected-square-energy domain `BrownianIntegrable ℱ P`, for any `SFinite` measure `P` and with no
monotonicity assumption on the grid. -/
theorem BrownianIntegrable.simpleHolding [SFinite P] {n : ℕ} {τ : ℕ → ℝ≥0} {a : ℕ → Ω → ℝ}
    (ha : ∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j))
    (ha₂ : ∀ j < n, MemLp (a j) 2 P) :
    BrownianIntegrable ℱ P (Finance.simpleHolding τ n a) :=
  (Finance.isStronglyPredictable_simpleHolding ha).brownianIntegrable_of_memLp_timeMeasure fun T ↦
    (ℱ.memLp_predictableMeasure_iff P (Finance.isStronglyPredictable_simpleHolding ha) T 2).mp
      (Finance.memLp_simpleHolding_predictableMeasure ha ha₂ T)

/-- Bounded left-measurable heights on any finite deterministic grid produce an integrand in
`BrownianIntegrable ℱ P` on a finite measure space `P`. -/
theorem BrownianIntegrable.simpleHolding_of_bdd [IsFiniteMeasure P]
    {n : ℕ} {τ : ℕ → ℝ≥0} {a : ℕ → Ω → ℝ}
    (ha : ∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j))
    (hb : ∀ j < n, ∃ C, ∀ ω, ‖a j ω‖ ≤ C) :
    BrownianIntegrable ℱ P (Finance.simpleHolding τ n a) :=
  BrownianIntegrable.simpleHolding ha fun j hj ↦
    let ⟨C, hC⟩ := hb j hj
    MemLp.of_bound ((ha j hj).mono (ℱ.le _)).aestronglyMeasurable C (.of_forall hC)

/-- **A criterion for Brownian integrability.** A predictable version of a process whose second
moments are bounded on every finite horizon is Brownian-integrable. -/
theorem _root_.MeasureTheory.IsStronglyPredictable.brownianIntegrable_of_ae_eq_of_lintegral_sq_le
    [SFinite P] {V : ℝ≥0 → Ω → ℝ} (hH : IsStronglyPredictable ℱ H)
    (hHV : ∀ T, Function.uncurry V =ᵐ[(Probability.timeMeasure T).prod P] Function.uncurry H)
    (hb : ∀ T : ℝ≥0, ∃ C : ℝ≥0, ∀ t ∈ Set.Ioc 0 T, ∫⁻ ω, ‖V t ω‖ₑ ^ 2 ∂P ≤ C) :
    BrownianIntegrable ℱ P H := by
  refine hH.brownianIntegrable_of_memLp_timeMeasure fun T ↦ ?_
  obtain ⟨C, hC⟩ := hb T
  have hm : AEStronglyMeasurable (Function.uncurry H) ((Probability.timeMeasure T).prod P) :=
    (hH.mono ℱ.predictable_le_prod).aestronglyMeasurable
  have hle : ∫⁻ p, ‖Function.uncurry H p‖ₑ ^ 2 ∂(Probability.timeMeasure T).prod P ≤ C * T := by
    rw [lintegral_congr_ae ((hHV T).mono fun p hp ↦ by rw [← hp]),
      lintegral_prod _ ((hm.congr (hHV T).symm).aemeasurable.eNorm.pow_const 2)]
    exact Probability.lintegral_timeMeasure_le hC
  exact hm.memLp_two_iff_lintegral_enorm_sq_lt_top.2
    (hle.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.coe_lt_top))

/-- For a finite measure, a uniformly bounded predictable process is Brownian-integrable. -/
theorem _root_.MeasureTheory.IsStronglyPredictable.brownianIntegrable_of_bound [IsFiniteMeasure P]
    (hH : IsStronglyPredictable ℱ H) (C : ℝ) (hC : ∀ t ω, ‖H t ω‖ ≤ C) :
    BrownianIntegrable ℱ P H :=
  hH.brownianIntegrable_of_memLp_timeMeasure fun _ ↦
    .of_bound (hH.mono ℱ.predictable_le_prod).aestronglyMeasurable C
      (ae_of_all _ fun z ↦ hC z.1 z.2)

/-- For a finite measure, a bounded Borel function of a predictable process is
Brownian-integrable. -/
theorem _root_.MeasureTheory.IsStronglyPredictable.brownianIntegrable_comp [IsFiniteMeasure P]
    (hH : IsStronglyPredictable ℱ H) {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ x, ‖g x‖ ≤ C) : BrownianIntegrable ℱ P fun t ω ↦ g (H t ω) :=
  IsStronglyPredictable.brownianIntegrable_of_bound (hg.comp hH.measurable).stronglyMeasurable C
    fun _ _ ↦ hC _

end TauCeti
