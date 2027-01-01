/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Martingale.Basic
public import TauCeti.Probability.Process.Filtration.Comp
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import TauCeti.MeasureTheory.Function.AEStronglyMeasurable
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Independence.Integration
import TauCeti.Probability.Process.Adapted
import TauCeti.Probability.Process.Filtration.RightCont

/-!
# Martingale closure properties, division by a process, norms, and submartingale bounds

`MeasureTheory.StronglyAdapted.martingale_iff_setIntegral_eq` characterizes martingales
among adapted integrable processes by equality of set integrals at two dates. This is useful
for transporting martingales between measures without comparing conditional-expectation
representatives. An adapted integrable process whose increments are centered given the past is a
martingale (`MeasureTheory.StronglyAdapted.martingale_of_condExp_sub_eq_zero`).

An adapted integrable process whose increments are independent of the past becomes a martingale
when its mean is subtracted (`MeasureTheory.StronglyAdapted.martingale_sub_integral_of_indep_sub`).

`MeasureTheory.submartingale_nat_of_le_condExp_succ` and
`MeasureTheory.supermartingale_nat_of_condExp_succ_le` extend the one-step criteria from
`Mathlib.Probability.Martingale.Basic` to arbitrary measures.

Closure properties of martingales, including building blocks of the elementary stochastic
integral:

* multiplying a martingale by a random scalar measurable at every time preserves the
  martingale property when the products are integrable, in particular for bounded scalars
  (`MeasureTheory.Martingale.smul_of_stronglyMeasurable`, `MeasureTheory.Martingale.bdd_smul`);
* pairing a later martingale value with a function known at time `i`, through a continuous bilinear
  map, and conditioning on `ℱ i` replaces the later value by the value at time `i`
  (`MeasureTheory.Martingale.condExp_bilin_left`);
* restricting a martingale to an event measurable at every time preserves the martingale
  property (`MeasureTheory.Martingale.indicator`; `MeasureTheory.Submartingale.indicator` for
  submartingales), and so does restricting the measure to such an event when the measure is
  σ-finite on every level (`MeasureTheory.Martingale.restrict`);
* a martingale `X` with values in a Banach space, frozen at a fixed date `w`, `t ↦ X (min w t)`,
  is a martingale (`MeasureTheory.Martingale.const_min`);
* if a Banach-valued martingale vanishes up to a date `r`, then pairing it by a continuous bilinear
  map with a random variable known at time `r` gives a martingale, provided every pairing is
  integrable, as it is for a bounded random variable
  (`MeasureTheory.Martingale.bilin_left_of_eq_zero`); for real martingales and multiplication this
  is `MeasureTheory.Martingale.mul_left_of_eq_zero`.

Together they show that a position chosen at `r`, times the change of a martingale over
`(r, r']`, is a martingale whenever this product is integrable at the final date `r'`. For a
Banach-valued martingale and a position paired with it by a continuous bilinear map, this is
`MeasureTheory.Martingale.bilin_min_sub_min`.

A martingale can be moved to another measure space: a process on the target of a measurable map
`π` that is adapted to a filtration whose pullback along `π` lies in the original one, and
whose composition with `π` is a martingale, is a martingale for the image measure
(`MeasureTheory.Martingale.map`). Conversely, a martingale for `μ` restricted to a measurable set
`s` of finite measure is a martingale on the subtype `s` for the pulled back filtration and measure
(`MeasureTheory.Martingale.comp_subtypeVal`). Scaling the measure by a finite constant preserves
σ-finiteness relative to a filtration (an instance) and martingales on σ-finite filtrations
(`MeasureTheory.Martingale.smul_measure`), and a process that is a martingale for two measures, each
σ-finite on every level, is a martingale for their sum (`MeasureTheory.Martingale.add_measure`).
Combining these, a martingale for
a finite measure whose levels up to time `n` take finitely many values factors, up to time `n`,
through a measurable map onto some `Fin N`, for the image measure
(`MeasureTheory.Martingale.exists_fin_factor_of_finite_range`), and for a nonzero finite measure
also for a probability measure on `Fin N` that scales all `Lᵖ` norms by a common factor
(`MeasureTheory.Martingale.exists_fin_probability_factor_of_finite_range`). On a finite
sample space a finite horizon also admits a martingale in a finite-dimensional subspace,
with the same filtration and values
(`MeasureTheory.Martingale.exists_finiteDimensional_martingale_up_to`).

The following results need only a preordered time index. An adapted integrable process which is
almost surely nondecreasing is a submartingale
(`MeasureTheory.StronglyAdapted.submartingale_of_ae_le`), and one which is almost surely
nonincreasing is a supermartingale (`MeasureTheory.StronglyAdapted.supermartingale_of_ae_ge`). The
values of a martingale are integrable,
also when the codomain is not complete (`MeasureTheory.Martingale.integrable'`).
Sampling along a monotone time map
preserves martingales, supermartingales, and submartingales with respect to the sampled
filtration (`MeasureTheory.Martingale.comp`, `MeasureTheory.Supermartingale.comp`, and
`MeasureTheory.Submartingale.comp`). On a partially ordered time index, subtracting an integrable
random variable known just after `t` from a submartingale gives a submartingale at the times after
`t` (`MeasureTheory.Submartingale.sub_const_Ioi`). The norm of a Banach-valued
martingale is a submartingale (`MeasureTheory.Martingale.norm`), a continuous linear map between
Banach spaces sends martingales to martingales (`ContinuousLinearMap.martingale_comp`), and raising
an almost everywhere nonnegative real submartingale — in particular the norm of a Banach-valued
martingale — to an integrable power `p ≥ 1` gives a submartingale
(`MeasureTheory.Submartingale.rpow` and `MeasureTheory.Martingale.norm_rpow`). For a real
submartingale, multiplication by a nonnegative position known at an earlier date preserves the
expectation inequality when both products are integrable
(`MeasureTheory.Submartingale.integral_mul_le`).
In particular, positions need not be bounded. A strategy holding one unit or nothing between times
`r` and `t` gains on average at most the mean increment of the submartingale from `r` to `t`
(`MeasureTheory.Submartingale.integral_sum_indicator_sub_le`). For levels `b ≤ a`, the positive
part of a real submartingale minus `a` lies below the conditional expectation of the positive part
of its later value minus `b` (`MeasureTheory.Submartingale.max_sub_le_condExp`). A predictable
height times a later martingale increment has mean zero when the product is integrable
(`MeasureTheory.Martingale.integral_mul_sub_eq_zero`), with a Banach-valued scalar-action form
`MeasureTheory.Martingale.integral_smul_sub_eq_zero` and a form for any continuous bilinear pairing
`MeasureTheory.Martingale.integral_bilin_sub_eq_zero`. Martingale values inherit deterministic
norm bounds and, for `p ≥ 1`, Lᵖ integrability from later values
(`MeasureTheory.Martingale.ae_norm_le_of_le`, `MeasureTheory.Martingale.memLp_of_le`), and for
`p ≥ 1` their `Lᵖ` seminorms increase with time (`MeasureTheory.Martingale.eLpNorm_monotone`).
If two processes differ by a martingale and the first has strongly measurable values, so does the
second (`MeasureTheory.Martingale.stronglyMeasurable_of_sub`). If `N` is adapted and `‖N‖² - A` is
a martingale, then `A` is adapted
(`MeasureTheory.StronglyAdapted.adapted_of_martingale_norm_sq_sub`).
A Banach-valued martingale minus its value at the least time is a martingale
(`MeasureTheory.Martingale.sub_bot`).
A martingale value vanishes a.e. at any date whose filtration trim is not sigma-finite
(`MeasureTheory.Martingale.ae_eq_zero_of_not_sigmaFinite`).
Shorter increments with the same starting date inherit deterministic norm bounds
(`MeasureTheory.Martingale.ae_norm_sub_le_of_le`), whereas increments over any contained interval
inherit Lᵖ integrability for `p ≥ 1` from the containing increment
(`MeasureTheory.Martingale.memLp_sub_of_le`).
Nonnegative submartingale values inherit Lᵖ
integrability from later values for `p ≥ 1` (`MeasureTheory.Submartingale.memLp_of_le`). The `L¹`
norm of a real submartingale at a time where its expectation is nonnegative is at most twice its
`L¹` norm at any later time (`MeasureTheory.Submartingale.integral_norm_le_two_mul`).

If `V / N` is a martingale under `Q` for a real process `N`, then `V` is recovered from its value
at a later date `j` as `V i = N i * Q[V j / N j | ℱ i]` wherever `N i` does not vanish
(`MeasureTheory.Martingale.ae_eq_mul_condExp_div`), so two such processes agreeing at `j` agree at
every earlier date (`MeasureTheory.Martingale.ae_eq_of_ae_eq_of_div`). In finance `N` is a
numeraire, the first statement is the conditional pricing formula and the second the law of one
price.
-/

public section

noncomputable section

open Filter
open scoped ENNReal NNReal

namespace MeasureTheory

section OfSucc

variable {Ω E : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  {ℱ : Filtration ℕ m} {f : ℕ → Ω → E}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [PartialOrder E]
  [IsOrderedAddMonoid E] [ClosedIciTopology E] [IsOrderedModule ℝ E]

/-- A strongly adapted, integrable process indexed by `ℕ` is a submartingale if its
one-step conditional expectations dominate its current values almost surely. Unlike
`submartingale_nat`, this does not require the measure to be finite. -/
theorem submartingale_nat_of_le_condExp_succ (hadp : StronglyAdapted ℱ f)
    (hint : ∀ i, Integrable (f i) μ) (hf : ∀ i, f i ≤ᵐ[μ] μ[f (i + 1) | ℱ i]) :
    Submartingale f ℱ μ := by
  refine ⟨hadp, fun {i j} hij ↦ ?_, hint⟩
  by_cases hfin : SigmaFinite (μ.trim (ℱ.le i))
  · induction j, hij using Nat.le_induction with
    | base => rw [condExp_of_stronglyMeasurable (ℱ.le i) (hadp i) (hint i)]
    | succ k hik ih =>
      have : SigmaFinite (μ.trim (ℱ.le k)) := sigmaFiniteTrim_mono (ℱ.le k) (ℱ.mono hik)
      exact ih.trans ((condExp_mono (hint k) integrable_condExp (hf k)).trans
        (ℱ.condExp_condExp (f (k + 1)) hik).le)
  · simpa only [condExp_of_not_sigmaFinite (ℱ.le i) hfin] using hf i

/-- A strongly adapted, integrable process indexed by `ℕ` is a supermartingale if its
one-step conditional expectations are almost surely bounded above by its current values.
Unlike `supermartingale_nat`, this does not require the measure to be finite. -/
theorem supermartingale_nat_of_condExp_succ_le (hadp : StronglyAdapted ℱ f)
    (hint : ∀ i, Integrable (f i) μ) (hf : ∀ i, μ[f (i + 1) | ℱ i] ≤ᵐ[μ] f i) :
    Supermartingale f ℱ μ := by
  rw [← neg_neg f]
  refine (submartingale_nat_of_le_condExp_succ hadp.neg (fun i ↦ (hint i).neg) fun i ↦
    EventuallyLE.trans ?_ (condExp_neg ..).symm.le).neg
  filter_upwards [hf i] with x hx using neg_le_neg hx

end OfSucc

/-- The values of a martingale are integrable. Unlike `MeasureTheory.Martingale.integrable`, this
does not require the codomain to be complete. -/
theorem Martingale.integrable' {Ω ι E : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
    [Preorder ι] [NormedAddCommGroup E] [NormedSpace ℝ E] {ℱ : Filtration ι m} {X : ι → Ω → E}
    (hX : Martingale X ℱ μ) (t : ι) : Integrable (X t) μ := by
  -- otherwise the conditional expectation of `X t` would vanish, forcing `X t = 0`
  by_contra h
  have h0 := hX.condExp_ae_eq (le_refl t)
  rw [condExp_of_not_integrable h] at h0
  exact h ((integrable_zero _ _ _).congr h0)

section Sampling

variable {Ω ι κ E : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [Preorder ι] [Preorder κ] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ℱ : Filtration ι m} {X : ι → Ω → E} {τ : κ → ι}

/-- Sampling a martingale along a monotone map gives a martingale. -/
theorem Martingale.comp (hX : Martingale X ℱ μ) (hτ : Monotone τ) :
    Martingale (fun n ↦ X (τ n)) (ℱ.comp hτ) μ := by
  refine ⟨hX.stronglyAdapted.comp hτ, fun {i j} hij ↦ ?_⟩
  simpa only [Filtration.comp_apply] using hX.condExp_ae_eq (hτ hij)

/-- Sampling a supermartingale along a monotone map gives a supermartingale. -/
theorem Supermartingale.comp [LE E] (hX : Supermartingale X ℱ μ) (hτ : Monotone τ) :
    Supermartingale (fun n ↦ X (τ n)) (ℱ.comp hτ) μ := by
  refine ⟨hX.stronglyAdapted.comp hτ, fun {i j} hij ↦ ?_, fun i ↦ hX.integrable (τ i)⟩
  simpa only [Filtration.comp_apply] using hX.condExp_ae_le (hτ hij)

/-- Sampling a submartingale along a monotone map gives a submartingale. -/
theorem Submartingale.comp [LE E] (hX : Submartingale X ℱ μ) (hτ : Monotone τ) :
    Submartingale (fun n ↦ X (τ n)) (ℱ.comp hτ) μ := by
  refine ⟨hX.stronglyAdapted.comp hτ, fun {i j} hij ↦ ?_, fun i ↦ hX.integrable (τ i)⟩
  simpa only [Filtration.comp_apply] using hX.ae_le_condExp (hτ hij)

end Sampling

/-- A submartingale minus an integrable random variable known just after `t`, that is, measurable
for the right-continuous filtration at `t`, is a submartingale at the times after `t`. -/
theorem Submartingale.sub_const_Ioi {Ω ι E : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
    [PartialOrder ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Preorder E]
    [AddLeftMono E] {ℱ : Filtration ι m} [SigmaFiniteFiltration μ ℱ] {X : ι → Ω → E} {t : ι}
    {Z : Ω → E} (hX : Submartingale X ℱ μ) (hZ : StronglyMeasurable[ℱ.rightCont t] Z)
    (hZi : Integrable Z μ) :
    Submartingale (fun s : Set.Ioi t ↦ X s - Z)
      (ℱ.comp (Subtype.val_monotone (· ∈ Set.Ioi t))) μ := by
  have hZm (s : Set.Ioi t) : StronglyMeasurable[ℱ s] Z :=
    hZ.mono (ℱ.rightCont_le_of_lt s.property)
  refine (hX.comp (Subtype.val_monotone (· ∈ Set.Ioi t))).sub_martingale
    ⟨fun s ↦ ?_, fun {s u} _ ↦ ?_⟩
  · rw [Filtration.comp_apply]
    exact hZm s
  · rw [Filtration.comp_apply, condExp_of_stronglyMeasurable (ℱ.le s) (hZm s) hZi]

/-- An adapted integrable process which is almost surely nondecreasing between any two dates is a
submartingale. The process takes values in an ordered Banach space, for instance `ℝ`. -/
theorem StronglyAdapted.submartingale_of_ae_le {Ω ι E : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [Preorder ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [PartialOrder E] [ClosedIciTopology E] [IsOrderedAddMonoid E] [IsOrderedModule ℝ E]
    {ℱ : Filtration ι mΩ} [SigmaFiniteFiltration μ ℱ] {X : ι → Ω → E} (hX : StronglyAdapted ℱ X)
    (hint : ∀ t, Integrable (X t) μ) (hle : ∀ s t, s ≤ t → X s ≤ᵐ[μ] X t) :
    Submartingale X ℱ μ := by
  refine ⟨hX, fun {s t} hst ↦ ?_, hint⟩
  rw [← condExp_of_stronglyMeasurable (ℱ.le s) (hX s) (hint s)]
  exact condExp_mono (hint s) (hint t) (hle s t hst)

/-- An adapted integrable process which is almost surely nonincreasing between any two dates is a
supermartingale. The process takes values in an ordered Banach space, for instance `ℝ`. -/
theorem StronglyAdapted.supermartingale_of_ae_ge {Ω ι E : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [Preorder ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [PartialOrder E] [ClosedIciTopology E] [IsOrderedAddMonoid E] [IsOrderedModule ℝ E]
    {ℱ : Filtration ι mΩ} [SigmaFiniteFiltration μ ℱ] {X : ι → Ω → E} (hX : StronglyAdapted ℱ X)
    (hint : ∀ t, Integrable (X t) μ) (hge : ∀ s t, s ≤ t → X t ≤ᵐ[μ] X s) :
    Supermartingale X ℱ μ := by
  refine ⟨hX, fun {s t} hst ↦ ?_, hint⟩
  rw [← condExp_of_stronglyMeasurable (ℱ.le s) (hX s) (hint s)]
  exact condExp_mono (hint t) (hint s) (hge s t hst)

/-- An adapted integrable process is a martingale exactly when its integrals on every
event known at an earlier date are unchanged between the two dates. -/
theorem StronglyAdapted.martingale_iff_setIntegral_eq {Ω ι E : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [Preorder ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ι mΩ} [SigmaFiniteFiltration μ ℱ] {X : ι → Ω → E}
    (hX : StronglyAdapted ℱ X) (hint : ∀ t, Integrable (X t) μ) :
    Martingale X ℱ μ ↔ ∀ s t, s ≤ t → ∀ A, MeasurableSet[ℱ s] A →
      ∫ ω in A, X s ω ∂μ = ∫ ω in A, X t ω ∂μ := by
  refine ⟨fun h s t hst A hA ↦ h.setIntegral_eq hst hA, fun h ↦ ⟨hX, ?_⟩⟩
  intro s t hst
  exact (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hint t)
    (fun _ _ _ ↦ (hint s).integrableOn) (fun A hA _ ↦ h s t hst A hA)
    (hX s).aestronglyMeasurable).symm

/-- An adapted integrable process whose increments are centered given the past is a martingale.
This is `MeasureTheory.martingale_of_condExp_sub_eq_zero_nat` for an arbitrary time index, where
the increments between any two times are needed. -/
theorem StronglyAdapted.martingale_of_condExp_sub_eq_zero {Ω ι E : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [Preorder ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ι mΩ} [SigmaFiniteFiltration μ ℱ] {X : ι → Ω → E}
    (hX : StronglyAdapted ℱ X) (hint : ∀ t, Integrable (X t) μ)
    (h : ∀ ⦃s t⦄, s ≤ t → μ[X t - X s | ℱ s] =ᵐ[μ] 0) : Martingale X ℱ μ := by
  refine ⟨hX, fun {s t} hst ↦ ?_⟩
  filter_upwards [condExp_sub (hint t) (hint s) (ℱ s), h hst] with ω h1 h2
  rw [h1, Pi.sub_apply, condExp_of_stronglyMeasurable (ℱ.le s) (hX s) (hint s)] at h2
  exact sub_eq_zero.1 h2

/-- **Independent increments give a martingale.** Let `X` be an adapted integrable process
such that every increment `X t - X s`, `s ≤ t`, is independent of `ℱ s`. Then `X t - E[X t]` is a
martingale. The measure need not be finite: if it has infinite total mass, every `X t` vanishes
almost everywhere. -/
theorem StronglyAdapted.martingale_sub_integral_of_indep_sub {Ω ι E : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [Preorder ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {ℱ : Filtration ι mΩ} {X : ι → Ω → E} (hX : StronglyAdapted ℱ X)
    (hint : ∀ t, Integrable (X t) μ)
    (hindep : ∀ ⦃s t⦄, s ≤ t →
      ProbabilityTheory.Indep (.comap (X t - X s) inferInstance) (ℱ s) μ) :
    Martingale (fun t ω ↦ X t ω - ∫ ω, X t ω ∂μ) ℱ μ := by
  refine ⟨fun t ↦ (hX t).sub stronglyMeasurable_const, fun {s t} hst ↦ ?_⟩
  by_cases hμ : μ Set.univ = ∞
  · -- Independence of the zero increment from `ℱ u` forces `X u = 0` almost everywhere.
    have h₀ (u : ι) : (fun ω ↦ X u ω - ∫ ω, X u ω ∂μ) =ᵐ[μ] 0 := by
      have hu := (hindep (le_refl u)).symm.ae_eq_zero_of_measure_univ_eq_top hμ (hint u)
        (hX u).aestronglyMeasurable
      filter_upwards [hu] with ω hω
      simp [hω, integral_congr_ae hu]
    exact (condExp_congr_ae (h₀ t)).trans (condExp_zero.eventuallyEq.trans (h₀ s).symm)
  have : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.2 hμ⟩
  have hinc : μ[X t - X s | ℱ s] =ᵐ[μ] fun _ ↦ ∫ ω, (X t - X s) ω ∂μ :=
    (hindep hst).condExp_ae_eq_integral (ℱ.le s) ((hint t).sub (hint s)).1.comap_self
  filter_upwards [hinc, condExp_sub (hint t) (hint s) (ℱ s),
    condExp_sub (hint t) (integrable_const (∫ ω, X t ω ∂μ)) (ℱ s)] with ω h₁ h₂ h₃
  rw [h₂, Pi.sub_apply, condExp_of_stronglyMeasurable (ℱ.le s) (hX s) (hint s),
    integral_sub' (hint t) (hint s), sub_eq_sub_iff_sub_eq_sub] at h₁
  rw [← Pi.sub_def, h₃, Pi.sub_apply, condExp_const (ℱ.le s), h₁]

section Transfer

variable {Ω Ω' ι E : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} {μ : Measure Ω}
  [Preorder ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {ℱ : Filtration ι m} {X : ι → Ω → E}

/-- **Pushing a martingale forward.** Let `π : Ω → Ω'` be measurable and `𝒢` a filtration on `Ω'`
whose pullback along `π` is contained in `ℱ`. A process `Y` adapted to `𝒢` with `Y i ∘ π = X i`
almost everywhere, for a martingale `X`, is a martingale for the image measure. -/
theorem Martingale.map [SigmaFiniteFiltration μ ℱ] {𝒢 : Filtration ι m'} {π : Ω → Ω'}
    [SigmaFiniteFiltration (μ.map π) 𝒢] {Y : ι → Ω' → E} (hX : Martingale X ℱ μ)
    (hπ : Measurable π) (h𝒢 : ∀ i, (𝒢 i).comap π ≤ ℱ i) (hY : StronglyAdapted 𝒢 Y)
    (hYX : ∀ i, Y i ∘ π =ᵐ[μ] X i) : Martingale Y 𝒢 (μ.map π) := by
  have hYm (i : ι) : AEStronglyMeasurable (Y i) (μ.map π) :=
    ((hY i).mono (𝒢.le i)).aestronglyMeasurable
  refine (hY.martingale_iff_setIntegral_eq fun i ↦ ?_).2 fun i j hij A hA ↦ ?_
  · exact (integrable_map_measure (hYm i) hπ.aemeasurable).2
      ((hX.integrable i).congr (hYX i).symm)
  -- Both set integrals are integrals of `X` over the `ℱ i`-measurable set `π ⁻¹' A`.
  rw [setIntegral_map (𝒢.le i A hA) (hYm i) hπ.aemeasurable,
    setIntegral_map (𝒢.le i A hA) (hYm j) hπ.aemeasurable]
  calc ∫ ω in π ⁻¹' A, Y i (π ω) ∂μ = ∫ ω in π ⁻¹' A, X i ω ∂μ :=
        integral_congr_ae (ae_restrict_of_ae (hYX i))
    _ = ∫ ω in π ⁻¹' A, X j ω ∂μ := hX.setIntegral_eq hij (h𝒢 i _ ⟨A, hA, rfl⟩)
    _ = ∫ ω in π ⁻¹' A, Y j (π ω) ∂μ := (integral_congr_ae (ae_restrict_of_ae (hYX j))).symm

/-- **Restricting a martingale to a subtype.** A martingale for `μ` restricted to a measurable set
`s` of finite measure is a martingale on the subtype `s`, for the pulled back filtration and
measure. The filtration `𝒢` on `s` is any filtration with `𝒢 i = (ℱ i).comap (↑)`. -/
theorem Martingale.comp_subtypeVal {s : Set Ω} (hX : Martingale X ℱ (μ.restrict s))
    (hs : MeasurableSet s) (hμs : μ s ≠ ∞) {𝒢 : Filtration ι (inferInstance : MeasurableSpace s)}
    (h𝒢 : ∀ i, 𝒢 i = (ℱ i).comap Subtype.val) :
    Martingale (fun i (x : s) ↦ X i x) 𝒢 (μ.comap Subtype.val) := by
  have : IsFiniteMeasure (μ.restrict s) := ⟨by simpa using hμs.lt_top⟩
  have : IsFiniteMeasure (μ.comap Subtype.val) :=
    ⟨by rw [comap_subtypeVal_apply hs, Set.image_univ, Subtype.range_coe]; exact hμs.lt_top⟩
  have hval (i : ι) : Measurable[𝒢 i, ℱ i] (Subtype.val : s → Ω) := by
    rw [h𝒢]
    exact comap_measurable _
  refine (StronglyAdapted.martingale_iff_setIntegral_eq (X := fun i (x : s) ↦ X i x)
    (fun i ↦ (hX.stronglyAdapted i).comp_measurable (hval i))
    fun i ↦ (integrableOn_iff_comap_subtypeVal hs).1 (hX.integrable i)).2 fun i j hij A hA ↦ ?_
  rw [h𝒢] at hA
  obtain ⟨B, hB, rfl⟩ := hA
  have he := MeasurableEmbedding.subtypeVal hs
  rw [← he.setIntegral_map (μ := μ.comap Subtype.val),
    ← he.setIntegral_map (μ := μ.comap Subtype.val), map_comap_subtypeVal hs]
  exact hX.setIntegral_eq hij hB

/-- A martingale on a σ-finite filtration stays a martingale when the measure is scaled by a
constant. -/
theorem Martingale.smul_measure [SigmaFiniteFiltration μ ℱ] (hX : Martingale X ℱ μ)
    (c : NNReal) : Martingale X ℱ (c • μ) := by
  refine (hX.stronglyAdapted.martingale_iff_setIntegral_eq (μ := c • μ) fun i ↦
    (hX.integrable i).smul_measure ENNReal.coe_ne_top).2 fun i j hij A hA ↦ ?_
  rw [Measure.restrict_smul, integral_smul_nnreal_measure, integral_smul_nnreal_measure,
    hX.setIntegral_eq hij hA]

/-- A process that is a martingale for two measures, each σ-finite on every level of the
filtration, is a martingale for their sum. -/
theorem Martingale.add_measure {ν : Measure Ω} [SigmaFiniteFiltration μ ℱ]
    [SigmaFiniteFiltration ν ℱ] (hμ : Martingale X ℱ μ) (hν : Martingale X ℱ ν) :
    Martingale X ℱ (μ + ν) := by
  have : SigmaFiniteFiltration (μ + ν) ℱ :=
    ⟨fun i ↦ by rw [trim_add]; infer_instance⟩
  refine (hμ.stronglyAdapted.martingale_iff_setIntegral_eq fun i ↦
    (hμ.integrable i).add_measure (hν.integrable i)).2 fun i j hij A hA ↦ ?_
  rw [Measure.restrict_add, integral_add_measure (hμ.integrable i).integrableOn
      (hν.integrable i).integrableOn, integral_add_measure (hμ.integrable j).integrableOn
      (hν.integrable j).integrableOn, hμ.setIntegral_eq hij hA, hν.setIntegral_eq hij hA]

end Transfer

section FiniteRange

variable {Ω E : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E] {G : Filtration ℕ m} {g : ℕ → Ω → E}

/-- A martingale for a finite measure whose levels up to time `n` take finitely many values is,
up to time `n`, a martingale on some `Fin N`, for the image measure under a measurable map `π`,
composed with `π`. -/
theorem Martingale.exists_fin_factor_of_finite_range [IsFiniteMeasure μ] (hg : Martingale g G μ)
    {n : ℕ} (hfin : ∀ j ≤ n, (Set.range (g j)).Finite) :
    ∃ (N : ℕ) (π : Ω → Fin N) (F : Filtration ℕ (inferInstance : MeasurableSpace (Fin N)))
      (f : ℕ → Fin N → E), Measurable π ∧ Martingale f F (μ.map π) ∧ ∀ j ≤ n, f j ∘ π = g j := by
  classical
  -- The point of `Fin N` records the values of the levels up to time `n`.
  let v : Ω → (Fin (n + 1) → E) := fun ω k ↦ g k ω
  have hv : (Set.range v).Finite :=
    (Set.Finite.pi fun k : Fin (n + 1) ↦ hfin k (Nat.lt_succ_iff.1 k.isLt)).subset <| by
      rintro _ ⟨ω, rfl⟩
      exact Set.mem_univ_pi.2 fun k ↦ ⟨ω, rfl⟩
  have := hv.to_subtype
  have e := Finite.equivFin (Set.range v)
  let π : Ω → Fin (Nat.card (Set.range v)) := fun ω ↦ e ⟨v ω, ω, rfl⟩
  let f : ℕ → Fin (Nat.card (Set.range v)) → E := fun j i ↦
    (e.symm i).val ⟨min j n, Nat.lt_succ_of_le (min_le_right j n)⟩
  have hfπ (j : ℕ) : f j ∘ π = g (min j n) := by
    funext ω
    simp only [Function.comp_apply, f, π, Equiv.symm_apply_apply]
    -- The coordinate `min j n` of `v ω` is `g (min j n) ω` by definition of `v`.
    rfl
  have hgm (k : ℕ) (x : E) : MeasurableSet[G k] {ω | g k ω = x} :=
    (hg.stronglyAdapted k).measurableSet_eq_fun stronglyMeasurable_const
  have hπ : Measurable π := measurable_to_countable' fun i ↦ by
    have : π ⁻¹' {i} = ⋂ k : Fin (n + 1), {ω | g k ω = (e.symm i).val k} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq, π]
      rw [← Equiv.eq_symm_apply, Subtype.ext_iff, funext_iff]
    rw [this]
    exact MeasurableSet.iInter fun k ↦ G.le k _ (hgm k _)
  -- Freeze the martingale at time `n` and push its filtration forward along `π`.
  have hmin : Monotone fun j : ℕ ↦ min j n := fun _ _ h ↦ min_le_min_right n h
  let F : Filtration ℕ (inferInstance : MeasurableSpace (Fin (Nat.card (Set.range v)))) :=
    ⟨fun j ↦ (G (min j n)).map π, fun _ _ h ↦ MeasurableSpace.map_mono (G.mono (hmin h)),
      fun _ ↦ le_top⟩
  -- Each level is a simple function for the pushed-forward σ-algebra: its fibres pull back to
  -- fibres of `g (min j n)`. The coercion of `SimpleFunc.mk (f j) _ _` is `f j` by definition
  -- (`SimpleFunc.coe_mk`).
  have hfF : StronglyAdapted F f := fun j ↦
    (@SimpleFunc.mk _ (F j) _ (f j) (fun x ↦ MeasurableSpace.map_def.2 <| by
      rw [← Set.preimage_comp, hfπ]
      exact hgm _ x) (Set.toFinite _)).stronglyMeasurable
  refine ⟨_, π, F, f, hπ, ?_, fun j hj ↦ by rw [hfπ, min_eq_left hj]⟩
  exact (hg.comp hmin).map hπ (fun j ↦ by
      simpa only [Filtration.comp_apply] using
        MeasurableSpace.comap_map_le (m := G (min j n)) (f := π)) hfF fun j ↦ .of_eq (hfπ j)

/-- A martingale for a finite nonzero measure whose levels up to time `n` take finitely many
values is, up to time `n`, a martingale on a finite probability space composed with a measurable
map `π`. The `Lᵖ` norms of functions on the finite space are those of their compositions with `π`
times a common constant factor. -/
theorem Martingale.exists_fin_probability_factor_of_finite_range [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    (hg : Martingale g G μ) {n : ℕ} (hfin : ∀ j ≤ n, (Set.range (g j)).Finite) (p : ℝ≥0∞) :
    ∃ (N : ℕ) (π : Ω → Fin N) (ν : Measure (Fin N))
      (F : Filtration ℕ (inferInstance : MeasurableSpace (Fin N))) (f : ℕ → Fin N → E),
      IsProbabilityMeasure ν ∧ Martingale f F ν ∧ (∀ j ≤ n, f j ∘ π = g j) ∧
      ∃ k : ℝ≥0∞, k ≠ 0 ∧ k ≠ ∞ ∧ (∀ φ : Fin N → E, eLpNorm φ p ν = k * eLpNorm (φ ∘ π) p μ) ∧
        ∀ φ : Fin N → ℝ≥0∞, eLpNorm φ p ν = k * eLpNorm (φ ∘ π) p μ := by
  obtain ⟨N, π, F, f, hπ, hM, hfg⟩ := hg.exists_fin_factor_of_finite_range hfin
  -- Normalize the image measure.
  have hμ0 : μ Set.univ ≠ 0 := by simpa using hμ
  have hc0 : (μ Set.univ).toNNReal ≠ 0 := ENNReal.toNNReal_ne_zero.2 ⟨hμ0, measure_ne_top μ _⟩
  set c : ℝ≥0 := (μ Set.univ).toNNReal⁻¹
  have hc : c ≠ 0 := inv_ne_zero hc0
  have hprob : IsProbabilityMeasure (c • μ.map π) := ⟨by
    simp [c, Measure.map_apply hπ MeasurableSet.univ, ENNReal.smul_def, ENNReal.coe_inv hc0,
      ENNReal.inv_mul_cancel hμ0 (measure_ne_top μ _)]⟩
  refine ⟨N, π, c • μ.map π, F, f, hprob, hM.smul_measure c, hfg, (c : ℝ≥0∞) ^ p.toReal⁻¹, ?_,
    ?_, fun φ ↦ ?_, fun φ ↦ ?_⟩
  · exact (ENNReal.rpow_pos (ENNReal.coe_pos.2 (pos_iff_ne_zero.2 hc)) ENNReal.coe_ne_top).ne'
  · exact ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) ENNReal.coe_ne_top
  all_goals
    rw [eLpNorm_smul_measure_of_ne_zero' hc, eLpNorm_map_measure .of_discrete hπ.aemeasurable,
      ENNReal.smul_def, smul_eq_mul, ENNReal.coe_rpow_of_ne_zero hc]

end FiniteRange

section Div

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P Q : Measure Ω} [Preorder ι]
  {ℱ : Filtration ι mΩ} {V V' N : ι → Ω → ℝ} {i j : ι}

/-- If `V / N` is a martingale under a measure `Q` with `P ≪ Q`, then `V` is determined by its
value at a later date `j`: at every date `i ≤ j` at which `N` does not vanish,
`V_i = N_i E_Q[V_j / N_j | ℱ_i]`, `P`-almost surely. For the wealth `V` of a strategy and a
numeraire `N`, this is the conditional pricing formula. -/
theorem Martingale.ae_eq_mul_condExp_div (hV : Martingale (V / N) ℱ Q) (hPQ : P ≪ Q)
    (hN : ∀ᵐ ω ∂P, N i ω ≠ 0) (hij : i ≤ j) :
    V i =ᵐ[P] N i * Q[V j / N j | ℱ i] := by
  filter_upwards [hPQ.ae_le (hV.condExp_ae_eq hij), hN] with ω hω hNω
  simp only [Pi.mul_apply, Pi.div_apply] at hω ⊢
  rw [hω]
  field_simp

/-- If `V / N` and `V' / N` are martingales under a measure `Q` equivalent to `P`, and `V` and
`V'` agree at a date `j`, then they agree at every earlier date `i` at which `N` does not
vanish. For the wealth of two strategies and a common numeraire `N`, this is the law of one
price: in particular the two strategies have the same initial cost. -/
theorem Martingale.ae_eq_of_ae_eq_of_div (hV : Martingale (V / N) ℱ Q)
    (hV' : Martingale (V' / N) ℱ Q) (hPQ : P ≪ Q) (hQP : Q ≪ P) (hN : ∀ᵐ ω ∂P, N i ω ≠ 0)
    (hij : i ≤ j) (hj : V j =ᵐ[P] V' j) : V i =ᵐ[P] V' i := by
  have hcond : Q[V j / N j | ℱ i] =ᵐ[Q] Q[V' j / N j | ℱ i] := by
    refine condExp_congr_ae ?_
    filter_upwards [hQP.ae_le hj] with ω hω
    simp only [Pi.div_apply, hω]
  filter_upwards [hV.ae_eq_mul_condExp_div hPQ hN hij, hV'.ae_eq_mul_condExp_div hPQ hN hij,
    hPQ.ae_le hcond] with ω h₁ h₂ h₃
  rw [h₁, h₂, Pi.mul_apply, Pi.mul_apply, h₃]

end Div

/-- Restricting a martingale to an event measurable at every time preserves the martingale
property. In particular, for an index with a bottom element it suffices that the event be
measurable at the bottom time. -/
theorem Martingale.indicator {Ω ι E : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
    [Preorder ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ι m} {X : ι → Ω → E} (hX : Martingale X ℱ μ) {s : Set Ω}
    (hs : ∀ t, MeasurableSet[ℱ t] s) :
    Martingale (fun t ↦ s.indicator (X t)) ℱ μ := by
  refine ⟨fun t ↦ (hX.stronglyMeasurable t).indicator (hs t), fun {i j} hij ↦ ?_⟩
  exact (condExp_indicator (hX.integrable j) (hs i)).trans (hX.condExp_ae_eq hij).indicator

/-- Restricting a submartingale to an event measurable at every time preserves the submartingale
property. In particular, for an index with a bottom element it suffices that the event be
measurable at the bottom time. -/
theorem Submartingale.indicator {Ω ι E : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
    [Preorder ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Preorder E]
    {ℱ : Filtration ι m} {X : ι → Ω → E} (hX : Submartingale X ℱ μ) {s : Set Ω}
    (hs : ∀ t, MeasurableSet[ℱ t] s) :
    Submartingale (fun t ↦ s.indicator (X t)) ℱ μ := by
  refine ⟨fun t ↦ (hX.stronglyMeasurable t).indicator (hs t), fun {i j} hij ↦ ?_,
    fun t ↦ (hX.integrable t).indicator (ℱ.le t _ (hs t))⟩
  filter_upwards [condExp_indicator (hX.integrable j) (hs i), hX.ae_le_condExp hij] with ω h h'
  rw [h]
  exact Set.indicator_le_indicator h'

/-- Restricting the measure to an event measurable at every time preserves the martingale
property, when the measure is σ-finite on every level of the filtration. In particular, for an
index with a bottom element it suffices that the event be measurable at the bottom time. -/
theorem Martingale.restrict {Ω ι E : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
    [Preorder ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ι m} [SigmaFiniteFiltration μ ℱ] {X : ι → Ω → E} (hX : Martingale X ℱ μ)
    {s : Set Ω} (hs : ∀ t, MeasurableSet[ℱ t] s) :
    Martingale X ℱ (μ.restrict s) :=
  ⟨hX.stronglyAdapted, fun {i j} hij ↦ (condExp_restrict_ae_eq_restrict (ℱ.le i) (hs i)
    (hX.integrable j)).trans (ae_restrict_of_ae (hX.condExp_ae_eq hij))⟩

section NormAndMultipliers

variable {Ω ι E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [Preorder ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {ℱ : Filtration ι mΩ} {X : ι → Ω → E} {Y : ι → Ω → ℝ}

/-- Multiplication by a random real scalar measurable at every time preserves a martingale
whenever all the products are integrable. No sigma-finiteness assumption is needed. -/
theorem Martingale.smul_of_stronglyMeasurable (hX : Martingale X ℱ μ) {c : Ω → ℝ}
    (hc : ∀ t, StronglyMeasurable[ℱ t] c)
    (hint : ∀ t, Integrable (fun ω ↦ c ω • X t ω) μ) :
    Martingale (fun t ω ↦ c ω • X t ω) ℱ μ := by
  refine ⟨fun t ↦ (hc t).smul (hX.stronglyMeasurable t), fun {s t} hst ↦ ?_⟩
  exact (condExp_smul_of_aestronglyMeasurable_left (hc s).aestronglyMeasurable
    (hint t) (hX.integrable t)).trans
      ((hX.condExp_ae_eq hst).mono fun ω hω ↦ by simp only [Pi.smul_apply', hω])

/-- An almost surely bounded random real scalar measurable at every time preserves
Banach-valued martingales. -/
theorem Martingale.bdd_smul (hX : Martingale X ℱ μ) {c : Ω → ℝ}
    (hc : ∀ t, StronglyMeasurable[ℱ t] c) (C : ℝ) (hbound : ∀ᵐ ω ∂μ, ‖c ω‖ ≤ C) :
    Martingale (fun t ω ↦ c ω • X t ω) ℱ μ := by
  apply hX.smul_of_stronglyMeasurable hc
  intro t
  exact (hX.integrable t).bdd_smul C ((hc t).mono (ℱ.le t)).aestronglyMeasurable hbound

omit [CompleteSpace E] in
/-- Given the past at time `i`, a martingale value at a later time `j` paired with a function `ξ`
known at time `i` can be replaced by the value at time `i`:
`E[B ξ (Z j) | ℱ i] = B ξ (Z i)`. -/
theorem Martingale.condExp_bilin_left {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {Z : ι → Ω → F} (hZ : Martingale Z ℱ μ) (B : E →L[ℝ] F →L[ℝ] G) {i j : ι} (hij : i ≤ j)
    {ξ : Ω → E} (hξ : AEStronglyMeasurable[ℱ i] ξ μ)
    (hint : Integrable (fun ω ↦ B (ξ ω) (Z j ω)) μ) :
    μ[fun ω ↦ B (ξ ω) (Z j ω) | ℱ i] =ᵐ[μ] fun ω ↦ B (ξ ω) (Z i ω) := by
  filter_upwards [condExp_bilin_of_aestronglyMeasurable_left B hξ hint (hZ.integrable j),
    hZ.condExp_ae_eq hij] with ω h₁ h₂
  rw [h₁, h₂]

/-- The norm of a Banach-valued martingale is a submartingale. -/
theorem Martingale.norm (hX : Martingale X ℱ μ) :
    Submartingale (fun t ω => ‖X t ω‖) ℱ μ := by
  refine ⟨fun t => (hX.stronglyAdapted t).norm, fun {s t} hst => ?_,
    fun t => (hX.integrable t).norm⟩
  filter_upwards [hX.condExp_ae_eq hst, norm_condExp_le (m := ℱ s) (X t)] with ω he hle
  simpa only [he] using hle

/-- A continuous linear map between Banach spaces sends martingales to martingales. -/
theorem _root_.ContinuousLinearMap.martingale_comp {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (T : E →L[ℝ] F) (hX : Martingale X ℱ μ) :
    Martingale (fun t ω ↦ T (X t ω)) ℱ μ :=
  ⟨fun t ↦ T.continuous.comp_stronglyMeasurable (hX.stronglyAdapted t), fun {s t} hst ↦
    (T.comp_condExp_comm (hX.integrable t)).symm.trans
      ((hX.condExp_ae_eq hst).mono fun ω hω ↦ by simp only [Function.comp_apply, hω])⟩

/-- A martingale whose joint range spans a finite-dimensional subspace is a martingale in
that subspace, with exactly the same values after inclusion. In particular, this applies to
finite time and sample types, without any restriction on the measure.

This is the finite-dimensional reduction used in Hytönen–van Neerven–Veraar–Weis,
*Analysis in Banach Spaces I*, §4.3, pp. 307–309. -/
theorem Martingale.exists_finiteDimensional_martingale {𝕜 : Type*} [RCLike 𝕜]
    [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E] (hX : Martingale X ℱ μ)
    [FiniteDimensional 𝕜 (Submodule.span 𝕜 (Set.range fun z : ι × Ω ↦ X z.1 z.2))] :
    ∃ (S : Submodule 𝕜 E) (_ : FiniteDimensional 𝕜 S) (g : ι → Ω → S),
      Martingale g ℱ μ ∧ ∀ i ω, (g i ω : E) = X i ω := by
  let S := Submodule.span 𝕜 (Set.range fun z : ι × Ω ↦ X z.1 z.2)
  have hmem (i : ι) (ω : Ω) : X i ω ∈ S := Submodule.subset_span ⟨(i, ω), rfl⟩
  obtain ⟨P, hP⟩ := Submodule.ClosedComplemented.of_finiteDimensional S
  refine ⟨S, inferInstance, fun i ω ↦ P (X i ω),
    (P.restrictScalars ℝ).martingale_comp hX, fun i ω ↦ ?_⟩
  exact congrArg Subtype.val (hP ⟨X i ω, hmem i ω⟩)

/-- A martingale value inherits Lᵖ integrability from a later value for `p ≥ 1`. -/
theorem Martingale.memLp_of_le (hX : Martingale X ℱ μ) {i j : ι} (hij : i ≤ j)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hj : MemLp (X j) p μ) : MemLp (X i) p μ :=
  (hj.condExp (m := ℱ i) hp).ae_eq (hX.condExp_ae_eq hij)

/-- For `p ≥ 1`, the `Lᵖ` seminorms of the values of a martingale increase with time. -/
theorem Martingale.eLpNorm_monotone (hX : Martingale X ℱ μ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    Monotone fun t ↦ eLpNorm (X t) p μ := fun _ t hst ↦
  (eLpNorm_congr_ae (hX.condExp_ae_eq hst)).symm.trans_le (eLpNorm_condExp_le_eLpNorm (X t) hp)

omit [CompleteSpace E] in
/-- If two processes differ by a martingale and the first has strongly measurable values, then so
does the second. Neither process needs to be adapted. -/
theorem Martingale.stronglyMeasurable_of_sub {A B : ι → Ω → E} (hAB : Martingale (A - B) ℱ μ)
    (hA : ∀ t, StronglyMeasurable (A t)) (t : ι) : StronglyMeasurable (B t) :=
  (hAB.stronglyAdapted.stronglyMeasurable_iff_of_sub t).1 (hA t)

/-- If `N` is adapted and `‖N‖² - A` is a martingale, then `A` is adapted. -/
theorem StronglyAdapted.adapted_of_martingale_norm_sq_sub {G : Type*} [SeminormedAddCommGroup G]
    {N : ι → Ω → G} {A : ι → Ω → ℝ} (hN : StronglyAdapted ℱ N)
    (hNA : Martingale (fun t ω ↦ ‖N t ω‖ ^ 2 - A t ω) ℱ μ) : Adapted ℱ A := fun t ↦ by
  convert (((hN t).norm.pow 2).sub (hNA.stronglyAdapted t)).measurable using 1
  ext ω
  simp

omit [CompleteSpace E] in
/-- A martingale value vanishes almost everywhere if the measure trimmed to the filtration at
that date is not sigma-finite. -/
theorem Martingale.ae_eq_zero_of_not_sigmaFinite (hX : Martingale X ℱ μ) {i : ι}
    (hi : ¬SigmaFinite (μ.trim (ℱ.le i))) : X i =ᵐ[μ] 0 := by
  simpa only [condExp_of_not_sigmaFinite (ℱ.le i) hi] using
    (hX.condExp_ae_eq (i := i) le_rfl).symm

/-- Conditioning a martingale increment on an intermediate date keeps its past part. -/
theorem Martingale.condExp_sub_ae_eq (hX : Martingale X ℱ μ) {s t u : ι}
    (hst : s ≤ t) (htu : t ≤ u) : μ[X u - X s | ℱ t] =ᵐ[μ] X t - X s := by
  have hs : μ[X s | ℱ t] =ᵐ[μ] X s := by
    by_cases ht : SigmaFinite (μ.trim (ℱ.le t))
    · exact EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le t)
        ((hX.stronglyMeasurable s).mono (ℱ.mono hst)) (hX.integrable s))
    · have hs : ¬SigmaFinite (μ.trim (ℱ.le s)) := fun hs ↦
        ht (sigmaFiniteTrim_mono (ℱ.le t) (ℱ.mono hst))
      rw [condExp_of_not_sigmaFinite (ℱ.le t) ht]
      exact (hX.ae_eq_zero_of_not_sigmaFinite hs).symm
  exact (condExp_sub (hX.integrable u) (hX.integrable s) _).trans
    ((hX.condExp_ae_eq htu).sub hs)

/-- A martingale minus its initial value is a martingale. No σ-finiteness is needed. -/
theorem Martingale.sub_bot [OrderBot ι] (hX : Martingale X ℱ μ) :
    Martingale (X - fun _ ↦ X ⊥) ℱ μ :=
  ⟨fun t ↦ (hX.stronglyAdapted t).sub ((hX.stronglyAdapted ⊥).mono (ℱ.mono bot_le)),
    fun hst ↦ hX.condExp_sub_ae_eq bot_le hst⟩

/-- A martingale increment inherits Lᵖ integrability from an increment over a containing
interval, for `p ≥ 1`. The initial value need only be integrable. -/
theorem Martingale.memLp_sub_of_le (hX : Martingale X ℱ μ) {s t u v : ι}
    (hst : s ≤ t) (htu : t ≤ u) (huv : u ≤ v) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hv : MemLp (X v - X s) p μ) : MemLp (X u - X t) p μ := by
  have hu := (hv.condExp (m := ℱ u) hp).ae_eq (hX.condExp_sub_ae_eq (hst.trans htu) huv)
  have ht := (hv.condExp (m := ℱ t) hp).ae_eq (hX.condExp_sub_ae_eq hst (htu.trans huv))
  simpa only [Pi.sub_def, sub_sub_sub_cancel_right] using hu.sub ht

/-- On a nondecreasing finite grid, Lᵖ integrability of the total martingale increment
implies Lᵖ integrability of each grid increment, for `p ≥ 1`. No Lᵖ assumption on the
initial value is needed. -/
theorem Martingale.memLp_sub_of_monotoneOn (hX : Martingale X ℱ μ) {τ : ℕ → ι} {n : ℕ}
    (hτ : MonotoneOn τ (Set.Iic n)) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hn : MemLp (X (τ n) - X (τ 0)) p μ) {i : ℕ} (hi : i < n) :
    MemLp (X (τ (i + 1)) - X (τ i)) p μ :=
  hX.memLp_sub_of_le (hτ (by simp) hi.le (Nat.zero_le i))
    (hτ hi.le hi (Nat.le_succ i)) (hτ hi (by simp) hi) hp hn

/-- Raising an almost everywhere nonnegative real submartingale to a power `p ≥ 1` gives a
submartingale whenever the powered values are integrable. No sigma-finiteness assumption on the
filtration trims is required. -/
theorem Submartingale.rpow (hY : Submartingale Y ℱ μ) (hpos : ∀ t, 0 ≤ᵐ[μ] Y t) {p : ℝ}
    (hp : 1 ≤ p) (hint : ∀ t, Integrable (fun ω ↦ Y t ω ^ p) μ) :
    Submartingale (fun t ω ↦ Y t ω ^ p) ℱ μ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  refine ⟨fun t ↦ (Real.continuous_rpow_const hp0.le).comp_stronglyMeasurable
    (hY.stronglyAdapted t), fun {i j} hij ↦ ?_, hint⟩
  by_cases hμ : SigmaFinite (μ.trim (ℱ.le i))
  · have hl :=
      (Real.continuous_rpow_const hp0.le).lowerSemicontinuous.lowerSemicontinuousOn (Set.Ici 0)
    have hjensen := (convexOn_rpow hp).map_condExp_le (ℱ.le i) hl (hpos j) isClosed_Ici
      (hY.integrable j) (hint j)
    filter_upwards [hpos i, hY.ae_le_condExp hij, hjensen] with ω hpos_i hle hjen
    exact (Real.rpow_le_rpow hpos_i hle hp0.le).trans hjen
  · have hcond0 : μ[Y j | ℱ i] = 0 := condExp_of_not_sigmaFinite (ℱ.le i) hμ
    have hcondp0 : μ[fun ω ↦ Y j ω ^ p | ℱ i] = 0 := condExp_of_not_sigmaFinite (ℱ.le i) hμ
    filter_upwards [hpos i, hY.ae_le_condExp hij] with ω hpos_i hle
    have hYi0 : Y i ω = 0 := le_antisymm (by simpa [hcond0] using hle) hpos_i
    simp [hYi0, hcondp0, Real.zero_rpow hp0.ne']

/-- For `p ≥ 1`, the `p`-th power of the norm of a Banach-valued martingale is a submartingale
whenever it is integrable at each date. -/
theorem Martingale.norm_rpow (hX : Martingale X ℱ μ) {p : ℝ} (hp : 1 ≤ p)
    (hint : ∀ t, Integrable (fun ω ↦ ‖X t ω‖ ^ p) μ) :
    Submartingale (fun t ω ↦ ‖X t ω‖ ^ p) ℱ μ :=
  hX.norm.rpow (fun _ ↦ .of_forall fun _ ↦ norm_nonneg _) hp hint

/-- A nonnegative position known at time `i` preserves a submartingale's expectation inequality
between `i` and `j`, provided its products with both values are integrable. -/
theorem Submartingale.integral_mul_le [SigmaFiniteFiltration μ ℱ]
    (hY : Submartingale Y ℱ μ) {i j : ι} (hij : i ≤ j) {a : Ω → ℝ}
    (ha : StronglyMeasurable[ℱ i] a) (hpos : 0 ≤ᵐ[μ] a)
    (hi : Integrable (a * Y i) μ) (hj : Integrable (a * Y j) μ) :
    ∫ ω, a ω * Y i ω ∂μ ≤ ∫ ω, a ω * Y j ω ∂μ := by
  have he := condExp_mul_of_stronglyMeasurable_left ha hj (hY.integrable j)
  calc
    _ ≤ ∫ ω, (a * μ[Y j | ℱ i]) ω ∂μ := by
      apply integral_mono_ae hi (integrable_condExp.congr he)
      filter_upwards [hpos, hY.ae_le_condExp hij] with ω hp hle
      exact mul_le_mul_of_nonneg_left hle hp
    _ = ∫ ω, μ[a * Y j | ℱ i] ω ∂μ := integral_congr_ae he.symm
    _ = _ := integral_condExp (ℱ.le i)

/-- **A submartingale has bounded mean gains.** The mean gain of a strategy which holds one unit or
nothing against a real submartingale, at increasing times from `r` to `t`, is at most the mean
increment of the submartingale from `r` to `t`. -/
theorem Submartingale.integral_sum_indicator_sub_le [SigmaFiniteFiltration μ ℱ]
    (hY : Submartingale Y ℱ μ) {r t : ι} {n : ℕ} {s : ℕ → ι} {A : ℕ → Set Ω}
    (hs : Monotone s) (hr : r ≤ s 0) (ht : s n ≤ t) (hA : ∀ k, MeasurableSet[ℱ (s k)] (A k)) :
    ∫ ω, ∑ k ∈ Finset.range n, (A k).indicator (fun ω ↦ Y (s (k + 1)) ω - Y (s k) ω) ω ∂μ ≤
      ∫ ω, Y t ω ∂μ - ∫ ω, Y r ω ∂μ := by
  have hint (k : ℕ) : Integrable (fun ω ↦ Y (s (k + 1)) ω - Y (s k) ω) μ :=
    (hY.integrable _).sub (hY.integrable _)
  have hmono {i j : ι} (hij : i ≤ j) : ∫ ω, Y i ω ∂μ ≤ ∫ ω, Y j ω ∂μ := by
    simpa using hY.setIntegral_le hij MeasurableSet.univ
  rw [integral_finsetSum _ fun k _ ↦ (hint k).indicator (ℱ.le _ _ (hA k))]
  calc ∑ k ∈ Finset.range n, ∫ ω, (A k).indicator (fun ω ↦ Y (s (k + 1)) ω - Y (s k) ω) ω ∂μ
      ≤ ∑ k ∈ Finset.range n, (∫ ω, Y (s (k + 1)) ω ∂μ - ∫ ω, Y (s k) ω ∂μ) := by
        gcongr with k
        -- out of `A k`, the mean increment is nonnegative
        have hc := hY.setIntegral_le (hs k.le_succ) (hA k).compl
        have hsplit := integral_add_compl (ℱ.le _ _ (hA k)) (hint k)
        rw [integral_indicator (ℱ.le _ _ (hA k)), ← integral_sub (hY.integrable _)
          (hY.integrable _), ← hsplit, le_add_iff_nonneg_right,
          integral_sub (hY.integrable _).integrableOn (hY.integrable _).integrableOn]
        exact sub_nonneg.2 hc
    _ = ∫ ω, Y (s n) ω ∂μ - ∫ ω, Y (s 0) ω ∂μ :=
        Finset.sum_range_sub (fun k ↦ ∫ ω, Y (s k) ω ∂μ) n
    _ ≤ ∫ ω, Y t ω ∂μ - ∫ ω, Y r ω ∂μ := sub_le_sub (hmono ht) (hmono hr)

/-- A height known at an earlier date, paired with a later martingale increment by a continuous
bilinear map, has integral zero. In the nonintegrable case or for an incomplete codomain, the
integral is zero by convention. -/
theorem Martingale.integral_bilin_sub_eq_zero {F G : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] (B : F →L[ℝ] E →L[ℝ] G)
    (hX : Martingale X ℱ μ) {s t : ι} [SigmaFinite (μ.trim (ℱ.le s))] (hst : s ≤ t)
    {ξ : Ω → F} (hξ : AEStronglyMeasurable[ℱ s] ξ μ) :
    ∫ ω, B (ξ ω) (X t ω - X s ω) ∂μ = 0 := by
  by_cases hG : CompleteSpace G
  swap
  · exact integral_of_not_completeSpace hG
  rw [← TauCeti.MeasureTheory.integral_bilin_sub_condExp B (ℱ.le s) hξ (hX.integrable t)]
  refine integral_congr_ae ?_
  filter_upwards [hX.condExp_ae_eq hst] with ω h
  rw [h]

omit [CompleteSpace E] in
/-- The integral of a predictable height times a later martingale increment is zero.
In the nonintegrable case or for an incomplete codomain, the integral is zero by convention. -/
theorem Martingale.integral_smul_sub_eq_zero
    (hX : Martingale X ℱ μ) {s t : ι} [SigmaFinite (μ.trim (ℱ.le s))] (hst : s ≤ t)
    {ξ : Ω → ℝ} (hξ : AEStronglyMeasurable[ℱ s] ξ μ) :
    ∫ ω, ξ ω • (X t ω - X s ω) ∂μ = 0 := by
  by_cases hE : CompleteSpace E
  · exact hX.integral_bilin_sub_eq_zero (ContinuousLinearMap.lsmul ℝ ℝ) hst hξ
  · exact integral_of_not_completeSpace hE

/-- The integral of a predictable real height times a later real martingale increment is zero.
In the nonintegrable case, the integral is zero by convention. -/
theorem Martingale.integral_mul_sub_eq_zero
    (hM : Martingale Y ℱ μ) {s t : ι} [SigmaFinite (μ.trim (ℱ.le s))] (hst : s ≤ t)
    {ξ : Ω → ℝ} (hξ : AEStronglyMeasurable[ℱ s] ξ μ) :
    ∫ ω, ξ ω * (Y t ω - Y s ω) ∂μ = 0 := by
  simpa only [smul_eq_mul] using hM.integral_smul_sub_eq_zero hst hξ

/-- A deterministic almost-sure norm bound on a martingale at a later date also bounds
its value at every earlier date. -/
theorem Martingale.ae_norm_le_of_le (hX : Martingale X ℱ μ) {i j : ι} (hij : i ≤ j)
    {C : ℝ} (hb : ∀ᵐ ω ∂μ, ‖X j ω‖ ≤ C) : ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ C := by
  filter_upwards [ae_bdd_norm_condExp_of_ae_bdd_norm (m := ℱ i) hb,
    hX.condExp_ae_eq hij] with ω hb he
  simpa only [he] using hb

/-- A deterministic almost-sure norm bound on a martingale increment also bounds shorter
increments with the same starting date. -/
theorem Martingale.ae_norm_sub_le_of_le (hX : Martingale X ℱ μ) {s t u : ι}
    (hst : s ≤ t) (htu : t ≤ u) {C : ℝ} (hb : ∀ᵐ ω ∂μ, ‖X u ω - X s ω‖ ≤ C) :
    ∀ᵐ ω ∂μ, ‖X t ω - X s ω‖ ≤ C := by
  filter_upwards [ae_bdd_norm_condExp_of_ae_bdd_norm (m := ℱ t) hb,
    hX.condExp_sub_ae_eq hst htu] with ω hb he
  exact (congrArg (fun x : E ↦ ‖x‖) he).symm.le.trans hb

/-- A nonnegative submartingale value inherits Lᵖ integrability from a later value,
for every `p ≥ 1`. Only the earlier value needs to be nonnegative. -/
theorem Submartingale.memLp_of_le (hY : Submartingale Y ℱ μ) {i j : ι} (hij : i ≤ j)
    (hpos : 0 ≤ᵐ[μ] Y i) {p : ℝ≥0∞} (hp : 1 ≤ p) (hj : MemLp (Y j) p μ) :
    MemLp (Y i) p μ := by
  apply (MemLp.condExp (m := ℱ i) hp hj).mono'
    ((hY.stronglyAdapted i).mono (ℱ.le i)).aestronglyMeasurable
  filter_upwards [hpos, hY.ae_le_condExp hij] with ω hposω hω
  simpa only [Real.norm_eq_abs, abs_of_nonneg hposω] using hω

/-- If the expectation of a real submartingale is nonnegative at time `i`, then its `L¹` norm at
time `i` is at most twice its `L¹` norm at any later time. -/
theorem Submartingale.integral_norm_le_two_mul (hY : Submartingale Y ℱ μ) {i j : ι} (hij : i ≤ j)
    (h0 : 0 ≤ ∫ ω, Y i ω ∂μ) : ∫ ω, ‖Y i ω‖ ∂μ ≤ 2 * ∫ ω, ‖Y j ω‖ ∂μ := by
  have hpos : ∫ ω, (Y⁺) i ω ∂μ ≤ ∫ ω, (Y⁺) j ω ∂μ :=
    (integral_mono_ae (hY.pos.integrable i) integrable_condExp (hY.pos.ae_le_condExp hij)).trans
      (integral_condExp_le_of_ae_nonneg (.of_forall fun ω ↦ posPart_nonneg (Y j) ω))
  have hi := integral_abs_eq_two_mul_integral_posPart_sub_integral (hY.integrable i)
  have hj := integral_abs_eq_two_mul_integral_posPart_sub_integral (hY.integrable j)
  have hle := (le_abs_self _).trans (abs_integral_le_integral_abs (f := Y j) (μ := μ))
  simp only [Pi.posPart_apply, Real.norm_eq_abs] at hpos ⊢
  linarith

end NormAndMultipliers

variable {Ω ι E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [LinearOrder ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {ℱ : Filtration ι mΩ} {X : ι → Ω → E} {Y : ι → Ω → ℝ}

omit [CompleteSpace E] in
/-- A martingale frozen at a fixed date `w`, `t ↦ X (min w t)`, is a martingale. The filtration need
not be σ-finite. -/
theorem Martingale.const_min (hX : Martingale X ℱ μ) (w : ι) :
    Martingale (fun t ↦ X (min w t)) ℱ μ := by
  refine ⟨fun t ↦ hX.stronglyAdapted.stronglyMeasurable_le (min_le_right _ _),
    fun {s t} hst ↦ ?_⟩
  rcases le_or_gt w s with hws | hsw
  · rw [min_eq_left (hws.trans hst), min_eq_left hws]
    by_cases hs : SigmaFinite (μ.trim (ℱ.le s))
    · rw [condExp_of_stronglyMeasurable (ℱ.le s) ((hX.stronglyAdapted w).mono (ℱ.mono hws))
        (hX.integrable' w)]
    · rw [condExp_of_not_sigmaFinite (ℱ.le s) hs]
      exact (hX.ae_eq_zero_of_not_sigmaFinite
        fun _ ↦ hs (sigmaFiniteTrim_mono (ℱ.le s) (ℱ.mono hws))).symm
  · rw [min_eq_right hsw.le]
    exact hX.condExp_ae_eq (le_min hsw.le hst)

/-- On a finite sample space, every finite horizon of a Banach-valued martingale lies
in a finite-dimensional subspace. The subspace-valued martingale has the original
filtration and agrees pointwise with the original process through the specified horizon. -/
theorem Martingale.exists_finiteDimensional_martingale_up_to {𝕜 : Type*} [RCLike 𝕜]
    [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E] [Finite Ω]
    {F : Filtration ℕ mΩ} {f : ℕ → Ω → E}
    (hf : Martingale f F μ) (n : ℕ) :
    ∃ (S : Submodule 𝕜 E) (_ : FiniteDimensional 𝕜 S) (g : ℕ → Ω → S),
      Martingale g F μ ∧ ∀ j ≤ n, ∀ ω, (g j ω : E) = f j ω := by
  let a : Fin (n + 1) × Ω → E := fun z ↦ f z.1 z.2
  have hfin : (Set.range fun z : ℕ × Ω ↦ f (min n z.1) z.2).Finite := by
    apply (Set.finite_range a).subset
    rintro _ ⟨⟨j, ω⟩, rfl⟩
    exact ⟨(⟨min n j, by omega⟩, ω), rfl⟩
  let := FiniteDimensional.span_of_finite 𝕜 hfin
  obtain ⟨S, hS, g, hg, hgf⟩ :=
    (hf.const_min n).exists_finiteDimensional_martingale (𝕜 := 𝕜)
  exact ⟨S, hS, g, hg, fun j hj ω ↦ by simpa [min_eq_right hj] using hgf j ω⟩

/-- If a Banach-valued martingale `Z` vanishes up to a date `r`, and `ξ` is a random variable known
at time `r` whose pairing with every `Z t` by a continuous bilinear map is integrable, then these
pairings form a martingale. The filtration need not be σ-finite. -/
theorem Martingale.bilin_left_of_eq_zero
    {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] {Z : ι → Ω → E} (hZ : Martingale Z ℱ μ) (B : F →L[ℝ] E →L[ℝ] G)
    {ξ : Ω → F} {r : ι} (hZ₀ : ∀ t ≤ r, Z t = 0) (hξ : StronglyMeasurable[ℱ r] ξ)
    (hint : ∀ t, Integrable (fun ω ↦ B (ξ ω) (Z t ω)) μ) :
    Martingale (fun t ω ↦ B (ξ ω) (Z t ω)) ℱ μ := by
  have hzero {t : ι} (ht : t ≤ r) : (fun ω ↦ B (ξ ω) (Z t ω)) = 0 := by
    ext ω
    simp [hZ₀ t ht]
  refine ⟨fun t ↦ ?_, fun {s t} hst ↦ ?_⟩
  · rcases le_total r t with hrt | htr
    · exact B.continuous₂.comp_stronglyMeasurable
        ((hξ.mono (ℱ.mono hrt)).prodMk (hZ.stronglyMeasurable t))
    · rw [hzero htr]
      exact stronglyMeasurable_zero
  rcases le_total r s with hrs | hsr
  · exact hZ.condExp_bilin_left B hst (hξ.mono (ℱ.mono hrs)).aestronglyMeasurable (hint t)
  rw [hzero hsr]
  rcases le_total t r with htr | hrt
  · rw [hzero htr, condExp_zero]
  by_cases hs : SigmaFinite (μ.trim (ℱ.le s))
  swap
  · rw [condExp_of_not_sigmaFinite (ℱ.le s) hs]
  -- Otherwise condition first on the information at `r`, where `Z` still vanishes.
  have : SigmaFinite (μ.trim (ℱ.le r)) := sigmaFiniteTrim_mono (ℱ.le r) (ℱ.mono hsr)
  refine (condExp_condExp_of_le (ℱ.mono hsr) (ℱ.le r)).symm.trans ?_
  refine (condExp_congr_ae ((hZ.condExp_bilin_left B hrt hξ.aestronglyMeasurable (hint t)).trans
    (.of_eq (hzero le_rfl)))).trans (.of_eq condExp_zero)

/-- If a martingale `Y` vanishes up to a date `r`, and `a` is a random variable known at time `r`
such that every product `a * Y t` is integrable, then `t ↦ a * Y t` is a martingale. -/
theorem Martingale.mul_left_of_eq_zero {a : Ω → ℝ} {r : ι}
    (hY : Martingale Y ℱ μ) (hY₀ : ∀ t ≤ r, Y t = 0) (ha : StronglyMeasurable[ℱ r] a)
    (hmul : ∀ t, Integrable (a * Y t) μ) : Martingale (fun t ↦ a * Y t) ℱ μ :=
  hY.bilin_left_of_eq_zero (.mul ℝ ℝ) hY₀ ha hmul

/-- **The integral of one step against a martingale.** For dates `σ ≤ ρ` and a random variable `ξ`
known at time `σ`, the pairing of `ξ` with the increment of a martingale `X` over the part of
`(σ, ρ]` before time `t` is a martingale in `t`, provided the pairing with the whole increment
`X ρ - X σ` is integrable. -/
theorem Martingale.bilin_min_sub_min {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] (hX : Martingale X ℱ μ) (B : F →L[ℝ] E →L[ℝ] G) {ξ : Ω → F} {σ ρ : ι}
    (hσρ : σ ≤ ρ) (hξ : StronglyMeasurable[ℱ σ] ξ)
    (hint : Integrable (fun ω ↦ B (ξ ω) (X ρ ω - X σ ω)) μ) :
    Martingale (fun t ω ↦ B (ξ ω) (X (min ρ t) ω - X (min σ t) ω)) ℱ μ := by
  have hZ := (hX.const_min ρ).sub (hX.const_min σ)
  refine hZ.bilin_left_of_eq_zero B
    (fun t ht ↦ by simp [min_eq_right ht, min_eq_right (ht.trans hσρ)]) hξ fun t ↦ ?_
  rcases le_total t σ with htσ | hσt
  · simp [min_eq_right htσ, min_eq_right (htσ.trans hσρ)]
  rcases le_total ρ t with hρt | htρ
  · simpa [min_eq_left hρt, min_eq_left hσt] using hint
  -- Between `σ` and `ρ` the pairing is the conditional expectation of the final one.
  · exact integrable_condExp.congr (hZ.condExp_bilin_left B htρ
      (hξ.mono (ℱ.mono hσt)).aestronglyMeasurable (by simpa [min_eq_left hσρ] using hint))

/-- Conditioning an increment restricted to an event known at its starting date truncates
the increment to the conditioning date, with zero increment before its start. -/
theorem Martingale.condExp_indicator_sub (hX : Martingale X ℱ μ) {s t : ι} (hst : s ≤ t) {A : Set Ω}
    (hA : MeasurableSet[ℱ s] A) (S : ι) :
    μ[A.indicator (X t - X s) | ℱ S] =ᵐ[μ]
      A.indicator (X (max s (min t S)) - X s) := by
  have hcond (u : ι) [SigmaFinite (μ.trim (ℱ.le u))] :
      μ[X t - X s | ℱ u] =ᵐ[μ] X (min t u) - X (min s u) := by
    have heval (v : ι) : μ[X v | ℱ u] =ᵐ[μ] X (min v u) := by
      rcases le_total v u with hvu | huv
      · rw [min_eq_left hvu, condExp_of_stronglyMeasurable (ℱ.le u)
          ((hX.stronglyMeasurable v).mono (ℱ.mono hvu)) (hX.integrable v)]
      · simpa only [min_eq_right huv] using hX.condExp_ae_eq huv
    exact (condExp_sub (hX.integrable t) (hX.integrable s) _).trans
      ((heval t).sub (heval s))
  have hint := (hX.integrable t).sub (hX.integrable s)
  by_cases hμS : SigmaFinite (μ.trim (ℱ.le S))
  swap
  · rw [condExp_of_not_sigmaFinite (ℱ.le S) hμS]
    by_cases hsS : s ≤ S
    · have hzero (u : ι) (hu : u ≤ S) : X u =ᵐ[μ] 0 := by
        have hμu : ¬SigmaFinite (μ.trim (ℱ.le u)) :=
          fun _ ↦ hμS (sigmaFiniteTrim_mono (ℱ.le S) (ℱ.mono hu))
        simpa only [condExp_of_not_sigmaFinite (ℱ.le u) hμu] using
          (hX.condExp_ae_eq (le_refl u)).symm
      simpa only [sub_zero, Set.indicator_zero'] using
        ((hzero _ (max_le hsS (min_le_right t S))).sub (hzero s hsS)).indicator.symm
    · simp [min_eq_right ((le_of_not_ge hsS).trans hst),
        max_eq_left (le_of_not_ge hsS)]
  by_cases hSs : S ≤ s
  · have : SigmaFinite (μ.trim (ℱ.le s)) :=
      sigmaFiniteTrim_mono (ℱ.le s) (ℱ.mono hSs)
    have hzero : μ[A.indicator (X t - X s) | ℱ s] =ᵐ[μ] 0 := by
      simpa only [min_eq_right hst, min_self, sub_self, Set.indicator_zero'] using
        (condExp_indicator hint hA).trans (hcond s).indicator
    calc
      _ =ᵐ[μ] μ[μ[A.indicator (X t - X s) | ℱ s] | ℱ S] :=
        (condExp_condExp_of_le (ℱ.mono hSs) (ℱ.le s)).symm
      _ =ᵐ[μ] μ[0 | ℱ S] := condExp_congr_ae hzero
      _ = _ := by rw [condExp_zero, min_eq_right (hSs.trans hst),
        max_eq_left hSs, sub_self, Set.indicator_zero']
  · have hsS := le_of_not_ge hSs
    simpa only [min_eq_left hsS, max_eq_right (le_min hst hsS)] using
      (condExp_indicator hint (ℱ.mono hsS _ hA)).trans (hcond S).indicator

section CallPayoff

variable {Ω ι : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] [Preorder ι]
  {ℱ : Filtration ι m} {Y : ι → Ω → ℝ}

/-- For a real submartingale `Y`, dates `i ≤ j` and levels `b ≤ a`, the positive part of
`Y i - a` lies below the conditional expectation, given `ℱ i`, of the positive part of
`Y j - b`. -/
theorem Submartingale.max_sub_le_condExp (hY : Submartingale Y ℱ μ) {i j : ι} (hij : i ≤ j)
    {a b : ℝ} (hab : b ≤ a) :
    (fun ω ↦ max (Y i ω - a) 0) ≤ᵐ[μ] μ[fun ω ↦ max (Y j ω - b) 0 | ℱ i] := by
  have hYj := hY.integrable j
  have hlow : μ[fun ω ↦ Y j ω - b | ℱ i] ≤ᵐ[μ] μ[fun ω ↦ max (Y j ω - b) 0 | ℱ i] :=
    condExp_mono (hYj.sub (integrable_const _))
      ((hYj.sub (integrable_const b)).sup (integrable_const (0 : ℝ)))
      (ae_of_all _ fun ω ↦ le_max_left _ _)
  have hnn : 0 ≤ᵐ[μ] μ[fun ω ↦ max (Y j ω - b) 0 | ℱ i] :=
    condExp_nonneg (ae_of_all _ fun ω ↦ le_max_right _ _)
  have hlin : μ[fun ω ↦ Y j ω - b | ℱ i] =ᵐ[μ] μ[Y j | ℱ i] - fun _ ↦ b := by
    refine (condExp_sub (m := ℱ i) hYj (integrable_const b)).trans ?_
    rw [condExp_const (ℱ.le i)]
  filter_upwards [hlow, hnn, hlin, hY.ae_le_condExp hij] with ω h1 h2 h3 h4
  simp only [Pi.zero_apply, Pi.sub_apply] at h1 h2 h3 h4 ⊢
  refine max_le ?_ h2
  linarith

end CallPayoff

end MeasureTheory
