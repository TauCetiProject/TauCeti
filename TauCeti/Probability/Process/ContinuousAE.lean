/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Process.Indistinguishable
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Continuous processes and time-product almost-everywhere identities

A time-product almost-everywhere identity between processes with almost surely continuous
paths holds simultaneously at all times of a half-open interval. The left endpoint is
included, even though it has zero Lebesgue measure. No continuity at the excluded right
endpoint is needed.

For continuous fields evaluated along a process with a deterministic starting point, this
recovers equality of the fields at that point. This is useful when an identity first obtained
almost everywhere along trajectories must be evaluated at the initial state.

Over a separable time domain, processes with almost surely continuous paths which agree
almost surely at each fixed time are indistinguishable. This identifies continuous versions,
for instance of stochastic integrals determined separately at each time.

An almost surely continuous real process is bounded on each compact horizon outside events of
small probability: the events on which its path is continuous and bounded by `R` up to a horizon
have complements of measure tending to zero. This localizes limit theorems for functions of the
process that have no moment bounds: a convergence in measure that depends on a continuous state
function only along the path holds as soon as it holds for bounded continuous state functions
(`TauCeti.tendstoInMeasure_of_forall_bounded_continuous`).

The main inputs are Mathlib's product-measure section theorem `ae_ae_of_ae_prod` and
`Measure.eqOn_Ico_of_ae_eq`, which extends equality from a full-measure dense subset.
-/

public section

open MeasureTheory Set

namespace TauCeti

variable {Ω E Y : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P]
  [TopologicalSpace Y] [T2Space Y] {a b : ℝ}

/-- Continuous processes equal almost everywhere for Lebesgue time times the sample measure
are equal simultaneously on `[a,b)` outside a single sample-null set. No measurability of
individual paths or joint measurability beyond the product-a.e. hypothesis is required. -/
theorem ae_eqOn_Ico_of_ae_eq_prod {f g : ℝ → Ω → Y}
    (hf : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ f t ω) (Ico a b))
    (hg : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ g t ω) (Ico a b))
    (hfg : ∀ᵐ p ∂(volume.restrict (Ico a b)).prod P, f p.1 p.2 = g p.1 p.2) :
    ∀ᵐ ω ∂P, EqOn (fun t ↦ f t ω) (fun t ↦ g t ω) (Ico a b) := by
  have hsections := Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hfg)
  filter_upwards [hf, hg, hsections] with ω hf hg hfg
  exact Measure.eqOn_Ico_of_ae_eq volume hfg hf hg

/-- A time-product-a.e. identity between continuous fields along a process holds at its
deterministic starting point. Only a nonzero sample measure is needed, not a probability
measure. The process need not be adapted or solve a differential equation. -/
theorem eq_of_ae_eq_along_process [TopologicalSpace E] [NeZero P]
    {D : Set (E × ℝ)} {F G : E × ℝ → Y} {S : ℝ → Ω → E} {x : E}
    (hab : a < b) (hF : ContinuousOn F D) (hG : ContinuousOn G D)
    (hS : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ S t ω) (Ico a b))
    (hD : ∀ᵐ ω ∂P, ∀ t ∈ Ico a b, (S t ω, t) ∈ D)
    (hstart : ∀ᵐ ω ∂P, S a ω = x)
    (hfg : ∀ᵐ p ∂(volume.restrict (Ico a b)).prod P,
      F (S p.1 p.2, p.1) = G (S p.1 p.2, p.1)) :
    F (x, a) = G (x, a) := by
  have hf : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ F (S t ω, t)) (Ico a b) := by
    filter_upwards [hS, hD] with ω hS hD
    exact hF.comp (hS.prodMk continuousOn_id) hD
  have hg : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ G (S t ω, t)) (Ico a b) := by
    filter_upwards [hS, hD] with ω hS hD
    exact hG.comp (hS.prodMk continuousOn_id) hD
  obtain ⟨ω, heq, hstart⟩ := ((ae_eqOn_Ico_of_ae_eq_prod hf hg hfg).and hstart).exists
  simpa only [hstart] using heq (left_mem_Ico.mpr hab)

omit [SFinite P] in
/-- Processes with almost surely continuous paths over a separable time domain are
indistinguishable once they agree almost surely at each fixed time. Only a countable dense
set of times is used, so no measurability of the paths is required. -/
theorem indist_of_forall_ae_eq {ι : Type*} [TopologicalSpace ι] [TopologicalSpace.SeparableSpace ι]
    {X X' : ι → Ω → Y} (hX : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω)
    (hX' : ∀ᵐ ω ∂P, Continuous fun t ↦ X' t ω) (h : ∀ t, X t =ᵐ[P] X' t) :
    ProbabilityTheory.Indistinguishable P X X' := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ι
  filter_upwards [hX, hX', (ae_ball_iff hDc).2 fun t _ ↦ h t] with ω hω hω' hD
  exact congr_fun (Continuous.ext_on hDd hω hω' fun t ht ↦ hD t ht)

section Bounded

open Filter
open scoped NNReal Topology

omit [SFinite P] in
/-- **Continuous paths are eventually bounded.** For a real process with measurable values and
almost surely continuous paths, the events on which the path is continuous and bounded by `R` on
`[0, T]` exhaust the sample space up to measure zero: their complements have measure tending to
zero as `R → ∞`. These events need not be measurable. -/
theorem tendsto_measure_compl_setOf_continuous_and_abs_le [IsFiniteMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (hX : ∀ t, Measurable (X t)) (hcont : ∀ᵐ ω ∂P, Continuous (X · ω))
    (T : ℝ≥0) :
    Tendsto (fun R : ℕ ↦ P {ω | Continuous (X · ω) ∧ ∀ s ∈ Iic T, |X s ω| ≤ R}ᶜ) atTop (𝓝 0) := by
  -- Bounds on a countable dense set of times give measurable approximations of these events.
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  let A (R : ℕ) : Set Ω := {ω | ∀ q ∈ D ∩ Iio (T + 1), |X q ω| ≤ R}
  have hAm (R : ℕ) : MeasurableSet (A R) := by
    have : A R = ⋂ q ∈ D ∩ Iio (T + 1), {ω | |X q ω| ≤ R} := by ext ω; simp [A]
    rw [this]
    exact MeasurableSet.biInter (hDc.mono inter_subset_left) fun q _ ↦
      measurableSet_le (continuous_abs.measurable.comp (hX q)) measurable_const
  have hA : Tendsto (fun R ↦ P (A R)ᶜ) atTop (𝓝 0) := by
    refine tendsto_measure_compl_of_ae_eventually_mem
      (.of_forall fun R ↦ (hAm R).nullMeasurableSet) (hcont.mono fun ω hω ↦ ?_)
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T + 1)).exists_bound_of_continuousOn
      hω.continuousOn
    filter_upwards [eventually_ge_atTop ⌈M⌉₊] with R hR q hq
    calc
      |X q ω| ≤ M := by simpa only [Real.norm_eq_abs] using hM q ⟨zero_le, hq.2.le⟩
      _ ≤ ⌈M⌉₊ := Nat.le_ceil M
      _ ≤ R := by exact_mod_cast hR
  have hN : P {ω | ¬Continuous (X · ω)} = 0 := ae_iff.1 hcont
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hA (fun _ ↦ zero_le)
    fun R ↦ ?_
  calc
    _ ≤ P ((A R)ᶜ ∪ {ω | ¬Continuous (X · ω)}) := measure_mono fun ω hω ↦ by
        by_contra hcon
        simp only [mem_union, mem_compl_iff, mem_ofPred_eq, not_or, not_not] at hcon
        refine hω ⟨hcon.2, fun s hs ↦ ?_⟩
        -- A closed bound on a dense set of times extends to all times by continuity.
        have hsub : Iio (T + 1) ⊆ closure (Iio (T + 1) ∩ D) :=
          hDd.open_subset_closure_inter isOpen_Iio
        have hclosed : IsClosed {s | |X s ω| ≤ R} :=
          isClosed_le (continuous_abs.comp hcon.2) continuous_const
        exact closure_minimal (fun q (hq : q ∈ Iio (T + 1) ∩ D) ↦ hcon.1 q ⟨hq.2, hq.1⟩) hclosed
          (hsub (lt_of_le_of_lt hs (lt_add_one T)))
    _ ≤ P (A R)ᶜ + P {ω | ¬Continuous (X · ω)} := measure_union_le _ _
    _ = P (A R)ᶜ := by rw [hN, add_zero]

omit [SFinite P] in
/-- **Localizing state functions to bounded ones.** Let `X` be a real process with measurable
values and almost surely continuous paths, and let `f g` (a family indexed by `ι`) and `f' g` be
random variables built from a state function `g : ℝ → ℝ` that depend on `g` only through its
values along the path of `X` up to time `T`. If `f g` converges in measure to `f' g` for every
bounded continuous `g`, then it does for every continuous `g`: on the events where the path is
bounded by `R` up to `T`, `g` agrees along the path with its composition with the truncation to
`[-R, R]`. -/
theorem tendstoInMeasure_of_forall_bounded_continuous [IsFiniteMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (hX : ∀ t, Measurable (X t)) (hcont : ∀ᵐ ω ∂P, Continuous (X · ω))
    (T : ℝ≥0) {ι F : Type*} [EDist F] {l : Filter ι} {f : (ℝ → ℝ) → ι → Ω → F}
    {f' : (ℝ → ℝ) → Ω → F}
    (hloc : ∀ g₁ g₂ ω, (∀ s ∈ Iic T, g₁ (X s ω) = g₂ (X s ω)) →
      (∀ k, f g₁ k ω = f g₂ k ω) ∧ f' g₁ ω = f' g₂ ω)
    (hbdd : ∀ g, Continuous g → (∃ C, ∀ x, |g x| ≤ C) → TendstoInMeasure P (f g) l (f' g))
    {g : ℝ → ℝ} (hg : Continuous g) :
    TendstoInMeasure P (f g) l (f' g) := by
  -- Truncating the state at level `R` makes `g` bounded.
  let gR (R : ℕ) (x : ℝ) : ℝ := g (max (-(R : ℝ)) (min R x))
  have hgR (R : ℕ) : Continuous (gR R) :=
    hg.comp (continuous_const.max (continuous_const.min continuous_id))
  have hgR_eq (R : ℕ) {x : ℝ} (hx : |x| ≤ R) : gR R x = g x := by
    simp only [gR, min_eq_right (abs_le.1 hx).2, max_eq_right (abs_le.1 hx).1]
  have hbound (R : ℕ) : ∃ C, ∀ x, |gR R x| ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := -(R : ℝ)) (b := R)).exists_bound_of_continuousOn
      hg.continuousOn
    refine ⟨C, fun x ↦ ?_⟩
    simpa only [Real.norm_eq_abs] using hC _ ⟨le_max_left _ _,
      max_le (by linarith [(R.cast_nonneg : (0 : ℝ) ≤ R)]) (min_le_left _ _)⟩
  -- Localize on the events that the path is continuous and bounded by `R` up to `T`.
  have hagree (R : ℕ) (ω : Ω) (hω : ω ∈ {ω | Continuous (X · ω) ∧ ∀ s ∈ Iic T, |X s ω| ≤ R}) :=
    hloc g (gR R) ω fun s hs ↦ (hgR_eq R (hω.2 s hs)).symm
  exact tendstoInMeasure_of_eqOn_of_tendsto_measure_compl (L := atTop)
    (fun R ↦ hbdd (gR R) (hgR R) (hbound R)) (fun R k ω hω ↦ (hagree R ω hω).1 k)
    (fun R ω hω ↦ (hagree R ω hω).2) (tendsto_measure_compl_setOf_continuous_and_abs_le hX hcont T)

end Bounded

end TauCeti
