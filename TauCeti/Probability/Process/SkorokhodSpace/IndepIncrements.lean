/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
public import TauCeti.Probability.Process.SkorokhodSpace.Topology
import TauCeti.MeasureTheory.Measure.Tight.Basic
import TauCeti.Probability.Independence.Basic
import TauCeti.Probability.Independence.Process.HasIndepIncrements
import TauCeti.Probability.Process.Aldous
import TauCeti.Probability.Process.Filtration.Comp
import TauCeti.Probability.Process.SkorokhodSpace.Aldous
import TauCeti.Probability.Process.SkorokhodSpace.Measurable
import TauCeti.Probability.Process.SkorokhodSpace.Modification
import TauCeti.Probability.Process.SkorokhodSpace.SequenceStepPath
import TauCeti.Topology.Instances.NNReal.Dyadic.Grid

/-!
# Càdlàg modifications of processes with independent increments

Let `X` be a process with time `ℝ≥0` and values in a complete separable normed group, such as a
separable Banach space. If `X` has independent increments and is continuous in probability, then it
has a modification all of whose paths are càdlàg
(`ProbabilityTheory.HasIndepIncrements.exists_cadlag_modification`). The increments need not be
stationary, and no value is prescribed at time `0`.

Right-continuity in probability alone does not suffice: a deterministic process has independent
increments, and a right-continuous path with no left limit at some time has no càdlàg modification.

## Proof

We may suppose that `X 0 = 0`. Let `Z n` be the step path with the values of `X` on the dyadic grid
of step `2⁻ⁿ`. At a dyadic time, `Z n` takes the value of `X` for all large `n`, so it suffices that
the laws of the `Z n` are tight (`MeasureTheory.IsTightMeasureSet.exists_cadlag_modification`), and
this follows from Aldous's criterion (`TauCeti.Cadlag.isTightMeasureSet_of_aldous`). Let `τ ≤ N` be
a stopping time for `Z n`. The increment of `Z n` over `[τ, τ + u]` is an increment of `X` from the
last grid time `σ` at or before `τ`, over a number of grid steps that takes one of two values. For
each grid time `s`, the event `σ = s` is determined by `X` up to time `s`, hence independent of the
increments of `X` after `s`. So the increment from `σ` is at least `ε` with probability at most that
of the least favourable `s ≤ N`, which is small for `u` small and `n` large because continuity in
probability is uniform on `[0, N]`.

Sato instead bounds the oscillations of `X` on a countable set of times and takes right limits.

## References

* K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge Studies in
  Advanced Mathematics 68, Cambridge University Press, 1999, Theorem 11.5, for processes in `ℝᵈ`.
* D. Aldous, *Stopping times and tightness*, Ann. Probab. 6 (1978), 335–340, Theorem 1.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup E]
  [MeasurableSpace E] [BorelSpace E] {X : ℝ≥0 → Ω → E}

/-- Let the increments of `X` after each time `s` be independent of `F s`, and let `τ` be a stopping
time of `F` sampled on the grid of step `1 / c`. If the increments of `X` over `j` grid steps from
each grid time that can start the cell of `τ` are at least `ε` with measure at most `η`, then so is
the increment from the start of the cell of `τ`. -/
private theorem measure_le_dist_natFloor_mul_div_le {F : Filtration ℝ≥0 mΩ}
    (hind : ∀ s t, s ≤ t → Indep (.comap (X t - X s) inferInstance) (F s) μ) {c : ℝ≥0}
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime (F.comp (monotone_natFloor_mul_div c))
      fun ω ↦ (τ ω : WithTop ℝ≥0))
    {j : ℕ} {ε : ℝ} {η : ℝ≥0∞} (h : ∀ k ∈ range fun ω ↦ ⌊c * τ ω⌋₊,
      μ {ω | ε ≤ dist (X ((k + j : ℕ) / c) ω) (X (k / c) ω)} ≤ η) :
    μ {ω | ε ≤ dist (X ((⌊c * τ ω⌋₊ + j : ℕ) / c) ω) (X (⌊c * τ ω⌋₊ / c) ω)} ≤ η := by
  have hset := hτ.measurableSet_natFloor_mul_eq
  -- Apply the bound for an event chosen by the independent index `⌊c τ⌋₊`.
  refine Probability.measure_mem_le_of_indepSet (σ := fun ω ↦ ⌊c * τ ω⌋₊)
    (B := fun k ↦ {ω | ε ≤ dist (X ((k + j : ℕ) / c) ω) (X (k / c) ω)})
    (fun k ↦ F.le _ _ (hset k)) (fun k _ ↦ ?_) h
  refine (hind (k / c) ((k + j : ℕ) / c) (by gcongr; simp)).indepSet_of_measurableSet
    ⟨{x | ε ≤ ‖x‖}, measurableSet_le measurable_const measurable_norm, ?_⟩ (hset k)
  simp [dist_eq_norm]

/-- The process `X` sampled on fine grids satisfies the uniform form of Aldous's condition: for all
`N` and `ε, η > 0`, there is a `δ > 0` such that, on every fine enough grid, the increments of the
sampled process over `[τ, τ + u]`, for `u ≤ δ` and stopping times `τ ≤ N`, are at least `ε` with
measure at most `η`. -/
private theorem exists_eventually_forall_measure_le_dist_natFloor_mul_div_le
    {F : Filtration ℝ≥0 mΩ}
    (hind : ∀ s t, s ≤ t → Indep (.comap (X t - X s) inferInstance) (F s) μ)
    (hX : ∀ t, TendstoInMeasure μ X (𝓝 t) (X t)) (N : ℝ≥0) {ε : ℝ} (hε : 0 < ε) {η : ℝ≥0∞}
    (hη : 0 < η) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ᶠ c : ℝ≥0 in atTop, ∀ τ : Ω → ℝ≥0,
      IsStoppingTime (F.comp (monotone_natFloor_mul_div c))
        (fun ω ↦ (τ ω : WithTop ℝ≥0)) →
      (∀ ω, τ ω ≤ N) → ∀ u ≤ δ,
        μ {ω | ε ≤ dist (X (⌊c * (τ ω + u)⌋₊ / c) ω) (X (⌊c * τ ω⌋₊ / c) ω)} ≤ η := by
  obtain ⟨V, hV, hVη⟩ :=
    (isCompact_Icc (a := 0) (b := N)).exists_mem_uniformity_forall_measure_le_edist_le
      (fun t _ ↦ hX t) (ENNReal.ofReal_pos.2 hε) (ENNReal.half_pos hη.ne')
  obtain ⟨r, hr, hrV⟩ := Metric.mem_uniformity_dist.1 hV
  lift r to ℝ≥0 using hr.le
  have hr' : (0 : ℝ≥0) < r := by exact_mod_cast hr
  refine ⟨r / 2, half_pos hr', ?_⟩
  filter_upwards [eventually_gt_atTop (2 / r)] with c hc τ hτ hτN u hu
  have hc0 : 0 < c := pos_of_gt hc
  have hcr : 1 / c < r / 2 := (one_div_lt hc0 (half_pos hr')).2 (by rwa [one_div_div])
  -- The increment runs over `⌊c u⌋` or `⌊c u⌋ + 1` steps of the grid.
  have hsteps (j : ℕ) (hj : j ≤ ⌊c * u⌋₊ + 1) :
      μ {ω | ε ≤ dist (X ((⌊c * τ ω⌋₊ + j : ℕ) / c) ω) (X (⌊c * τ ω⌋₊ / c) ω)} ≤ η / 2 := by
    refine measure_le_dist_natFloor_mul_div_le hind hτ ?_
    rintro _ ⟨ω, rfl⟩
    have hjr : (j : ℝ≥0) / c < r := by
      calc (j : ℝ≥0) / c ≤ (c * u + 1) / c := by
            gcongr
            exact (Nat.cast_le.2 hj).trans (by push_cast; gcongr; exact Nat.floor_le zero_le)
        _ = u + 1 / c := by field_simp
        _ < r / 2 + r / 2 := add_lt_add_of_le_of_lt hu hcr
        _ = r := add_halves r
    have hdist : dist (((⌊c * τ ω⌋₊ + j : ℕ) : ℝ≥0) / c) (⌊c * τ ω⌋₊ / c) < r := by
      simpa [add_div, NNReal.dist_eq, abs_div] using NNReal.coe_lt_coe.2 hjr
    have h := hVη (⌊c * τ ω⌋₊ / c) ⟨zero_le, ?_⟩ _ (hrV hdist)
    · simpa only [edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg, dist_comm] using h
    · rw [div_le_iff₀ hc0, mul_comm]
      exact (Nat.floor_le zero_le).trans (by gcongr; exact hτN ω)
  refine (measure_mono fun ω hω ↦ ?_).trans <|
    (measure_union_le _ _).trans <|
      (add_le_add (hsteps ⌊c * u⌋₊ (Nat.le_succ _)) (hsteps (⌊c * u⌋₊ + 1) le_rfl)).trans_eq
        (ENNReal.add_halves η)
  have hle : ⌊c * τ ω⌋₊ + ⌊c * u⌋₊ ≤ ⌊c * τ ω + c * u⌋₊ := Nat.le_floor <| by
    push_cast
    gcongr <;> exact Nat.floor_le zero_le
  have hlt : ⌊c * τ ω + c * u⌋₊ < (⌊c * τ ω⌋₊ + 1) + (⌊c * u⌋₊ + 1) :=
    (Nat.floor_lt zero_le).2 <| by
      push_cast
      exact add_lt_add (Nat.lt_floor_add_one _) (Nat.lt_floor_add_one _)
  obtain h | h : ⌊c * τ ω + c * u⌋₊ = ⌊c * τ ω⌋₊ + ⌊c * u⌋₊ ∨
      ⌊c * τ ω + c * u⌋₊ = ⌊c * τ ω⌋₊ + ⌊c * u⌋₊ + 1 := by omega
  · exact .inl (by simpa only [mem_ofPred_eq, mul_add, h] using hω)
  · exact .inr (by simpa only [mem_ofPred_eq, mul_add, h, add_assoc] using hω)

/-- The case of `ProbabilityTheory.HasIndepIncrements.exists_cadlag_modification` where `X` has
measurable coordinates and starts at `0`. -/
private theorem exists_cadlag_modification_aux [SecondCountableTopology E] [CompleteSpace E]
    (hm : ∀ t, Measurable (X t)) (h0 : ∀ᵐ ω ∂μ, X 0 ω = 0) (hinc : HasIndepIncrements X μ)
    (hX : ∀ t, TendstoInMeasure μ X (𝓝 t) (X t)) :
    ∃ Y : Ω → Cadlag E, Measurable Y ∧ ∀ t, (fun ω ↦ Y ω t) =ᵐ[μ] X t := by
  have : IsProbabilityMeasure μ := hinc.isProbabilityMeasure
  have hsm (t : ℝ≥0) : StronglyMeasurable (X t) := (hm t).stronglyMeasurable
  let F := Filtration.natural X hsm
  have hind (s t : ℝ≥0) (hst : s ≤ t) : Indep (.comap (X t - X s) inferInstance) (F s) μ :=
    hinc.indep_comap_sub_natural hsm h0 hst
  -- The paths of `X` sampled on the dyadic grids.
  let Z (n : ℕ) (ω : Ω) : Cadlag E := .stepPath (2 ^ n) fun j ↦ X (j / 2 ^ n) ω
  have hZ_apply (n : ℕ) (ω : Ω) (t : ℝ≥0) : Z n ω t = X (⌊2 ^ n * t⌋₊ / 2 ^ n) ω :=
    Cadlag.stepPath_apply _ _ _
  have hZF (n : ℕ) : Adapted (F.comp (monotone_natFloor_mul_div (2 ^ n)))
      fun t ω ↦ Z n ω t := by
    simpa only [hZ_apply] using (Filtration.stronglyAdapted_natural hsm).adapted.comp
      (monotone_natFloor_mul_div (2 ^ n))
  have hZ (n k : ℕ) {m : ℕ} (hnm : n ≤ m) (ω : Ω) :
      Z m ω (dyadicNNRat n k : ℝ≥0) = X (dyadicNNRat n k : ℝ≥0) ω := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
    simp only [hZ_apply, ← dyadicNNRat_scale n d k, coe_dyadicNNRat]
    rw [mul_div_cancel₀ _ (by positivity), Nat.floor_natCast]
  have htight : IsTightMeasureSet (range fun n ↦ μ.map (Z n)) := by
    refine Cadlag.isTightMeasureSet_of_aldous hZF denseRange_dyadicNNRat ?_ ?_
    · rintro _ ⟨⟨n, k⟩, rfl⟩
      refine isTightMeasureSet_range_of_eventually_eq
        (ν := μ.map (X (dyadicNNRat n k : ℝ≥0))) ?_
      rw [Nat.cofinite_eq_atTop]
      filter_upwards [eventually_ge_atTop n] with m hm
      simp only [hZ n k hm]
    · refine (forall_exists_eventually_measure_le_dist_le_iff_forall_tendstoInProbability
        (X := fun n t ω ↦ Z n ω t)).1 fun N ε hε η hη ↦ ?_
      obtain ⟨δ, hδ, h⟩ :=
        exists_eventually_forall_measure_le_dist_natFloor_mul_div_le hind hX N hε hη
      refine ⟨δ, hδ, ?_⟩
      simpa only [hZ_apply] using (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually h
  have hZm (n : ℕ) : Measurable (Z n) := Cadlag.measurable_iff_eval.2 fun t ↦ by
    simpa only [hZ_apply] using hm _
  refine htight.exists_cadlag_modification (l := atTop) (fun n ↦ (hZm n).aemeasurable)
    denseRange_dyadicNNRat ?_ fun t ↦ (hX t).mono nhdsWithin_le_nhds
  rintro _ ⟨⟨n, k⟩, rfl⟩
  refine .of_forall fun ω ↦ tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop n] with m hm using (hZ n k hm ω).symm

/-- **Processes with independent increments have càdlàg modifications** (Sato, Theorem 11.5). Let
`X` be a process with values in a complete separable normed group, with almost everywhere measurable
coordinates and independent increments, which is continuous in probability. Then there is a random
element `Y` of the Skorokhod space, that is, a process all of whose paths are càdlàg, with
`Y t = X t` almost surely for every time `t`. Nothing is assumed of `X 0`, and `Y` is unique up to a
null set by `Dense.cadlag_ae_eq`. The measure is a probability measure, because the increments are
independent. -/
theorem _root_.ProbabilityTheory.HasIndepIncrements.exists_cadlag_modification
    [SecondCountableTopology E] [CompleteSpace E]
    (hinc : HasIndepIncrements X μ) (hm : ∀ t, AEMeasurable (X t) μ)
    (hX : ∀ t, TendstoInMeasure μ X (𝓝 t) (X t)) :
    ∃ Y : Ω → Cadlag E, Measurable Y ∧ ∀ t, (fun ω ↦ Y ω t) =ᵐ[μ] X t := by
  -- Apply the previous case to a measurable version of `X - X 0`.
  let X' (t : ℝ≥0) (ω : Ω) : E := (hm t).mk (X t) ω - (hm 0).mk (X 0) ω
  have hX' (t : ℝ≥0) : X' t =ᵐ[μ] fun ω ↦ X t ω - X 0 ω :=
    (hm t).ae_eq_mk.symm.sub (hm 0).ae_eq_mk.symm
  have hm' (t : ℝ≥0) : Measurable (X' t) := (hm t).measurable_mk.sub (hm 0).measurable_mk
  have hinc' : HasIndepIncrements X' μ := (hinc.add_left fun ω ↦ -X 0 ω).congr fun t ↦ by
    filter_upwards [hX' t] with ω h
    rw [h, neg_add_eq_sub]
  have hlim (t : ℝ≥0) : TendstoInMeasure μ X' (𝓝 t) (X' t) := by
    have hsub : TendstoInMeasure μ (fun s ω ↦ X s ω - X 0 ω) (𝓝 t) fun ω ↦ X t ω - X 0 ω :=
      fun ε hε ↦ by simpa only [edist_sub_right] using hX t ε hε
    exact hsub.congr (fun s ↦ (hX' s).symm) (hX' t).symm
  obtain ⟨Y, hY, hYX⟩ := exists_cadlag_modification_aux hm' (.of_forall fun ω ↦ sub_self _) hinc'
    hlim
  refine ⟨fun ω ↦ ⟨fun t ↦ (hm 0).mk (X 0) ω + Y ω t,
    (Y ω).isCadlag.continuous_comp (g := fun x ↦ (hm 0).mk (X 0) ω + x) (by fun_prop)⟩,
    Cadlag.measurable_iff_eval.2 fun t ↦
      (hm 0).measurable_mk.add (Cadlag.measurable_iff_eval.1 hY t), fun t ↦ ?_⟩
  filter_upwards [hYX t, (hm t).ae_eq_mk] with ω h h'
  simp [h, h', X']

end TauCeti
