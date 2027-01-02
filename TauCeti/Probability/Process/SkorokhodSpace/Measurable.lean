/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SkorokhodSpace.Topology

import Mathlib.Topology.Separation.PerfectlyNormal
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Process.SkorokhodSpace.Convergence
import TauCeti.Probability.Process.SkorokhodSpace.Evaluation
import TauCeti.Probability.Process.SkorokhodSpace.Separable
import TauCeti.Probability.Process.StoppedValue.Basic
import TauCeti.Probability.Process.StoppingApproximation
import TauCeti.Topology.Order.Cadlag
import TauCeti.Topology.Order.Monotone.Basic
import TauCeti.MeasureTheory.MeasurableSpace.Comap
import TauCeti.MeasureTheory.MeasurableSpace.StrictMono
import TauCeti.MeasureTheory.Measure.Comap
import TauCeti.Topology.Order.IsLUB
import TauCeti.Topology.Order.SigmaCompact

/-!
# Measurable functionals of càdlàg paths

These measurability results let users evaluate a random càdlàg path at a measurable random time,
including taking its left limit at that time. For an ordered state space, the supremum result also
makes the running supremum of a random path measurable at each fixed time.

Fixed-time evaluation, joint evaluation in path and time, and the left-limit functional are Borel
measurable on half-line càdlàg paths with their J1 topology. For ordered paths, `sSup (x '' J)` is
measurable for every set of times `J`; conditionally complete orders use `sSup ∅` for an empty image
or one unbounded above (zero in the real case). Evaluation and left limits need no separability or
completeness of the state space.

For a pseudo-emetric Borel state space, without separability, evaluations at any dense set of
times generate the same σ-algebra as evaluations at all times. With second countability, this is
the Borel σ-algebra, the corresponding finite-dimensional cylinders form a π-system generating it,
finite-dimensional laws determine a finite measure, and a map into path space is measurable, or
almost everywhere measurable, exactly when its evaluations at the times of a dense set are. No
completeness is assumed; second countability enters only through the Borel σ-algebras of finite
products, and measure uniqueness assumes finiteness only of the first measure.

## Main declarations

* `TauCeti.Cadlag.measurable_eval`: measurability of evaluation at a fixed time.
* `TauCeti.Cadlag.measurableSet_setOf_continuousAt`: the paths continuous at a fixed time form a
  Borel set.
* `TauCeti.Cadlag.measurableSet_setOf_continuousAt₂`: the pairs of a path and a time at which it is
  continuous form a measurable set.
* `TauCeti.Cadlag.measurableSet_setOf_strictMono`: the strictly increasing paths form a Borel set.
* `TauCeti.Cadlag.measurable_finsetRestrict_eval`: measurability of evaluation at finitely many
  times, from the J1 Borel σ-algebra to `MeasurableSpace.pi`, which can differ from
  `borel (J → E)` without second countability.
* `TauCeti.Cadlag.measurable_eval₂`: joint measurability of path and time evaluation.
* `TauCeti.Cadlag.measurable_leftLim₂`: joint measurability of the left limit in path and time.
* `TauCeti.Cadlag.measurable_leftLim`: measurability of the left-limit functional at a fixed time.
* `TauCeti.Cadlag.measurable_sSup_image`: measurability of arbitrary suprema of ordered paths.
* `IsClosed.measurableSet_cadlag_setOf_forall_mem_apply_mem`: the paths with values in a closed set
  at every time of an arbitrary set of times form a Borel set.
* `TauCeti.Cadlag.iSup_comap_eval_eq_iSup_of_dense`: dense-time evaluations generate the same
  σ-algebra as evaluations at all times, without second countability.
* `TauCeti.Cadlag.measurableSpace_eq_iSup_comap_eval`: evaluations on a dense set generate the
  Borel σ-algebra.
* `TauCeti.Cadlag.measurable_iff_eval_of_dense`, `TauCeti.Cadlag.aemeasurable_iff_eval_of_dense`:
  a map into path space is measurable, or almost everywhere measurable, iff its evaluations at a
  dense set of times are.
* `Dense.cadlag_aemeasurable`: it is almost everywhere measurable if its evaluations at the finite
  sets of times of a dense set are.
* `TauCeti.Cadlag.measure_ext_of_eval`: finite-dimensional laws at a dense set of times determine
  a finite law.
* `TauCeti.Cadlag.measure_map_coe_injective`: a measure on path space, finite or not, is determined
  by its image on the space of all functions of time.
* `TauCeti.Cadlag.isPiSystem_eval`, `TauCeti.Cadlag.generateFrom_eval`: the separating π-system of
  finite-dimensional cylinders and its generation theorem.
* `TauCeti.Cadlag.measurable_iff_eval`: a map into path space is measurable iff every evaluation is.

## Implementation notes

Fixed-time evaluation is recovered from Ethier–Kurtz's right-hand time averages (7.2),
`ε⁻¹ ∫_t^{t+ε} f(x(s)) ds` for bounded continuous real test functions, applying Mathlib's
limit-of-measurable argument `measurable_of_tendsto_metrizable'`. Their limit comes from Tau
Ceti's `intervalIntegral.tendsto_sub_inv_smul_integral_nhdsGT`, with right continuity transported
through nonnegative-time truncation by `IsRightContinuous.comp_monotone`.
Joint evaluation applies `IsStoppingTime.aemeasurable_stoppedValue` to the constant filtration and
counting measure; `Measure.ae_count_iff` makes equality with its measurable representative
pointwise. Left limits use evaluations at `t - 1 / (n + 1)`. Suprema use Mathlib's
`exists_countable_subset_mem_closure_inter_Ici`, as in
`IsRightContinuousOn.separableSpace_image`, to choose a countable subset whose rightward closure
contains every time in `J`, and Tau Ceti's `csSup_eq_of_subset_of_subset_closure` to compare the two
suprema. Second countability is derived locally from the ordered pseudo-emetric space's
σ-compactness, proved in `TauCeti.Topology.Order.SigmaCompact`.

For dense-time generation, right-continuity along a decreasing sequence from the dense set makes
every fixed-time evaluation measurable for the supremum σ-algebra. The grid step paths, continuous
in their finite-dimensional values and converging in J1, then approximate the identity on path
space; limits of measurable maps finish the generation argument. Second countability of `E` is
used only through `Pi.opensMeasurableSpace`: open sets of the finite products of copies of `E` are
measurable for the product σ-algebra, so the continuous step-path map is measurable. Uniqueness
applies Mathlib's `MeasureTheory.ext_of_generate_finite` directly to finite-dimensional cylinders,
with the empty marginal identifying total masses.

## References

* S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley,
  1986, Chapter 3, (7.2) and Proposition 7.1 with (7.1), (7.4)–(7.6), pp. 127–128.
* P. Billingsley, *Convergence of Probability Measures*, second edition, Wiley, 1999, p. 134,
  and Theorem 16.6(ii)–(iii), p. 172, for the case `E = ℝ`.

The all-times reduction adapts `ContinuousMap.borel_eq_iSup_comap_eval_of_dense`; uniqueness uses
Mathlib's `MeasureTheory.ext_of_generate_finite`.
-/

public section

open Filter Function Set TopologicalSpace MeasureTheory Metric
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace TauCeti.Cadlag

variable {E : Type*}

/-- Composition with the nonnegative-time truncation is measurable along each càdlàg path. -/
private theorem measurable_time_comp [TopologicalSpace E] (f : E →ᵇ ℝ) (x : Cadlag E) :
    Measurable fun u : ℝ ↦ f (x u.toNNReal) :=
  (x.isCadlag.isRightContinuous.continuous_comp f.continuous).measurable.comp
    continuous_real_toNNReal.measurable

/-- For bounded continuous `f`, `x ↦ ∫ u in a..b, f (x u.toNNReal)` is J1-continuous,
for any endpoints `a`, `b`. -/
private theorem continuous_intervalIntegral_comp [PseudoEMetricSpace E] (f : E →ᵇ ℝ) (a b : ℝ) :
    Continuous fun x : Cadlag E ↦ ∫ u in a..b, f (x u.toNNReal) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ ↦ ‖f‖)
  · exact Eventually.of_forall fun y ↦ (measurable_time_comp f y).aestronglyMeasurable
  · exact Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ _ ↦ f.norm_coe_le_norm _
  · exact intervalIntegrable_const
  · filter_upwards [x.ae_continuousAt_toNNReal] with u huc
    intro _hu
    exact f.continuous.continuousAt.comp (continuousAt_eval_iff.2 huc)

/-- Right-continuity makes right averages of a bounded continuous function tend to its value. -/
private theorem tendsto_rightAverage [TopologicalSpace E]
    (f : E →ᵇ ℝ) (x : Cadlag E) (t : ℝ≥0) :
    Tendsto (fun s : ℝ ↦ (s - (t : ℝ))⁻¹ • ∫ u in (t : ℝ)..s, f (x u.toNNReal))
      (𝓝[>] (t : ℝ)) (𝓝 (f (x t))) := by
  have hmeas : StronglyMeasurableAtFilter (fun u : ℝ ↦ f (x u.toNNReal))
      (𝓝[>] (t : ℝ)) volume :=
    (measurable_time_comp f x).stronglyMeasurable.stronglyMeasurableAtFilter
  have hg : ContinuousWithinAt (fun u : ℝ ↦ f (x u.toNNReal)) (Ioi (t : ℝ)) (t : ℝ) := by
    simpa only [Function.comp_def, Real.toNNReal_coe] using
      ((IsRightContinuous.comp_monotone x.isCadlag.isRightContinuous Real.toNNReal_monotone
        continuous_real_toNNReal.isRightContinuous).continuous_comp f.continuous (t : ℝ))
  simpa only [Real.toNNReal_coe] using
    TauCeti.intervalIntegral.tendsto_sub_inv_smul_integral_nhdsGT hmeas hg

/-- Evaluation at a fixed time is Borel measurable for the J1 topology. -/
theorem measurable_eval [PseudoEMetricSpace E] [MeasurableSpace E] [BorelSpace E] (t : ℝ≥0) :
    Measurable fun x : Cadlag E ↦ x t := by
  apply measurable_of_isClosed
  intro C hC
  obtain ⟨g, hC, hg⟩ :=
    perfectlyNormalSpace_iff_forall_isClosed_preimage_zero.1 inferInstance C hC
  let f : E →ᵇ ℝ := .ofNormedAddCommGroup g g.continuous 1 fun y ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hg y).1]
    exact (hg y).2
  have hm : Measurable fun x : Cadlag E ↦ f (x t) := by
    apply measurable_of_tendsto_metrizable' (𝓝[>] (t : ℝ))
      (f := fun s : ℝ ↦ fun x : Cadlag E ↦ (s - (t : ℝ))⁻¹ •
        ∫ u in (t : ℝ)..s, f (x u.toNNReal))
    · intro s
      have hc : Continuous (fun _ : Cadlag E ↦ (s - (t : ℝ))⁻¹) := continuous_const
      exact (hc.smul (continuous_intervalIntegral_comp f (t : ℝ) s)).measurable
    · rw [tendsto_pi_nhds]
      exact fun x ↦ tendsto_rightAverage f x t
  have hfg : ⇑f = g := BoundedContinuousFunction.coe_ofNormedAddCommGroup ..
  rw [hC, ← hfg]
  exact hm (measurableSet_singleton 0)

/-- The coordinate process is measurable at each fixed time. -/
@[fun_prop]
theorem measurable_coord [PseudoEMetricSpace E] [MeasurableSpace E] [BorelSpace E] (t : ℝ≥0) :
    Measurable (coord t : Cadlag E → E) := by
  rw [coord_def]
  exact measurable_eval t

/-- The set of paths continuous at a given time is Borel for the J1 topology. -/
@[measurability]
theorem measurableSet_setOf_continuousAt [PseudoEMetricSpace E] (t : ℝ≥0) :
    MeasurableSet {x : Cadlag E | ContinuousAt x t} :=
  (isGδ_setOf_continuousAt t).measurableSet

/-- The pairs of a path and a time at which the path is continuous form a measurable set. -/
@[measurability]
theorem measurableSet_setOf_continuousAt₂ [PseudoEMetricSpace E] :
    MeasurableSet {p : Cadlag E × ℝ≥0 | ContinuousAt p.1 p.2} :=
  (measurableSet_of_continuousAt fun p : Cadlag E × ℝ≥0 ↦ p.1 p.2).congr <|
    Set.ext fun _ ↦ continuousAt_eval₂_iff

/-- For second-countable values, the strictly increasing paths form a Borel set for the J1 topology.
Unlike the monotone paths, they need not form a closed set. -/
@[measurability]
theorem measurableSet_setOf_strictMono [PseudoEMetricSpace E] [LinearOrder E]
    [OrderClosedTopology E] [SecondCountableTopology E] :
    MeasurableSet {y : Cadlag E | StrictMono y} := by
  borelize E
  obtain ⟨S, hSc, hS⟩ := exists_countable_dense ℝ≥0
  -- Strict monotonicity of a monotone path can be tested on `S`.
  have h : {y : Cadlag E | StrictMono y} =
      {y : Cadlag E | Monotone y} ∩ (fun y (s : S) ↦ y s) ⁻¹' {x | StrictMono x} := by
    ext y
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq]
    exact ⟨fun hy ↦ ⟨hy.monotone, fun _ _ hpq ↦ hy hpq⟩, fun ⟨hm, hs⟩ ↦
      hS.strictMono_of_monotone hm fun p hp q hq hpq ↦ hs (a := ⟨p, hp⟩) (b := ⟨q, hq⟩) hpq⟩
  rw [h]
  have := hSc.to_subtype
  exact isClosed_setOf_monotone.measurableSet.inter <|
    (Measurable.of_eval fun s : S ↦ measurable_eval s.val) TauCeti.measurableSet_setOf_strictMono

/-- Finite evaluation is measurable from the J1 Borel σ-algebra to the product σ-algebra
`MeasurableSpace.pi`, which can differ from `borel (J → E)` without second countability. -/
theorem measurable_finsetRestrict_eval [PseudoEMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (J : Finset ℝ≥0) : Measurable fun (x : Cadlag E) (t : J) ↦ x t :=
  Measurable.of_eval fun _ ↦ measurable_eval _

/-- Evaluation is jointly Borel measurable in a càdlàg path and a time. -/
theorem measurable_eval₂ [PseudoEMetricSpace E] [MeasurableSpace E] [BorelSpace E] :
    Measurable fun p : Cadlag E × ℝ≥0 ↦ p.1 p.2 := by
  let X : ℝ≥0 → (Cadlag E × ℝ≥0) → E := fun s p ↦ p.1 s
  let τ : (Cadlag E × ℝ≥0) → WithTop ℝ≥0 := fun p ↦ p.2
  have hX (s : ℝ≥0) : Measurable (X s) := (measurable_eval s).comp measurable_fst
  have hτmeas : Measurable τ := measurable_snd.withTop_coe
  have hτ : IsStoppingTime (Filtration.const ℝ≥0 _ le_rfl) τ := fun i ↦ by
    rw [Filtration.const_apply]
    exact measurableSet_le hτmeas measurable_const
  have hrc : ∀ᵐ p ∂Measure.count, τ p ≠ ⊤ →
      ContinuousWithinAt (fun u ↦ X u p) (Ici (τ p).untopA) (τ p).untopA :=
    ae_of_all _ fun p _ ↦
      isRightContinuous_iff_continuousWithinAt_Ici.mp p.1.isCadlag.isRightContinuous (τ p).untopA
  have hstopped : AEMeasurable (stoppedValue X τ) Measure.count :=
    hτ.aemeasurable_stoppedValue hX hrc
  have heq (p : Cadlag E × ℝ≥0) : hstopped.mk (stoppedValue X τ) p = p.1 p.2 := by
    rw [← Measure.ae_count_iff.1 hstopped.ae_eq_mk p]
    -- The local stopping time is definitionally the coercion of the second component.
    exact stoppedValue_of_eq (by rfl)
  have heqfun : hstopped.mk (stoppedValue X τ) = fun p ↦ p.1 p.2 := funext heq
  rw [← heqfun]
  exact hstopped.measurable_mk

/-- Taking the left limit jointly in a càdlàg path and a time is Borel measurable for the J1
topology. -/
theorem measurable_leftLim₂ [PseudoEMetricSpace E] [MeasurableSpace E] [BorelSpace E] :
    Measurable fun p : Cadlag E × ℝ≥0 ↦ Function.leftLim p.1 p.2 := by
  have hε : Tendsto (fun n : ℕ ↦ (1 / (n + 1) : ℝ≥0)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  apply measurable_of_tendsto_metrizable
    (f := fun n (p : Cadlag E × ℝ≥0) ↦ p.1 (p.2 - 1 / (n + 1)))
  · intro n
    exact measurable_eval₂.comp (measurable_fst.prodMk (measurable_snd.sub measurable_const))
  · rw [tendsto_pi_nhds]
    rintro ⟨x, t⟩
    have htlim : Tendsto (fun n : ℕ ↦ t - 1 / (n + 1)) atTop (𝓝 t) := by
      simpa using hε.const_sub t
    by_cases ht : t = 0
    · subst t
      simpa [leftLim_eq_of_isBot isBot_zero] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ x 0) atTop (𝓝 (x 0)))
    · apply (x.isCadlag.tendsto_nhdsLT_leftLim t).comp
      rw [tendsto_nhdsWithin_iff]
      refine ⟨htlim, Eventually.of_forall fun n ↦
        tsub_lt_self (pos_of_ne_zero ht) (by positivity)⟩

/-- Taking the left limit at a fixed time is Borel measurable for the J1 topology. -/
theorem measurable_leftLim [PseudoEMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (t : ℝ≥0) : Measurable fun x : Cadlag E ↦ Function.leftLim x t :=
  measurable_leftLim₂.comp (measurable_id.prodMk measurable_const)

/-- Every set of times `J` has a countable subset `D` such that, for every càdlàg path, the values
at the times of `J` lie in the closure of the values at the times of `D`. The set `D` does not
depend on the path. -/
private theorem exists_countable_subset_forall_image_subset_closure [TopologicalSpace E]
    (J : Set ℝ≥0) :
    ∃ D ⊆ J, D.Countable ∧ ∀ x : Cadlag E, x '' J ⊆ closure (x '' D) := by
  obtain ⟨D, hDJ, hDc, hJD⟩ := exists_countable_subset_mem_closure_inter_Ici J
  refine ⟨D, hDJ, hDc, fun x ↦ ?_⟩
  rintro _ ⟨s, hsJ, rfl⟩
  have hxIci : ContinuousWithinAt x (Ici s) s :=
    continuousWithinAt_Ioi_iff_Ici.mp (x.isCadlag.isRightContinuous s)
  have hm : x s ∈ closure (x '' (D ∩ Ici s)) :=
    (hxIci.mono inter_subset_right).mem_closure_image (hJD s hsJ)
  exact closure_mono (image_mono inter_subset_left) hm

/-- For every set of times `J`, `x ↦ sSup (x '' J)` is Borel measurable on ordered càdlàg paths.
It is the supremum of `x` over `J` when `J` is nonempty and `x` is bounded above on `J`;
conditional completeness uses `sSup ∅` for an empty image or one unbounded above
(so `0` for `ℝ`). -/
theorem measurable_sSup_image [PseudoEMetricSpace E] [ConditionallyCompleteLinearOrder E]
    [OrderTopology E] [MeasurableSpace E] [BorelSpace E]
    (J : Set ℝ≥0) : Measurable fun x : Cadlag E ↦ sSup (x '' J) := by
  have : SigmaCompactSpace E := TauCeti.sigmaCompactSpace_of_compactIccSpace E
  have : SecondCountableTopology E := EMetric.secondCountable_of_sigmaCompact E
  obtain ⟨D, hDJ, hDc, hclosure⟩ := exists_countable_subset_forall_image_subset_closure (E := E) J
  have heq (x : Cadlag E) : sSup (x '' J) = sSup (x '' D) :=
    TauCeti.csSup_eq_of_subset_of_subset_closure (image_mono hDJ) (hclosure x)
  simp_rw [heq]
  exact Measurable.sSup hDc fun s _ ↦ measurable_eval s

/-- For every set of times `J` and every closed set `C`, the càdlàg paths whose values at the times
of `J` all lie in `C` form a Borel set for the J1 topology. The set `J` need not be measurable. -/
theorem _root_.IsClosed.measurableSet_cadlag_setOf_forall_mem_apply_mem [PseudoEMetricSpace E]
    {C : Set E} (hC : IsClosed C) (J : Set ℝ≥0) :
    MeasurableSet {x : Cadlag E | ∀ t ∈ J, x t ∈ C} := by
  borelize E
  obtain ⟨D, hDJ, hDc, hclosure⟩ := exists_countable_subset_forall_image_subset_closure (E := E) J
  -- By right-continuity it suffices to consider the times of the countable set `D`.
  have heq : {x : Cadlag E | ∀ t ∈ J, x t ∈ C} = ⋂ t ∈ D, (fun x ↦ x t) ⁻¹' C := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter, mem_preimage]
    exact ⟨fun h t ht ↦ h t (hDJ ht), fun h t ht ↦
      closure_minimal (image_subset_iff.2 h) hC (hclosure x (mem_image_of_mem x ht))⟩
  rw [heq]
  exact .biInter hDc fun t _ ↦ measurable_eval t hC.measurableSet

section EvalGeneration

private theorem measurable_eval_of_dense [TopologicalSpace E] [PseudoMetrizableSpace E]
    [MeasurableSpace E] [BorelSpace E] {Ω : Type*} {mΩ : MeasurableSpace Ω} {S : Set ℝ≥0}
    (hS : Dense S) {f : Ω → Cadlag E}
    (hf : ∀ t ∈ S, Measurable[mΩ, inferInstance] fun ω ↦ f ω t) (t : ℝ≥0) :
    Measurable[mΩ, inferInstance] fun ω ↦ f ω t := by
  obtain ⟨s, -, hsS, hs⟩ := hS.exists_seq_strictAnti_tendsto t
  apply measurable_of_tendsto_metrizable (f := fun n ω ↦ f ω (s n))
  · exact fun n ↦ hf (s n) (hsS n).2
  · rw [tendsto_pi_nhds]
    intro ω
    have hright : Tendsto (fun n ↦ s n) atTop (𝓝[>] t) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨hs, Eventually.of_forall fun n ↦ (hsS n).1⟩
    exact ((f ω).isCadlag.isRightContinuous t).tendsto.comp hright

private theorem measurable_eval_iSup_of_dense [TopologicalSpace E] [PseudoMetrizableSpace E]
    [MeasurableSpace E] [BorelSpace E] {S : Set ℝ≥0} (hS : Dense S) (t : ℝ≥0) :
    @Measurable (Cadlag E) E
      (⨆ s ∈ S, MeasurableSpace.comap (fun x : Cadlag E ↦ x s) ‹MeasurableSpace E›)
      ‹MeasurableSpace E› (fun x ↦ x t) := by
  let mS : MeasurableSpace (Cadlag E) :=
    ⨆ s ∈ S, MeasurableSpace.comap (fun x : Cadlag E ↦ x s) ‹MeasurableSpace E›
  exact measurable_eval_of_dense (mΩ := mS) hS (fun s hs ↦
    (comap_measurable _).mono (le_iSup₂_of_le s hs le_rfl) le_rfl) t

private theorem measurable_of_forall_measurable_eval [PseudoEMetricSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {f : Ω → Cadlag E}
    (hf : ∀ t, Measurable[mΩ, inferInstance] fun ω ↦ f ω t) :
    Measurable[mΩ, inferInstance] f := by
  apply measurable_of_tendsto_metrizable (f := fun n ω ↦ gridStepPath n (f ω))
  · intro m
    rw [gridStepPath_eq_comp]
    exact (continuous_finStepPath (gridTimes m)).measurable.comp
      (Measurable.of_eval fun _ ↦ hf _)
  · rw [tendsto_pi_nhds]
    exact fun ω ↦ tendsto_gridStepPath (f ω)

/-- Evaluations on a dense set generate the same σ-algebra as evaluations at all times. -/
theorem iSup_comap_eval_eq_iSup_of_dense [TopologicalSpace E] [PseudoMetrizableSpace E]
    [MeasurableSpace E] [BorelSpace E] {S : Set ℝ≥0} (hS : Dense S) :
    (⨆ t ∈ S, MeasurableSpace.comap (fun x : Cadlag E ↦ x t) ‹MeasurableSpace E›) =
      ⨆ t : ℝ≥0, MeasurableSpace.comap (fun x : Cadlag E ↦ x t) ‹MeasurableSpace E› := by
  apply le_antisymm
  · exact iSup₂_le_iSup (fun t ↦ t ∈ S) _
  · exact iSup_le fun t ↦ (measurable_eval_iSup_of_dense hS t).comap_le

/-- **The Borel σ-algebra is generated by the evaluations** at the times of any dense set. -/
theorem measurableSpace_eq_iSup_comap_eval [PseudoEMetricSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {S : Set ℝ≥0} (hS : Dense S) :
    (inferInstance : MeasurableSpace (Cadlag E)) =
      ⨆ t ∈ S, MeasurableSpace.comap (fun x : Cadlag E ↦ x t) ‹MeasurableSpace E› := by
  refine le_antisymm ?_ (iSup₂_le fun t _ ↦ (measurable_eval t).comap_le)
  simpa only [MeasurableSpace.comap_id] using
    (measurable_of_forall_measurable_eval
      (mΩ := ⨆ t ∈ S, MeasurableSpace.comap (fun x : Cadlag E ↦ x t) _)
      (f := id) (measurable_eval_iSup_of_dense hS)).comap_le

/-- **The law of the values at all times determines a measure** on half-line càdlàg paths: two
measures with the same image under `x ↦ (x t)_t` on the space of all functions `ℝ≥0 → E` are equal.
The measures need not be finite, unlike in `TauCeti.Cadlag.measure_ext_of_eval`. -/
theorem measure_map_coe_injective [PseudoEMetricSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] :
    Injective (Measure.map fun (x : Cadlag E) t ↦ x t) := by
  refine Measure.map_injective_of_comap ((measurableSpace_eq_iSup_comap_eval dense_univ).trans ?_)
  simpa only [mem_univ, iSup_pos] using
    (MeasurableSpace.comap_process_pi fun t (x : Cadlag E) ↦ x t).symm

/-- A map into path space is measurable exactly when its evaluations at the times of a dense set
are. -/
theorem measurable_iff_eval_of_dense [PseudoEMetricSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {Ω : Type*} [MeasurableSpace Ω] {f : Ω → Cadlag E}
    {S : Set ℝ≥0} (hS : Dense S) : Measurable f ↔ ∀ t ∈ S, Measurable (fun ω ↦ f ω t) := by
  rw [measurable_iff_forall_measurable_comp_of_eq_iSup_comap
    (f := fun (t : S) (x : Cadlag E) ↦ x t)
    ((measurableSpace_eq_iSup_comap_eval hS).trans iSup_subtype'), Subtype.forall]

/-- A map into path space is almost everywhere measurable exactly when its evaluations at the times
of a dense set are. The exceptional null sets of the evaluations may depend on the time. -/
theorem aemeasurable_iff_eval_of_dense [PseudoEMetricSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → Cadlag E} {S : Set ℝ≥0} (hS : Dense S) :
    AEMeasurable f μ ↔ ∀ t ∈ S, AEMeasurable (fun ω ↦ f ω t) μ := by
  refine ⟨fun hf t _ ↦ (measurable_eval t).comp_aemeasurable hf, fun hf ↦ ?_⟩
  -- Null measurability is measurability for the completed σ-algebra, so evaluations detect it.
  have hnull : NullMeasurable f μ :=
    (measurable_iff_eval_of_dense (Ω := NullMeasurableSpace Ω μ) hS).2
      fun t ht ↦ (hf t ht).nullMeasurable.measurable'
  exact hnull.aemeasurable

/-- A map into path space is almost everywhere measurable if its evaluations at the finite sets of
times of a dense set are, for instance if they converge in distribution. -/
theorem _root_.Dense.cadlag_aemeasurable [PseudoEMetricSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → Cadlag E} {S : Set ℝ≥0} (hS : Dense S)
    (hf : ∀ J : Finset ℝ≥0, ↑J ⊆ S → AEMeasurable (fun ω (t : J) ↦ f ω t) μ) :
    AEMeasurable f μ :=
  (aemeasurable_iff_eval_of_dense hS).2 fun t ht ↦
    aemeasurable_pi_iff.1 (hf {t} (by simpa using ht)) ⟨t, by simp⟩

/-- The finite-dimensional cylinder sets based on a prescribed set of times form a π-system. -/
theorem isPiSystem_eval [TopologicalSpace E] [MeasurableSpace E] (S : Set ℝ≥0) :
    IsPiSystem {A : Set (Cadlag E) |
      ∃ (J : Finset ℝ≥0) (B : Set (J → E)), ↑J ⊆ S ∧ MeasurableSet B ∧
        (fun x (t : J) ↦ x t) ⁻¹' B = A} := by
  classical
  rintro A ⟨J, B, hJS, hB, rfl⟩ C ⟨K, D, hKS, hD, rfl⟩ _
  let left : ((J ∪ K : Finset ℝ≥0) → E) → (J → E) :=
    Finset.restrict₂ (π := fun _ : ℝ≥0 ↦ E) Finset.subset_union_left
  let right : ((J ∪ K : Finset ℝ≥0) → E) → (K → E) :=
    Finset.restrict₂ (π := fun _ : ℝ≥0 ↦ E) Finset.subset_union_right
  have hleft : Measurable left := Finset.measurable_restrict₂ _
  have hright : Measurable right := Finset.measurable_restrict₂ _
  refine ⟨J ∪ K, left ⁻¹' B ∩ right ⁻¹' D,
    by simpa only [Finset.coe_union] using Set.union_subset hJS hKS,
    (hB.preimage hleft).inter (hD.preimage hright), ?_⟩
  ext x
  simp only [Set.mem_preimage, Set.mem_inter_iff, left, right, Finset.restrict₂_def]

/-- The finite-dimensional cylinder sets based on a dense set of times generate the Borel
σ-algebra. -/
theorem generateFrom_eval [PseudoEMetricSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {S : Set ℝ≥0} (hS : Dense S) :
    MeasurableSpace.generateFrom {A : Set (Cadlag E) |
      ∃ (J : Finset ℝ≥0) (B : Set (J → E)), ↑J ⊆ S ∧ MeasurableSet B ∧
        (fun x (t : J) ↦ x t) ⁻¹' B = A} =
      (inferInstance : MeasurableSpace (Cadlag E)) := by
  apply le_antisymm
  · apply MeasurableSpace.generateFrom_le
    rintro A ⟨J, B, _hJS, hB, rfl⟩
    exact (measurable_finsetRestrict_eval J) hB
  · rw [measurableSpace_eq_iSup_comap_eval hS]
    refine iSup_le fun t ↦ iSup_le fun ht ↦ ?_
    intro B hB
    obtain ⟨D, hD, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hB
    apply MeasurableSpace.measurableSet_generateFrom
    let B' : Set (({t} : Finset ℝ≥0) → E) := (fun v ↦ v ⟨t, by simp⟩) ⁻¹' D
    have hB' : MeasurableSet B' := hD.preimage (measurable_pi_apply _)
    exact ⟨{t}, B', by simpa, hB', rfl⟩

/-- **Finite-dimensional laws determine a law** on half-line càdlàg paths, already on a dense
set of times. The empty marginal forces equality of total masses. -/
theorem measure_ext_of_eval [PseudoEMetricSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {P Q : Measure (Cadlag E)} [IsFiniteMeasure P]
    {S : Set ℝ≥0} (hS : Dense S)
    (h : ∀ J : Finset ℝ≥0, ↑J ⊆ S →
      P.map (fun x (t : J) ↦ x t) = Q.map (fun x (t : J) ↦ x t)) :
    P = Q := by
  have hcylinder (J : Finset ℝ≥0) (hJS : ↑J ⊆ S) (B : Set (J → E))
      (hB : MeasurableSet B) :
      P ((fun x (t : J) ↦ x t) ⁻¹' B) = Q ((fun x (t : J) ↦ x t) ⁻¹' B) := by
    have hh := congrArg (fun R : Measure (J → E) ↦ R B) (h J hJS)
    simpa only [Measure.map_apply (measurable_finsetRestrict_eval J) hB] using hh
  refine MeasureTheory.ext_of_generate_finite _ (generateFrom_eval hS).symm
    (isPiSystem_eval S) ?_ ?_
  · rintro A ⟨J, B, hJS, hB, rfl⟩
    exact hcylinder J hJS B hB
  · simpa only [Set.preimage_univ] using hcylinder ∅ (by simp) Set.univ MeasurableSet.univ

/-- A map into càdlàg path space is measurable exactly when every fixed-time evaluation is. -/
theorem measurable_iff_eval [PseudoEMetricSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {Ω : Type*} [MeasurableSpace Ω] {f : Ω → Cadlag E} :
    Measurable f ↔ ∀ t, Measurable (fun ω ↦ f ω t) := by
  simpa only [Set.mem_univ, forall_const] using measurable_iff_eval_of_dense (f := f) dense_univ

end EvalGeneration

end TauCeti.Cadlag
