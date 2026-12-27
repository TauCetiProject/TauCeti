/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Topology.Instances.RatLemmas
public import TauCeti.Examples.Probability.Process.SkorokhodSpace.FiniteDimensional
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Dirac
import TauCeti.Probability.Process.SkorokhodSpace.Complete
import TauCeti.Probability.Process.SkorokhodSpace.Concat
public import TauCeti.Probability.Process.SkorokhodSpace.Map.OnePoint
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.CompactlySupported
import TauCeti.Topology.MetricSpace.Polish.LocallyCompact
import TauCeti.Topology.Order.Cadlag

/-!
# Checks: test functions vanishing at infinity

These examples check `TauCeti.Probability.Process.SkorokhodSpace.Map.OnePoint`.

* For a sequence of random paths and all test functions in `C₀(E, ℝ)`, tightness on the paths in
  `OnePoint E` with the metric `metrizableSpaceMetric (OnePoint E)` is Corollary 9.3 of Ethier and
  Kurtz, *Markov Processes: Characterization and Convergence*, Wiley, 1986, Chapter 3, p. 144.
* Test functions with compact support suffice for convergence in law.
* Local compactness is needed. No continuous real function on `ℚ` but `0` vanishes at infinity, so
  the test functions say nothing about the spikes `1_{[1, 1 + 1 / (n + 1))}` in `ℚ`. Their
  finite-dimensional laws converge to those of the zero path at all times other than `1`, but they
  do not converge in law.

That the limit must have its paths in `E` is checked on the constant real paths `n` in
`TauCeti.Examples.Probability.Process.SkorokhodSpace.Map.Law`.
-/

open Filter MeasureTheory Set TauCeti TauCeti.Cadlag TopologicalSpace Topology
open TauCeti.Examples.SkorokhodFiniteDimensional
open scoped NNReal ZeroAtInfty

public noncomputable section

namespace TauCeti.Examples.SkorokhodMap

section LocallyCompact

variable {E : Type*} [MetricSpace E] [LocallyCompactSpace E] [SecondCountableTopology E]

-- If the images of the laws `P n` under `x ↦ f ∘ x` are tight for every `f` vanishing at infinity,
-- then the `P n` are tight on the paths in the one-point compactification.
example {P : ℕ → Measure (Cadlag E)}
    (h : ∀ f : C₀(E, ℝ), IsTightMeasureSet (range fun n ↦ (P n).map (Cadlag.map f))) :
    letI := metrizableSpaceMetric (OnePoint E)
    IsTightMeasureSet (range fun n ↦ (P n).map (Cadlag.map ((↑) : E → OnePoint E))) := by
  let := metrizableSpaceMetric (OnePoint E)
  have := (dense_univ.cadlag_isTightMeasureSet_map_onePoint_iff (.refl (OnePoint E))
    (S := range P)).2 fun f _ ↦ by
      simpa only [← range_comp, Function.comp_def] using h f
  simpa only [← range_comp, Function.comp_def, Homeomorph.refl_apply, id_eq] using this

-- For convergence in law it suffices to test against the functions with compact support.
example [MeasurableSpace E] [BorelSpace E] {Ω : ℕ → Type*} {_ : ∀ n, MeasurableSpace (Ω n)}
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)] {Ω' : Type*}
    {_ : MeasurableSpace Ω'} {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {X : ∀ n, Ω n → Cadlag E} {Z : Ω' → Cadlag E}
    (h : ∀ f : C₀(E, ℝ), HasCompactSupport f →
      IsTightMeasureSet (range fun n ↦ (μ n).map fun ω ↦ Cadlag.map f (X n ω)))
    (hfdd : ∀ J : Finset ℝ≥0,
      TendstoInDistribution (fun n ω (t : J) ↦ X n ω t) atTop (fun ω (t : J) ↦ Z ω t) μ μ') :
    TendstoInDistribution X atTop Z μ μ' :=
  ZeroAtInftyContinuousMap.dense_compactlySupportedIdeal.cadlag_tendstoInDistribution_of_isTight_map
    (fun f hf ↦ h f (ZeroAtInftyContinuousMap.mem_compactlySupportedIdeal.1 hf))
    dense_univ fun J _ ↦ hfdd J

end LocallyCompact

/-- The spike `1_{[1, 1 + 1 / (n + 1))}`, as a path in `ℚ`. -/
def ratSpike (n : ℕ) : Cadlag ℚ :=
  concat (1 + 1 / ((n : ℝ≥0) + 1)) ⟨_, isCadlag_ite_le 1 1 0⟩ (const 0)

/-- The values of the rational spike. -/
theorem ratSpike_apply (n : ℕ) (t : ℝ≥0) :
    ratSpike n t = if t < 1 + 1 / ((n : ℝ≥0) + 1) then if 1 ≤ t then 1 else 0 else 0 := by
  rw [ratSpike, concat_apply, const_apply, coe_mk]

/-- Seen as a real path, the rational spike is the real spike. -/
theorem map_ratSpike (n : ℕ) : Cadlag.map ((↑) : ℚ → ℝ) (ratSpike n) = spike n := by
  ext t
  rw [map_apply _ Rat.continuous_coe_real, spike_apply, ratSpike_apply]
  split_ifs <;> simp_all [unitStep_apply]

-- The conclusion of `Dense.cadlag_tendstoInDistribution_of_isTight_map` fails for the spikes in
-- `ℚ`, although its other hypotheses hold.
example (μ : Measure Unit) [IsProbabilityMeasure μ] :
    (∀ f : C₀(ℚ, ℝ), IsTightMeasureSet
      (range fun n : ℕ ↦ μ.map fun _ ↦ Cadlag.map f (ratSpike n))) ∧
    (∀ J : Finset ℝ≥0, ↑J ⊆ ({1}ᶜ : Set ℝ≥0) → TendstoInDistribution
      (fun n (_ : Unit) (t : J) ↦ ratSpike n t) atTop (fun _ (t : J) ↦ const (0 : ℚ) t)
      (fun _ ↦ μ) μ) ∧
    ¬TendstoInDistribution (fun n (_ : Unit) ↦ ratSpike n) atTop (fun _ ↦ const (0 : ℚ))
      (fun _ ↦ μ) μ := by
  refine ⟨fun f ↦ ?_, fun J hJ ↦ ?_, fun h ↦ not_tendsto_diracProba_spike ?_⟩
  · obtain rfl := f.eq_zero_of_forall_interior_eq_empty fun _ ↦ Rat.interior_compact_eq_empty
    have h (n : ℕ) : Cadlag.map (0 : C₀(ℚ, ℝ)) (ratSpike n) = const 0 := by
      rw [FunLike.coe_zero, Pi.zero_def, map_fun_const]
    simp only [h, range_const]
    exact isTightMeasureSet_singleton
  · refine tendstoInDistribution_of_ae_tendsto (fun _ ↦ aemeasurable_const) aemeasurable_const <|
      ae_of_all _ fun _ ↦ tendsto_pi_nhds.2 fun t ↦ tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_spike_apply_eq_zero (hJ t.property)] with n hn
    rw [← map_ratSpike, map_apply _ Rat.continuous_coe_real, Rat.cast_eq_zero] at hn
    rw [hn, Cadlag.const_apply]
  · simpa [Function.comp_def, map_ratSpike] using
      (h.continuous_comp Rat.continuous_coe_real.cadlagMap).tendsto

end TauCeti.Examples.SkorokhodMap
