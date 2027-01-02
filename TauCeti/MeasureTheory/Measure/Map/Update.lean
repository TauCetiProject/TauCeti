/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Function.DependsOn
public import Mathlib.MeasureTheory.Measure.AEMeasurable
import TauCeti.MeasureTheory.OptimalTransport.GraphPlan.Basic

/-!
# Pushforwards under the replacement of a coordinate

Let `μ` be a measure on a product `∀ k, X k`, and replace the `i`-th coordinate of a point `u` by
a measurable function `f u` of the other coordinates. If the diagonal of `X i × X i` is measurable
(`MeasurableEq (X i)`), then among the `μ`-a.e. measurable replacements the image of `μ` determines
`f` almost everywhere: it is carried by the set where the `i`-th coordinate is equal to `f`.

## Main statements

* `MeasureTheory.Measure.map_update_eq_map_update_iff`: if `X i` has a measurable diagonal, `f` is a
  measurable function of the other coordinates and `g` is `μ`-a.e. measurable, then replacing the
  `i`-th coordinate by `f` or by `g` gives the same image of `μ` if and only if `f = g` almost
  everywhere.
-/

public section

open Function Set TauCeti

namespace MeasureTheory.Measure

/-- Suppose that the diagonal of `X i × X i` is measurable. Let `f` be a measurable function that
does not depend on the `i`-th coordinate, and let `g` be `μ`-a.e. measurable. Replacing the `i`-th
coordinate by `f` or by `g` gives the same image of `μ` if and only if `f = g` almost everywhere. -/
theorem map_update_eq_map_update_iff {ι : Type*} [DecidableEq ι] {X : ι → Type*}
    [∀ k, MeasurableSpace (X k)] {μ : Measure (∀ k, X k)} {i : ι} [MeasurableEq (X i)]
    {f g : (∀ k, X k) → X i} (hf : Measurable f) (hfi : DependsOn f {i}ᶜ) (hg : AEMeasurable g μ) :
    μ.map (fun u ↦ update u i (f u)) = μ.map (fun u ↦ update u i (g u)) ↔ f =ᵐ[μ] g := by
  refine ⟨fun h ↦ ?_, fun h ↦ map_congr (h.mono fun u hu ↦ congrArg (update u i) hu)⟩
  have hfu (u : ∀ k, X k) (t : X i) : f (update u i t) = f u :=
    hfi fun k hk ↦ update_of_ne hk _ _
  have hU : AEMeasurable (fun u ↦ update u i (g u)) μ :=
    measurable_update'.comp_aemeasurable (aemeasurable_id.prodMk hg)
  have hV : Measurable fun u : ∀ k, X k ↦ (u, u i) := by fun_prop
  -- The joint law of the new point and its `i`-th coordinate `g` is the graph plan of `f`.
  have hgraph : μ.map (fun u ↦ (update u i (g u), g u)) =
      graphPlan f (μ.map fun u ↦ update u i (g u)) := by
    have h' := congrArg (map fun u ↦ (u, u i)) h
    rw [map_map hV (by fun_prop), AEMeasurable.map_map_of_aemeasurable hV.aemeasurable hU] at h'
    rw [graphPlan_def, ← h, map_map (by fun_prop) (by fun_prop)]
    simpa [comp_def, hfu] using h'.symm
  filter_upwards [ae_eq_comp_of_map_prodMk_eq_graphPlan hf.aemeasurable hU hg hgraph] with u hu
  simpa [hfu] using hu.symm

end MeasureTheory.Measure
