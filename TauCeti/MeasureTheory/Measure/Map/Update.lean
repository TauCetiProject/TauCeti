/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Function.DependsOn
public import Mathlib.MeasureTheory.Measure.AEMeasurable

/-!
# Pushforwards under the replacement of a coordinate

Let `μ` be a measure on a product `∀ k, X k`, and replace the `i`-th coordinate of a point `u` by
a function `f u` of the other coordinates. The image of `μ` determines `f` almost everywhere: it is
carried by the set where the `i`-th coordinate is equal to `f`.

## Main statements

* `MeasureTheory.Measure.map_update_eq_map_update_iff`: replacing the `i`-th coordinate by `f`, a
  function of the other coordinates, or by `g` gives the same image of `μ` if and only if `f = g`
  almost everywhere.
-/

public section

open Function Set

namespace MeasureTheory.Measure

/-- Let `f` be a measurable function that does not depend on the `i`-th coordinate. Replacing the
`i`-th coordinate by `f` or by `g` gives the same image of a measure `μ` if and only if `f = g`
almost everywhere. -/
theorem map_update_eq_map_update_iff {ι : Type*} [DecidableEq ι] {X : ι → Type*}
    [∀ k, MeasurableSpace (X k)] {μ : Measure (∀ k, X k)} {i : ι} [MeasurableEq (X i)]
    {f g : (∀ k, X k) → X i} (hf : Measurable f) (hfi : DependsOn f {i}ᶜ) (hg : AEMeasurable g μ) :
    μ.map (fun u ↦ update u i (f u)) = μ.map (fun u ↦ update u i (g u)) ↔ f =ᵐ[μ] g := by
  refine ⟨fun h ↦ ?_, fun h ↦ map_congr (h.mono fun u hu ↦ congrArg (update u i) hu)⟩
  have hfu (u : ∀ k, X k) (t : X i) : f (update u i t) = f u :=
    hfi fun k hk ↦ update_of_ne hk _ _
  have hN : MeasurableSet {u : ∀ k, X k | u i = f u} :=
    measurableSet_eq_fun (measurable_pi_apply i) hf
  have hae : ∀ᵐ u ∂μ.map fun u ↦ update u i (f u), u i = f u :=
    (ae_map_iff (by fun_prop) hN).2 (ae_of_all _ fun u ↦ by simp [hfu])
  have hg' : AEMeasurable (fun u ↦ update u i (g u)) μ :=
    measurable_update'.comp_aemeasurable (aemeasurable_id.prodMk hg)
  rw [h, ae_map_iff hg' hN] at hae
  exact hae.mono fun u hu ↦ by simpa [hfu] using hu.symm

end MeasureTheory.Measure
