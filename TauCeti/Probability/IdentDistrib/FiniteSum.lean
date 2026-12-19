/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.IdentDistrib
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable

/-!
# Laws of finite sums in nonseparable spaces

Families with the same joint law have identically distributed finite sums.
A.e. strong measurability suffices even when addition is not measurable for the product of
the ambient Borel sigma-algebras: each coordinate of the joint law has essentially separable
range.
-/

public section

open MeasureTheory

namespace ProbabilityTheory.IdentDistrib

/-- Finite families with the same joint law have identically distributed sums.
Only the first family needs an explicit a.e. strong measurability assumption. -/
theorem sum {Ω Ω' ι E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype ι]
    [AddCommMonoid E] [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
    [ContinuousAdd E] [MeasurableSpace E] [BorelSpace E] {μ : Measure Ω} {ν : Measure Ω'}
    {X : ι → Ω → E} {Y : ι → Ω' → E} (h : IdentDistrib (fun ω i => X i ω) (fun ω i => Y i ω) μ ν)
    (hX : ∀ i, AEStronglyMeasurable (X i) μ) :
    IdentDistrib (fun ω => ∑ i, X i ω) (fun ω => ∑ i, Y i ω) μ ν := by
  let Z : Ω → ι → E := fun ω i => X i ω
  have hZ : AEMeasurable Z μ := .of_eval fun i => (hX i).aemeasurable
  have hcoord (i : ι) : AEStronglyMeasurable (fun z : ι → E => z i) (μ.map Z) := by
    have hi := (hX i).aestronglyMeasurable_id_map
    have heq : (μ.map Z).map (fun z => z i) = μ.map (X i) :=
      AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable hZ
    rw [← heq] at hi
    exact hi.comp_aemeasurable (measurable_pi_apply i).aemeasurable
  exact h.comp_of_aemeasurable
    (Finset.aestronglyMeasurable_fun_sum _ fun i _ => hcoord i).aemeasurable

end ProbabilityTheory.IdentDistrib
