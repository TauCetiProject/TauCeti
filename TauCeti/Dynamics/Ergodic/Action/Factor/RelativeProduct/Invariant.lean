/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.ConditionalLabelEntropy.Mass
public import TauCeti.Dynamics.Ergodic.Action.Factor.RelativeProduct
import TauCeti.Probability.Kernel.Composition.MeasureCompProd

/-!
# Transport of relative self-joinings

Let `T` preserve finite measures between standard Borel spaces. Suppose the measurable
labels `a` and `a'` take values in spaces with measurable diagonals. If `a` and `a' ∘ T` have
the same atoms, `Prod.map T T` sends the relative self-joining over `a` to that over `a'`.
For probability measures, each joining is the law of two points sampled independently
given their common label.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti

variable {X X' Y Y' : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
  [MeasurableSpace X'] [StandardBorelSpace X'] [Nonempty X']
  [MeasurableSpace Y] [MeasurableEq Y] [MeasurableSpace Y'] [MeasurableEq Y']
  {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure X'} [IsFiniteMeasure ν]
  {T : X → X'} {a : X → Y} {a' : X' → Y'}

/-- Suppose two measurable labels take values in spaces with measurable diagonals.
A measure-preserving map between finite standard Borel measure spaces transports the relative
self-joinings if the source label and the pullback of the target label have the same atoms. -/
theorem _root_.MeasureTheory.MeasurePreserving.relativeSelfJoining_measurePreserving
    (hT : MeasurePreserving T μ ν) (ha : Measurable a) (ha' : Measurable a')
    (hi : ∀ x y, a' (T y) = a' (T x) ↔ a y = a x) :
    MeasurePreserving (Prod.map T T) (relativeSelfJoining a μ) (relativeSelfJoining a' ν) := by
  rw [relativeSelfJoining_eq_compProd ha, relativeSelfJoining_eq_compProd ha']
  refine hT.compProd hT.measurable ?_
  filter_upwards [hT.conditionalMeasure_equivariant ha ha' hi] with x hx
  exact ⟨hT.measurable, by simpa only [conditionalMeasure_def, Kernel.comap_apply] using hx⟩

end TauCeti
