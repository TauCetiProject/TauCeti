/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import TauCeti.Algebra.GroupAction.OrbitRelQuotient.InvariantFunction

/-!
# Strongly measurable functions on a quotient

A quotient `Quotient s` of a measurable space carries the quotient σ-algebra, for which a function
on the quotient is measurable exactly when its composite with the quotient map is (Mathlib's
`measurable_from_quotient`). The same holds for strong measurability, with values in a
pseudo-metrizable space. In particular a strongly measurable function that is invariant under
a group action defines a strongly measurable function on the orbit space.

## Main results

* `stronglyMeasurable_from_quotient`: a function on a quotient is strongly measurable exactly when
  its composite with the quotient map is.
* `MeasureTheory.StronglyMeasurable.comp_out_of_smul_invariant`: the function `q ↦ F q.out` on the
  orbit space attached to a strongly measurable invariant function `F` is strongly measurable.
-/

public section

open MeasureTheory

/-- A function on a quotient is strongly measurable for the quotient σ-algebra exactly when its
composite with the quotient map is strongly measurable. -/
theorem stronglyMeasurable_from_quotient {α β : Type*} [MeasurableSpace α] {s : Setoid α}
    [TopologicalSpace β] [TopologicalSpace.PseudoMetrizableSpace β] {f : Quotient s → β} :
    StronglyMeasurable f ↔ StronglyMeasurable (f ∘ Quotient.mk'') := by
  borelize β
  simp only [stronglyMeasurable_iff_measurable_separable, measurable_from_quotient,
    Quotient.mk''_surjective.range_comp]

/-- A strongly measurable function on `X` that is invariant under the action of a group `H` induces
a strongly measurable function on the orbit space. -/
@[to_additive /-- A strongly measurable function on `X` that is invariant under the additive action
of an additive group `H` induces a strongly measurable function on the orbit space. -/]
theorem MeasureTheory.StronglyMeasurable.comp_out_of_smul_invariant {H X β : Type*} [Group H]
    [MulAction H X] [MeasurableSpace X] [TopologicalSpace β]
    [TopologicalSpace.PseudoMetrizableSpace β] {F : X → β} (hF : StronglyMeasurable F)
    (hinv : ∀ (h : H) (x : X), F (h • x) = F x) :
    StronglyMeasurable fun q : MulAction.orbitRel.Quotient H X ↦ F q.out :=
  stronglyMeasurable_from_quotient.2 <| by
    have h : (fun q : MulAction.orbitRel.Quotient H X ↦ F q.out) ∘ Quotient.mk'' = F :=
      funext (TauCeti.MulAction.apply_out_mk_of_smul_invariant hinv)
    rwa [h]
