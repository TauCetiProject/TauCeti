/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.Topology.Algebra.GroupAction.ConnectedComponents
import TauCeti.NumberTheory.Padics.PadicInt.Basic

/-!
# A connected orbit space whose group is not transitive on components

If a compact group `K` acts continuously on a space `X` with connected orbit space, then `K`
permutes the connected components of `X` transitively
(`ConnectedComponents.isPretransitive_iff_preconnectedSpace_orbitRelQuotient`). This file shows that
compactness cannot be weakened to local compactness. The discrete group `ℤ` acts on `ℤ_[p]` by
translation, with dense orbits. So for `X` connected with any action of `ℤ` by continuous maps,
such as the trivial one, the orbit space of `ℤ_[p] × X` is connected. But the components of
`ℤ_[p] × X` are the sets `{a} × X`, and `ℤ` is not transitive on the first coordinates `a`.

The same example shows that the openness hypothesis cannot be dropped from the criterion for a
group with a compact subgroup
(`ConnectedComponents.isPretransitive_iff_preconnectedSpace_orbitRelQuotient_of_discreteTopology`):
for the trivial subgroup of `ℤ` it asks that the components of `ℤ_[p] × X` be open.

## Main results

* `PadicInt.intTranslation`: the translation action of `ℤ` on `ℤ_[p]`, written multiplicatively.
* `PadicInt.isMinimal_intTranslation`: its orbits are dense.
* `PadicInt.connectedSpace_orbitRelQuotient_intTranslation_prod`: the orbit space of `ℤ_[p] × X` is
  connected.
* `PadicInt.not_isPretransitive_intTranslation_connectedComponents_prod`: the action on the
  components of `ℤ_[p] × X` is not transitive.
-/

public section

open MulAction

namespace PadicInt

variable (p : ℕ) [Fact p.Prime]

/-- The translation action `n • a = n + a` of `ℤ`, written multiplicatively, on `ℤ_[p]`. It is a
local instance in this file only. -/
noncomputable abbrev intTranslation : MulAction (Multiplicative ℤ) ℤ_[p] :=
  MulAction.compHom ℤ_[p] (Int.castAddHom ℤ_[p]).toMultiplicative

attribute [local instance] intTranslation

variable {p}

/-- The element `n` of `ℤ` acts on `ℤ_[p]` by adding `n`. -/
theorem intTranslation_smul_def (n : Multiplicative ℤ) (a : ℤ_[p]) :
    n • a = (n.toAdd : ℤ_[p]) + a :=
  (rfl)

/-- The integers act on `ℤ_[p]` by continuous translations. -/
theorem continuousConstSMul_intTranslation : ContinuousConstSMul (Multiplicative ℤ) ℤ_[p] :=
  ⟨fun n ↦ by simpa only [intTranslation_smul_def] using continuous_const_add (n.toAdd : ℤ_[p])⟩

attribute [local instance] continuousConstSMul_intTranslation

/-- The orbits of `ℤ` acting on `ℤ_[p]` by translation are dense. -/
theorem isMinimal_intTranslation : IsMinimal (Multiplicative ℤ) ℤ_[p] := by
  refine ⟨fun a ↦ ?_⟩
  have h : DenseRange fun n : ℤ ↦ (n : ℤ_[p]) + a :=
    (add_right_surjective a).denseRange.comp denseRange_intCast (continuous_add_const a)
  exact h.mono (Set.range_subset_iff.2 fun n ↦ ⟨.ofAdd n, intTranslation_smul_def _ _⟩)

attribute [local instance] isMinimal_intTranslation

variable {X : Type*} [TopologicalSpace X] [MulAction (Multiplicative ℤ) X]

/-- For `X` connected, the orbit space of `ℤ` acting on `ℤ_[p] × X`, by translation on `ℤ_[p]`, is
connected. -/
theorem connectedSpace_orbitRelQuotient_intTranslation_prod [ConnectedSpace X] :
    ConnectedSpace (orbitRel.Quotient (Multiplicative ℤ) (ℤ_[p] × X)) where
  toNonempty := (inferInstance : Nonempty (ℤ_[p] × X)).map (Quotient.mk _)

/-- For `X` nonempty, the group `ℤ`, acting on `ℤ_[p] × X` by translation on `ℤ_[p]`, does not
permute the connected components transitively. -/
theorem not_isPretransitive_intTranslation_connectedComponents_prod [Nonempty X]
    [ContinuousConstSMul (Multiplicative ℤ) X] :
    ¬ IsPretransitive (Multiplicative ℤ) (ConnectedComponents (ℤ_[p] × X)) := by
  refine fun _ ↦ intCast_not_surjective (p := p) fun a ↦ ?_
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨n, hn⟩ := exists_smul_eq (Multiplicative ℤ)
    (ConnectedComponents.mk ((0 : ℤ_[p]), x)) (ConnectedComponents.mk (a, x))
  -- The first coordinate is constant on components, `ℤ_[p]` being totally disconnected.
  have hfst : n • (0 : ℤ_[p]) = a := by
    simpa only [ConnectedComponents.smul_mk, Continuous.connectedComponentsLift_apply_coe,
      Prod.smul_fst] using
      congrArg (continuous_fst (X := ℤ_[p]) (Y := X)).connectedComponentsLift hn
  exact ⟨n.toAdd, by rw [← hfst, intTranslation_smul_def, add_zero]⟩

end PadicInt
