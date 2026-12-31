/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.Transitive
public import TauCeti.Dynamics.TopologicalMixing
public import TauCeti.Topology.Instances.AddCircle.Flow
public import TauCeti.Topology.Instances.EReal.Flow
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Checks: topologically transitive flows

* The translation flow on `AddCircle p` is topologically transitive for every `p`; for `p ≠ 0`
  this is the circle, and the flow is the flow on a periodic orbit of period `|p|`. For the
  unit-speed flow on `UnitAddCircle` the time-`1` map is the identity, which is not transitive:
  transitivity of the flow does not pass to its time-`t` maps.
* The translation flow `x ↦ x + t` on `EReal`, a compact metrizable space without isolated points,
  is topologically transitive, since the orbit of `0` is the dense set of reals. No forward orbit
  is dense, as the forward orbit of `x` lies in `[x, ⊤]`. So a transitive flow on a compact metric
  space without isolated points need not have a dense forward orbit; it has a dense orbit
  (`Flow.isTopologicallyTransitive_iff_exists_dense_orbit`).
-/

public section

open Set Filter Topology

namespace TauCeti.Examples.FlowTransitive

/-! ### Translation flows on the circle -/

/-- **Check.** The translation flow on `AddCircle p` is topologically transitive, for every `p`:
every orbit is the whole space. For `p ≠ 0` this is the flow on a periodic orbit of period `|p|`,
and for `p = 0` it is the translation flow on `ℝ`. -/
theorem isTopologicallyTransitive_translationFlow (p : ℝ) :
    (AddCircle.translationFlow p).IsTopologicallyTransitive := by
  refine Flow.isTopologicallyTransitive_of_dense_orbit (x := 0) ?_
  convert dense_univ
  refine eq_univ_of_forall fun y ↦ ?_
  induction y using QuotientAddGroup.induction_on with
  | H z =>
    exact (Flow.mem_orbit_iff _).2 ⟨z, by simp⟩

/-- **Check.** The time-`1` map of the unit-speed flow on the circle is the identity, and its
iterates are not topologically transitive: the time-`t` map of a transitive flow need not be
transitive. -/
theorem not_isTopologicallyTransitive_translationFlow_one :
    AddCircle.translationFlow (1 : ℝ) 1 = id ∧
      ¬ MulAction.IsTopologicallyTransitive
        (IterateMulAct (AddCircle.translationFlow (1 : ℝ) 1)) UnitAddCircle :=
  have hid : AddCircle.translationFlow (1 : ℝ) 1 = id :=
    (AddCircle.translationFlow_eq_id_iff 1).2 (AddSubgroup.mem_zmultiples 1)
  ⟨hid, hid ▸ TauCeti.not_isTopologicallyTransitive_id⟩

/-! ### The translation flow on `EReal` -/

/-- **Check.** The translation flow on `EReal` is topologically transitive: the orbit of `0` is
the dense set of reals. -/
theorem isTopologicallyTransitive_erealTranslationFlow :
    EReal.translationFlow.IsTopologicallyTransitive := by
  refine Flow.isTopologicallyTransitive_of_dense_orbit (x := 0) ?_
  have hd : Dense (range ((↑) : ℝ → EReal)) :=
    EReal.denseRange_ratCast.mono (range_comp_subset_range _ _)
  convert hd using 1
  ext y
  simp [Flow.orbit_eq_range]

/-- The forward orbit of `x` under the translation flow on `EReal` lies in `[x, ⊤]`. -/
theorem forwardOrbit_erealTranslationFlow_subset (x : EReal) :
    EReal.translationFlow.forwardOrbit x ⊆ Ici x := by
  rintro _ ⟨⟨t, ht⟩, rfl⟩
  exact (le_add_of_nonneg_right (EReal.coe_nonneg.2 ht)).trans_eq
    (EReal.translationFlow_apply t x).symm

/-- **Check.** No forward orbit of the translation flow on `EReal` is dense, although `EReal` is a
compact metrizable space without isolated points and the flow is topologically transitive. -/
theorem not_dense_forwardOrbit_erealTranslationFlow (x : EReal) :
    ¬ Dense (EReal.translationFlow.forwardOrbit x) := by
  intro h
  have hx : Ici x = univ :=
    (h.mono (forwardOrbit_erealTranslationFlow_subset x)).closure_eq.symm.trans
      isClosed_Ici.closure_eq |>.symm
  obtain rfl : x = ⊥ := le_bot_iff.1 (hx ▸ mem_univ ⊥ : ⊥ ∈ Ici x)
  have hsub : EReal.translationFlow.forwardOrbit ⊥ ⊆ {⊥} := by
    rintro _ ⟨⟨t, -⟩, rfl⟩
    exact (EReal.translationFlow_apply t ⊥).trans (EReal.bot_add t)
  have := (h.mono hsub).closure_eq
  rw [closure_singleton] at this
  exact bot_ne_top ((this ▸ mem_univ ⊤ : ⊤ ∈ ({⊥} : Set EReal))).symm

example : CompactSpace EReal := inferInstance

example : TopologicalSpace.MetrizableSpace EReal := inferInstance

example (x : EReal) : (𝓝[≠] x).NeBot := inferInstance

end TauCeti.Examples.FlowTransitive
