/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Metrizable.ContinuousMap
import TauCeti.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import TauCeti.MeasureTheory.Constructions.Polish.RealInjection
import TauCeti.MeasureTheory.Integral.IntervalIntegral.IncrementShift

/-!
# Encoding measurable curves in a standard Borel space with an action of `ℝ`

Let `γ x : ℝ → Z`, for `x : X`, be a jointly measurable family of curves in a countably separated
measurable space, for instance a standard Borel space. Up to equality almost everywhere, these
curves can be encoded measurably by the points `J x` of a standard Borel space `C` with a measurable
action of `ℝ`, in such a way that translation of the curve corresponds to the action
(`TauCeti.exists_measurable_eq_vadd_iff_ae_eq`). The group law of the action holds at every point of
`C`, and not only almost everywhere. This makes the encoding useful for the study of flows that are
defined only almost everywhere.

The space `C` constructed here is the space of continuous paths `ω : ℝ → ℝ` with `ω 0 = 0`, with the
increment shift `(t +ᵥ ω) s = ω (s + t) - ω t`, and `J x` is the primitive of `v ↦ i (γ x v)` for a
bounded measurable injection `i : Z → ℝ` (`TauCeti.exists_measurable_injective_norm_le`).
-/

public section

open MeasureTheory Set Function

namespace TauCeti

/-- A jointly measurable family of curves in a countably separated measurable space is encoded, up
to equality almost everywhere, by a measurable map `J` to a standard Borel space with a measurable
action of `ℝ`. Translation of the curves by `t` corresponds to the action of `t`; for `t = 0` this
says that `J x = J y` exactly when the curves of `x` and `y` agree almost everywhere. -/
theorem exists_measurable_eq_vadd_iff_ae_eq {X Z : Type*} [MeasurableSpace X]
    [MeasurableSpace Z] [MeasurableSpace.CountablySeparated Z] {γ : X → ℝ → Z}
    (hγ : Measurable (uncurry γ)) :
    ∃ (C : Type) (_ : MeasurableSpace C) (_ : StandardBorelSpace C) (_ : AddAction ℝ C)
      (_ : MeasurableVAdd₂ ℝ C) (J : X → C), Measurable J ∧
        ∀ x y t, J y = t +ᵥ J x ↔ ∀ᵐ v, γ y v = γ x (v + t) := by
  obtain ⟨i, him, hi, c, hc⟩ := exists_measurable_injective_norm_le Z
  have hg : Measurable (uncurry fun x v ↦ i (γ x v)) := him.comp hγ
  have hloc (x : X) : LocallyIntegrable (fun v ↦ i (γ x v)) := by
    refine (locallyIntegrable_const c).mono (hg.comp measurable_prodMk_left).aestronglyMeasurable
      (ae_of_all _ fun v ↦ ?_)
    exact (hc _).trans (Real.le_norm_self c)
  have hC : StandardBorelSpace (BasedMap ℝ ℝ 0 0) :=
    ((ContinuousMap.measurable_eval (0 : ℝ)) (measurableSet_singleton (0 : ℝ))).standardBorel
  refine ⟨BasedMap ℝ ℝ 0 0, inferInstance, hC, inferInstance, ⟨continuous_vadd.measurable⟩,
    fun x ↦ BasedMap.primitive _ (hloc x), BasedMap.measurable_primitive hg hloc, fun x y t ↦ ?_⟩
  rw [BasedMap.vadd_primitive, BasedMap.primitive_eq_primitive_iff]
  exact Filter.eventually_congr (ae_of_all _ fun v ↦ hi.eq_iff)

end TauCeti
