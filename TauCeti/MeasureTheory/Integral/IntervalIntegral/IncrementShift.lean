/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import TauCeti.MeasureTheory.Function.LocallyIntegrable
public import TauCeti.Topology.MappingSpace.IncrementShift
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Primitives as based paths, and the increment shift

The primitive `t ↦ ∫ s in 0..t, f s` of a locally integrable function `f : ℝ → E` is a continuous
path that starts at `0`, `TauCeti.BasedMap.primitive f hf : BasedMap ℝ E 0 0`. The increment shift
of paths corresponds to the translation of functions (`TauCeti.BasedMap.vadd_primitive`), and the
primitive determines the function up to equality almost everywhere
(`TauCeti.BasedMap.primitive_eq_primitive_iff`). The primitives of a jointly measurable family of
functions depend measurably on the parameter (`TauCeti.BasedMap.measurable_primitive`).
-/

public section

open MeasureTheory Set Function

namespace TauCeti.BasedMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℝ → E}

omit [NormedSpace ℝ E] in
private theorem intervalIntegrable_of_locallyIntegrable (hf : LocallyIntegrable f) (a b : ℝ) :
    IntervalIntegrable f volume a b :=
  (hf.locallyIntegrableOn univ).intervalIntegrable (subset_univ _)

/-- The primitive `t ↦ ∫ s in 0..t, f s` of a locally integrable function, as a path starting at
`0`. -/
noncomputable def primitive (f : ℝ → E) (hf : LocallyIntegrable f) : BasedMap ℝ E 0 0 :=
  ⟨⟨fun t ↦ ∫ s in 0..t, f s, intervalIntegral.continuous_primitive
    (intervalIntegrable_of_locallyIntegrable hf) 0⟩, intervalIntegral.integral_same⟩

@[simp]
theorem primitive_apply (hf : LocallyIntegrable f) (t : ℝ) :
    (primitive f hf).val t = ∫ s in 0..t, f s :=
  (rfl)

/-- The increment shift of a primitive is the primitive of the translated function. -/
theorem vadd_primitive (hf : LocallyIntegrable f) (t : ℝ) :
    t +ᵥ primitive f hf = primitive (fun s ↦ f (s + t)) (locallyIntegrableOn_univ.1
      ((hf.locallyIntegrableOn univ).comp_add_right_of_mapsTo (mapsTo_univ _ _))) := by
  have hi := intervalIntegrable_of_locallyIntegrable hf
  ext s
  rw [vadd_apply, primitive_apply, primitive_apply, primitive_apply,
    intervalIntegral.integral_interval_sub_left (hi _ _) (hi _ _),
    intervalIntegral.integral_comp_add_right, zero_add]

/-- Two locally integrable functions have the same primitive exactly when they agree almost
everywhere. -/
theorem primitive_eq_primitive_iff [CompleteSpace E] (hf : LocallyIntegrable f)
    (hg : LocallyIntegrable g) : primitive f hf = primitive g hg ↔ f =ᵐ[volume] g := by
  have hfi := intervalIntegrable_of_locallyIntegrable hf
  have hgi := intervalIntegrable_of_locallyIntegrable hg
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hs (s : ℝ) : ∫ v in 0..s, f v = ∫ v in 0..s, g v := by
      rw [← primitive_apply hf, h, primitive_apply]
    refine (sub_ae_eq_zero _ _).1 ((hf.sub hg).ae_eq_zero_of_forall_intervalIntegral_eq_zero
      fun a b ↦ ?_)
    simp only [Pi.sub_apply]
    rw [intervalIntegral.integral_sub (hfi a b) (hgi a b),
      ← intervalIntegral.integral_interval_sub_left (hfi 0 b) (hfi 0 a),
      ← intervalIntegral.integral_interval_sub_left (hgi 0 b) (hgi 0 a), hs, hs, sub_self]
  · ext s
    rw [primitive_apply, primitive_apply]
    exact intervalIntegral.integral_congr_ae (h.mono fun _ hv _ ↦ hv)

/-- The primitives of a jointly measurable family of locally integrable functions form a measurable
family of paths. -/
theorem measurable_primitive {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {F : Ω → ℝ → E} (hF : Measurable (uncurry F))
    (hFi : ∀ ω, LocallyIntegrable (F ω)) : Measurable fun ω ↦ primitive (F ω) (hFi ω) := by
  refine measurable_iff_eval.2 fun t ↦ ?_
  simp only [primitive_apply, intervalIntegral]
  exact hF.stronglyMeasurable.integral_prod_right.measurable.sub
    hF.stronglyMeasurable.integral_prod_right.measurable

end TauCeti.BasedMap
