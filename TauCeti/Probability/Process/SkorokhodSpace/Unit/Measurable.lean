/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SkorokhodSpace.Unit.Restriction

import TauCeti.MeasureTheory.MeasurableSpace.Comap
import TauCeti.Probability.Process.SkorokhodSpace.Separable
import TauCeti.Topology.UnitInterval.NNReal

/-!
# Measurable functionals of càdlàg paths on the unit interval

For the J1 topology, evaluation on the càdlàg paths of the unit interval is Borel measurable,
jointly in the path and the time. When the state space is second countable, the rescaled restriction
of half-line paths to `[0, t]` is Borel measurable, so laws on the half-line can be pushed forward
to the unit interval. Under the same hypothesis, the evaluations at the times of any dense set
containing the final time generate the Borel σ-algebra, and a map into the path space is measurable
exactly when all its evaluations are. Completeness of the state space is not needed.

The final time cannot be left out: the paths `0` and `1_{{1}}` agree at every other time. On the
half-line every dense set of times suffices, since each value is a limit from the right
(`TauCeti.Cadlag.measurableSpace_eq_iSup_comap_eval`).

## Main declarations

* `TauCeti.CadlagUnit.measurable_eval`, `TauCeti.CadlagUnit.measurable_eval₂`: measurability of
  evaluation at a fixed time, and jointly in the path and the time.
* `TauCeti.Cadlag.measurable_restrictUnit`: measurability of the rescaled restriction.
* `Filter.Frequently.aemeasurable_cadlag_of_restrictUnit`: almost everywhere measurability of a
  random half-line path from that of its rescaled restrictions.
* `TauCeti.CadlagUnit.measurableSpace_eq_iSup_comap_eval`: evaluations at a dense set of times
  containing `1` generate the Borel σ-algebra.
* `TauCeti.CadlagUnit.measurable_iff_eval`: a map into the path space is measurable iff every
  evaluation is.

## Implementation notes

The results are transferred from the half-line. The restriction to `[0, t]` can be discontinuous
only at the paths that jump at `t`. Freezing a path at its left limit at `t` removes this jump, and
the restriction is recovered from the frozen path and from the value at `t` by a map that is
continuous by `TauCeti.Cadlag.continuousAt_restrictUnit_concat`. Generation follows because the
identity is the restriction to `[0, 1]` of the extension to the half-line, where evaluations
generate.

## References

* P. Billingsley, *Convergence of Probability Measures*, second edition, Wiley, 1999,
  Theorem 12.5(ii)–(iii), p. 134, for real paths.
-/

public section

open Filter MeasureTheory Set
open scoped NNReal unitInterval

namespace TauCeti

variable {E : Type*} [PseudoEMetricSpace E]

namespace CadlagUnit

section Eval

variable [MeasurableSpace E] [BorelSpace E]

/-- Evaluation is jointly Borel measurable in a càdlàg path of the unit interval and a time. -/
theorem measurable_eval₂ : Measurable fun p : CadlagUnit E × I ↦ p.1 p.2 := by
  simpa [Function.comp_def] using Cadlag.measurable_eval₂.comp
    ((Cadlag.continuous_extendUnit (E := E)).measurable.prodMap
      unitInterval.toNNReal_continuous.measurable)

/-- Evaluation at a fixed time is Borel measurable for the J1 topology. -/
theorem measurable_eval (t : I) : Measurable fun f : CadlagUnit E ↦ f t :=
  measurable_eval₂.comp (measurable_id.prodMk measurable_const)

end Eval

end CadlagUnit

/-- A random càdlàg path is almost everywhere measurable if its rescaled restrictions to `[0, t]`
are, for arbitrarily large times `t`. -/
theorem _root_.Filter.Frequently.aemeasurable_cadlag_of_restrictUnit {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Cadlag E}
    (h : ∃ᶠ t in atTop, AEMeasurable (Cadlag.restrictUnit t ∘ X) μ) : AEMeasurable X μ := by
  obtain ⟨u, hu, hX⟩ := exists_seq_forall_of_frequently h
  refine aemeasurable_of_tendsto_metrizable_ae atTop (f := fun n ↦ Cadlag.stop (u n) ∘ X)
    (fun n ↦ ?_) (ae_of_all _ fun ω ↦ (Cadlag.tendsto_stop_atTop (X ω)).comp hu)
  obtain ⟨c, hc, hct⟩ := Cadlag.exists_continuous_comp_restrictUnit_eq_stop (E := E) (u n)
  rw [← hct]
  exact hc.measurable.comp_aemeasurable (hX n)

variable [SecondCountableTopology E]

/-- **Rescaled restrictions are Borel measurable** for a second-countable state space, although they
can be discontinuous at paths that jump at the end `t` of the interval. -/
theorem Cadlag.measurable_restrictUnit (t : ℝ≥0) : Measurable (restrictUnit (E := E) t) := by
  borelize E
  -- On pairs whose first path is continuous at `t`, replacing the final value is continuous.
  let g : {x : Cadlag E // ContinuousAt x t} × Cadlag E → CadlagUnit E :=
    fun p ↦ restrictUnit t (concat t p.1 p.2)
  have hg : Continuous g := continuous_iff_continuousAt.2 fun p ↦
    (continuousAt_restrictUnit_concat p.1.property).comp
      (f := fun p : {x : Cadlag E // ContinuousAt x t} × Cadlag E ↦ ((p.1 : Cadlag E), p.2))
      (by fun_prop)
  -- Freeze a path at its left limit at `t`, and record its value at `t` separately.
  have hleft : Measurable fun x : Cadlag E ↦ concat t x (const (Function.leftLim x t)) :=
    (measurable_concat t).comp (measurable_id.prodMk
      (measurable_iff_eval.2 fun _ ↦ by simpa using measurable_leftLim t))
  have hval : Measurable fun x : Cadlag E ↦ const (x t) :=
    measurable_iff_eval.2 fun _ ↦ by simpa using measurable_eval t
  have heq (x : Cadlag E) : restrictUnit t x =
      g (⟨concat t x (const (Function.leftLim x t)), continuousAt_coe_concat_const_leftLim t x⟩,
        const (x t)) := by
    simp [g, concat_const_eq_stop]
  rw [funext heq]
  exact hg.measurable.comp (hleft.subtype_mk.prodMk hval)

namespace CadlagUnit

variable [MeasurableSpace E] [BorelSpace E]

/-- **The Borel σ-algebra is generated by the evaluations** at the times of any dense set containing
the final time, for a second-countable state space. -/
theorem measurableSpace_eq_iSup_comap_eval {S : Set I} (hS : Dense S) (h1 : 1 ∈ S) :
    (inferInstance : MeasurableSpace (CadlagUnit E)) =
      ⨆ t ∈ S, MeasurableSpace.comap (fun f : CadlagUnit E ↦ f t) ‹MeasurableSpace E› := by
  refine le_antisymm ?_ (iSup₂_le fun t _ ↦ (measurable_eval t).comap_le)
  let proj (t : ℝ≥0) : I := projIcc (0 : ℝ) 1 zero_le_one t
  have hid : Cadlag.restrictUnit 1 ∘ Cadlag.extendUnit = (id : CadlagUnit E → CadlagUnit E) :=
    funext Cadlag.restrictUnit_one_extendUnit
  calc (inferInstance : MeasurableSpace (CadlagUnit E))
      = MeasurableSpace.comap (Cadlag.restrictUnit 1 ∘ Cadlag.extendUnit) inferInstance := by
        rw [hid, MeasurableSpace.comap_id]
    _ ≤ MeasurableSpace.comap Cadlag.extendUnit inferInstance := by
        rw [← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono (Cadlag.measurable_restrictUnit 1).comap_le
    _ = ⨆ t ∈ proj ⁻¹' S, MeasurableSpace.comap (fun f : CadlagUnit E ↦ f (proj t)) _ := by
        rw [Cadlag.measurableSpace_eq_iSup_comap_eval (hS.preimage_projIcc_coe_nnreal h1)]
        simp [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp, Function.comp_def, proj]
    _ ≤ _ := iSup₂_le fun t ht ↦ le_iSup₂_of_le (proj t) ht le_rfl

/-- For a second-countable state space, a map into the càdlàg paths of the unit interval is
measurable exactly when every fixed-time evaluation is. -/
theorem measurable_iff_eval {Ω : Type*} [MeasurableSpace Ω] {F : Ω → CadlagUnit E} :
    Measurable F ↔ ∀ t, Measurable fun ω ↦ F ω t := by
  apply measurable_iff_forall_measurable_comp_of_eq_iSup_comap
    (f := fun t : I ↦ fun f : CadlagUnit E ↦ f t)
  simpa only [mem_univ, iSup_true] using
    measurableSpace_eq_iSup_comap_eval (E := E) dense_univ (mem_univ 1)

end CadlagUnit

end TauCeti
