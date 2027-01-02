/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Set integral bounds from closed subsets

On a pseudometrizable space, a bound `‖∫ x in F, f x ∂μ‖ₑ ≤ ∫⁻ x in F, k x ∂μ` on every closed
subset `F` of a measurable set `B` on which `f` is integrable extends to `B` itself. The proof
approximates `B` from inside by a closed set, for the finite and hence weakly regular measure with
density `‖f‖ₑ` on `B`. When `B` lies in a compact set, its closed subsets are compact, so bounds on
compact sets extend to measurable subsets of compact sets.

For a measure inner regular for compact sets on sets of finite measure, as regular and inner
regular measures are, the integral of the norm of an integrable function is carried by a compact
set up to an arbitrarily small error: the function is first cut off to a set of finite measure,
which is approximated from inside by a compact set, and absolute continuity of the integral
controls the difference.

## Main statements

* `TauCeti.enorm_setIntegral_le_of_forall_isClosed_subset`: the bound on closed subsets of `B`
  gives the bound on `B`.
* `MeasureTheory.Integrable.exists_isCompact_isClosed_setIntegral_compl_norm_lt`: an integrable
  `a` has `∫_{Kᶜ} ‖a‖ < ε` for some closed compact `K`.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace TauCeti

/-- **Inner regularity of set integral bounds.** On a pseudometrizable space, if
`‖∫ x in F, f x ∂μ‖ₑ ≤ ∫⁻ x in F, k x ∂μ` for every closed subset `F` of a measurable set `B`
on which `f` is integrable, then the same bound holds on `B`. -/
theorem enorm_setIntegral_le_of_forall_isClosed_subset {X G : Type*} [TopologicalSpace X]
    [PseudoMetrizableSpace X] [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {μ : Measure X} {f : X → G} {k : X → ℝ≥0∞} {B : Set X}
    (hf : IntegrableOn f B μ) (hB : MeasurableSet B)
    (hF : ∀ F ⊆ B, IsClosed F → ‖∫ x in F, f x ∂μ‖ₑ ≤ ∫⁻ x in F, k x ∂μ) :
    ‖∫ x in B, f x ∂μ‖ₑ ≤ ∫⁻ x in B, k x ∂μ := by
  -- A finite measure carrying the mass of `‖f‖` on `B`; it is weakly regular.
  set ζ := (μ.restrict B).withDensity fun x => ‖f x‖ₑ
  have : IsFiniteMeasure ζ := isFiniteMeasure_withDensity hf.2.ne
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨F, hFB, hFc, hζ⟩ :=
    hB.exists_isClosed_sdiff_lt (measure_ne_top ζ B) (ENNReal.coe_ne_zero.2 hε.ne')
  rw [withDensity_apply _ (hB.diff hFc.measurableSet),
    Measure.restrict_restrict (hB.diff hFc.measurableSet), inter_eq_left.2 sdiff_subset] at hζ
  calc ‖∫ x in B, f x ∂μ‖ₑ = ‖∫ x in F, f x ∂μ + ∫ x in B \ F, f x ∂μ‖ₑ := by
        rw [setIntegral_sdiff hFc.measurableSet hf hFB, add_sub_cancel]
    _ ≤ ‖∫ x in F, f x ∂μ‖ₑ + ‖∫ x in B \ F, f x ∂μ‖ₑ := eNorm_add_le _ _
    _ ≤ ∫⁻ x in B, k x ∂μ + ε :=
        add_le_add ((hF F hFB hFc).trans (lintegral_mono_set hFB))
          ((eNorm_integral_le_lintegral_eNorm _).trans hζ.le)

end TauCeti

namespace MeasureTheory

/-- The integral of an integrable function is concentrated on a compact set, up to an arbitrarily
small error: for a measure inner regular for compact sets on sets of finite measure, every
integrable `a` has `∫_{Kᶜ} ‖a‖ < ε` for some closed compact `K`. -/
theorem Integrable.exists_isCompact_isClosed_setIntegral_compl_norm_lt
    {X E : Type*} [TopologicalSpace X] [R1Space X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [μ.InnerRegularCompactLTTop] [NormedAddCommGroup E] {a : X → E}
    (ha : Integrable a μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K, IsCompact K ∧ IsClosed K ∧ ∫ x in Kᶜ, ‖a x‖ ∂μ < ε := by
  have hε2 : ENNReal.ofReal (ε / 2) ≠ 0 := by simpa using hε
  -- Cut off first to a set `s` of finite measure, then to a compact `K ⊆ s`.
  obtain ⟨s, hs, hμs, hsa⟩ := exists_setLIntegral_compl_lt ha.2.ne hε2
  obtain ⟨δ, hδ, hδa⟩ := exists_pos_setLIntegral_lt_of_measure_lt ha.2.ne hε2
  obtain ⟨K, -, hK, hKc, hKδ⟩ := hs.exists_isCompact_isClosed_sdiff_lt hμs.ne hδ.ne'
  refine ⟨K, hK, hKc, ?_⟩
  rw [← ENNReal.ofReal_lt_ofReal_iff hε, ofReal_integral_norm_eq_lintegral_eNorm ha.restrict]
  calc ∫⁻ x in Kᶜ, ‖a x‖ₑ ∂μ ≤ ∫⁻ x in sᶜ ∪ s \ K, ‖a x‖ₑ ∂μ :=
        lintegral_mono_set fun x hx ↦ by by_cases hxs : x ∈ s <;> simp_all
    _ ≤ ∫⁻ x in sᶜ, ‖a x‖ₑ ∂μ + ∫⁻ x in s \ K, ‖a x‖ₑ ∂μ := lintegral_union_le _ _ _
    _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := ENNReal.add_lt_add hsa (hδa _ hKδ)
    _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

end MeasureTheory
