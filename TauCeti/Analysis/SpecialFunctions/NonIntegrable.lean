/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.NonIntegrable

/-!
# Non-integrability of `x⁻¹` at `0⁺` and at `∞`

The function `x⁻¹` is not integrable near `0` on the right, nor near `∞`
(`TauCeti.not_integrableAtFilter_inv_nhdsGT_zero`, `TauCeti.not_integrableAtFilter_inv_atTop`).
Hence a function `g` with `x⁻¹ • g x` integrable near such a filter can only tend to `0` along it
(`MeasureTheory.IntegrableAtFilter.eq_zero_of_tendsto_of_inv_smul`).

## Main results

* `TauCeti.not_integrableAtFilter_inv_nhdsGT_zero`, `TauCeti.not_integrableAtFilter_inv_atTop`:
  `x⁻¹` is not integrable near `0⁺` nor near `∞`.
* `MeasureTheory.IntegrableAtFilter.eq_zero_of_tendsto_of_inv_smul`: if `x⁻¹ • g x` is integrable
  near a filter along which `x⁻¹` is not, the only possible limit of `g` along it is `0`.
-/

public section

namespace TauCeti

open Filter MeasureTheory Set
open scoped Topology

/-- The function `x⁻¹` is not integrable near `0` on the right. -/
theorem not_integrableAtFilter_inv_nhdsGT_zero :
    ¬ IntegrableAtFilter (fun x : ℝ ↦ x⁻¹) (𝓝[>] 0) := by
  rintro ⟨s, hs, hi⟩
  obtain ⟨b, hb, hbs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hs
  have := (intervalIntegrable_iff_integrableOn_Ioc_of_le (mem_Ioi.1 hb).le).2 (hi.mono_set hbs)
  simp [(mem_Ioi.1 hb).ne] at this

/-- The function `x⁻¹` is not integrable near `∞`. -/
theorem not_integrableAtFilter_inv_atTop :
    ¬ IntegrableAtFilter (fun x : ℝ ↦ x⁻¹) atTop := by
  rintro ⟨s, hs, hi⟩
  obtain ⟨b, hb⟩ := mem_atTop_sets.1 hs
  exact not_integrableOn_Ici_inv (hi.mono_set fun x hx ↦ hb x hx)

/-- If `x⁻¹ • g x` is integrable near the filter `l`, and `x⁻¹` is not, the only possible limit of
`g` along `l` is `0`. -/
theorem _root_.MeasureTheory.IntegrableAtFilter.eq_zero_of_tendsto_of_inv_smul {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ → E} {l : Filter ℝ} {L : E}
    (hi : IntegrableAtFilter (fun x ↦ x⁻¹ • g x) l) (hg : Tendsto g l (𝓝 L))
    (hl : ¬ IntegrableAtFilter (fun x : ℝ ↦ x⁻¹) l) : L = 0 := by
  by_contra hL
  have hL' : 0 < ‖L‖ := norm_pos_iff.2 hL
  obtain ⟨u, hu, hi⟩ := hi
  have ht := hg.norm.eventually_const_lt (half_lt_self hL')
  refine hl ⟨_, inter_mem hu ht, ?_⟩
  -- on `u ∩ {‖g‖ > ‖L‖ / 2}`, `|x⁻¹| ≤ (2 / ‖L‖) ‖x⁻¹ • g x‖`
  have hi' := hi.mono_set (inter_subset_left (t := {x | ‖L‖ / 2 < ‖g x‖}))
  refine Integrable.mono' (hi'.norm.const_mul (2 / ‖L‖)) (by fun_prop) ?_
  refine (ae_restrict_iff₀ (nullMeasurableSet_le (by fun_prop)
    (hi'.norm.const_mul (2 / ‖L‖)).aestronglyMeasurable.aemeasurable)).2
    (ae_of_all _ fun x hx ↦ ?_)
  have : 1 ≤ 2 / ‖L‖ * ‖g x‖ := by
    rw [div_mul_eq_mul_div, one_le_div hL']
    linarith [hx.2.out]
  rw [norm_smul]
  nlinarith [norm_nonneg x⁻¹]

end TauCeti
