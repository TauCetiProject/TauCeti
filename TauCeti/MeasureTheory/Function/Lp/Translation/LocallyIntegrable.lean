/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Group.Measure
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Translations and local `L¹` convergence

On a locally compact group with a right-invariant measure, the translation increments of an
integrable function tend to `0` in `L¹` as the translation tends to `0`
(`MeasureTheory.MemLp.tendsto_eLpNorm_comp_add_sub`). This file gives the local version for a family
of functions: convergence in `L¹` on every compact set persists when the functions are translated by
vectors that tend to `0`.

## Main results

* `MeasureTheory.LocallyIntegrable.tendsto_setLIntegral_eNorm_comp_add_sub`: if `w i → v` in `L¹` on
  compact sets, `v` is locally integrable and `c i → 0`, then `w i (· + c i) → v` in `L¹` on compact
  sets.
-/

public section

open Filter Set
open scoped Topology

namespace MeasureTheory

/-- **Convergence in `L¹_loc` persists under vanishing translations.** If the functions `w i`
converge to a locally integrable `v` in `L¹` on every compact set, and the vectors `c i` tend to
`0`, then the translates `w i (· + c i)` converge to `v` in `L¹` on every compact set. The functions
`w i` need not be measurable. -/
theorem LocallyIntegrable.tendsto_setLIntegral_eNorm_comp_add_sub
    {G E ι : Type*} [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup E]
    {μ : Measure G} [μ.IsAddRightInvariant] [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop]
    {w : ι → G → E} {v : G → E} {c : ι → G} {l : Filter ι} (hv : LocallyIntegrable v μ)
    (hlim : ∀ K, IsCompact K → Tendsto (fun i ↦ ∫⁻ x in K, ‖w i x - v x‖ₑ ∂μ) l (𝓝 0))
    (hc : Tendsto c l (𝓝 0)) {K : Set G} (hK : IsCompact K) :
    Tendsto (fun i ↦ ∫⁻ x in K, ‖w i (x + c i) - v x‖ₑ ∂μ) l (𝓝 0) := by
  -- The compact set `L` contains `K` and its translates by vectors close to `0`.
  obtain ⟨L₀, hL₀, hKL₀⟩ := exists_compact_superset hK
  set L := closure L₀
  have hL : IsCompact L := hL₀.closure
  have hLm : MeasurableSet L := isClosed_closure.measurableSet
  obtain ⟨V, hV, hKV⟩ := compact_open_separated_add_right hK isOpen_interior hKL₀
  have hsub : interior L₀ ⊆ L := interior_subset.trans subset_closure
  have hvL : MemLp (L.indicator v) 1 μ := memLp_one_iff_integrable.2
    ((hv.integrableOn_isCompact hL).integrable_indicator hLm)
  have hsum := (hlim L hL).add ((hvL.tendsto_eLpNorm_comp_add_sub ENNReal.one_ne_top).comp hc)
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hc.eventually_mem hV] with i hi
  have hm : AEStronglyMeasurable (fun x ↦ L.indicator v (x + c i) - L.indicator v x) μ :=
    (hvL.aestronglyMeasurable.comp_measurePreserving
      (measurePreserving_add_right μ (c i))).sub hvL.aestronglyMeasurable
  calc ∫⁻ x in K, ‖w i (x + c i) - v x‖ₑ ∂μ
      ≤ ∫⁻ x in (· + c i) ⁻¹' L ∩ L, ‖w i (x + c i) - v x‖ₑ ∂μ :=
        lintegral_mono_set fun x hx ↦ ⟨hsub (hKV (Set.add_mem_add hx hi)), hsub (hKL₀ hx)⟩
    _ ≤ ∫⁻ x in (· + c i) ⁻¹' L ∩ L, ‖w i (x + c i) - v (x + c i)‖ₑ +
          ‖L.indicator v (x + c i) - L.indicator v x‖ₑ ∂μ := by
        refine setLIntegral_mono' ((measurable_add_const _ hLm).inter hLm) fun x hx ↦ ?_
        rw [indicator_of_mem (mem_preimage.1 hx.1), indicator_of_mem hx.2]
        exact TauCeti.eNorm_sub_le_eNorm_sub_add_eNorm_sub _ _ _
    _ = (∫⁻ x in (· + c i) ⁻¹' L ∩ L, ‖w i (x + c i) - v (x + c i)‖ₑ ∂μ) +
          ∫⁻ x in (· + c i) ⁻¹' L ∩ L, ‖L.indicator v (x + c i) - L.indicator v x‖ₑ ∂μ :=
        lintegral_add_right' _ hm.eNorm.restrict
    _ ≤ (∫⁻ x in L, ‖w i x - v x‖ₑ ∂μ) +
          eLpNorm (fun x ↦ L.indicator v (x + c i) - L.indicator v x) 1 μ := by
        rw [eLpNorm_one_eq_lintegral_eNorm hm, ← (measurePreserving_add_right μ
          (c i)).setLIntegral_comp_preimage_emb (measurableEmbedding_addRight _)
            (fun x ↦ ‖w i x - v x‖ₑ) L]
        exact add_le_add (lintegral_mono_set inter_subset_left) (setLIntegral_le_lintegral _ _)

end MeasureTheory
