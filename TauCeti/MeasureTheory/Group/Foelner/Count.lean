/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.MeasureTheory.Group.FoelnerFilter
public import Mathlib.MeasureTheory.Measure.Count
import TauCeti.MeasureTheory.Group.Foelner.Basic

/-!
# Følner families of finite sets for counting measure

For counting measure the relative translation boundaries in Mathlib's `IsFoelner G μ l F` are ratios
of cardinalities. In a space with measurable singletons, finite sets `F i` therefore form a Følner
family along `l` exactly when they are eventually nonempty and `|gF i △ F i| / |F i| → 0` for
every `g`. That a Følner family of finite sets has vanishing cardinality ratios needs no hypothesis
on the measurable space.

## Main results

* `MeasureTheory.Measure.card_smul_symmDiff_div_card_le_count_div_count` and
  `MeasureTheory.Measure.card_vadd_symmDiff_div_card_le_count_div_count`: the cardinality ratio of a
  measurable finite set is at most its counting-measure ratio.
* `IsFoelner.tendsto_card_smul_symmDiff_div_card` and
  `IsAddFoelner.tendsto_card_vadd_symmDiff_div_card`: the real cardinality ratios of a
  counting-measure Følner family of finite sets tend to zero.
* `TauCeti.isFoelner_count_iff` and `TauCeti.isAddFoelner_count_iff`: finite sets form a
  counting-measure Følner family exactly when they are eventually nonempty and these ratios tend to
  zero.
-/

public section

open MeasureTheory Filter Finset
open scoped ENNReal Pointwise symmDiff Topology

variable {G X : Type*} [Group G] [MeasurableSpace X] [DecidableEq X]

/-- The counting-measure Følner ratio of a measurable finite set bounds the cardinality ratio
from above. -/
@[to_additive MeasureTheory.Measure.card_vadd_symmDiff_div_card_le_count_div_count
  /-- The counting-measure additive Følner ratio of a measurable finite set bounds the cardinality
  ratio from above. -/]
theorem MeasureTheory.Measure.card_smul_symmDiff_div_card_le_count_div_count {M : Type*}
    [SMul M X] {F : Finset X} (hFm : MeasurableSet (F : Set X)) (m : M) :
    (#((m • F) ∆ F) : ℝ≥0∞) / #F ≤
      Measure.count ((m • (F : Set X)) ∆ F) / Measure.count (F : Set X) := by
  rw [Measure.count_apply_finset' hFm]
  refine ENNReal.div_le_div_right ?_ _
  rw [← coe_smul_finset, ← coe_symmDiff]
  calc (#((m • F) ∆ F) : ℝ≥0∞) = ∑' _ : (((m • F) ∆ F : Finset X) : Set X), (1 : ℝ≥0∞) := by simp
    _ ≤ _ := Measure.le_count_apply

/-- The real cardinality ratios of a counting-measure Følner family of finite sets tend to
zero for every group element. -/
@[to_additive IsAddFoelner.tendsto_card_vadd_symmDiff_div_card
  /-- The real cardinality ratios of a counting-measure additive Følner family of finite sets tend
  to zero for every group element. -/]
theorem IsFoelner.tendsto_card_smul_symmDiff_div_card [MulAction G X] {ι : Type*}
    {l : Filter ι} {F : ι → Finset X}
    (hF : IsFoelner G Measure.count l (fun i => (F i : Set X))) (g : G) :
    Tendsto (fun i => (#((g • F i) ∆ F i) : ℝ) / #(F i)) l (𝓝 0) := by
  have hlimit := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (hF.tendsto_meas_smul_symmDiff g)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlimit
    (Eventually.of_forall fun i => by positivity) ?_
  filter_upwards [hF.eventually_measurableSet,
    (hF.tendsto_meas_smul_symmDiff g).eventually (gt_mem_nhds zero_lt_one)] with i hFm hlt
  have hle := Measure.card_smul_symmDiff_div_card_le_count_div_count hFm g
  have := ENNReal.toReal_mono hlt.ne_top hle
  simpa [ENNReal.toReal_div, Function.comp_def] using this

namespace TauCeti

/-- **Følner families of finite sets through cardinalities.** In a space with measurable singletons,
finite sets `F i` form a Følner family for counting measure exactly when they are eventually
nonempty and `|gF i △ F i| / |F i| → 0` for every `g`. -/
@[to_additive isAddFoelner_count_iff /-- **Additive Følner families of finite sets through
cardinalities.** In a space with measurable singletons, finite sets `F i` form an additive Følner
family for counting measure exactly when they are eventually nonempty and
`|(g +ᵥ F i) △ F i| / |F i| → 0` for every `g`. -/]
theorem isFoelner_count_iff [MeasurableSingletonClass X] [MulAction G X] {ι : Type*}
    {l : Filter ι} {F : ι → Finset X} :
    IsFoelner G Measure.count l (fun i => (F i : Set X)) ↔
      (∀ᶠ i in l, (F i).Nonempty) ∧
        ∀ g : G, Tendsto (fun i => (#((g • F i) ∆ F i) : ℝ) / #(F i)) l (𝓝 0) := by
  refine ⟨fun hF => ⟨hF.eventually_nonempty.mono fun _ h => coe_nonempty.1 h,
    hF.tendsto_card_smul_symmDiff_div_card⟩, fun ⟨hne, hF⟩ => ⟨.of_forall fun i =>
      (F i).measurableSet, hne.mono fun i hi => ?_, .of_forall fun i => ?_, fun g => ?_⟩⟩
  · simpa [Measure.count_apply_finset] using hi.ne_empty
  · simp [Measure.count_apply_finset]
  · refine (ENNReal.ofReal_zero ▸ ENNReal.tendsto_ofReal (hF g)).congr' (hne.mono fun i hi => ?_)
    beta_reduce
    rw [← coe_smul_finset, ← coe_symmDiff, Measure.count_apply_finset, Measure.count_apply_finset,
      ENNReal.ofReal_div_of_pos (by exact_mod_cast hi.card_pos), ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast]

end TauCeti
