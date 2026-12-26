/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Finite.Poisson.ConfigLaw
import TauCeti.MeasureTheory.MeasurableSpace.Graph
import TauCeti.Probability.PointProcess.Finite.ConfigurationBorel

/-!
# Joint measurability on finite configurations

The `σ`-algebra `TauCeti.configMeasurableSpace` on finite configurations is defined by the tuple
maps `Fin n → S → Finset S`. Over a countably separated point space, for example a standard Borel
space, the same description holds with a parameter: a function of `b` and a configuration is
jointly measurable as soon as it is jointly measurable in `b` and the tuple, for every length
(`TauCeti.measurable_prod_config_iff`). It follows that inserting a point, membership, inclusion,
and sums over a measurably varying configuration are jointly measurable. The proofs use a
measurable enumeration of the configurations, namely the increasing one for a measurable injection
of the point space into the reals.

## Main results

* `TauCeti.exists_measurable_enumeration_config`: a measurable enumeration of configurations by
  tuples of distinct points.
* `TauCeti.measurable_prod_config_iff`: joint measurability is tested on tuples.
* `TauCeti.measurable_insert_config`: inserting a point is jointly measurable. Over an arbitrary
  measurable space, `TauCeti.measurable_insert_config_left` is the case of a fixed configuration.
* `TauCeti.measurable_prod_comp_config`, `TauCeti.measurable_sum_comp_config`: a product or sum
  over a measurably varying configuration is measurable.
* `TauCeti.measurableSet_setOf_mem_config`: membership is a jointly measurable relation.
* `TauCeti.measurable_prod_comp_config_sdiff`, `TauCeti.measurable_sum_comp_config_sdiff`: the
  product or sum over the difference of two measurably varying configurations is measurable.
* `TauCeti.measurable_card_config_sdiff`, `TauCeti.measurableSet_setOf_config_subset`: the number
  of points of a difference, and inclusion, are jointly measurable.
-/

public section

open Function MeasureTheory
open scoped TauCeti.FiniteConfiguration

namespace TauCeti

variable {S β M : Type*} [MeasurableSpace S] [MeasurableSpace.CountablySeparated S]
  [MeasurableSpace β]

/-- **Measurable enumeration of configurations.** Over a countably separated point space there is a
measurable choice of a tuple of distinct points enumerating each finite configuration. -/
theorem exists_measurable_enumeration_config (S : Type*) [MeasurableSpace S]
    [MeasurableSpace.CountablySeparated S] :
    ∃ e : Finset S → Σ n : ℕ, Fin n → S,
      Measurable e ∧ ∀ x, Injective (e x).2 ∧ toConfig (e x).2 = x := by
  obtain ⟨f, hf, hinj⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated S
  -- Order the points through a measurable injection into the reals.
  let e := increasingTuplesMeasurableEquiv (embeddingReal _ ∘ f)
    ((measurableEmbedding_embeddingReal _).measurable.comp hf)
    ((measurableEmbedding_embeddingReal _).injective.comp hinj)
  exact ⟨fun x ↦ (e.symm x).val, measurable_subtypeVal.comp e.symm.measurable, fun x ↦
    ⟨(e.symm x).property.injective.of_comp,
      (increasingTuplesMeasurableEquiv_apply _ _ _ _).symm.trans (e.apply_symm_apply x)⟩⟩

/-- A function of a parameter and a configuration is jointly measurable if and only if it is
jointly measurable in the parameter and the tuple on every tuple space. -/
theorem measurable_prod_config_iff {γ : Type*} [MeasurableSpace γ] {f : β × Finset S → γ} :
    Measurable f ↔ ∀ n : ℕ, Measurable fun z : β × (Fin n → S) ↦ f (z.1, toConfig z.2) := by
  refine ⟨fun hf n ↦ hf.comp (measurable_fst.prodMk ((measurable_toConfig n).comp measurable_snd)),
    fun hf ↦ ?_⟩
  obtain ⟨e, he, hex⟩ := exists_measurable_enumeration_config S
  have hG : Measurable fun z : β × (Σ n : ℕ, Fin n → S) ↦ f (z.1, toConfig z.2.2) :=
    measurable_prod_sigma_iff.mpr hf
  simpa only [comp_def, (hex _).2] using
    hG.comp (measurable_fst.prodMk (he.comp measurable_snd))

/-- Inserting a point into a configuration is jointly measurable. -/
@[fun_prop]
theorem measurable_insert_config [DecidableEq S] :
    Measurable fun z : S × Finset S ↦ insert z.1 z.2 :=
  measurable_prod_config_iff.mpr (measurable_insert_toConfig measurable_id)

omit [MeasurableSpace.CountablySeparated S] in
/-- Inserting a point into a fixed configuration is measurable, for every measurable space of
points. -/
theorem measurable_insert_config_left [DecidableEq S] (x : Finset S) :
    Measurable fun ξ : S ↦ insert ξ x := by
  have h := (measurable_insert_toConfig (S := S) (F := id) measurable_id x.card).comp
    (measurable_id.prodMk (measurable_const (a := fun i ↦ (x.equivFin.symm i : S))))
  simpa [comp_def, toConfig_equivFin_symm] using h

/-- **Products over measurably varying configurations.** If the configuration `Y b` depends
measurably on `b` and `g` is jointly measurable, then `b ↦ ∏ ξ ∈ Y b, g b ξ` is measurable. -/
@[to_additive
  /-- **Sums over measurably varying configurations.** If the configuration `Y b` depends measurably
  on `b` and `g` is jointly measurable, then `b ↦ ∑ ξ ∈ Y b, g b ξ` is measurable. -/]
theorem measurable_prod_comp_config [CommMonoid M] [MeasurableSpace M] [MeasurableMul₂ M]
    {Y : β → Finset S} (hY : Measurable Y) {g : β → S → M} (hg : Measurable (uncurry g)) :
    Measurable fun b ↦ ∏ ξ ∈ Y b, g b ξ := by
  classical
  obtain ⟨e, he, hex⟩ := exists_measurable_enumeration_config S
  have hG : Measurable fun z : β × (Σ n : ℕ, Fin n → S) ↦ ∏ j, g z.1 (z.2.2 j) :=
    measurable_prod_sigma_iff.mpr fun n ↦ by
      have hj (j : Fin n) : Measurable fun z : β × (Fin n → S) ↦ g z.1 (z.2 j) :=
        hg.comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))
      exact Finset.measurable_fun_prod Finset.univ fun j _ ↦ hj j
  convert hG.comp (measurable_id.prodMk (he.comp hY)) using 1
  ext b
  have hb := (hex (Y b)).2
  rw [toConfig_def] at hb
  conv_lhs => rw [← hb, Finset.prod_image (hex (Y b)).1.injOn]
  simp only [comp_apply, id_eq]

/-- Membership of a point in a finite configuration is a jointly measurable relation. -/
theorem measurableSet_setOf_mem_config : MeasurableSet {z : S × Finset S | z.1 ∈ z.2} := by
  classical
  have h : Measurable fun z : S × Finset S ↦ ∑ η ∈ z.2, if z.1 = η then 1 else 0 :=
    measurable_sum_comp_config measurable_snd (g := fun z η ↦ if z.1 = η then (1 : ℕ) else 0)
      (Measurable.ite (measurableSet_eq_fun (measurable_fst.comp measurable_fst) measurable_snd)
        measurable_const measurable_const)
  convert h (measurableSet_singleton 1) using 1
  ext z
  simp [Finset.sum_ite_eq]

/-- If the configurations `X b` and `Y b` depend measurably on `b` and `g` is jointly measurable,
then `b ↦ ∏ ξ ∈ Y b \ X b, g b ξ` is measurable. -/
@[to_additive
  /-- If the configurations `X b` and `Y b` depend measurably on `b` and `g` is jointly measurable,
  then `b ↦ ∑ ξ ∈ Y b \ X b, g b ξ` is measurable. -/]
theorem measurable_prod_comp_config_sdiff [DecidableEq S] [CommMonoid M] [MeasurableSpace M]
    [MeasurableMul₂ M] {X Y : β → Finset S} (hX : Measurable X) (hY : Measurable Y)
    {g : β → S → M} (hg : Measurable (uncurry g)) :
    Measurable fun b ↦ ∏ ξ ∈ Y b \ X b, g b ξ := by
  have hmem : MeasurableSet {z : β × S | z.2 ∈ X z.1} :=
    (measurable_snd.prodMk (hX.comp measurable_fst)) measurableSet_setOf_mem_config
  convert measurable_prod_comp_config hY (g := fun b ξ ↦ if ξ ∈ X b then 1 else g b ξ)
    (Measurable.ite hmem measurable_const hg) using 1
  ext b
  rw [Finset.sdiff_eq_filter, Finset.prod_filter]
  exact Finset.prod_congr rfl fun ξ _ ↦ by split_ifs <;> simp_all

/-- The number of points of a difference of two configurations is jointly measurable. -/
theorem measurable_card_config_sdiff [DecidableEq S] :
    Measurable fun z : Finset S × Finset S ↦ (z.1 \ z.2).card := by
  simpa only [Finset.card_eq_sum_ones] using
    measurable_sum_comp_config_sdiff measurable_snd measurable_fst (g := fun _ _ ↦ 1)
      measurable_const

/-- Inclusion of finite configurations is a jointly measurable relation. -/
theorem measurableSet_setOf_config_subset :
    MeasurableSet {z : Finset S × Finset S | z.1 ⊆ z.2} := by
  classical
  convert measurable_card_config_sdiff (S := S) (measurableSet_singleton 0) using 1
  ext z
  simp [Finset.sdiff_eq_empty_iff_subset]

end TauCeti
