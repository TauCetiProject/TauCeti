/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.AddCircleAdd
public import TauCeti.Dynamics.Ergodic.WeakMixing
public import TauCeti.Examples.Dynamics.Ergodic.MeasureEntropy.Basic
public import TauCeti.MeasureTheory.Measure.AddCircle
import TauCeti.Analysis.SpecificLimits.Cesaro.Basic

/-!
# Checks: weak mixing of a measure-preserving map

These examples verify the definitions and characterizations in `TauCeti.Dynamics.Ergodic.WeakMixing`
against four standard probability-preserving systems:

* **Two-point swap.** `Bool.not` on `(Bool, fairBit)` is ergodic
  (`ergodic_not_fairBit`), yet not weakly mixing (`not_weakMixing_not_fairBit`), with invariant
  product diagonal `{(false, false), (true, true)}` of measure `1 / 2` and alternating
  correlations for `A = B = {true}`.
* **Two-point identity.** `id` on `(Bool, fairBit)` has constant correlation `1 / 2` for
  `A = B = {true}` at every `n`, which converges along *every* set `J` of natural density `1`
  to `1 / 2 ≠ 1 / 4 = fairBit.real {true} * fairBit.real {true}` (`not_weakMixing_id_fairBit`);
  this confirms that convergence along `J` alone without specifying the limit `μ(A) μ(B)` would
  not exclude the two-point identity.
* **Circle rotation.** No rotation `x ↦ α +ᵥ x` on `UnitAddCircle` is weakly mixing
  (`not_weakMixing_vadd_unitAddCircle`); in particular, irrational rotations are ergodic
  (`ergodic_vadd_unitAddCircle`) yet not weakly mixing: its Cartesian square preserves
  `{(x, y) | equivIco 1 0 (x - y) < 1 / 2}`, of measure `1 / 2`.
* **One-point identity.** `id` on `(Unit, Measure.dirac ())` is strongly mixing
  (`tendsto_measureReal_inter_id_dirac`) and hence weakly mixing (`weakMixing_id_dirac`).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TauCeti.Examples.WeakMixing.Map

open TauCeti.MeasureEntropyExamples

/-! ### 1. Swap on two equiprobable points -/

/-- The swap `Bool.not` is ergodic for the fair bit measure on `Bool`. -/
theorem ergodic_not_fairBit : Ergodic Bool.not fairBit := by
  refine Ergodic.of_preimage_eq measurePreserving_not_fairBit fun s _ hs ↦ ?_
  have hmem : ∀ x, x ∈ s ↔ (!x) ∈ s := fun x ↦ by rw [← Set.mem_preimage, hs]
  by_cases ht : true ∈ s
  · have hf : false ∈ s := by simpa using (hmem true).mp ht
    rw [show s = univ by ext b; cases b <;> simp [ht, hf]]
    exact eventuallyEmptyOrUniv_iff'.mpr (.inr .rfl)
  · have hf : false ∉ s := fun hf ↦ ht (by simpa using (hmem false).mp hf)
    rw [show s = ∅ by ext b; cases b <;> simp [ht, hf]]
    exact eventuallyEmptyOrUniv_iff'.mpr (.inl .rfl)

/-- For `A = B = {true}`, the two-point swap has correlation `1 / 2` at even times and `0` at odd
times, so its Cesàro distance from `1 / 4` stays `1 / 4`. -/
theorem abs_sub_not_fairBit (n : ℕ) :
    |fairBit.real ({true} ∩ Bool.not^[n] ⁻¹' {true}) -
        fairBit.real {true} * fairBit.real {true}| = 1 / 4 := by
  rw [fairBit_real_singleton]
  have h2 : Bool.not^[2] = id := funext fun b ↦ by cases b <;> rfl
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hiter : Bool.not^[k + k] = id := by
      rw [← two_mul, Function.iterate_mul, h2, Function.iterate_id]
    rw [hiter, preimage_id, inter_self, fairBit_real_singleton]
    norm_num
  · have h2k : Bool.not^[2 * k] = id := by
      rw [Function.iterate_mul, h2, Function.iterate_id]
    have hiter : Bool.not^[2 * k + 1] = Bool.not := by
      funext b
      rw [Function.iterate_add_apply]
      simp [h2k]
    rw [hiter, show ({true} : Set Bool) ∩ Bool.not ⁻¹' {true} = ∅ by ext b; cases b <;> simp,
      measureReal_empty]
    norm_num

/-- **The two-point swap is ergodic but not weakly mixing** (`A = B = {true}`). -/
theorem not_weakMixing_not_fairBit : ¬WeakMixing Bool.not fairBit := by
  intro h
  have hlim :=
    h.tendsto_cesaro_abs_sub (measurableSet_singleton true) (measurableSet_singleton true)
  simp only [abs_sub_not_fairBit] at hlim
  have h0 := tendsto_nhds_unique hlim (tendsto_cesaro_const (1 / 4 : ℝ))
  norm_num at h0

/-! ### 2. Identity on two equiprobable points -/

/-- For `A = B = {true}`, the two-point identity has constant correlation `1 / 2` at every `n`. -/
theorem measureReal_inter_id_fairBit (n : ℕ) :
    fairBit.real ({true} ∩ (id^[n]) ⁻¹' {true}) = 1 / 2 := by
  simp

/-- Along any filter `l` on `ℕ`, the correlation sequence of the two-point identity for
`A = B = {true}` converges to `1 / 2`. -/
theorem tendsto_id_fairBit (l : Filter ℕ) :
    Tendsto (fun n : ℕ ↦ fairBit.real ({true} ∩ (id^[n]) ⁻¹' {true})) l (𝓝 (1 / 2)) := by
  have hconst : (fun n : ℕ ↦ fairBit.real ({true} ∩ (id^[n]) ⁻¹' {true})) = fun _ ↦ 1 / 2 :=
    funext measureReal_inter_id_fairBit
  rw [hconst]
  exact tendsto_const_nhds

/-- For `A = B = {true}`, no set `J ⊆ ℕ` of natural density `1` sees the correlation of the
two-point identity converge to `fairBit.real {true} * fairBit.real {true} = 1 / 4`. -/
theorem not_exists_density_one_tendsto_id_fairBit :
    ¬∃ J : Set ℕ, HasNaturalDensity J 1 ∧
      Tendsto (fun n : ℕ ↦ fairBit.real ({true} ∩ (id^[n]) ⁻¹' {true}))
        (atTop ⊓ 𝓟 J) (𝓝 (fairBit.real {true} * fairBit.real {true})) := by
  rintro ⟨J, hJ, hlim⟩
  have : (atTop ⊓ 𝓟 J).NeBot := hJ.neBot_inf_principal one_ne_zero
  have heq := tendsto_nhds_unique (tendsto_id_fairBit (atTop ⊓ 𝓟 J)) hlim
  rw [fairBit_real_singleton] at heq
  norm_num at heq

/-- **The two-point identity is not weakly mixing**: the correlation does not converge to
`μ A * μ B` along any set of natural density one (the condition of
`TauCeti.weakMixing_iff_exists_hasNaturalDensity_one_tendsto`). -/
theorem not_weakMixing_id_fairBit : ¬WeakMixing id fairBit := by
  intro h
  have h4 :=
    (weakMixing_iff_exists_hasNaturalDensity_one_tendsto (MeasurePreserving.id fairBit)).mp h
  exact not_exists_density_one_tendsto_id_fairBit
    (h4 (measurableSet_singleton true) (measurableSet_singleton true))

/-! ### 3. Rotation of `UnitAddCircle` -/

/-- Every irrational rotation of `UnitAddCircle` is ergodic for the circle volume. -/
theorem ergodic_vadd_unitAddCircle {α : ℝ} (hα : Irrational α) :
    Ergodic (fun x : UnitAddCircle ↦ α +ᵥ x) := by
  rw [AddCircle.ergodic_vadd_iff, div_one]
  exact hα

private theorem volume_unitAddCircle_equivIco_lt_half :
    (volume : Measure UnitAddCircle)
        ((fun θ : UnitAddCircle ↦ (AddCircle.equivIco 1 0 θ : ℝ)) ⁻¹' Iio (1 / 2)) =
      (1 / 2 : ℝ≥0∞) := by
  have hmchart : Measurable (fun θ : UnitAddCircle ↦ (AddCircle.equivIco 1 0 θ : ℝ)) :=
    measurable_subtypeVal.comp (AddCircle.measurableEquivIco 1 0).measurable
  rw [← Measure.map_apply hmchart measurableSet_Iio, AddCircle.map_coe_equivIco_volume,
    Measure.restrict_apply measurableSet_Iio]
  have hinter : Iio (1 / 2 : ℝ) ∩ Ico 0 (0 + 1) = Ico 0 (1 / 2) := by
    ext x
    simp only [mem_inter_iff, mem_Iio, mem_Ico, zero_add]
    grind
  rw [hinter, Real.volume_Ico, sub_zero, one_div, ENNReal.ofReal_inv_of_pos zero_lt_two]
  norm_num

private theorem volume_prod_unitAddCircle_diff_lt_half :
    let A : Set UnitAddCircle :=
      (fun θ : UnitAddCircle ↦ (AddCircle.equivIco 1 0 θ : ℝ)) ⁻¹' Iio (1 / 2)
    ((volume : Measure UnitAddCircle).prod volume) {p : UnitAddCircle × UnitAddCircle |
        p.1 - p.2 ∈ A} = 1 / 2 := by
  intro A
  have hmchart : Measurable (fun θ : UnitAddCircle ↦ (AddCircle.equivIco 1 0 θ : ℝ)) :=
    measurable_subtypeVal.comp (AddCircle.measurableEquivIco 1 0).measurable
  have hmA : MeasurableSet A := measurableSet_Iio.preimage hmchart
  have hmS : MeasurableSet {p : UnitAddCircle × UnitAddCircle | p.1 - p.2 ∈ A} :=
    hmA.preimage (measurable_fst.sub measurable_snd)
  have hvol1 : (volume : Measure UnitAddCircle) univ = 1 := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul, measure_univ]
  rw [Measure.prod_apply_symm hmS]
  have hslice : ∀ y : UnitAddCircle,
      volume ((fun x : UnitAddCircle ↦ (x, y)) ⁻¹' {p | p.1 - p.2 ∈ A}) =
        (1 / 2 : ℝ≥0∞) := fun y ↦ by
    have hpre : ((fun x : UnitAddCircle ↦ (x, y)) ⁻¹' {p | p.1 - p.2 ∈ A}) =
        (fun x : UnitAddCircle ↦ x - y) ⁻¹' A := by ext x; simp
    rw [hpre, (measurePreserving_sub_right (volume : Measure UnitAddCircle)
      y).measure_preimage hmA.nullMeasurableSet]
    exact volume_unitAddCircle_equivIco_lt_half
  simp_rw [hslice, lintegral_const, hvol1, mul_one]

/-- **No rotation of `UnitAddCircle` is weakly mixing** (see `ergodic_vadd_unitAddCircle` for
ergodicity of irrational rotations): its Cartesian square preserves
`{(x, y) | (AddCircle.equivIco 1 0 (x - y) : ℝ) < 1 / 2}`, which has measure `1 / 2`. -/
theorem not_weakMixing_vadd_unitAddCircle (α : ℝ) :
    ¬WeakMixing (fun x : UnitAddCircle ↦ α +ᵥ x) volume := by
  intro h
  let A : Set UnitAddCircle :=
    (fun θ : UnitAddCircle ↦ (AddCircle.equivIco 1 0 θ : ℝ)) ⁻¹' Iio (1 / 2)
  let S : Set (UnitAddCircle × UnitAddCircle) := {p | p.1 - p.2 ∈ A}
  have hmS : MeasurableSet S :=
    (measurableSet_Iio.preimage (measurable_subtypeVal.comp
      (AddCircle.measurableEquivIco 1 0).measurable)).preimage (measurable_fst.sub measurable_snd)
  have hSinv :
      Prod.map (fun x : UnitAddCircle ↦ α +ᵥ x) (fun x : UnitAddCircle ↦ α +ᵥ x) ⁻¹' S = S := by
    ext ⟨x, y⟩
    simp only [mem_preimage, Prod.map_apply, mem_ofPred_eq, S, AddCircle.vadd_eq_add]
    have hsub : ((α : UnitAddCircle) + x) - ((α : UnitAddCircle) + y) = x - y := by abel
    rw [hsub]
  have hvolS : ((volume : Measure UnitAddCircle).prod volume) S = 1 / 2 :=
    volume_prod_unitAddCircle_diff_lt_half
  have hconst := h.ergodic_prodMap.aeconst_set hmS.nullMeasurableSet hSinv.eventuallyEqSet
  rcases eventuallyEmptyOrUniv_iff.1 hconst with huniv | hemp
  · have h1 : ((volume : Measure UnitAddCircle).prod volume) Sᶜ = 0 := ae_iff.1 huniv
    have hvol1 : (volume : Measure UnitAddCircle) univ = 1 := by
      rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul, measure_univ]
    have : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨hvol1⟩
    rw [prob_compl_eq_zero_iff hmS, hvolS] at h1
    norm_num at h1
  · have h0 : ((volume : Measure UnitAddCircle).prod volume) S = 0 :=
      measure_eq_zero_iff_ae_notMem.mpr hemp
    rw [hvolS] at h0
    norm_num at h0

/-! ### 4. Identity on a one-point space -/

/-- **The identity on a one-point probability space is strongly mixing.** -/
theorem tendsto_measureReal_inter_id_dirac :
    ∀ ⦃A B : Set Unit⦄, MeasurableSet A → MeasurableSet B →
      Tendsto (fun n : ℕ ↦ (Measure.dirac ()).real (A ∩ id^[n] ⁻¹' B))
        atTop (𝓝 ((Measure.dirac ()).real A * (Measure.dirac ()).real B)) := by
  intro A B _ _
  rcases Subsingleton.set_cases (p := fun s ↦ s = ∅ ∨ s = univ) (.inl rfl) (.inr rfl) A
    with rfl | rfl <;>
    rcases Subsingleton.set_cases (p := fun s ↦ s = ∅ ∨ s = univ) (.inl rfl) (.inr rfl) B
      with rfl | rfl <;>
    simp

/-- **The identity on a one-point probability space is weakly mixing.** -/
theorem weakMixing_id_dirac : WeakMixing (id : Unit → Unit) (Measure.dirac ()) :=
  .of_tendsto_measureReal_inter (MeasurePreserving.id _) tendsto_measureReal_inter_id_dirac

end TauCeti.Examples.WeakMixing.Map
