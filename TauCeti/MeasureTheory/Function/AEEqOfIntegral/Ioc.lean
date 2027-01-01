/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Stieltjes

import Mathlib.MeasureTheory.VectorMeasure.AddContent
import TauCeti.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.MeasureTheory.Integral.PiSystem
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Identifying a function by its integrals over the intervals `(s, t]`

On a second-countable linear order with its Borel σ-algebra, the intervals `(s, t]` form a π-system
which generates the σ-algebra. They cover the order up to its least element, if it has one. So if a
measure gives no mass to the least element, a function with values in a Banach space that is
integrable on each of these intervals is determined almost everywhere by its integrals over them.
The statement here is local: up to a point `b`, among the functions that are integrable on `(s, b]`
for every `s`, a function is determined by its integrals over the intervals `(s, t]` with `t ≤ b`.
Integrability is needed: if every interval that is not empty has infinite measure, all the constant
functions have the integrals zero. The result applies to the densities of a function `f` with `f t -
f s = ∫ u in (s, t], h u ∂μ`, for instance when `μ` is a Stieltjes measure.

A bound on the function can be read on the same integrals. If the intervals `(s, t]` have finite
measure, and the integral of `g` over each of them has norm at most `C` times its measure, then
`‖g‖ ≤ C` almost everywhere.

## Main results

* `TauCeti.ae_eq_on_Iic_of_forall_setIntegral_Ioc_eq`: for a measure without mass at a least
  element, two functions with values in a Banach space that are integrable on every interval
  `(s, b]`, and have the same integrals over the intervals `(s, t]` with `t ≤ b`, are equal almost
  everywhere up to `b`.
* `TauCeti.ae_norm_le_of_forall_norm_setIntegral_Ioc_le`: a bound on the integrals over the
  intervals `(s, t]` by a multiple of their measures bounds the norm of the function almost
  everywhere.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti

variable {R E : Type*} [LinearOrder R] [TopologicalSpace R] [OrderTopology R]
  [SecondCountableTopology R] [MeasurableSpace R] [BorelSpace R]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Uniqueness of densities on intervals.** Let `μ` be a measure without mass at a least element.
If two functions with values in a Banach space are integrable on every interval `(s, b]`, and have
the same integral over every interval `(s, t]` with `t ≤ b`, then they are equal at `μ`-almost every
`t ≤ b`. The order need not be complete, and may have gaps. -/
theorem ae_eq_on_Iic_of_forall_setIntegral_Ioc_eq {μ : Measure R} (hbot : μ botSet = 0)
    {h h' : R → E} {b : R} (hh : ∀ s, IntegrableOn h (Ioc s b) μ)
    (hh' : ∀ s, IntegrableOn h' (Ioc s b) μ)
    (hint : ∀ s t, s ≤ t → t ≤ b → ∫ u in Ioc s t, h u ∂μ = ∫ u in Ioc s t, h' u ∂μ) :
    ∀ᵐ t ∂μ, t ≤ b → h t = h' t := by
  have hzero (s t : R) (ht : t ≤ b) : ∫ u in Ioc s t, (h - h') u ∂μ = 0 := by
    rcases le_total s t with hst | hts
    · have hsub : Ioc s t ⊆ Ioc s b := Ioc_subset_Ioc_right ht
      simp only [Pi.sub_apply]
      rw [integral_sub ((hh s).mono_set hsub) ((hh' s).mono_set hsub), hint s t hst ht, sub_self]
    · simp [Ioc_eq_empty_of_le hts]
  have key (s : R) : h - h' =ᵐ[μ.restrict (Ioc s b)] 0 := by
    have hi := (hh s).sub (hh' s)
    refine hi.ae_eq_zero_of_forall_setIntegral_eq_zero fun u hu _ ↦
      setIntegral_eq_zero_of_isPiSystem le_rfl
        (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Ioc R)) (isPiSystem_Ioc id id) hi
        (hzero s b le_rfl) ?_ u hu
    rintro _ ⟨x, y, -, rfl⟩
    rw [Measure.restrict_restrict measurableSet_Ioc, Ioc_inter_Ioc]
    exact hzero _ _ inf_le_right
  have : Nonempty R := ⟨b⟩
  obtain ⟨a, -, ha⟩ := exists_seq_antitone_tendsto_atTop_atBot R
  filter_upwards [ae_all_iff.2 fun n ↦ (ae_restrict_iff' measurableSet_Ioc).1 (key (a n)),
    measure_eq_zero_iff_ae_notMem.1 hbot] with t ht hbt htb
  obtain ⟨y, hy⟩ : ∃ y, y < t := by simpa [botSet, IsBot] using hbt
  obtain ⟨n, hn⟩ := (ha.eventually_le_atBot y).exists
  exact sub_eq_zero.1 (ht n ⟨hn.trans_lt hy, htb⟩)

/-- **A bound on a function from its integrals over intervals.** Let `μ` be a measure which is
finite on the intervals `(s, t]` and has no mass at a least element, and let `g` be integrable on
these intervals, with values in a Banach space. If the integral of `g` over every interval `(s, t]`
has norm at most `C * μ (s, t]`, then `‖g‖ ≤ C` almost everywhere. The order need not be complete,
and may have gaps. -/
theorem ae_norm_le_of_forall_norm_setIntegral_Ioc_le {μ : Measure R} (hbot : μ botSet = 0)
    (hfin : ∀ s t, μ (Ioc s t) ≠ ∞) {g : R → E} {C : ℝ≥0}
    (hg : ∀ s t, IntegrableOn g (Ioc s t) μ)
    (h : ∀ s t, s ≤ t → ‖∫ u in Ioc s t, g u ∂μ‖ ≤ C * μ.real (Ioc s t)) :
    ∀ᵐ t ∂μ, ‖g t‖ ≤ C := by
  cases isEmpty_or_nonempty R
  · exact .of_forall isEmptyElim
  have key (a b : R) : ∀ᵐ t ∂μ.restrict (Ioc a b), ‖g t‖ ≤ C := by
    set ρ := μ.restrict (Ioc a b)
    have : IsFiniteMeasure ρ := isFiniteMeasure_restrict.2 (hfin a b)
    have hi : Integrable g ρ := hg a b
    have hρ (s t : R) (hst : s ≤ t) : (∫ u in Iic t, g u ∂ρ) - ∫ u in Iic s, g u ∂ρ =
        ∫ u in Ioc s t, g u ∂ρ := by
      rw [← setIntegral_sdiff measurableSet_Iic hi.integrableOn (Iic_subset_Iic.2 hst),
        Iic_sdiff_Iic]
    -- The vector measure `g • ρ` extends its values on the intervals, so it is at most `C • ρ`.
    have hle : ∀ s ∈ {s | ∃ a b, a ≤ b ∧ s = Ioc a b},
        ‖AddContent.onIoc (fun t ↦ ∫ u in Iic t, g u ∂ρ) s‖ₑ ≤ (C • ρ) s := by
      rintro _ ⟨s, t, hst, rfl⟩
      rw [AddContent.onIoc_apply hst, hρ s t hst, smul_apply,
        Measure.restrict_restrict measurableSet_Ioc, Measure.restrict_apply measurableSet_Ioc,
        Ioc_inter_Ioc]
      rcases le_total (s ⊔ a) (t ⊓ b) with hst' | hst'
      · rw [← ofReal_norm, ENNReal.smul_def, smul_eq_mul, ← ENNReal.ofReal_coe_nnreal,
          ← ofReal_measureReal (hfin _ _), ← ENNReal.ofReal_mul C.coe_nonneg]
        exact ENNReal.ofReal_le_ofReal (h _ _ hst')
      · simp [Ioc_eq_empty_of_le hst']
    obtain ⟨ν, hν, hν_le⟩ :=
      VectorMeasure.exists_extension_of_isSetSemiring_of_le_measure IsSetSemiring.Ioc hle
        (by rintro _ ⟨s, t, -, rfl⟩; exact measurableSet_Ioc)
    have hbotρ : ρ botSet = 0 :=
      Measure.absolutelyContinuous_of_le Measure.restrict_le_self hbot
    have hνg : ν = ρ.withDensityᵥ g := by
      refine VectorMeasure.ext_of_Ioc (fun s t hst ↦ ?_) ?_
      · rw [hν _ ⟨s, t, hst, rfl⟩, AddContent.onIoc_apply hst, hρ s t hst,
          withDensityᵥ_apply hi measurableSet_Ioc]
      · rw [withDensityᵥ_apply hi measurableSet_botSet, setIntegral_measure_zero _ hbotρ]
        exact eNorm_eq_zero.1 (nonpos_iff_eq_zero.1 ((hν_le _).trans (by simp [hbotρ])))
    have hvar : (ρ.withDensityᵥ g).variation ≤ (C : ℝ≥0∞) • ρ :=
      hνg ▸ VectorMeasure.variation_le_of_forall_eNorm_le fun s _ ↦ hν_le s
    filter_upwards [(Measure.variation_withDensityᵥ_le_smul_iff hi).1 hvar] with t ht
    exact_mod_cast ht
  obtain ⟨a, -, ha⟩ := exists_seq_antitone_tendsto_atTop_atBot R
  obtain ⟨b, -, hb⟩ := exists_seq_monotone_tendsto_atTop_atTop R
  filter_upwards [ae_all_iff.2 fun n ↦ (ae_restrict_iff' measurableSet_Ioc).1 (key (a n) (b n)),
    measure_eq_zero_iff_ae_notMem.1 hbot] with t ht hbt
  obtain ⟨y, hy⟩ : ∃ y, y < t := by simpa [botSet, IsBot] using hbt
  obtain ⟨n, hna, hnb⟩ := ((ha.eventually_le_atBot y).and (hb.eventually_ge_atTop t)).exists
  exact ht n ⟨hna.trans_lt hy, hnb⟩

end TauCeti
