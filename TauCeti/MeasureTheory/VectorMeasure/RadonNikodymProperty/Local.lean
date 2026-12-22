/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Gluing
import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.Universal
import TauCeti.MeasureTheory.VectorMeasure.Variation.Basic
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Densities of locally defined vector measures

Let `R i` be countably many measurable sets and `ν i` vector measures with values in `X`, consistent
in the sense that `ν i` and `ν j` agree on the measurable subsets of `R i ∩ R j`. Such a family
defines a set function on the measurable sets contained in some `R i`. In general it does not come
from a vector measure on the whole space, because the variations of the `ν i` on `R i` need not be
bounded: on `ℝ`, the signed measures `t ↦ ∫ x in t ∩ [-n, n], x` are an example.

If `X` has the Radon–Nikodým property and every `ν i` has finite variation on `R i`, absolutely
continuous with respect to `μ`, then one strongly measurable function, integrable on every `R i`,
is a density of all the `ν i` at once. If the family is dominated, `‖ν i t‖ₑ ≤ C * μ t` for
measurable `t ⊆ R i`, the density can be chosen bounded by `C` everywhere.

This is how the Banach-valued compensator of a process of locally integrable variation is
constructed: the `R i` are predictable sets on which the process has integrable variation, `μ` is
the measure on the product space associated to its variation, and the density has to be measurable
for the predictable σ-algebra. The last theorem below is therefore stated for vector measures on a
sub-σ-algebra `m` of the σ-algebra of `μ`, and gives a density strongly measurable for `m`.

## Main results

* `TauCeti.exists_forall_setIntegral_eq_of_forall_hasRNPWith`: a consistent family of vector
  measures of finite variation, absolutely continuous with respect to `μ`, has a common locally
  integrable density.
* `TauCeti.HasRNP.exists_forall_setIntegral_eq_of_forall_eNorm_le`: a consistent family dominated by
  `C * μ` has a common density bounded by `C`.
* `TauCeti.HasRNP.exists_forall_setIntegral_eq_of_forall_eNorm_le_of_le`: the same for vector
  measures on a sub-σ-algebra.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982, §15.
* J. Diestel and J. J. Uhl, Jr., *Vector Measures*, Mathematical Surveys 15, American Mathematical
  Society, 1977, Chapter III.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti

variable {S X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Countable ι] {R : ι → Set S}

section Measure

variable [MeasurableSpace S] {μ : Measure S} {ν : ι → VectorMeasure S X}

/-- **Densities of a consistent family of vector measures.** Let `R i` be countably many measurable
sets such that `X` has the Radon–Nikodým property with respect to `μ.restrict (R i)`. Let `ν i` be
vector measures whose variation on `R i` is finite and absolutely continuous with respect to `μ`,
such that `ν i` and `ν j` agree on the measurable subsets of `R i ∩ R j`. There is one strongly
measurable function, integrable on every `R i`, whose integral over every measurable `t ⊆ R i` is
`ν i t`. -/
theorem exists_forall_setIntegral_eq_of_forall_hasRNPWith (hR : ∀ i, MeasurableSet (R i))
    (hX : ∀ i, HasRNPWith X (μ.restrict (R i))) (hfin : ∀ i, (ν i).variation (R i) ≠ ∞)
    (hac : ∀ i, (ν i).variation.restrict (R i) ≪ μ)
    (hν : ∀ i j t, MeasurableSet t → t ⊆ R i ∩ R j → ν i t = ν j t) :
    ∃ g : S → X, StronglyMeasurable g ∧ (∀ i, IntegrableOn g (R i) μ) ∧
      ∀ i t, MeasurableSet t → t ⊆ R i → ∫ x in t, g x ∂μ = ν i t := by
  have hvar (i : ι) : ((ν i).restrict (R i)).variation = (ν i).variation.restrict (R i) :=
    VectorMeasure.variation_restrict (hR i)
  have hfin' (i : ι) : IsFiniteMeasure ((ν i).restrict (R i)).variation := by
    rw [hvar i]
    exact ⟨by simpa using (hfin i).lt_top⟩
  have hac' (i : ι) : ((ν i).restrict (R i)).variation ≪ μ.restrict (R i) := by
    rw [hvar i, ← Measure.restrict_restrict_of_subset Subset.rfl]
    exact (hac i).restrict _
  by_cases hc : CompleteSpace X
  swap
  · refine ⟨0, stronglyMeasurable_zero, fun _ ↦ integrableOn_zero, fun i t ht hti ↦ ?_⟩
    rw [integral_of_not_completeSpace hc, ← VectorMeasure.restrict_eq_self (ν i) (hR i) ht hti,
      (hX i).eq_zero_of_not_completeSpace hc _ (hac' i), zero_apply]
  choose f hf hνf using fun i ↦ (hX i).exists_density _ (hac' i)
  -- Replace the densities by strongly measurable ones, and glue.
  let f' (i : ι) : S → X := (hf i).aestronglyMeasurable.mk (f i)
  have hff' (i : ι) : f i =ᵐ[μ.restrict (R i)] f' i := (hf i).aestronglyMeasurable.ae_eq_mk
  have hint (i : ι) (t : Set S) (ht : MeasurableSet t) (hti : t ⊆ R i) :
      ∫ x in t, f' i x ∂μ = ν i t := by
    rw [VectorMeasure.apply_eq_setIntegral_of_restrict_eq_withDensityᵥ (hR i) (hνf i) (hf i) ht hti]
    exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hti (hff' i).symm)
  obtain ⟨g, hg, hgf, -⟩ :=
    exists_stronglyMeasurable_forall_ae_eq_restrict_of_forall_setIntegral_eq (μ := μ) hR
      (fun i ↦ (hf i).aestronglyMeasurable.stronglyMeasurable_mk) (fun i ↦ (hf i).congr (hff' i))
      fun i j t ht hts ↦ by
        rw [hint i t ht (hts.trans inter_subset_left), hint j t ht (hts.trans inter_subset_right),
          hν i j t ht hts]
  exact ⟨g, hg, fun i ↦ ((hf i).congr (hff' i)).congr (hgf i).symm, fun i t ht hti ↦
    (integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hti (hgf i))).trans (hint i t ht hti)⟩

/-- **Bounded densities of a consistent dominated family.** Let `X` have the Radon–Nikodým property
and let `R i` be countably many measurable sets of finite `μ`-measure. Let `ν i` be vector measures
with `‖ν i t‖ₑ ≤ C * μ t` for every measurable `t ⊆ R i`, such that `ν i` and `ν j` agree on the
measurable subsets of `R i ∩ R j`. There is one strongly measurable function, with norm at most `C`
everywhere, whose integral over every measurable `t ⊆ R i` is `ν i t`. -/
theorem HasRNP.exists_forall_setIntegral_eq_of_forall_eNorm_le (hX : HasRNP X)
    (hR : ∀ i, MeasurableSet (R i)) (hRfin : ∀ i, μ (R i) ≠ ∞) {C : ℝ≥0}
    (hνC : ∀ i t, MeasurableSet t → t ⊆ R i → ‖ν i t‖ₑ ≤ C * μ t)
    (hν : ∀ i j t, MeasurableSet t → t ⊆ R i ∩ R j → ν i t = ν j t) :
    ∃ g : S → X, StronglyMeasurable g ∧ (∀ x, ‖g x‖ ≤ C) ∧
      ∀ i t, MeasurableSet t → t ⊆ R i → ∫ x in t, g x ∂μ = ν i t := by
  have hc : CompleteSpace X := hX.completeSpace
  have hfinR (i : ι) : IsFiniteMeasure (μ.restrict (R i)) := isFiniteMeasure_restrict.2 (hRfin i)
  have hle (i : ι) : ((ν i).restrict (R i)).variation ≤ (C : ℝ≥0∞) • μ.restrict (R i) :=
    VectorMeasure.variation_le_of_forall_eNorm_le fun t ht ↦ by
      rw [VectorMeasure.restrict_apply _ (hR i) ht, smul_apply, Measure.restrict_apply ht]
      exact hνC i _ (ht.inter (hR i)) inter_subset_right
  have hle' (i : ι) : (ν i).variation.restrict (R i) ≤ (C : ℝ≥0∞) • μ.restrict (R i) :=
    VectorMeasure.variation_restrict (μ := ν i) (hR i) ▸ hle i
  obtain ⟨g, hg, hgi, hgν⟩ := exists_forall_setIntegral_eq_of_forall_hasRNPWith (μ := μ) hR
    (fun i ↦ hX.hasRNPWith _)
    (fun i ↦ by
      have := hle' i univ
      rw [Measure.restrict_apply_univ, smul_apply, Measure.restrict_apply_univ] at this
      exact (this.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top (hRfin i).lt_top)).ne)
    (fun i ↦ (Measure.absolutelyContinuous_of_le (hle' i)).trans
      ((Measure.AbsolutelyContinuous.rfl.smul_left _).trans
        Measure.absolutelyContinuous_restrict)) hν
  -- The domination bounds `g` almost everywhere on every `R i`; replace it by `0` elsewhere.
  have hgC (i : ι) : ∀ᵐ x ∂μ.restrict (R i), ‖g x‖ₑ ≤ C := by
    refine (Measure.variation_withDensityᵥ_le_smul_iff (hgi i)).1 ?_
    convert hle i using 2
    ext t ht
    rw [withDensityᵥ_apply (hgi i) ht, VectorMeasure.restrict_apply _ (hR i) ht,
      Measure.restrict_restrict ht, hgν i _ (ht.inter (hR i)) inter_subset_right]
  refine ⟨{x | ‖g x‖ ≤ C}.indicator g,
    hg.indicator (measurableSet_le hg.norm.measurable measurable_const), fun x ↦ ?_,
    fun i t ht hti ↦ ?_⟩
  · by_cases hx : ‖g x‖ ≤ C <;> simp [hx]
  · rw [← hgν i t ht hti]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hti (hgC i)] with x hx
    exact indicator_of_mem (by exact_mod_cast hx) g

end Measure

/-- **Bounded densities measurable for a sub-σ-algebra.** Let `X` have the Radon–Nikodým property,
`μ` a measure for the σ-algebra `m₀`, and `m ≤ m₀`. Let `R i` be countably many sets of `m` of
finite `μ`-measure and `ν i` vector measures on `m` with `‖ν i t‖ₑ ≤ C * μ t` for every `t ⊆ R i`
in `m`, such that `ν i` and `ν j` agree on the subsets of `R i ∩ R j` in `m`. There is one function,
strongly measurable for `m` and with norm at most `C` everywhere, whose integral over every
`t ⊆ R i` in `m` is `ν i t`. -/
theorem HasRNP.exists_forall_setIntegral_eq_of_forall_eNorm_le_of_le (hX : HasRNP X)
    {m m₀ : MeasurableSpace S} (hm : m ≤ m₀) {μ : Measure[m₀] S} {ν : ι → @VectorMeasure S m X _ _}
    (hR : ∀ i, MeasurableSet[m] (R i)) (hRfin : ∀ i, μ (R i) ≠ ∞) {C : ℝ≥0}
    (hνC : ∀ i t, MeasurableSet[m] t → t ⊆ R i → ‖ν i t‖ₑ ≤ C * μ t)
    (hν : ∀ i j t, MeasurableSet[m] t → t ⊆ R i ∩ R j → ν i t = ν j t) :
    ∃ g : S → X, StronglyMeasurable[m] g ∧ (∀ x, ‖g x‖ ≤ C) ∧
      ∀ i t, MeasurableSet[m] t → t ⊆ R i → ∫ x in t, g x ∂μ = ν i t := by
  obtain ⟨g, hg, hgC, hgν⟩ := @HasRNP.exists_forall_setIntegral_eq_of_forall_eNorm_le
    S X ι _ _ _ R m (μ.trim hm) ν hX hR
    (fun i ↦ by rw [trim_measurableSet_eq hm (hR i)]; exact hRfin i) C
    (fun i t ht hti ↦ by rw [trim_measurableSet_eq hm ht]; exact hνC i t ht hti) hν
  exact ⟨g, hg, hgC, fun i t ht hti ↦ (setIntegral_trim hm hg ht).trans (hgν i t ht hti)⟩

end TauCeti
