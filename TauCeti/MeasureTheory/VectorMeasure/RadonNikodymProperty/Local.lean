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
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Densities of locally defined vector measures

Let `R i` be countably many measurable sets and `ν i` vector measures with values in `X`, consistent
in the sense that `ν i` and `ν j` agree on the measurable subsets of `R i ∩ R j`. Such a family
defines a set function on the measurable sets contained in some `R i`. In general it does not come
from a vector measure on the whole space, because the variations of the `ν i` on `R i` need not be
bounded: on `ℝ`, the signed measures `t ↦ ∫ x in t ∩ [-n, n], x` are an example.

If `X` has the Radon–Nikodým property with respect to every `μ.restrict (R i)`, and every `ν i` has
finite variation on `R i`, absolutely continuous with respect to `μ`, then one strongly measurable
function, integrable on every `R i`, is a density of all the `ν i` at once. If moreover the family
is dominated, `‖ν i t‖ₑ ≤ C * μ t` for measurable `t ⊆ R i`, there is such a density bounded by `C`
everywhere. When every `R i` has finite `μ`-measure, a dominated family has finite variation on the
`R i`, and it is enough that `X` has the Radon–Nikodým property.

This is how the Banach-valued compensator of a process of locally integrable variation is
constructed: the `R i` are predictable sets on which the process has integrable variation, `μ` is
the measure on the product space associated to its variation, and the density has to be measurable
for the predictable σ-algebra. The last theorem below is therefore stated for vector measures on a
sub-σ-algebra `m` of the σ-algebra of `μ`, and gives a density strongly measurable for `m`. The case
where `m` is the whole σ-algebra is allowed.

## Main results

* `TauCeti.exists_forall_setIntegral_eq_of_forall_hasRNPWith`: a consistent family of vector
  measures of finite variation, absolutely continuous with respect to `μ`, has a common locally
  integrable density.
* `TauCeti.exists_forall_setIntegral_eq_of_forall_eNorm_le`: a consistent family of finite
  variation dominated by `C * μ` has a common density bounded by `C`.
* `TauCeti.HasRNP.exists_forall_setIntegral_eq_of_forall_eNorm_le_of_le`: if `X` has the
  Radon–Nikodým property, a consistent family of vector measures on a sub-σ-algebra, dominated by
  `C * μ` on sets of finite measure, has a common density bounded by `C`.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982, §15.
* J. Diestel and J. J. Uhl, Jr., *Vector Measures*, Mathematical Surveys 15, American Mathematical
  Society, 1977, Chapter III.

## Provenance

`TauCeti.HasRNP.exists_forall_setIntegral_eq_of_forall_eNorm_le_of_le` is an abstract form of a step
in the proof of `ProbabilityTheory.HasFiniteVariation.exists_isStronglyPredictable_density` in
brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/Compensator/Banach.lean` by Rémy Degenne. That proof takes a density on each set of
an increasing sequence, for the measure trimmed to the predictable σ-algebra, and glues these
densities. The proof here is different: it goes through the two theorems above, for a countable
family of sets.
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
such that `ν i` and `ν j` agree on the measurable subsets of `R i ∩ R j` of finite `μ`-measure.
There is one strongly measurable function, integrable on every `R i`, whose integral over every
measurable `t ⊆ R i`, of finite `μ`-measure or not, is `ν i t`. -/
theorem exists_forall_setIntegral_eq_of_forall_hasRNPWith (hR : ∀ i, MeasurableSet (R i))
    (hX : ∀ i, HasRNPWith X (μ.restrict (R i))) (hfin : ∀ i, (ν i).variation (R i) ≠ ∞)
    (hac : ∀ i, (ν i).variation.restrict (R i) ≪ μ)
    (hν : ∀ i j t, MeasurableSet t → t ⊆ R i ∩ R j → μ t < ∞ → ν i t = ν j t) :
    ∃ g : S → X, StronglyMeasurable g ∧ (∀ i, IntegrableOn g (R i) μ) ∧
      ∀ i t, MeasurableSet t → t ⊆ R i → ∫ x in t, g x ∂μ = ν i t := by
  have hvar (i : ι) : ((ν i).restrict (R i)).variation = (ν i).variation.restrict (R i) :=
    VectorMeasure.variation_restrict (hR i)
  have hfin' (i : ι) : IsFiniteMeasure ((ν i).restrict (R i)).variation := by
    rw [hvar i]
    exact ⟨by simpa using (hfin i).lt_top⟩
  have hac' (i : ι) : ((ν i).restrict (R i)).variation ≪ μ.restrict (R i) := by
    have := (hac i).restrict (R i)
    rwa [Measure.restrict_restrict_of_subset Subset.rfl, ← hvar i] at this
  by_cases hc : CompleteSpace X
  swap
  · refine ⟨0, stronglyMeasurable_zero, fun _ ↦ integrableOn_zero, fun i t ht hti ↦ ?_⟩
    rw [integral_of_not_completeSpace hc, ← VectorMeasure.restrict_eq_self (ν i) (hR i) ht hti,
      (hX i).eq_zero_of_not_completeSpace hc _ (hac' i), zero_apply]
  choose f hf hνf using fun i ↦ (hX i).exists_density _ (hac' i)
  have hfν (i : ι) (t : Set S) (ht : MeasurableSet t) (hti : t ⊆ R i) :
      ∫ x in t, f i x ∂μ = ν i t :=
    (VectorMeasure.apply_eq_setIntegral_of_restrict_eq_withDensityᵥ (hR i) (hνf i) (hf i) ht
      hti).symm
  obtain ⟨g, hg, hgf, -⟩ :=
    exists_stronglyMeasurable_forall_ae_eq_restrict_of_forall_setIntegral_eq (μ := μ) hR hf
      fun i j t ht hts hμt ↦ by
        rw [hfν i t ht (hts.trans inter_subset_left), hfν j t ht (hts.trans inter_subset_right),
          hν i j t ht hts hμt]
  exact ⟨g, hg, fun i ↦ (hf i).congr (hgf i).symm, fun i t ht hti ↦
    (integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hti (hgf i))).trans (hfν i t ht hti)⟩

/-- **Bounded densities of a consistent dominated family.** Let `R i` be countably many measurable
sets such that `X` has the Radon–Nikodým property with respect to `μ.restrict (R i)`. Let `ν i` be
vector measures of finite variation on `R i`, with `‖ν i t‖ₑ ≤ C * μ t` for every measurable
`t ⊆ R i`, such that `ν i` and `ν j` agree on the measurable subsets of `R i ∩ R j` of finite
`μ`-measure. There is one strongly measurable function, with norm at most `C` everywhere and
integrable on every `R i`, whose integral over every measurable `t ⊆ R i` is `ν i t`. If `μ (R i)`
is finite, then the variation of `ν i` on `R i` is automatically finite. -/
theorem exists_forall_setIntegral_eq_of_forall_eNorm_le (hR : ∀ i, MeasurableSet (R i))
    (hX : ∀ i, HasRNPWith X (μ.restrict (R i))) (hfin : ∀ i, (ν i).variation (R i) ≠ ∞) {C : ℝ≥0}
    (hνC : ∀ i t, MeasurableSet t → t ⊆ R i → ‖ν i t‖ₑ ≤ C * μ t)
    (hν : ∀ i j t, MeasurableSet t → t ⊆ R i ∩ R j → μ t < ∞ → ν i t = ν j t) :
    ∃ g : S → X, StronglyMeasurable g ∧ (∀ x, ‖g x‖ ≤ C) ∧ (∀ i, IntegrableOn g (R i) μ) ∧
      ∀ i t, MeasurableSet t → t ⊆ R i → ∫ x in t, g x ∂μ = ν i t := by
  have hle (i : ι) : ((ν i).restrict (R i)).variation ≤ (C : ℝ≥0∞) • μ.restrict (R i) :=
    VectorMeasure.variation_le_of_forall_eNorm_le fun t ht ↦ by
      rw [VectorMeasure.restrict_apply _ (hR i) ht, smul_apply, Measure.restrict_apply ht]
      exact hνC i _ (ht.inter (hR i)) inter_subset_right
  have hac (i : ι) : (ν i).variation.restrict (R i) ≪ μ := by
    rw [← VectorMeasure.variation_restrict (hR i)]
    exact (Measure.absolutelyContinuous_of_le (hle i)).trans
      (Measure.restrict_le_self.absolutelyContinuous.smul_left _)
  obtain ⟨f, -, hf, hfν⟩ := exists_forall_setIntegral_eq_of_forall_hasRNPWith hR hX hfin hac hν
  by_cases hc : CompleteSpace X
  swap
  · refine ⟨0, stronglyMeasurable_zero, by simp, fun _ ↦ integrableOn_zero, fun i t ht hti ↦ ?_⟩
    rw [← hfν i t ht hti, integral_of_not_completeSpace hc, integral_of_not_completeSpace hc]
  -- The domination bounds the common density almost everywhere on every `R i`.
  have hfC (i : ι) : ∀ᵐ x ∂μ.restrict (R i), ‖f x‖ ≤ C := by
    have hνf : (ν i).restrict (R i) = (μ.restrict (R i)).withDensityᵥ f := by
      ext t ht
      rw [VectorMeasure.restrict_apply _ (hR i) ht, withDensityᵥ_apply (hf i) ht,
        Measure.restrict_restrict ht, hfν i _ (ht.inter (hR i)) inter_subset_right]
    filter_upwards [(Measure.variation_withDensityᵥ_le_smul_iff (hf i)).1 (hνf ▸ hle i)]
      with x hx using by exact_mod_cast hx
  -- Gluing the constant family `f` replaces it by a function bounded everywhere.
  obtain ⟨g, hg, hgC, hgi, hgf⟩ := exists_forall_setIntegral_eq_of_norm_le hR hf C.coe_nonneg hfC
    fun _ _ _ _ _ _ ↦ rfl
  exact ⟨g, hg, hgC, hgi, fun i t ht hti ↦ (hgf i t hti).trans (hfν i t ht hti)⟩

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
  have hνC' (i : ι) (t : Set S) (ht : MeasurableSet[m] t) (hti : t ⊆ R i) :
      ‖ν i t‖ₑ ≤ C * μ.trim hm t := by
    rw [trim_measurableSet_eq hm ht]
    exact hνC i t ht hti
  have hRfin' (i : ι) : μ.trim hm (R i) ≠ ∞ := by
    rw [trim_measurableSet_eq hm (hR i)]
    exact hRfin i
  have hX' (i : ι) : @HasRNPWith S m X _ _ ((μ.trim hm).restrict (R i)) := by
    have := isFiniteMeasure_restrict.2 (hRfin' i)
    exact @HasRNP.hasRNPWith X _ _ hX S m _ inferInstance
  have hfin (i : ι) : (ν i).variation (R i) ≠ ∞ :=
    ((VectorMeasure.variation_apply_le_of_forall_eNorm_le (m := (C : ℝ≥0∞) • μ.trim hm) (hR i)
      (hνC' i)).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top (hRfin' i).lt_top)).ne
  obtain ⟨g, hg, hgC, -, hgν⟩ := @exists_forall_setIntegral_eq_of_forall_eNorm_le
    S X ι _ _ _ R m (μ.trim hm) ν hR hX' hfin C hνC' fun i j t ht hts _ ↦ hν i j t ht hts
  exact ⟨g, hg, hgC, fun i t ht hti ↦ (setIntegral_trim hm hg ht).trans (hgν i t ht hti)⟩

end TauCeti
