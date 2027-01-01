/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.UniformOn
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.Probability.Cdf
import TauCeti.MeasureTheory.Integral.Prod.Basic
import TauCeti.Probability.ConditionalProbability

/-!
# Uniform measures on finite types

This file develops uniform probability measures on finite discrete spaces.  It identifies the
conditional counting measure `ProbabilityTheory.uniformOn` with Mathlib's finite Dirac-sum
measure, computes its masses and Bochner integrals, and shows that embeddings transport finite
uniform measures to uniform measures on their images, including uniform `n`-element subsets. For
labels in a measurable space, it computes masses by counting inputs, retaining multiplicities of
repeated labels; for real labels, it also computes the cdf. Quantile formulas and endpoint limits
are in `TauCeti.Probability.Distributions.Uniform.Quantile`.

## Main results

* `Finset.uniformOn_coe_finset_eq_uniformOfFinset`: the conditional-counting and
  finite Dirac-sum constructions agree.
* `Finset.support_uniformOn_coe_finset`: in a T₁ space, the topological support of a finite
  uniform law is its finite set.
* `Finset.uniformOn_univ_real_finset`: finite-type uniform masses are normalized cardinalities.
* `TauCeti.Probability.uniformOn_univ_apply`: the uniform law on a finite type gives a set its
  proportion of the points; `TauCeti.Probability.uniformOn_univ_singleton`: in particular each point
  has mass the inverse of the number of points.
* `TauCeti.Probability.uniformOn_univ_singleton_ne_zero` and
  `TauCeti.Probability.uniformOn_univ_real_singleton_pos`: the uniform law on a finite type charges
  every point.
* `TauCeti.Probability.uniformOn_toReal`: the uniform law on any set `S` gives an event `T` the mass
  `|S ∩ T| / |S|`; `TauCeti.Probability.uniformOn_compl_self`: it gives `Sᶜ` zero mass.
* `TauCeti.Probability.uniformOn_univ_real`: the uniform law on a type gives a set its proportion
  of the points (zero on an infinite type).
* `TauCeti.Probability.uniformOn_univ_real_singleton`: in particular each point has mass `1 / n`.
* `Finset.integral_uniformOn_finset`: integration against a finite uniform law is a
  normalized finite sum.
* `TauCeti.Probability.lintegral_uniformOn_univ`: the Lebesgue integral against the uniform law on a
  finite type is a normalized finite sum.
* `TauCeti.Probability.integral_uniformOn_univ_eq_expect`: on a finite type it is the average
  `𝔼 x, f x`.
* `TauCeti.Probability.setIntegral_uniformOn_univ_prod`: a set integral on the product with a
  finite uniform law is the average of the integrals over the sections.
* `Finset.measureReal_map_uniformOn_finset_apply` and `Finset.cdf_map_uniformOn_finset`:
  label masses and cumulative masses are proportions of inputs.
* `Set.integrable_map_uniformOn` and `Finset.integral_map_uniformOn_finset`:
  every labelled observable is integrable, with expectation given by its average over inputs.
* `Set.Finite.cond_uniformOn`: conditioning the uniform law on a finite set `s` on a set `t` gives
  the uniform law on `s ∩ t`.
* `Set.BijOn.map_uniformOn`: a bijection between sets pushes a uniform law to
  the uniform law on its target, with no finiteness restriction.
* `Set.map_subtypeVal_uniformOn_univ`: the uniform law on the type of the elements of a set `s` is
  sent by the inclusion to the uniform law on `s`; `SetLike.map_subtypeVal_uniformOn_univ` is the
  same statement for set-like objects such as subgroups.
* `Equiv.measurePreserving_uniformOn_univ`: a measurable bijection is measure preserving
  between the `uniformOn univ` measures on its domain and codomain (both are zero when the
  carriers are infinite or empty).
* `MeasureTheory.Measure.uniformOfFinset_univ_eq_smul_count`: the uniform law on a finite type is
  scaled counting measure; `MeasureTheory.Measure.uniformOfFinset_univ_real_singleton`: it gives
  each point mass `1 / n`, `n` the number of points.
* `TauCeti.Probability.smulInvariantMeasure_uniformOn`,
  `TauCeti.Probability.vaddInvariantMeasure_uniformOn`: the uniform law on a set that every group
  element maps onto itself is invariant under the group.
* `TauCeti.Probability.isMulLeftInvariant_uniformOn_univ`,
  `TauCeti.Probability.isAddLeftInvariant_uniformOn_univ`: in particular the uniform law on a
  group is left-invariant (an instance), so on a nonempty finite group it is the left-invariant
  probability measure.
* `TauCeti.Probability.isMulLeftInvariant_uniformOfFinset_univ`,
  `TauCeti.Probability.isAddLeftInvariant_uniformOfFinset_univ`: the same instance for the uniform
  law `Measure.uniformOfFinset Finset.univ` on a finite group, which is also right-invariant
  (`TauCeti.Probability.isMulRightInvariant_uniformOfFinset_univ`,
  `TauCeti.Probability.isAddRightInvariant_uniformOfFinset_univ`).
* `TauCeti.Probability.uniformOn_univ_pi` identifies the uniform law on a finite dependent product
  with the product of the uniform laws on its factors.
* `TauCeti.Probability.uniformOn_univ_prod`: the uniform law on a product `α × β` is the
  product of the uniform laws on `α` and on `β`.
* `Set.uniformOn_prod`: the uniform law on a rectangle `s ×ˢ t` is the product of the uniform laws
  on `s` and on `t`, with no finiteness restriction.
* `TauCeti.Probability.uniformOfFinset_univ_fin_two_prod_offDiagonal`: two independent uniform
  samples from `Fin 2` differ with probability `1 / 2`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]

namespace Finset

/-- On a finite set, conditional counting measure agrees with the corresponding normalized
finite sum of Dirac measures.  This includes the common zero-measure convention for the empty
set. -/
theorem uniformOn_coe_finset_eq_uniformOfFinset (s : Finset α) :
    uniformOn (s : Set α) = Measure.uniformOfFinset s := by
  ext t _
  classical
  rw [uniformOn, cond_apply s.measurableSet, Measure.uniformOfFinset_apply, ENNReal.div_eq_inv_mul]
  -- Both sides count the points of `s` lying in `t`.
  simp [← Measure.count_apply_finset, Set.inter_def]

open scoped Classical in
/-- Every point of a finite set has mass the reciprocal of its cardinality, and points outside
the set have mass zero. -/
@[simp]
theorem uniformOn_coe_finset_apply_singleton (s : Finset α) (a : α) :
    uniformOn (s : Set α) {a} = if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0 := by
  rw [uniformOn_coe_finset_eq_uniformOfFinset]
  exact Measure.uniformOfFinset_apply_singleton a

/-- In a T₁ space, the topological support of the uniform law on a finite set is that set. -/
@[simp]
theorem support_uniformOn_coe_finset [TopologicalSpace α] [T1Space α] (s : Finset α) :
    (uniformOn (s : Set α)).support = s := by
  refine (Measure.support_subset_of_isClosed s.finite_toSet.isClosed ?_).antisymm fun x hx ↦ ?_
  · rw [mem_ae_iff, ← uniformOn_inter_self s.finite_toSet, inter_compl_self, measure_empty]
  · refine (Measure.mem_support_iff_forall x).2 fun U hU ↦ ?_
    have hatom : 0 < uniformOn (s : Set α) {x} := by simp [mem_coe.mp hx]
    exact hatom.trans_le (measure_mono (Set.singleton_subset_iff.mpr (mem_of_mem_nhds hU)))

/-- The real mass of a finite set under the uniform law on a finite type is its cardinality
divided by the cardinality of the type. -/
theorem uniformOn_univ_real_finset [Fintype α] (s : Finset α) :
    (uniformOn (Set.univ : Set α)).real s = (s.card : ℝ) / Fintype.card α := by
  classical
  rw [measureReal_def, ← Finset.coe_univ, uniformOn_apply_finset]
  simp [ENNReal.toReal_div]

/-- Integration against a uniform law on a finite set is the normalized finite sum. -/
theorem integral_uniformOn_finset [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (s : Finset α) (f : α → E) :
    ∫ x, f x ∂uniformOn (s : Set α) = (s.card : ℝ)⁻¹ • ∑ x ∈ s, f x := by
  rw [uniformOn_coe_finset_eq_uniformOfFinset, Measure.uniformOfFinset,
    integral_finsetSum_measure]
  · simp [Finset.smul_sum]
  exact fun _ hx ↦
    (integrable_dirac (by simp)).smul_measure (by simp [s.ne_empty_of_mem hx])

end Finset

namespace Set

/-- Every function is integrable against `uniformOn`, which vanishes on infinite sets. -/
@[simp]
theorem integrable_uniformOn [SeminormedAddGroup E] (s : Set α) (f : α → E) :
    Integrable f (uniformOn s) := by
  by_cases hs : s.Finite
  · rw [← hs.coe_toFinset, Finset.uniformOn_coe_finset_eq_uniformOfFinset,
      Measure.uniformOfFinset]
    exact integrable_finsetSum_measure.2 fun _ hx ↦
      (integrable_dirac (by simp)).smul_measure (by simp [hs.toFinset.ne_empty_of_mem hx])
  · simp [(uniformOn_eq_zero).2 (Or.inl hs)]

/-- Every function is almost everywhere measurable against `uniformOn`, including on infinite
sets, where the measure is zero. -/
@[fun_prop]
theorem aemeasurable_uniformOn [MeasurableSpace β] (s : Set α) (f : α → β) :
    AEMeasurable f (uniformOn s) := by
  by_cases hs : s.Finite
  · rw [← hs.coe_toFinset, Finset.uniformOn_coe_finset_eq_uniformOfFinset,
      Measure.uniformOfFinset, ← Measure.sum_coe_finset]
    exact aemeasurable_sum_measure_iff.2 fun _ ↦ aemeasurable_dirac.smul_measure _
  · simp [(uniformOn_eq_zero).2 (Or.inl hs)]

/-- The uniform law on a finite set `s`, conditioned on a set `t`, is the uniform law on `s ∩ t`.
Both sides are the zero measure when `s ∩ t` is empty. No measurability of `t` is needed. -/
theorem Finite.cond_uniformOn {s : Set α} (hs : s.Finite) (t : Set α) :
    (uniformOn s)[|t] = uniformOn (s ∩ t) := by
  have hst : MeasurableSet (s ∩ t) := (hs.inter_of_left t).measurableSet
  -- Almost every point is in `s`, so conditioning on `t` is conditioning on `s ∩ t`.
  have hae : t =ᵐ[uniformOn s] (s ∩ t : Set α) := by
    filter_upwards [ae_cond_mem (μ := Measure.count) hs.measurableSet] with x hx
    simp [hx]
  rw [cond_congr_ae hae, uniformOn, cond_cond_eq_cond_inter' hs.measurableSet hst
    (Measure.count_apply_lt_top.2 hs).ne, Set.inter_eq_right.2 Set.inter_subset_left, uniformOn]

end Set

namespace TauCeti.Probability

omit [MeasurableSingletonClass α] in
/-- The uniform law on a finite type charges every point, for an arbitrary σ-algebra on the type. -/
theorem uniformOn_univ_singleton_ne_zero [Finite α] (a : α) :
    uniformOn (Set.univ : Set α) {a} ≠ 0 := by
  let _ : Fintype α := Fintype.ofFinite α
  rw [uniformOn_univ]
  exact ENNReal.div_ne_zero.2
    ⟨Measure.count_ne_zero (Set.singleton_nonempty a), ENNReal.natCast_ne_top _⟩

omit [MeasurableSingletonClass α] in
/-- The uniform law on a finite type gives every point positive real-valued mass, for an arbitrary
σ-algebra on the type. -/
theorem uniformOn_univ_real_singleton_pos [Finite α] (a : α) :
    0 < (uniformOn (Set.univ : Set α)).real {a} :=
  ENNReal.toReal_pos (uniformOn_univ_singleton_ne_zero a) (measure_ne_top _ _)

/-- The mass of a set under the uniform measure on a finite type is its proportion of the points.
See `TauCeti.Probability.uniformOn_univ_real` for the real-valued version. -/
theorem uniformOn_univ_apply [Finite α] (s : Set α) :
    uniformOn (Set.univ : Set α) s = (s.ncard : ℝ≥0∞) / Nat.card α := by
  let _ : Fintype α := Fintype.ofFinite α
  rw [uniformOn_univ, Measure.count_apply s.toFinite.measurableSet, ← s.toFinite.cast_ncard_eq,
    Nat.card_eq_fintype_card, ENat.toENNReal_coe]

/-- Each point has mass the inverse of the number of points under the uniform measure on a finite
type. -/
@[simp]
theorem uniformOn_univ_singleton [Finite α] (a : α) :
    uniformOn (Set.univ : Set α) {a} = (Nat.card α : ℝ≥0∞)⁻¹ := by
  rw [uniformOn_univ_apply, Set.ncard_singleton, Nat.cast_one, one_div]

/-- The real-valued mass of an event under a uniform measure is the ratio of its cardinality to
the cardinality of the sampling set. This also covers the zero measure when the sampling set is
empty or infinite, where both sides vanish. -/
theorem uniformOn_toReal (S T : Set α) :
    (uniformOn S T).toReal =
      (Nat.card {x : α // x ∈ S ∩ T} : ℝ) /
        (Nat.card {x : α // x ∈ S} : ℝ) := by
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
  rcases S.finite_or_infinite with hS | hS
  · simp [uniformOn, cond_apply hS.measurableSet, Measure.count_apply_finite _ hS,
      Measure.count_apply_finite _ (hS.inter_of_left T), ← Set.ncard_eq_toFinset_card,
      div_eq_inv_mul]
  · simp [uniformOn_eq_zero.2 (.inl hS), hS.ncard]

/-- The uniform measure on a set gives its complement zero mass. -/
@[simp]
theorem uniformOn_compl_self (S : Set α) : uniformOn S Sᶜ = 0 := by
  rw [← measureReal_eq_zero_iff, measureReal_def, uniformOn_toReal]
  simp

/-- The real-valued mass of a set under the uniform measure on a whole type is its proportion of
the points: the case `S = univ` of `TauCeti.Probability.uniformOn_toReal`. When the type is
infinite both sides vanish. -/
theorem uniformOn_univ_real (A : Set α) :
    (uniformOn (Set.univ : Set α)).real A = A.ncard / Nat.card α := by
  rw [measureReal_def, uniformOn_toReal, Set.univ_inter, Nat.card_coe_set_eq, Nat.card_univ]

/-- The uniform measure on a finite type gives each point mass `1 / n`, `n` the number of points. -/
@[simp]
theorem uniformOn_univ_real_singleton [Fintype α] (x : α) :
    (uniformOn (Set.univ : Set α)).real {x} = (Fintype.card α : ℝ)⁻¹ := by
  simpa using Finset.uniformOn_univ_real_finset {x}

/-- The Lebesgue integral against the uniform law on a finite type is the average over the type. -/
theorem lintegral_uniformOn_univ [Fintype α] (f : α → ℝ≥0∞) :
    ∫⁻ x, f x ∂uniformOn (Set.univ : Set α) = (Fintype.card α : ℝ≥0∞)⁻¹ * ∑ x, f x := by
  simp [lintegral_fintype, Finset.sum_mul, mul_comm (Fintype.card α : ℝ≥0∞)⁻¹]

/-- Integration against the uniform law on a finite type is the average over the type. -/
theorem integral_uniformOn_univ [Fintype α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : α → E) :
    ∫ x, f x ∂uniformOn (Set.univ : Set α) =
      (Fintype.card α : ℝ)⁻¹ • ∑ x, f x := by
  simpa using Finset.integral_uniformOn_finset (Finset.univ : Finset α) f

open scoped BigOperators in
/-- Integration against the uniform law on a finite type is the average `𝔼 x, f x`. -/
theorem integral_uniformOn_univ_eq_expect [Fintype α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Module ℚ≥0 E] (f : α → E) :
    ∫ x, f x ∂uniformOn (Set.univ : Set α) = 𝔼 x, f x := by
  rw [integral_uniformOn_univ, Finset.expect_univ, ← NNRat.cast_smul_eq_nnqsmul ℝ]
  simp

/-- A set integral on the product of the uniform law on a finite type with an s-finite measure
is the average, over the points of the finite type, of the integrals over the sections. -/
theorem setIntegral_uniformOn_univ_prod [Fintype α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace β] {μ : Measure β} [SFinite μ] {h : α × β → E}
    {A : Set (α × β)} (hA : MeasurableSet A)
    (hh : IntegrableOn h A ((uniformOn (Set.univ : Set α)).prod μ)) :
    ∫ z in A, h z ∂(uniformOn Set.univ).prod μ =
      (Fintype.card α : ℝ)⁻¹ • ∑ a, ∫ b in Prod.mk a ⁻¹' A, h (a, b) ∂μ := by
  rw [setIntegral_eq_integral_setIntegral_prodMk_left _ hA hh, integral_uniformOn_univ]

end TauCeti.Probability

namespace Set.BijOn

variable [MeasurableSpace β] [MeasurableSingletonClass β]

/-- A bijection between sets transports one uniform law to the other. -/
theorem map_uniformOn {f : α → β} {s : Set α} {t : Set β}
    (h : Set.BijOn f s t) : (uniformOn s).map f = uniformOn t := by
  by_cases hs : s.Finite
  · have ht : t.Finite := h.finite_iff_finite.mp hs
    have hf := s.aemeasurable_uniformOn f
    ext t' ht'
    have hinter : Set.BijOn f (s ∩ f ⁻¹' t') (t ∩ t') :=
      h.inter_mapsTo (fun _ hx ↦ hx) Set.inter_subset_right
    rw [Measure.map_apply_of_aemeasurable hf ht', uniformOn, cond_apply hs.measurableSet,
      uniformOn, cond_apply ht.measurableSet]
    rw [Measure.count_apply hs.measurableSet, Measure.count_apply ht.measurableSet,
      Measure.count_apply (hs.inter_of_left _).measurableSet,
      Measure.count_apply (ht.inter_of_left _).measurableSet]
    rw [Set.encard_congr h.equiv, Set.encard_congr hinter.equiv]
  · have ht : ¬ t.Finite := fun ht ↦ hs (h.finite_iff_finite.mpr ht)
    rw [(uniformOn_eq_zero).2 (Or.inl hs), (uniformOn_eq_zero).2 (Or.inl ht), Measure.map_zero]

end Set.BijOn

/-- The uniform law on the type of the elements of a set `s` is sent by the inclusion to the uniform
law on `s`. Both are the zero measure when `s` is infinite or empty. -/
@[simp]
theorem Set.map_subtypeVal_uniformOn_univ (s : Set α) :
    (uniformOn (univ : Set s)).map Subtype.val = uniformOn s := by
  rw [(injOn_subtypeVal (s := univ)).bijOn_image.map_uniformOn, Subtype.coe_image_univ]

/-- The uniform law on the type of the elements of a set-like object `s`, such as a subgroup, is
sent by the inclusion to the uniform law on `s` as a set. -/
@[simp]
theorem SetLike.map_subtypeVal_uniformOn_univ {S : Type*} [SetLike S α] (s : S) :
    (uniformOn (univ : Set s)).map ((↑) : s → α) = uniformOn (s : Set α) :=
  Set.map_subtypeVal_uniformOn_univ (s : Set α)

namespace Function.Embedding

variable [MeasurableSpace β] [MeasurableSingletonClass β]

/-- An embedding transports the uniform law on a finite set to the uniform law on its image. -/
theorem map_uniformOn_finset (e : α ↪ β) (s : Finset α) :
    (uniformOn (s : Set α)).map e = uniformOn (s.map e : Finset β) := by
  simpa only [Finset.coe_map] using
    e.injective.injOn.bijOn_image.map_uniformOn

section PowersetCard

variable {γ δ : Type*}
    [MeasurableSpace (Finset γ)] [MeasurableSingletonClass (Finset γ)]
    [MeasurableSpace (Finset δ)] [MeasurableSingletonClass (Finset δ)]

/-- An embedding sends a uniform `n`-element subset of a finset `s` to a uniform `n`-element
subset of the image of `s`. For example, `Fin.valEmbedding` moves positions indexed by `Fin N`
into `ℕ`. -/
theorem map_finsetMap_uniformOn_powersetCard (f : γ ↪ δ) (s : Finset γ) (n : ℕ) :
    (uniformOn (s.powersetCard n : Set (Finset γ))).map (Finset.map f) =
      uniformOn ((s.map f).powersetCard n : Set (Finset δ)) := by
  rw [Finset.powersetCard_map]
  exact (Finset.mapEmbedding f).toEmbedding.map_uniformOn_finset _

end PowersetCard

end Function.Embedding

namespace Equiv

variable [MeasurableSpace β]

omit [MeasurableSingletonClass α] in
/-- A measurable bijection is measure preserving from the `uniformOn univ` measure on its domain
to the `uniformOn univ` measure on its codomain, for arbitrary measurable-space structures on
both types. When the carriers are infinite or empty, both measures are zero. -/
theorem measurePreserving_uniformOn_univ (e : α ≃ β) (he : Measurable e) :
    MeasurePreserving e (uniformOn (_root_.Set.univ : Set α))
      (uniformOn (_root_.Set.univ : Set β)) := by
  refine ⟨he, ?_⟩
  by_cases hα : Finite α
  · ext t ht
    rw [Measure.map_apply he ht]
    simp only [uniformOn, cond_apply .univ, _root_.Set.univ_inter, Measure.count_apply .univ,
      Measure.count_apply ht, Measure.count_apply (he ht)]
    rw [Set.encard_univ, Set.encard_univ, ENat.card_congr e,
      Set.encard_preimage_of_injective_subset_range e.injective (by simp)]
  · have hα' : Infinite α := not_finite_iff_infinite.mp hα
    have hβ : Infinite β := Infinite.of_injective e e.injective
    rw [(uniformOn_eq_zero' .univ).2 (Or.inl Set.infinite_univ),
      (uniformOn_eq_zero' .univ).2 (Or.inl Set.infinite_univ), Measure.map_zero]

/-- A bijection transports the uniform law on a type to the uniform law on its codomain. -/
theorem map_uniformOn_univ (e : α ≃ β) :
    (uniformOn (_root_.Set.univ : Set α)).map e = uniformOn (_root_.Set.univ : Set β) := by
  by_cases hα : Finite α
  · exact (e.measurePreserving_uniformOn_univ .of_discrete).map_eq
  · have hα' : Infinite α := not_finite_iff_infinite.mp hα
    have hβ : Infinite β := Infinite.of_injective e e.injective
    rw [(uniformOn_eq_zero' .univ).2 (Or.inl Set.infinite_univ),
      (uniformOn_eq_zero' .univ).2 (Or.inl Set.infinite_univ), Measure.map_zero]

end Equiv

namespace MeasureTheory.Measure

/-- The uniform measure on all of a finite type is counting measure scaled by the reciprocal of the
cardinality. -/
theorem uniformOfFinset_univ_eq_smul_count {γ : Type*} [Fintype γ] [MeasurableSpace γ] :
    uniformOfFinset (Finset.univ : Finset γ) = (Fintype.card γ : ℝ≥0∞)⁻¹ • count := by
  rw [uniformOfFinset, ← Finset.smul_sum, ← sum_fintype, ← count, Finset.card_univ]

/-- The uniform law on a finite type gives each point mass `1 / n`, `n` the number of points. -/
@[simp]
theorem uniformOfFinset_univ_real_singleton [Fintype α] (x : α) :
    (uniformOfFinset (Finset.univ : Finset α)).real {x} = (Fintype.card α : ℝ)⁻¹ := by
  rw [← Finset.uniformOn_coe_finset_eq_uniformOfFinset, Finset.coe_univ,
    TauCeti.Probability.uniformOn_univ_real_singleton]

end MeasureTheory.Measure

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] {Ω : ι → Type*} in
/-- The uniform measure on a finite dependent product is the product of the uniform measures on
its factors. Each factor can carry any measurable structure with measurable singletons. -/
theorem uniformOn_univ_pi [∀ i, Finite (Ω i)] [∀ i, MeasurableSpace (Ω i)]
    [∀ i, MeasurableSingletonClass (Ω i)] :
    uniformOn (Set.univ : Set (∀ i, Ω i)) =
      Measure.pi (fun i ↦ uniformOn (Set.univ : Set (Ω i))) := by
  classical
  let (i : ι) : Fintype (Ω i) := Fintype.ofFinite _
  apply Measure.ext_of_singleton
  intro x
  have (i : ι) : Nonempty (Ω i) := ⟨x i⟩
  simp only [Measure.pi_singleton, uniformOn_univ, Measure.count_singleton, Fintype.card_pi,
    Nat.cast_prod, one_div]
  exact ENNReal.prod_inv_distrib fun _ _ _ _ _ ↦ Or.inr (ENNReal.natCast_ne_top _)

/-- The uniform law on a product of two types is the product of the uniform laws on the
factors, for any measurable structures on the factors. If a factor is infinite, both sides are
the zero measure. -/
theorem uniformOn_univ_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] :
    uniformOn (Set.univ : Set (α × β)) =
      (uniformOn (Set.univ : Set α)).prod (uniformOn (Set.univ : Set β)) := by
  rcases isEmpty_or_nonempty α with hα | hα
  · exact Subsingleton.elim _ _
  rcases isEmpty_or_nonempty β with hβ | hβ
  · exact Subsingleton.elim _ _
  -- If a factor is infinite, then `α × β` is infinite and both sides are `0`.
  rcases finite_or_infinite α with hαf | hαf; swap
  · have h : uniformOn (Set.univ : Set α) = 0 := by simp [Set.infinite_univ]
    simp [h, Set.infinite_univ]
  rcases finite_or_infinite β with hβf | hβf; swap
  · have h : uniformOn (Set.univ : Set β) = 0 := by simp [Set.infinite_univ]
    simp [h, Set.infinite_univ]
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype β := Fintype.ofFinite β
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [uniformOn_univ, uniformOn_univ, uniformOn_univ, Measure.count_apply (hs.prod ht),
    Measure.count_apply hs, Measure.count_apply ht, Set.encard_prod, ENat.toENNReal_mul,
    Fintype.card_prod, Nat.cast_mul]
  exact ENNReal.mul_div_mul_comm (Or.inr (ENNReal.natCast_ne_top _))
    (Or.inl (ENNReal.natCast_ne_top _))

end TauCeti.Probability

namespace Set

variable [MeasurableSpace β] [MeasurableSingletonClass β]

/-- The uniform law on a rectangle is the product of the uniform laws on its sides. If a side is
empty or infinite, both measures are zero. -/
theorem uniformOn_prod (s : Set α) (t : Set β) :
    uniformOn (s ×ˢ t) = (uniformOn s).prod (uniformOn t) := by
  -- Transport the uniform law on the product of the types `s` and `t` along the inclusions.
  have hs : BijOn (Subtype.val : s → α) univ s :=
    ⟨fun x _ ↦ x.property, Subtype.val_injective.injOn, by simp [SurjOn]⟩
  have ht : BijOn (Subtype.val : t → β) univ t :=
    ⟨fun x _ ↦ x.property, Subtype.val_injective.injOn, by simp [SurjOn]⟩
  have hprod : BijOn (Prod.map (Subtype.val : s → α) (Subtype.val : t → β)) univ (s ×ˢ t) := by
    rw [← univ_prod_univ]
    exact hs.prodMap ht
  rw [← hs.map_uniformOn, ← ht.map_uniformOn,
    Measure.map_prod_map _ _ measurable_subtypeVal measurable_subtypeVal,
    ← TauCeti.Probability.uniformOn_univ_prod, hprod.map_uniformOn]

end Set

namespace TauCeti.Probability

/-- If every element of a group maps a set onto itself, the uniform law on the set is invariant
under the group. -/
@[to_additive /-- If every element of an additive group maps a set onto itself, the uniform law
on the set is invariant under the group. -/]
theorem smulInvariantMeasure_uniformOn {G : Type*} [Group G] [MulAction G α] {s : Set α}
    (hs : ∀ (g : G) (x : α), g • x ∈ s ↔ x ∈ s) : SMulInvariantMeasure G α (uniformOn s) := by
  refine ⟨fun g t ht ↦ ?_⟩
  have hbij : Set.BijOn (g • ·) s s :=
    ⟨fun x hx ↦ (hs g x).2 hx, (MulAction.injective g).injOn,
      fun y hy ↦ ⟨g⁻¹ • y, (hs g _).1 (by simpa using hy), smul_inv_smul g y⟩⟩
  rw [← Measure.map_apply_of_aemeasurable (s.aemeasurable_uniformOn _) ht, hbij.map_uniformOn]

/-- The uniform measure on a group is left-invariant. On a nonempty finite group it is therefore
the left-invariant probability measure. -/
@[to_additive /-- The uniform measure on an additive group is left-invariant. On a nonempty finite
additive group it is therefore the left-invariant probability measure. -/]
instance isMulLeftInvariant_uniformOn_univ {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableSingletonClass G] [MeasurableMul G] :
    (uniformOn (Set.univ : Set G)).IsMulLeftInvariant :=
  have := smulInvariantMeasure_uniformOn (G := G) (s := Set.univ) fun _ _ ↦ by simp
  (forall_measure_preimage_mul_iff _).1 fun g _ hA ↦ by
    simpa only [smul_eq_mul] using this.measure_preimage_smul g hA

/-- The uniform measure on a finite group, written with `Measure.uniformOfFinset`, is
left-invariant. -/
@[to_additive /-- The uniform measure on a finite additive group, written with
`Measure.uniformOfFinset`, is left-invariant. -/]
instance isMulLeftInvariant_uniformOfFinset_univ {G : Type*} [Group G] [Fintype G]
    [MeasurableSpace G] [MeasurableMul G] :
    (Measure.uniformOfFinset (Finset.univ : Finset G)).IsMulLeftInvariant := by
  refine (forall_measure_preimage_mul_iff _).1 fun g A hA ↦ ?_
  simp only [Measure.uniformOfFinset, sum_apply, smul_apply,
    Measure.dirac_apply' _ hA, Measure.dirac_apply' _ (hA.preimage (measurable_const_mul g))]
  -- Left multiplication by `g` permutes the atoms of the uniform law.
  refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun x ↦ ?_
  rw [Equiv.coe_mulLeft, ← Set.indicator_comp_right, Pi.one_comp]

/-- The uniform measure on a finite group, written with `Measure.uniformOfFinset`, is
right-invariant. -/
@[to_additive /-- The uniform measure on a finite additive group, written with
`Measure.uniformOfFinset`, is right-invariant. -/]
instance isMulRightInvariant_uniformOfFinset_univ {G : Type*} [Group G] [Fintype G]
    [MeasurableSpace G] [MeasurableMul G] :
    (Measure.uniformOfFinset (Finset.univ : Finset G)).IsMulRightInvariant := by
  -- The uniform law is a multiple of counting measure, which is right-invariant.
  rw [Measure.uniformOfFinset_univ_eq_smul_count]
  infer_instance

/-- The uniform measure on all of a nonempty finite type is a probability measure. -/
instance isProbabilityMeasure_uniformOfFinset_univ {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset α)) := by
  constructor
  simp [Measure.uniformOfFinset, _root_.sum_apply, Finset.sum_const, nsmul_eq_mul,
    ENNReal.mul_inv_cancel, Fintype.card_ne_zero]

/-- Two independent uniform samples from `Fin 2` differ with probability `1 / 2`. -/
@[simp]
theorem uniformOfFinset_univ_fin_two_prod_offDiagonal :
    ((Measure.uniformOfFinset (Finset.univ : Finset (Fin 2))).prod
      (Measure.uniformOfFinset (Finset.univ : Finset (Fin 2)))) {q | q.1 ≠ q.2} = (2 : ℝ≥0∞)⁻¹ := by
  -- Sum the masses `2⁻¹ * 2⁻¹` of the two off-diagonal points `(0, 1)` and `(1, 0)`.
  rw [← Finset.coe_filter_univ, ← sum_measure_singleton]
  simp [← singleton_prod_singleton, Measure.prod_prod, Finset.sum_filter, Fintype.sum_prod_type,
    ← mul_add, ENNReal.inv_two_add_inv_two]

end TauCeti.Probability

namespace Finset

variable [MeasurableSpace β]

open Classical in
/-- The real mass of a set of labels under finite uniform sampling is the proportion of inputs
with labels in that set. Repeated labels are counted with their multiplicities. -/
theorem measureReal_map_uniformOn_finset_apply (s : Finset α) (f : α → β)
    {t : Set β} (ht : MeasurableSet t) :
    ((uniformOn (s : Set α)).map f).real t =
      ((s.filter fun i ↦ f i ∈ t).card : ℝ) / s.card := by
  rw [← integral_indicator_one ht,
    integral_map (Set.aemeasurable_uniformOn (s : Set α) f) (by fun_prop),
    integral_uniformOn_finset]
  simp [Set.indicator, sum_boole, div_eq_mul_inv, mul_comm]

open Classical in
/-- The cdf of a finitely labeled uniform sample counts inputs with label at most the argument. -/
theorem cdf_map_uniformOn_finset (s : Finset α) (hs : s.Nonempty) (f : α → ℝ) (x : ℝ) :
    cdf ((uniformOn (s : Set α)).map f) x =
      ((s.filter fun i ↦ f i ≤ x).card : ℝ) / s.card := by
  let _ := isProbabilityMeasure_uniformOn s.finite_toSet hs
  rw [cdf_eq_real, measureReal_map_uniformOn_finset_apply s f measurableSet_Iic]
  simp only [Set.mem_Iic]

open Classical in
/-- A labeled finite uniform sample lies in the finite image of its sampling set almost surely.
The labeling function need not be globally measurable. -/
theorem ae_mem_image_map_uniformOn_finset [MeasurableSingletonClass β] (s : Finset α) (f : α → β) :
    ∀ᵐ x ∂(uniformOn (s : Set α)).map f, x ∈ s.image f := by
  apply (ae_map_iff (Set.aemeasurable_uniformOn (s : Set α) f) (s.image f).measurableSet).2
  rw [s.uniformOn_coe_finset_eq_uniformOfFinset, Measure.uniformOfFinset,
    ae_finsetSum_measure_iff]
  intro i hi
  apply Measure.ae_smul_measure
  simpa using s.mem_image_of_mem f hi

end Finset

namespace Set

/-- Every observable of a labelled uniform law is integrable, including on infinite sampling
sets, where the law is zero. No global measurability assumptions are needed. -/
@[simp]
theorem integrable_map_uniformOn [MeasurableSpace β] [MeasurableSingletonClass β]
    [SeminormedAddGroup E] (s : Set α) (f : α → β) (g : β → E) :
    Integrable g ((uniformOn s).map f) := by
  classical
  by_cases hs : s.Finite
  · have h : IntegrableOn g (hs.toFinset.image f : Set β) ((uniformOn s).map f) := by
      rw [← (hs.toFinset.image f : Set β).biUnion_of_singleton]
      simp only [Finset.mem_coe, integrableOn_finset_iUnion]
      exact fun _ _ ↦ integrableOn_singleton
    have hmem := hs.toFinset.ae_mem_image_map_uniformOn_finset f
    rw [hs.coe_toFinset] at hmem
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hmem] at h
  · simp [(uniformOn_eq_zero).2 (Or.inl hs)]

end Set

namespace Finset

variable [MeasurableSpace β]

/-- The expectation of an observable of a finite uniform sample is its average over inputs.
Repeated labels retain their multiplicities. -/
theorem integral_map_uniformOn_finset [MeasurableSingletonClass β]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (s : Finset α) (f : α → β) (g : β → E) :
    ∫ x, g x ∂(uniformOn (s : Set α)).map f =
      (s.card : ℝ)⁻¹ • ∑ i ∈ s, g (f i) := by
  rw [integral_map (Set.aemeasurable_uniformOn (s : Set α) f)
    (Set.integrable_map_uniformOn (s : Set α) f g).aestronglyMeasurable,
    integral_uniformOn_finset]

open Classical in
/-- Every label attained by a finite uniform sample has nonzero mass. -/
theorem map_uniformOn_finset_singleton_ne_zero (s : Finset α) (f : α → β)
    {x : β} (hx : x ∈ s.image f) : (uniformOn (s : Set α)).map f {x} ≠ 0 := by
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
  apply ne_of_gt
  calc
    0 < uniformOn (s : Set α) {i} := by simp [hi]
    _ ≤ uniformOn (s : Set α) (f ⁻¹' {f i}) := measure_mono (by simp)
    _ ≤ (uniformOn (s : Set α)).map f {f i} :=
      Measure.le_map_apply (Set.aemeasurable_uniformOn (s : Set α) f) _

end Finset

namespace TauCeti.Probability

/-- The cdf after assigning real labels to a uniform sample from a nonempty finite type is the
proportion of labels no larger than the cutoff. Equal labels are counted with their full
multiplicity. -/
theorem cdf_map_uniformOn_univ [Fintype α] [Nonempty α] (label : α → ℝ) (x : ℝ) :
    cdf ((uniformOn (Set.univ : Set α)).map label) x =
      ((Finset.univ.filter fun i ↦ label i ≤ x).card : ℝ) / Fintype.card α := by
  simpa using Finset.univ.cdf_map_uniformOn_finset Finset.univ_nonempty label x

end TauCeti.Probability

namespace ProbabilityTheory.HasLaw

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The expectation of any observable of a native finite uniform sample is its average over
the sampling set, without a global measurability assumption on the observable. -/
theorem integral_comp_uniformOn_finset {s : Finset α} {X : Ω → α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hX : HasLaw X (uniformOn (s : Set α)) P) (g : α → E) :
    ∫ ω, g (X ω) ∂P = (s.card : ℝ)⁻¹ • ∑ i ∈ s, g i :=
  (hX.integral_comp (Set.integrable_uniformOn (s : Set α) g).aestronglyMeasurable).trans
    (s.integral_uniformOn_finset g)

/-- Assigning arbitrary labels to a native uniform random variable gives the mapped uniform
law, without requiring the labels to be globally measurable. -/
theorem fun_comp_uniformOn {s : Set α} [MeasurableSpace β] {X : Ω → α}
    (hX : HasLaw X (uniformOn s) P) (f : α → β) :
    HasLaw (fun ω ↦ f (X ω)) ((uniformOn s).map f) P :=
  (hasLaw_map (s.aemeasurable_uniformOn f)).fun_comp hX

/-- The expectation of any observable of a finitely labelled uniform random variable is its
average over the sampling inputs, without global measurability assumptions. -/
theorem integral_comp_map_uniformOn_finset {s : Finset α} [MeasurableSpace β]
    [MeasurableSingletonClass β] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {X : Ω → β} {f : α → β}
    (hX : HasLaw X ((uniformOn (s : Set α)).map f) P) (g : β → E) :
    ∫ ω, g (X ω) ∂P = (s.card : ℝ)⁻¹ • ∑ i ∈ s, g (f i) :=
  (hX.integral_comp (Set.integrable_map_uniformOn (s : Set α) f g).aestronglyMeasurable).trans
    (s.integral_map_uniformOn_finset f g)

end ProbabilityTheory.HasLaw
