/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Constructions.Setoid.Exchangeable
public import TauCeti.ModelTheory.RelationalConfiguration.Setoid
public import TauCeti.Probability.Exchangeability.RelationalLaw.Basic

/-!
# Exchangeable partition laws as exchangeable relational laws

An equivalence relation is coded by a relational configuration of a language with one binary symbol
(`Setoid.toRelationalConfiguration`). Under this coding, an exchangeable probability law on
partitions of `ℕ` becomes an exchangeable relational law in both of its presentations:

* the coded restrictions to the initial segments are consistent finite marginals
  (`MeasureTheory.Measure.IsPartitionExchangeable.toRelationalLaw`);
* the coded law is an invariant law on configurations over `ℕ`
  (`MeasureTheory.Measure.IsPartitionExchangeable.toInfiniteRelationalLaw`).

The general correspondence `TauCeti.Probability.exchangeableRelationalLawEquivInfinite` takes the
first to the second (`exchangeableRelationalLawEquivInfinite_toRelationalLaw`). Thus the two ways to
build an exchangeable law from symmetric consistent weights `a n p` on the partitions of the initial
segments agree: extending the coded finite laws by Kolmogorov's theorem for relational
configurations gives the coded law of `Setoid.extensionMeasure`
(`Setoid.exchangeableRelationalLawEquivInfinite_law_eq_map_extensionMeasure`). Such a law is
concentrated on the codes of equivalence relations, by
`Setoid.ae_equivalence_codeRel_map_toRelationalConfiguration`.

## References

* J. Bertoin, *Random Fragmentation and Coagulation Processes*, Cambridge University Press,
  2006, Section 2.3.
* O. Kallenberg, *Probabilistic Symmetries and Invariance Principles*, Springer, 2005, Chapter 7.
-/

public section

noncomputable section

open MeasureTheory TauCeti.RelationalConfiguration TauCeti.Probability

open _root_.FirstOrder (Language)
open scoped ENNReal

namespace MeasureTheory.Measure.IsPartitionExchangeable

variable {μ : Measure (Setoid ℕ)} [IsProbabilityMeasure μ]

/-- The **exchangeable relational law of an exchangeable partition law**: its restrictions to the
initial segments, coded as configurations with one binary symbol. -/
def toRelationalLaw (hμ : μ.IsPartitionExchangeable) :
    ExchangeableRelationalLaw Language.order where
  law n := (μ.map (Setoid.comap (Fin.val : Fin n → ℕ))).map Setoid.toRelationalConfiguration
  prob _ := inferInstance
  consistent f := by
    rw [Setoid.map_restrict_map_toRelationalConfiguration,
      isPartitionExchangeable_iff_forall_map_comap_val.1 hμ f]

/-- The level-`n` marginal of the relational law is the coded restriction to the first `n`
labels. -/
@[simp]
theorem toRelationalLaw_law (hμ : μ.IsPartitionExchangeable) (n : ℕ) :
    hμ.toRelationalLaw.law n =
      (μ.map (Setoid.comap (Fin.val : Fin n → ℕ))).map Setoid.toRelationalConfiguration := (rfl)

/-- The **invariant relational law on `ℕ` of an exchangeable partition law**: the law itself, coded
as a configuration with one binary symbol. -/
def toInfiniteRelationalLaw (hμ : μ.IsPartitionExchangeable) :
    InfiniteExchangeableRelationalLaw Language.order where
  law := μ.map Setoid.toRelationalConfiguration
  prob := inferInstance
  exchangeable σ := by
    rw [Setoid.map_restrict_map_toRelationalConfiguration,
      isPartitionExchangeable_iff_forall_perm.1 hμ σ]

/-- The law on configurations over `ℕ` is the coded partition law. -/
@[simp]
theorem toInfiniteRelationalLaw_law (hμ : μ.IsPartitionExchangeable) :
    hμ.toInfiniteRelationalLaw.law = μ.map Setoid.toRelationalConfiguration := (rfl)

/-- **The two relational presentations of an exchangeable partition law agree**: extending the coded
restrictions to the initial segments gives the coded law. -/
theorem exchangeableRelationalLawEquivInfinite_toRelationalLaw (hμ : μ.IsPartitionExchangeable) :
    exchangeableRelationalLawEquivInfinite Language.order hμ.toRelationalLaw =
      hμ.toInfiniteRelationalLaw := by
  rw [← Equiv.eq_symm_apply]
  refine ExchangeableRelationalLaw.ext fun n => ?_
  rw [exchangeableRelationalLawEquivInfinite_symm_law, toRelationalLaw_law,
    toInfiniteRelationalLaw_law, Setoid.map_restrict_map_toRelationalConfiguration]

end MeasureTheory.Measure.IsPartitionExchangeable

namespace Setoid

/-- **Kolmogorov's extension and the extension of partition weights agree.** Let `a` be consistent
weights on the partitions of the initial segments, and let `R` be an exchangeable relational law
whose level-`n` marginal gives the code of each partition `p` of `Fin n` the mass `a n p`. Then the
law on configurations over `ℕ` extending `R` is the coded law of the measure on partitions of `ℕ`
extending `a`. -/
theorem exchangeableRelationalLawEquivInfinite_law_eq_map_extensionMeasure
    {a : ∀ n, Setoid (Fin n) → ℝ≥0∞} (ha : IsConsistent a)
    (R : ExchangeableRelationalLaw Language.order)
    (hR : ∀ n (p : Setoid (Fin n)), R.law n {p.toRelationalConfiguration} = a n p) :
    (exchangeableRelationalLawEquivInfinite Language.order R).law =
      (extensionMeasure a ha).map toRelationalConfiguration := by
  -- There is only one configuration on `Fin 0`, so the total weight is one.
  have h0 : a 0 ⊤ = 1 := by
    have huniv : {(⊤ : Setoid (Fin 0)).toRelationalConfiguration} = Set.univ :=
      Set.eq_univ_of_forall fun c => by
        rw [Set.mem_singleton_iff, ← ofRel_codeRel c, toRelationalConfiguration_def, ofRel_inj]
        exact Subsingleton.elim _ _
    rw [← hR, huniv, measure_univ]
  have := isProbabilityMeasure_extensionMeasure ha h0
  -- The marginals of `R` are invariant under permutations, so the weights are symmetric.
  have hsymm (n : ℕ) (p : Setoid (Fin n)) (σ : Equiv.Perm (Fin n)) : a n (comap σ p) = a n p := by
    have hσ : Function.Injective (restrict (L := Language.order) σ) :=
      Function.LeftInverse.injective (g := restrict ⇑σ⁻¹) fun c => by
        rw [← restrict_comp, ← Equiv.Perm.coe_mul, mul_inv_cancel, Equiv.Perm.coe_one, restrict_id]
    have hmeas : MeasurableSet {(comap σ p).toRelationalConfiguration} := by
      rw [← Set.image_singleton]
      exact measurableEmbedding_toRelationalConfiguration.measurableSet_image.2
        (measurableSet_singleton _)
    have h := congrArg (· {(comap σ p).toRelationalConfiguration}) (R.consistent σ.toEmbedding)
    rw [Measure.map_apply (measurable_restrict _) hmeas, hR, toRelationalConfiguration_comap,
      ← Set.image_singleton, Equiv.coe_toEmbedding, hσ.preimage_image, hR] at h
    exact h.symm
  have hμ := (isPartitionExchangeable_extensionMeasure_iff ha (by simp [h0])).2 hsymm
  -- A marginal of `R` and that of the coded extension agree on codes, which carry the latter.
  have hlaw : R = hμ.toRelationalLaw := by
    refine ExchangeableRelationalLaw.ext fun n => ?_
    have hcode : (R.law n).comap toRelationalConfiguration =
        (extensionMeasure a ha).map (comap Fin.val) := by
      refine Measure.ext_of_singleton fun p => ?_
      rw [measurableEmbedding_toRelationalConfiguration.comap_apply, Set.image_singleton, hR,
        map_comap_val_singleton, extensionMeasure_preimage_comap_val_singleton]
    refine (Measure.eq_of_le_of_isProbabilityMeasure ?_).symm
    rw [Measure.IsPartitionExchangeable.toRelationalLaw_law, ← hcode,
      measurableEmbedding_toRelationalConfiguration.map_comap]
    exact Measure.restrict_le_self
  rw [hlaw, hμ.exchangeableRelationalLawEquivInfinite_toRelationalLaw,
    hμ.toInfiniteRelationalLaw_law]

end Setoid
