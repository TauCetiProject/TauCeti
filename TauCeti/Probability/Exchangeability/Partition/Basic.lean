/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import TauCeti.Algebra.GroupAction.FiniteSupportPerm
public import TauCeti.MeasureTheory.Constructions.Setoid
public import TauCeti.Order.Setoid.Partition.Sizes

/-!
# Exchangeable measures on partitions

A measure on the partitions of a set `α` of labels, that is on `Setoid α`, is *exchangeable*
(`MeasureTheory.Measure.PartitionExchangeable`) when it is invariant under relabelling by every
permutation of `α` moving finitely many labels. The law of an exchangeable random partition of `ℕ`
is the case of a probability measure on `Setoid ℕ`.

Exchangeability implies that any two injections of a finite type into the labels see the same
restricted law (`MeasureTheory.Measure.PartitionExchangeable.map_comap_eq`). For a finite measure
on the partitions of `ℕ` this can be reversed, and it is enough to look at the cylinders
`comap Fin.val ⁻¹' {p}`, the events that the restriction to the first `n` labels is `p`. Such a
measure is exchangeable exactly when

* every injection `Fin n → ℕ` gives the same restricted law as the inclusion of the first `n`
  labels (`MeasureTheory.Measure.partitionExchangeable_iff_forall_map_comap_eq`);
* the mass of each cylinder is unchanged by permuting its `n` labels
  (`MeasureTheory.Measure.partitionExchangeable_iff_forall_comap_perm`);
* the mass of the cylinder of `p` depends only on the block sizes of `p`
  (`MeasureTheory.Measure.partitionExchangeable_iff_forall_sizes_eq`).

The last form is what makes the exchangeable partition probability function of an exchangeable
law well defined.

## References

* J. Bertoin, *Random Fragmentation and Coagulation Processes*, Cambridge University Press,
  2006, Section 2.3.
-/

public section

open Setoid

namespace MeasureTheory.Measure

variable {α : Type*} {μ : Measure (Setoid α)}

/-- A measure on the partitions of `α` is *exchangeable* when it is invariant under pullback of
partitions by the permutations of `α` that move finitely many labels. -/
def PartitionExchangeable (μ : Measure (Setoid α)) : Prop :=
  ∀ σ : Equiv.Perm α, (MulAction.fixedBy α σ)ᶜ.Finite → μ.map (Setoid.comap σ) = μ

/-- Unfolding exchangeability of a measure on partitions. -/
theorem partitionExchangeable_iff :
    μ.PartitionExchangeable ↔
      ∀ σ : Equiv.Perm α, (MulAction.fixedBy α σ)ᶜ.Finite → μ.map (Setoid.comap σ) = μ :=
  Iff.rfl

/-- Restricting a measure on partitions along `f` and then along `g` is restricting it along
`f ∘ g`. -/
private theorem map_comap_map_comap {β γ : Type*} (μ : Measure (Setoid α)) (f : β → α)
    (g : γ → β) : (μ.map (Setoid.comap f)).map (Setoid.comap g) = μ.map (Setoid.comap (f ∘ g)) := by
  rw [Measure.map_map (measurable_comap g) (measurable_comap f)]
  exact congrArg μ.map (funext fun _ => (Setoid.comap_comp ..).symm)

/-- **Finite restrictions of an exchangeable measure.** Any two injections of a finite type into the
labels give the same restricted measure. -/
theorem PartitionExchangeable.map_comap_eq (hμ : μ.PartitionExchangeable) {ι : Type*} [Finite ι]
    {f g : ι → α} (hf : Function.Injective f) (hg : Function.Injective g) :
    μ.map (Setoid.comap f) = μ.map (Setoid.comap g) := by
  obtain ⟨σ, hσ, h⟩ := Equiv.Perm.exists_finite_compl_fixedBy_apply_eq ⟨g, hg⟩ ⟨f, hf⟩
  have hfg : f = σ ∘ g := (funext h).symm
  rw [hfg, ← map_comap_map_comap, hμ σ hσ]

/-- The mass of a cylinder is the mass of a point under the restricted measure. -/
private theorem map_comap_val_singleton (μ : Measure (Setoid ℕ)) {n : ℕ} (p : Setoid (Fin n)) :
    μ.map (Setoid.comap Fin.val) {p} = μ (Setoid.comap Fin.val ⁻¹' {p}) :=
  Measure.map_apply (measurable_comap _) (measurableSet_singleton p)

variable {μ : Measure (Setoid ℕ)}

/-- **Exchangeability tested on injections.** A finite measure on the partitions of `ℕ` is
exchangeable exactly when every injection of `Fin n` into `ℕ` gives the same restricted measure as
the inclusion of the first `n` labels. -/
theorem partitionExchangeable_iff_forall_map_comap_eq [IsFiniteMeasure μ] :
    μ.PartitionExchangeable ↔
      ∀ (n : ℕ) (f : Fin n → ℕ), Function.Injective f →
        μ.map (Setoid.comap f) = μ.map (Setoid.comap Fin.val) := by
  refine ⟨fun hμ n f hf => hμ.map_comap_eq hf Fin.val_injective, fun h σ _ => ?_⟩
  refine (measure_ext_of_finCylinders fun s hs => ?_).symm
  obtain ⟨n, p, rfl⟩ := mem_finCylinders.1 hs
  rw [← map_comap_val_singleton, ← map_comap_val_singleton, map_comap_map_comap,
    h n _ (σ.injective.comp Fin.val_injective)]

/-- An exchangeable finite measure on the partitions of `ℕ` is invariant under pullback along every
injection of the labels, not only under finitely supported permutations. -/
theorem PartitionExchangeable.map_comap_of_injective [IsFiniteMeasure μ]
    (hμ : μ.PartitionExchangeable) {f : ℕ → ℕ} (hf : Function.Injective f) :
    μ.map (Setoid.comap f) = μ := by
  refine (measure_ext_of_finCylinders fun s hs => ?_).symm
  obtain ⟨n, p, rfl⟩ := mem_finCylinders.1 hs
  rw [← map_comap_val_singleton, ← map_comap_val_singleton, map_comap_map_comap,
    hμ.map_comap_eq (hf.comp Fin.val_injective) Fin.val_injective]

/-- Relabelling a cylinder of an exchangeable measure does not change its mass. -/
theorem PartitionExchangeable.measure_preimage_comap_perm (hμ : μ.PartitionExchangeable) {n : ℕ}
    (p : Setoid (Fin n)) (σ : Equiv.Perm (Fin n)) :
    μ (Setoid.comap Fin.val ⁻¹' {Setoid.comap σ p}) = μ (Setoid.comap Fin.val ⁻¹' {p}) := by
  have hpre : (Setoid.comap σ : Setoid (Fin n) → _) ⁻¹' {Setoid.comap σ p} = {p} :=
    Set.ext fun _ => (Setoid.comap_injective _ σ.surjective).eq_iff
  rw [← map_comap_val_singleton, ← map_comap_val_singleton, ← hpre,
    ← Measure.map_apply (measurable_comap _) (measurableSet_singleton _), map_comap_map_comap,
    hμ.map_comap_eq (Fin.val_injective.comp σ.injective) Fin.val_injective]

/-- **Exchangeability tested on finite restrictions.** A finite measure on the partitions of `ℕ`
is exchangeable exactly when, for every `n`, the mass of the cylinder of a partition of the first
`n` labels does not change when these labels are permuted. -/
theorem partitionExchangeable_iff_forall_comap_perm [IsFiniteMeasure μ] :
    μ.PartitionExchangeable ↔ ∀ (n : ℕ) (p : Setoid (Fin n)) (σ : Equiv.Perm (Fin n)),
      μ (Setoid.comap Fin.val ⁻¹' {Setoid.comap σ p}) = μ (Setoid.comap Fin.val ⁻¹' {p}) := by
  refine ⟨fun hμ _ => hμ.measure_preimage_comap_perm, fun h => ?_⟩
  -- The restriction to an initial segment is invariant under all permutations of the segment.
  have hperm (N : ℕ) (σ : Equiv.Perm (Fin N)) :
      (μ.map (Setoid.comap Fin.val)).map (Setoid.comap σ) = μ.map (Setoid.comap Fin.val) := by
    refine Measure.ext_iff_singleton.2 fun p => ?_
    have hpre : (Setoid.comap σ : Setoid (Fin N) → _) ⁻¹' {p} =
        {Setoid.comap (σ⁻¹ : Equiv.Perm (Fin N)) p} := by
      ext q
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor <;> rintro rfl <;> ext a b <;> simp [comap_rel]
    rw [Measure.map_apply (measurable_comap _) (measurableSet_singleton _), hpre,
      map_comap_val_singleton, map_comap_val_singleton, h]
  rw [partitionExchangeable_iff_forall_map_comap_eq]
  intro n f hf
  -- An injection of `Fin n` lands in some segment `Fin N`, where a permutation straightens it.
  obtain ⟨N, hnN, hN⟩ : ∃ N, n ≤ N ∧ ∀ i, f i < N :=
    ⟨max n (Finset.univ.sup f + 1), le_max_left _ _, fun i =>
      lt_max_of_lt_right (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i)))⟩
  obtain ⟨σ, -, hσ⟩ := Equiv.Perm.exists_finite_compl_fixedBy_apply_eq (Fin.castLEEmb hnN)
    ⟨fun i => (⟨f i, hN i⟩ : Fin N), fun i j hij => hf (Fin.ext_iff.1 hij)⟩
  have hfσ : f = (Fin.val ∘ σ) ∘ Fin.castLE hnN :=
    funext fun i => (congrArg Fin.val (hσ i)).symm
  rw [hfσ, ← map_comap_map_comap, ← map_comap_map_comap, hperm, map_comap_map_comap]
  rfl

/-- The mass that an exchangeable measure gives to the cylinder of a partition of an initial
segment depends only on the block sizes of the partition. -/
theorem PartitionExchangeable.measure_preimage_eq_of_sizes_eq (hμ : μ.PartitionExchangeable)
    {m n : ℕ} {p : Setoid (Fin m)} {q : Setoid (Fin n)} (h : p.sizes = q.sizes) :
    μ (Setoid.comap Fin.val ⁻¹' {p}) = μ (Setoid.comap Fin.val ⁻¹' {q}) := by
  obtain rfl : m = n := by
    simpa only [sum_sizes, Nat.card_fin] using congrArg Multiset.sum h
  obtain ⟨σ, rfl⟩ := (sizes_eq_iff p q).1 h
  exact (hμ.measure_preimage_comap_perm p σ).symm

/-- **Exchangeability tested on block sizes.** A finite measure on the partitions of `ℕ` is
exchangeable exactly when the mass of the cylinder of a partition of the first `n` labels depends
only on its multiset of block sizes. -/
theorem partitionExchangeable_iff_forall_sizes_eq [IsFiniteMeasure μ] :
    μ.PartitionExchangeable ↔ ∀ (n : ℕ) (p q : Setoid (Fin n)), p.sizes = q.sizes →
      μ (Setoid.comap Fin.val ⁻¹' {p}) = μ (Setoid.comap Fin.val ⁻¹' {q}) :=
  ⟨fun hμ _ _ _ => hμ.measure_preimage_eq_of_sizes_eq, fun h =>
    partitionExchangeable_iff_forall_comap_perm.2 fun n p σ => h n _ _ (sizes_comap_perm p σ)⟩

end MeasureTheory.Measure
