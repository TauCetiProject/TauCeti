/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import TauCeti.Algebra.GroupAction.FiniteSupportPerm
public import TauCeti.MeasureTheory.Constructions.Setoid.Extension
public import TauCeti.Order.Setoid.Partition.Sizes
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import TauCeti.Data.Fin.ValComp

/-!
# Exchangeable measures on partitions

A measure on the equivalence relations on `α` is *exchangeable*
(`MeasureTheory.Measure.IsPartitionExchangeable`) when it is invariant under relabelling by every
permutation of `α` that moves only finitely many labels. A random partition whose law is
exchangeable treats its labels alike: the restrictions of an exchangeable measure along two
injections of the same finite label set agree (`IsPartitionExchangeable.map_comap_eq_map_comap`).
A mixture `κ ∘ₘ ν` of exchangeable measures is exchangeable (`isPartitionExchangeable_comp`).

For a finite measure on partitions of `ℕ` exchangeability is a property of the restrictions to the
initial segments, and each of the following is equivalent to it.

* The mass of the cylinder of a partition `p` of `Fin n` does not change when the labels of `p` are
  permuted (`isPartitionExchangeable_iff_measure_preimage_comap_val_singleton`).
* The mass of the cylinder of `p` depends only on the block sizes of `p`
  (`isPartitionExchangeable_iff_forall_measure_preimage_eq_of_sizes_eq`).
* Restricting the partition of `Fin n` along any injection `Fin k ↪ Fin n` gives the same measure
  as restricting to the first `k` labels (`isPartitionExchangeable_iff_forall_map_comap_val`).
* The measure is invariant under every permutation of `ℕ`, finitely supported or not
  (`isPartitionExchangeable_iff_forall_perm`). It is then invariant under restriction along every
  injection `ℕ → ℕ` (`IsPartitionExchangeable.map_comap_eq_self`).

So the measure with prescribed consistent cylinder masses `Setoid.extensionMeasure` is exchangeable
exactly when the prescribed masses are symmetric
(`Setoid.isPartitionExchangeable_extensionMeasure_iff`).

## References

* J. Bertoin, *Random Fragmentation and Coagulation Processes*, Cambridge University Press,
  2006, Section 2.3.
* J. Pitman, *Combinatorial Stochastic Processes*, Lecture Notes in Mathematics 1875, Springer,
  2006, Section 2.2.
-/

public section

open MeasureTheory ProbabilityTheory

namespace MeasureTheory.Measure

variable {α β ι : Type*}

/-- A measure on the equivalence relations on `α` is **exchangeable** when it is invariant under
pullback along every permutation of `α` that moves only finitely many labels. -/
def IsPartitionExchangeable (μ : Measure (Setoid α)) : Prop :=
  ∀ σ : Equiv.Perm α, (MulAction.fixedBy α σ)ᶜ.Finite → μ.map (Setoid.comap σ) = μ

variable {μ : Measure (Setoid α)}

/-- Unfolding exchangeability of a measure on equivalence relations. -/
theorem isPartitionExchangeable_iff :
    μ.IsPartitionExchangeable ↔
      ∀ σ : Equiv.Perm α, (MulAction.fixedBy α σ)ᶜ.Finite → μ.map (Setoid.comap σ) = μ :=
  Iff.rfl

/-- **A mixture of exchangeable measures is exchangeable**: if a kernel `κ` takes exchangeable
values `ν`-almost everywhere, then `κ ∘ₘ ν` is exchangeable. -/
theorem isPartitionExchangeable_comp {S : Type*} [MeasurableSpace S]
    {κ : Kernel S (Setoid α)} {ν : Measure S} (h : ∀ᵐ s ∂ν, (κ s).IsPartitionExchangeable) :
    (κ ∘ₘ ν).IsPartitionExchangeable := by
  refine isPartitionExchangeable_iff.2 fun σ hσ => ?_
  rw [Measure.map_comp _ _ (Setoid.measurable_comap σ)]
  refine Measure.comp_congr (h.mono fun s hs => ?_)
  rw [Kernel.map_apply _ (Setoid.measurable_comap σ), hs σ hσ]

/-- **The restrictions of an exchangeable measure along two injections of a finite label set
agree.** -/
theorem IsPartitionExchangeable.map_comap_eq_map_comap [Finite ι] (hμ : μ.IsPartitionExchangeable)
    {f g : ι → α} (hf : Function.Injective f) (hg : Function.Injective g) :
    μ.map (Setoid.comap f) = μ.map (Setoid.comap g) := by
  obtain ⟨σ, hσ, hfg⟩ := Equiv.Perm.exists_finite_compl_fixedBy_apply_eq ⟨g, hg⟩ ⟨f, hf⟩
  obtain rfl : σ ∘ g = f := funext hfg
  rw [← Setoid.map_comap_map_comap, hμ σ hσ]

/-- Restricting an exchangeable measure along an injection of labels gives an exchangeable
measure. -/
theorem IsPartitionExchangeable.map_comap (hμ : μ.IsPartitionExchangeable) {f : β → α}
    (hf : Function.Injective f) : (μ.map (Setoid.comap f)).IsPartitionExchangeable := by
  intro σ hσ
  -- Relabel the image of `f` by `σ` and leave the other labels in place.
  let e : β ↪ α := ⟨f, hf⟩
  have hfin : (MulAction.fixedBy α (σ.viaEmbedding e))ᶜ.Finite := by
    rw [Equiv.Perm.compl_fixedBy_viaEmbedding]
    exact hσ.image e
  have hcomp : f ∘ σ = σ.viaEmbedding e ∘ f :=
    funext fun b => (Equiv.Perm.viaEmbedding_apply σ e b).symm
  rw [Setoid.map_comap_map_comap, hcomp, ← Setoid.map_comap_map_comap, hμ _ hfin]

/-- On a finite label set, a measure on partitions is exchangeable exactly when relabelling a
partition does not change its mass. -/
theorem isPartitionExchangeable_iff_measure_singleton [Finite α] :
    μ.IsPartitionExchangeable ↔
      ∀ (p : Setoid α) (σ : Equiv.Perm α), μ {Setoid.comap σ p} = μ {p} := by
  -- Pulling back along `σ` is a bijection, so it carries the mass of `p` to its pullback.
  have hmap (p : Setoid α) (σ : Equiv.Perm α) :
      μ.map (Setoid.comap σ) {Setoid.comap σ p} = μ {p} := by
    rw [Setoid.map_comap_singleton, ← Set.image_singleton,
      (Setoid.comap_injective σ σ.surjective).preimage_image]
  refine ⟨fun hμ p σ => ?_, fun h σ _ => Measure.ext_of_singleton fun p => ?_⟩
  · rw [← hmap p σ, hμ σ (Set.toFinite _)]
  · obtain ⟨q, rfl⟩ := Setoid.comap_surjective σ σ.injective p
    rw [hmap, h]

/-! ### Partitions of `ℕ` -/

variable {μ : Measure (Setoid ℕ)}

/-- If the restrictions of a finite measure to the initial segments are consistent along every
injection of labels, the measure is invariant under restriction along every injection `ℕ → ℕ`. -/
private theorem map_comap_eq_self_of_forall_map_comap_val [IsFiniteMeasure μ]
    (h : ∀ ⦃k n : ℕ⦄ (f : Fin k ↪ Fin n),
      (μ.map (Setoid.comap (Fin.val : Fin n → ℕ))).map (Setoid.comap f) =
        μ.map (Setoid.comap Fin.val))
    {f : ℕ → ℕ} (hf : Function.Injective f) : μ.map (Setoid.comap f) = μ := by
  refine Setoid.measure_ext_of_finCylinders fun s hs => ?_
  obtain ⟨k, p, rfl⟩ := Setoid.mem_finCylinders.1 hs
  -- The first `k` labels are sent by `f` into some longer initial segment.
  obtain ⟨n, g, hg⟩ :=
    (hf.comp (Fin.val_injective (n := k))).exists_embedding_val_comp_eq
  rw [← Setoid.map_comap_singleton, ← Setoid.map_comap_singleton,
    Setoid.map_comap_map_comap, ← hg, ← Setoid.map_comap_map_comap, h g]

/-- **Exchangeability through injections.** A finite measure on partitions of `ℕ` is exchangeable
exactly when, for every injection `f : Fin k ↪ Fin n`, restricting the partition of the first `n`
labels along `f` gives the same measure as restricting to the first `k` labels. -/
theorem isPartitionExchangeable_iff_forall_map_comap_val [IsFiniteMeasure μ] :
    μ.IsPartitionExchangeable ↔ ∀ ⦃k n : ℕ⦄ (f : Fin k ↪ Fin n),
      (μ.map (Setoid.comap (Fin.val : Fin n → ℕ))).map (Setoid.comap f) =
        μ.map (Setoid.comap Fin.val) := by
  refine ⟨fun hμ k n f => ?_, fun h σ _ =>
    map_comap_eq_self_of_forall_map_comap_val h σ.injective⟩
  rw [Setoid.map_comap_map_comap]
  exact hμ.map_comap_eq_map_comap (Fin.val_injective.comp f.injective) Fin.val_injective

/-- A finite exchangeable measure on partitions of `ℕ` is invariant under restriction along every
injection `ℕ → ℕ`. -/
theorem IsPartitionExchangeable.map_comap_eq_self [IsFiniteMeasure μ]
    (hμ : μ.IsPartitionExchangeable) {f : ℕ → ℕ} (hf : Function.Injective f) :
    μ.map (Setoid.comap f) = μ :=
  map_comap_eq_self_of_forall_map_comap_val
    (isPartitionExchangeable_iff_forall_map_comap_val.1 hμ) hf

/-- A finite measure on partitions of `ℕ` is exchangeable exactly when it is invariant under every
permutation of `ℕ`, finitely supported or not. -/
theorem isPartitionExchangeable_iff_forall_perm [IsFiniteMeasure μ] :
    μ.IsPartitionExchangeable ↔ ∀ σ : Equiv.Perm ℕ, μ.map (Setoid.comap σ) = μ :=
  ⟨fun hμ σ => hμ.map_comap_eq_self σ.injective, fun h σ _ => h σ⟩

/-- **Exchangeability is tested on the finite restrictions.** A finite measure on partitions of `ℕ`
is exchangeable exactly when, for every `n`, the mass of the cylinder of a partition of `Fin n` is
unchanged by permuting its labels. -/
theorem isPartitionExchangeable_iff_measure_preimage_comap_val_singleton [IsFiniteMeasure μ] :
    μ.IsPartitionExchangeable ↔ ∀ (n : ℕ) (p : Setoid (Fin n)) (σ : Equiv.Perm (Fin n)),
      μ (Setoid.comap Fin.val ⁻¹' {Setoid.comap σ p}) = μ (Setoid.comap Fin.val ⁻¹' {p}) := by
  simp only [← Setoid.map_comap_singleton, ← isPartitionExchangeable_iff_measure_singleton]
  refine ⟨fun hμ n => hμ.map_comap Fin.val_injective, fun h =>
    isPartitionExchangeable_iff_forall_map_comap_val.2 fun k n f => ?_⟩
  -- By symmetry at level `n` the injection `f` may be replaced by the standard inclusion.
  have hkn : k ≤ n := by simpa using Fintype.card_le_of_embedding f
  have hval : (Fin.val : Fin n → ℕ) ∘ Fin.castLE hkn = Fin.val := funext fun i => i.val_castLE hkn
  rw [(h n).map_comap_eq_map_comap f.injective (Fin.castLE_injective hkn),
    Setoid.map_comap_map_comap, hval]

/-- The mass that an exchangeable measure gives to the cylinder of a partition of an initial
segment depends only on the block sizes of the partition. -/
theorem IsPartitionExchangeable.measure_preimage_eq_of_sizes_eq (hμ : μ.IsPartitionExchangeable)
    {m n : ℕ} {p : Setoid (Fin m)} {q : Setoid (Fin n)} (h : p.sizes = q.sizes) :
    μ (Setoid.comap Fin.val ⁻¹' {p}) = μ (Setoid.comap Fin.val ⁻¹' {q}) := by
  obtain rfl : m = n := by
    simpa only [Setoid.sum_sizes, Nat.card_fin] using congrArg Multiset.sum h
  obtain ⟨σ, rfl⟩ := (Setoid.sizes_eq_iff p q).1 h
  rw [← Setoid.map_comap_singleton, ← Setoid.map_comap_singleton,
    isPartitionExchangeable_iff_measure_singleton.1 (hμ.map_comap Fin.val_injective)]

/-- **Exchangeability tested on block sizes.** A finite measure on the partitions of `ℕ` is
exchangeable exactly when the mass of the cylinder of a partition of the first `n` labels depends
only on its multiset of block sizes. -/
theorem isPartitionExchangeable_iff_forall_measure_preimage_eq_of_sizes_eq [IsFiniteMeasure μ] :
    μ.IsPartitionExchangeable ↔ ∀ (n : ℕ) (p q : Setoid (Fin n)), p.sizes = q.sizes →
      μ (Setoid.comap Fin.val ⁻¹' {p}) = μ (Setoid.comap Fin.val ⁻¹' {q}) :=
  ⟨fun hμ _ _ _ => hμ.measure_preimage_eq_of_sizes_eq, fun h =>
    isPartitionExchangeable_iff_measure_preimage_comap_val_singleton.2 fun n p σ =>
      h n _ _ (p.sizes_comap_perm σ)⟩

end MeasureTheory.Measure

namespace Setoid

open scoped ENNReal

/-- **Symmetric weights extend to exchangeable measures.** The measure on partitions of `ℕ` with
consistent cylinder masses `a n p` and finite total mass is exchangeable exactly when the weights
are unchanged by permuting labels. -/
theorem isPartitionExchangeable_extensionMeasure_iff {a : ∀ n, Setoid (Fin n) → ℝ≥0∞}
    (ha : IsConsistent a) (h0 : a 0 ⊤ ≠ ∞) :
    (extensionMeasure a ha).IsPartitionExchangeable ↔
      ∀ (n : ℕ) (p : Setoid (Fin n)) (σ : Equiv.Perm (Fin n)), a n (comap σ p) = a n p := by
  have := isFiniteMeasure_extensionMeasure ha h0
  simp only [Measure.isPartitionExchangeable_iff_measure_preimage_comap_val_singleton,
    extensionMeasure_preimage_comap_val_singleton]

end Setoid
