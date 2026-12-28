/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupAction.FiniteSupportPerm
public import TauCeti.MeasureTheory.Constructions.Setoid.Extension
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Exchangeable measures on partitions

A measure on the equivalence relations on `α` is *exchangeable*
(`MeasureTheory.Measure.IsPartitionExchangeable`) when it is invariant under relabelling by every
permutation of `α` that moves only finitely many labels. A random partition whose law is
exchangeable treats its labels alike: the restrictions of an exchangeable measure along two
injections of the same finite label set agree (`IsPartitionExchangeable.map_comap_eq_map_comap`).

For a finite measure on partitions of `ℕ` exchangeability is a property of the restrictions to the
initial segments, and each of the following is equivalent to it.

* The mass of the cylinder of a partition `p` of `Fin n` does not change when the labels of `p` are
  permuted (`isPartitionExchangeable_iff_measure_preimage_comap_val_singleton`).
* Restricting the partition of `Fin n` along any injection `Fin k ↪ Fin n` gives the same measure
  as restricting to the first `k` labels (`isPartitionExchangeable_iff_forall_map_comap_val`).
* The measure is invariant under every permutation of `ℕ`, finitely supported or not
  (`isPartitionExchangeable_iff_forall_perm`). It is then invariant under restriction along every
  injection `ℕ → ℕ` (`IsPartitionExchangeable.map_comap_of_injective`).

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

open MeasureTheory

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
    refine (hσ.image f).subset fun a ha => ?_
    simp only [Set.mem_compl_iff, MulAction.mem_fixedBy, Equiv.Perm.smul_def] at ha
    by_cases har : a ∈ Set.range e
    · obtain ⟨b, rfl⟩ := har
      rw [Equiv.Perm.viaEmbedding_apply, e.injective.eq_iff] at ha
      exact ⟨b, by simpa using ha, rfl⟩
    · exact absurd (Equiv.Perm.viaEmbedding_apply_of_notMem σ e a har) ha
  have hcomp : f ∘ σ = σ.viaEmbedding e ∘ f :=
    funext fun b => (Equiv.Perm.viaEmbedding_apply σ e b).symm
  rw [Setoid.map_comap_map_comap, hcomp, ← Setoid.map_comap_map_comap, hμ _ hfin]

/-- On a finite label set, a measure on partitions is exchangeable exactly when relabelling a
partition does not change its mass. -/
theorem isPartitionExchangeable_iff_measure_singleton [Finite α] :
    μ.IsPartitionExchangeable ↔
      ∀ (p : Setoid α) (σ : Equiv.Perm α), μ {Setoid.comap σ p} = μ {p} := by
  -- The pullback along `σ⁻¹` inverts the pullback along `σ`.
  have hpre (p : Setoid α) (σ : Equiv.Perm α) :
      Setoid.comap σ ⁻¹' {p} = {Setoid.comap ⇑σ⁻¹ p} := by
    ext q
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Setoid.ext_iff, Setoid.comap_rel]
    exact ⟨fun h a b => by simpa using h (σ⁻¹ a) (σ⁻¹ b), fun h a b => by simpa using h (σ a) (σ b)⟩
  have hmap (p : Setoid α) (σ : Equiv.Perm α) :
      μ.map (Setoid.comap σ) {p} = μ {Setoid.comap ⇑σ⁻¹ p} := by
    rw [Measure.map_apply (Setoid.measurable_comap _) (measurableSet_singleton p), hpre]
  refine ⟨fun hμ p σ => ?_, fun h σ _ => Measure.ext_of_singleton fun p => ?_⟩
  · have h := hmap p σ⁻¹
    rw [hμ _ (Set.toFinite _), inv_inv] at h
    exact h.symm
  · rw [hmap, h]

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
  obtain ⟨n, hn⟩ := Finset.exists_nat_subset_range (Finset.univ.image fun i : Fin k => f i)
  let g : Fin k ↪ Fin n :=
    ⟨fun i => ⟨f i, Finset.mem_range.1 (hn (Finset.mem_image_of_mem _ (Finset.mem_univ i)))⟩,
      fun i j hij => Fin.ext (hf (Fin.mk.inj_iff.1 hij))⟩
  have hg : f ∘ (Fin.val : Fin k → ℕ) = Fin.val ∘ g := rfl
  rw [← Setoid.map_comap_val_singleton, ← Setoid.map_comap_val_singleton,
    Setoid.map_comap_map_comap, hg, ← Setoid.map_comap_map_comap, h g]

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
theorem IsPartitionExchangeable.map_comap_of_injective [IsFiniteMeasure μ]
    (hμ : μ.IsPartitionExchangeable) {f : ℕ → ℕ} (hf : Function.Injective f) :
    μ.map (Setoid.comap f) = μ :=
  map_comap_eq_self_of_forall_map_comap_val
    (isPartitionExchangeable_iff_forall_map_comap_val.1 hμ) hf

/-- A finite measure on partitions of `ℕ` is exchangeable exactly when it is invariant under every
permutation of `ℕ`, finitely supported or not. -/
theorem isPartitionExchangeable_iff_forall_perm [IsFiniteMeasure μ] :
    μ.IsPartitionExchangeable ↔ ∀ σ : Equiv.Perm ℕ, μ.map (Setoid.comap σ) = μ :=
  ⟨fun hμ σ => hμ.map_comap_of_injective σ.injective, fun h σ _ => h σ⟩

/-- **Exchangeability is tested on the finite restrictions.** A finite measure on partitions of `ℕ`
is exchangeable exactly when, for every `n`, the mass of the cylinder of a partition of `Fin n` is
unchanged by permuting its labels. -/
theorem isPartitionExchangeable_iff_measure_preimage_comap_val_singleton [IsFiniteMeasure μ] :
    μ.IsPartitionExchangeable ↔ ∀ (n : ℕ) (p : Setoid (Fin n)) (σ : Equiv.Perm (Fin n)),
      μ (Setoid.comap Fin.val ⁻¹' {Setoid.comap σ p}) = μ (Setoid.comap Fin.val ⁻¹' {p}) := by
  simp only [← Setoid.map_comap_val_singleton, ← isPartitionExchangeable_iff_measure_singleton]
  refine ⟨fun hμ n => hμ.map_comap Fin.val_injective, fun h =>
    isPartitionExchangeable_iff_forall_map_comap_val.2 fun k n f => ?_⟩
  -- By symmetry at level `n` the injection `f` may be replaced by the standard inclusion.
  have hkn : k ≤ n := by simpa using Fintype.card_le_of_embedding f
  have hval : (Fin.val : Fin n → ℕ) ∘ Fin.castLE hkn = Fin.val := funext fun i => i.val_castLE hkn
  rw [(h n).map_comap_eq_map_comap f.injective (Fin.castLE_injective hkn),
    Setoid.map_comap_map_comap, hval]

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
