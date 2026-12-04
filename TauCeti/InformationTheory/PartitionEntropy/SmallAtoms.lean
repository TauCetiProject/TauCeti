/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.PartitionEntropy.Conditional
public import TauCeti.MeasureTheory.Measure.Regular
import Mathlib.Data.Set.Finite.Lemmas
import TauCeti.InformationTheory.PartitionEntropy.Mismatch
import TauCeti.MeasureTheory.Measure.Regular.Relabel

/-!
# Conditional entropy given partitions with shrinking atoms

The conditional entropy of a finite measurable label given finite measurable partitions
with shrinking atoms tends to zero
(`Measurable.tendsto_conditionalPartitionEntropy_of_small_atoms`). A best relabeling of
each partition approximates the label, and the entropy of the disagreement controls
conditional entropy.
-/

public section

open Filter Function MeasureTheory Set TauCeti
open scoped ENNReal Topology Uniformity

namespace Measurable

variable {X A : Type*} [UniformSpace X] [CompactSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  [μ.WeaklyRegular]
  [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A]

/-- The conditional entropy of a finite label given a sequence of finite labels with
shrinking atoms tends to zero. The finite target alphabets may vary along the sequence. -/
theorem tendsto_conditionalPartitionEntropy_of_small_atoms {a : X → A} (ha : Measurable a)
    {B : ℕ → Type*} [∀ n, Finite (B n)] [∀ n, MeasurableSpace (B n)]
    [∀ n, MeasurableSingletonClass (B n)] {b : ∀ n, X → B n} (hb : ∀ n, Measurable (b n))
    (hsmall : ∀ U ∈ 𝓤 X, ∀ᶠ n in atTop, ∀ x y, b n x = b n y → (x, y) ∈ U) :
    Tendsto (fun n ↦ conditionalPartitionEntropy μ a (b n)) atTop (𝓝 0) := by
  classical
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure μ
  have : Nonempty A := ⟨a x₀⟩
  -- Choose the best approximation to `a` through each of the finitely many relabelings.
  have hmin (n : ℕ) : ∃ g : B n → A, ∀ k : B n → A,
      μ {x | a x ≠ g (b n x)} ≤ μ {x | a x ≠ k (b n x)} := by
    obtain ⟨g, -, hg⟩ := Set.exists_min_image (univ : Set (B n → A))
      (fun k ↦ μ {x | a x ≠ k (b n x)}) Set.finite_univ univ_nonempty
    exact ⟨g, fun k ↦ hg k (mem_univ _)⟩
  choose g hg using hmin
  have herror : Tendsto (fun n ↦ μ {x | a x ≠ g n (b n x)}) atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun _ hc ↦ (not_lt_zero hc).elim, fun c hc ↦ ?_⟩
    obtain ⟨ε, hε, hεc⟩ := exists_between hc
    obtain ⟨U, hU, happrox⟩ := ha.exists_mem_uniformity_relabel_measure_ne_le (μ := μ) hε.ne'
    filter_upwards [hsmall U hU] with n hn
    obtain ⟨k, hk⟩ := happrox (b n) hn
    exact ((hg n k).trans hk).trans_lt hεc
  have hreal : Tendsto (fun n ↦ μ.real {x | a x ≠ g n (b n x)}) atTop (𝓝 0) := by
    simpa only [measureReal_def, Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp herror
  have hgm (n : ℕ) : Measurable (g n ∘ b n) := (measurable_of_countable _).comp (hb n)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_countablePartitionEntropy_mismatchLabel ha hgm hreal) (fun _ ↦ zero_le) ?_
  exact fun n ↦ (conditionalPartitionEntropy_le_comp a (hb n) (g n)).trans
    (conditionalPartitionEntropy_le_countablePartitionEntropy_mismatchLabel ha (hgm n))

end Measurable
