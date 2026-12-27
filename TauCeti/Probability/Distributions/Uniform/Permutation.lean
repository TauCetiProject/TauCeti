/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Probability.Distributions.Uniform.Action
public import Mathlib.Data.Set.PowersetCard
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity

/-!
# Uniform subsets and injective tuples from random permutations

A uniform permutation of a finite population sends a fixed set to a uniformly chosen subset of
the same cardinality, and sends a fixed embedding to a uniformly chosen injective map. Taking the
inverse image of a set gives the uniform law of the positions occupied by fixed success labels in a
random ordering. This connects permutation-based sampling without replacement both to uniform
sampling of subsets and to uniform injective selections. Evaluating a uniform permutation at a
point gives a uniform point, so a uniform permutation of `n ≥ 1` points has one fixed point on
average.

The subset argument uses Mathlib's `Set.powersetCard.isPretransitive`, while the ordered
embedding argument uses `Equiv.Perm.exists_smul_eq_embedding`.

## References

* N. L. Johnson, A. W. Kemp, S. Kotz, *Univariate Discrete Distributions*, third edition,
  Wiley, 2005, chapter 6.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace Finset

variable {α : Type*} [Finite α]
    [MeasurableSpace (Equiv.Perm α)] [MeasurableSingletonClass (Equiv.Perm α)]
    [MeasurableSpace (Finset α)] [MeasurableSingletonClass (Finset α)]

/-- The image of a fixed finite set under a uniform permutation is uniform among all subsets
of the same size. The empty set and the full population are included. -/
theorem map_uniformOn_perm (s : Finset α) :
    (uniformOn (Set.univ : Set (Equiv.Perm α))).map (fun σ ↦ s.map σ.toEmbedding) =
      uniformOn (Set.powersetCard α s.card) := by
  classical
  let : MulAction.IsPretransitive (Equiv.Perm α) (Set.powersetCard α s.card) :=
    Set.powersetCard.isPretransitive
  have hcoe : BijOn (Subtype.val : Set.powersetCard α s.card → Finset α) Set.univ
      (Set.powersetCard α s.card) :=
    ⟨fun t _ ↦ t.prop, Subtype.val_injective.injOn, fun t ht ↦ ⟨⟨t, ht⟩, Set.mem_univ _, rfl⟩⟩
  have h := congrArg (fun μ : Measure (Set.powersetCard α s.card) ↦ μ.map Subtype.val)
    (TauCeti.Probability.map_smul_uniformOn_univ (G := Equiv.Perm α)
      (⟨s, rfl⟩ : Set.powersetCard α s.card))
  rw [Measure.map_map measurable_subtypeVal (measurable_of_countable _), hcoe.map_uniformOn] at h
  convert h using 1
  congr 1
  funext σ
  simp only [Function.comp_apply, Set.powersetCard.coe_smul, smul_finset_def, map_eq_image]
  rfl

/-- The positions occupied by a fixed set of labels in a uniform random permutation form a
uniform subset of the same size. -/
theorem map_preimage_uniformOn_perm (s : Finset α) :
    (uniformOn (Set.univ : Set (Equiv.Perm α))).map
        (fun σ : Equiv.Perm α ↦ s.preimage σ σ.injective.injOn) =
      uniformOn (Set.powersetCard α s.card) := by
  classical
  have hinv := (Equiv.inv (Equiv.Perm α)).map_uniformOn_univ
  have h := congrArg (fun μ : Measure (Equiv.Perm α) ↦
    μ.map (fun σ ↦ s.map σ.toEmbedding)) hinv
  rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
    s.map_uniformOn_perm] at h
  convert h using 1
  congr 1
  funext σ
  ext a
  simp [Equiv.Perm.inv_def]

end Finset

namespace Function.Embedding

/-- Composing a fixed embedding into a finite type with a uniform permutation gives the uniform
law on injective maps. -/
theorem map_uniformOn_perm {ι α : Type*} [Finite α]
    [MeasurableSpace (Equiv.Perm α)] [MeasurableSingletonClass (Equiv.Perm α)]
    [MeasurableSpace α] [MeasurableSingletonClass α] (e : ι ↪ α) :
    (uniformOn (Set.univ : Set (Equiv.Perm α))).map (fun σ ↦ fun i ↦ σ (e i)) =
      uniformOn {f : ι → α | Function.Injective f} := by
  classical
  have : Finite ι := Finite.of_injective e e.injective
  let _ : MeasurableSpace (ι ↪ α) := ⊤
  have : MeasurableSingletonClass (ι ↪ α) := ⟨fun _ ↦ trivial⟩
  let _ : MulAction.IsPretransitive (Equiv.Perm α) (ι ↪ α) :=
    ⟨Equiv.Perm.exists_smul_eq_embedding⟩
  have hcoe : BijOn (fun f : ι ↪ α ↦ (f : ι → α)) Set.univ
      {f : ι → α | Function.Injective f} :=
    ⟨fun f _ ↦ f.injective, fun _ _ _ _ h ↦ DFunLike.coe_injective h,
      fun f hf ↦ ⟨⟨f, hf⟩, Set.mem_univ _, rfl⟩⟩
  have h := congrArg (fun μ : Measure (ι ↪ α) ↦ μ.map (fun f : ι ↪ α ↦ (f : ι → α)))
    (TauCeti.Probability.map_smul_uniformOn_univ (G := Equiv.Perm α) e)
  rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
    hcoe.map_uniformOn] at h
  convert h using 2
  ext σ i
  simp [Equiv.Perm.smul_def]

end Function.Embedding

namespace TauCeti.Probability

/-- Viewing a uniform permutation of a finite type as a function gives the uniform law on
injective self-maps. -/
theorem map_coe_uniformOn_perm {α : Type*} [Finite α]
    [MeasurableSpace (Equiv.Perm α)] [MeasurableSingletonClass (Equiv.Perm α)]
    [MeasurableSpace α] [MeasurableSingletonClass α] :
    (uniformOn (Set.univ : Set (Equiv.Perm α))).map (fun σ : Equiv.Perm α ↦ (σ : α → α)) =
      uniformOn {f : α → α | Function.Injective f} := by
  simpa only [Function.Embedding.refl_apply] using (Function.Embedding.refl α).map_uniformOn_perm

/-- **The mean number of fixed points of a uniform permutation.** A uniform permutation of a
nonempty finite type has one fixed point on average: each point is fixed with probability `1 / n`,
where `n` is the number of points. -/
theorem integral_card_fixedPoints_uniformOn_perm {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [MeasurableSpace (Equiv.Perm α)] [MeasurableSingletonClass (Equiv.Perm α)] :
    ∫ σ, (Finset.card {x | σ x = x} : ℝ) ∂uniformOn (Set.univ : Set (Equiv.Perm α)) = 1 := by
  let _ : MeasurableSpace α := ⊤
  have : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  -- The image of a point under a uniform permutation is uniform.
  have hfix (x : α) : (uniformOn (Set.univ : Set (Equiv.Perm α))).real {σ | σ x = x} =
      (Fintype.card α : ℝ)⁻¹ := by
    have hpre : {σ : Equiv.Perm α | σ x = x} = (fun σ : Equiv.Perm α ↦ σ • x) ⁻¹' {x} := by
      ext σ
      simp [Equiv.Perm.smul_def]
    rw [hpre, ← map_measureReal_apply (measurable_of_countable _) (measurableSet_singleton x),
      map_smul_uniformOn_univ, uniformOn_univ_real_singleton]
  have hsum (σ : Equiv.Perm α) : (Finset.card {x | σ x = x} : ℝ) =
      ∑ x, {σ : Equiv.Perm α | σ x = x}.indicator 1 σ := by
    rw [Finset.natCast_card_filter]
    exact Finset.sum_congr rfl fun x _ ↦ by simp [Set.indicator_apply]
  simp_rw [hsum]
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  simp_rw [integral_indicator_one (.of_discrete), hfix, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

end TauCeti.Probability

namespace ProbabilityTheory.HasLaw

variable {α Ω : Type*} [Finite α]
    [MeasurableSpace (Equiv.Perm α)] [MeasurableSingletonClass (Equiv.Perm α)]
    [MeasurableSpace Ω] {P : Measure Ω} {σ : Ω → Equiv.Perm α}

/-- A uniform random permutation puts any fixed success labels in a uniform set of positions. -/
theorem preimage_finset_uniformOn_perm
    [MeasurableSpace (Finset α)] [MeasurableSingletonClass (Finset α)]
    (hσ : HasLaw σ (uniformOn univ) P) (s : Finset α) :
    HasLaw (fun ω ↦ s.preimage (σ ω) (σ ω).injective.injOn)
      (uniformOn (Set.powersetCard α s.card)) P := by
  rw [← s.map_preimage_uniformOn_perm]
  exact (hasLaw_map (measurable_of_countable
    (fun τ : Equiv.Perm α ↦ s.preimage τ τ.injective.injOn)).aemeasurable).comp hσ

/-- Evaluating a uniform random permutation along a fixed embedding gives a uniform random
injective map. -/
theorem embedding_uniformOn_perm {ι : Type*}
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (hσ : HasLaw σ (uniformOn univ) P) (e : ι ↪ α) :
    HasLaw (fun ω i ↦ σ ω (e i)) (uniformOn {f : ι → α | Function.Injective f}) P := by
  rw [← e.map_uniformOn_perm]
  exact (hasLaw_map
    (measurable_of_countable (fun τ : Equiv.Perm α ↦ fun i ↦ τ (e i))).aemeasurable).comp hσ

end ProbabilityTheory.HasLaw
