/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Probability.Distributions.Uniform.Finite.Basic
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Uniform laws from finite transitive actions

A uniformly chosen element of a finite group sends any fixed point of a transitive action to a
uniformly distributed point. No measurable-action hypothesis is needed: finiteness and measurable
singletons make the maps measurable. This identifies sampling by a random symmetry with uniform
sampling on the space on which it acts. By Burnside's lemma, a uniform element of a finite group
acting transitively on a nonempty finite type has one fixed point on average.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti.Probability

/-- A finite group's transitive action sends its uniform law to the uniform law on the target.
The target is automatically finite, since it is the image of the group under the orbit map. -/
theorem map_smul_uniformOn_univ {G α : Type*} [Group G] [Finite G]
    [MeasurableSpace G] [MeasurableSingletonClass G]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MulAction G α] [MulAction.IsPretransitive G α] (a : α) :
    (uniformOn (univ : Set G)).map (fun g ↦ g • a) = uniformOn (univ : Set α) := by
  classical
  let : Finite α := Finite.of_surjective (fun g : G ↦ g • a)
    (fun b ↦ MulAction.exists_smul_eq G a b)
  let : Fintype α := Fintype.ofFinite α
  let : Fintype G := Fintype.ofFinite G
  let : Nonempty α := ⟨a⟩
  let μ := (uniformOn (univ : Set G)).map (fun g ↦ g • a)
  have hmeas : Measurable (fun g : G ↦ g • a) := measurable_of_countable _
  have hinv (g : G) : μ.map (fun b ↦ g • b) = μ := by
    calc
      μ.map (fun b ↦ g • b) =
          (uniformOn (univ : Set G)).map ((fun h : G ↦ h • a) ∘ Equiv.mulLeft g) := by
        rw [Measure.map_map (measurable_of_countable _) hmeas]
        congr 1
        funext h
        exact (mul_smul g h a).symm
      _ = μ := by
        rw [← Measure.map_map hmeas (measurable_of_countable _),
          (Equiv.mulLeft g).map_uniformOn_univ]
  have hmass (b : α) : μ {b} = μ {a} := by
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G a b
    calc
      μ {g • a} = μ.map (fun b ↦ g • b) {g • a} := by rw [hinv]
      _ = μ {a} := by
        rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
        congr 1
        ext b
        simp
  have hatom : μ {a} = (Fintype.card α : ℝ≥0∞)⁻¹ := by
    apply ENNReal.eq_inv_of_mul_eq_one_left
    calc
      μ {a} * Fintype.card α = ∑ b : α, μ {b} := by simp [hmass, mul_comm]
      _ = 1 := by
        rw [sum_measure_singleton, Finset.coe_univ]
        exact (Measure.map_apply hmeas MeasurableSet.univ).trans (by simp)
  apply Measure.ext_of_singleton
  intro b
  rw [hmass, hatom, uniformOn_univ, Measure.count_singleton, one_div]

/-- **The mean number of fixed points of a uniform group element.** A uniform element of a finite
group acting transitively on a nonempty finite type has one fixed point on average. This is
Burnside's lemma for a single orbit. -/
theorem integral_card_fixedPoints_uniformOn {G α : Type*} [Group G] [Finite G]
    [MeasurableSpace G] [MeasurableSingletonClass G] [Fintype α] [DecidableEq α] [Nonempty α]
    [MulAction G α] [MulAction.IsPretransitive G α] :
    ∫ g, (Finset.card {x : α | g • x = x} : ℝ) ∂uniformOn (univ : Set G) = 1 := by
  classical
  let : Fintype G := Fintype.ofFinite G
  have : Subsingleton (MulAction.orbitRel.Quotient G α) :=
    (MulAction.pretransitive_iff_subsingleton_quotient G α).1 inferInstance
  have : Nonempty (MulAction.orbitRel.Quotient G α) := Nonempty.map (Quotient.mk _) inferInstance
  have hΩ : Fintype.card (MulAction.orbitRel.Quotient G α) = 1 :=
    le_antisymm (Fintype.card_le_one_iff_subsingleton.2 ‹_›) Fintype.card_pos
  have hG : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  -- Burnside's lemma with one orbit: the fixed points of all elements number `#G` in total.
  have h := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G α
  rw [hΩ, one_mul] at h
  rw [integral_uniformOn_univ, ← Nat.cast_sum, smul_eq_mul]
  convert inv_mul_cancel₀ hG using 3
  convert h using 2 with g
  rw [← Fintype.card_subtype]
  exact Fintype.card_congr' rfl

end TauCeti.Probability
