/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Probability.Distributions.Uniform.Finite.Basic
public import Mathlib.MeasureTheory.Group.Measure
import TauCeti.MeasureTheory.Group.Measure

/-!
# Uniform laws from finite transitive actions

A uniformly chosen element of a finite group sends any fixed point of a transitive action to a
uniformly distributed point. No measurable-action hypothesis is needed: finiteness and measurable
singletons make the maps measurable. This identifies sampling by a random symmetry with uniform
sampling on the space on which it acts.

We also record left- and right-translation invariance of `Measure.uniformOfFinset Finset.univ` on
a finite group, together with the bound `(Measure.uniformOfFinset Finset.univ).real (g • K) ≤ 1 / 2`
for any coset of a proper subgroup `K ≠ ⊤`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Pointwise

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

end TauCeti.Probability

namespace MeasureTheory.Measure

section FiniteGroup

variable {G : Type*} [Group G] [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]

/-- Left multiplication preserves the uniform probability measure on a finite group. -/
@[to_additive /-- Left addition preserves the uniform probability measure on a finite additive
group. -/]
theorem map_mul_left_uniformOfFinset (x : G) :
    (Measure.uniformOfFinset (Finset.univ : Finset G)).map (x * ·) =
      Measure.uniformOfFinset Finset.univ := by
  rw [← Finset.uniformOn_coe_finset_eq_uniformOfFinset, Finset.coe_univ]
  exact (Equiv.mulLeft x).map_uniformOn_univ

/-- Right multiplication preserves the uniform probability measure on a finite group. -/
@[to_additive /-- Right addition preserves the uniform probability measure on a finite additive
group. -/]
theorem map_mul_right_uniformOfFinset (x : G) :
    (Measure.uniformOfFinset (Finset.univ : Finset G)).map (· * x) =
      Measure.uniformOfFinset Finset.univ := by
  rw [← Finset.uniformOn_coe_finset_eq_uniformOfFinset, Finset.coe_univ]
  exact (Equiv.mulRight x).map_uniformOn_univ

@[to_additive]
instance isMulLeftInvariant_uniformOfFinset_univ :
    (Measure.uniformOfFinset (Finset.univ : Finset G)).IsMulLeftInvariant :=
  ⟨map_mul_left_uniformOfFinset⟩

@[to_additive]
instance isMulRightInvariant_uniformOfFinset_univ :
    (Measure.uniformOfFinset (Finset.univ : Finset G)).IsMulRightInvariant :=
  ⟨map_mul_right_uniformOfFinset⟩

end FiniteGroup

end MeasureTheory.Measure

namespace Subgroup

open MeasureTheory

/-- On a finite group with measurable singletons, every left coset of a proper subgroup has mass
at most `1 / 2` under the uniform probability measure. -/
@[to_additive /-- On a finite additive group with measurable singletons, every coset of a proper
additive subgroup has mass at most `1 / 2` under the uniform probability measure. -/]
theorem uniformOfFinset_univ_real_smul_coe_le_half {G : Type*} [Group G] [Fintype G]
    [MeasurableSpace G] [MeasurableSingletonClass G] (K : Subgroup G) (hK : K ≠ ⊤) (g : G) :
    (Measure.uniformOfFinset (Finset.univ : Finset G)).real (g • (K : Set G)) ≤ 1 / 2 := by
  rw [measureReal_def, MeasureTheory.measure_smul _ g (K : Set G),
    K.measure_eq_inv_index (Set.to_countable _).measurableSet,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, inv_eq_one_div]
  have hidx : (2 : ℝ) ≤ K.index := by exact_mod_cast Subgroup.one_lt_index_of_ne_top hK
  exact one_div_le_one_div_of_le (by norm_num) hidx

end Subgroup
