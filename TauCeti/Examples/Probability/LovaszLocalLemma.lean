/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Uniform.Finite.Basic
public import TauCeti.Probability.LovaszLocalLemma.DependencyDigraph
import Mathlib.Tactic.NormNum

/-!
# Equality and counterexamples for the Lovász local lemma

For independent events the empty dependency digraph gives equality in the local lemma
when each weight is the probability of its event. Three events on two fair bits show why
pairwise independence alone does not suffice. Each event has probability `1/2` and any
two meet with probability `1/4`, yet every outcome belongs to at least one event.

Complementary events illustrate two different obstructions. With no arcs, testing the
lopsided inequality just on the empty set of indices misses the obstruction. With one arc
in each direction the digraph is valid, but `p (d + 1) ≤ 1` alone cannot ensure avoidance.

See Yufei Zhao, *Probabilistic Methods in Combinatorics*, MIT 18.226 (2022), §§6.1 and 6.5,
for the dependency digraph and lopsided forms of the lemma.
-/

public section

open MeasureTheory MeasurableSpace ProbabilityTheory Finset
open TauCeti.Probability

namespace TauCeti.Examples.LovaszLocalLemma

section Independent

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {A : ι → Set Ω}

-- With no neighbours, the lopsided hypothesis holds with equality for every admissible S.
example (h : iIndepSet A μ) (hm : ∀ i, MeasurableSet (A i))
    {i : ι} {S : Finset ι} (hi : i ∉ S) :
    μ.real (A i ∩ ⋂ j ∈ S, (A j)ᶜ) = μ.real (A i) * μ.real (⋂ j ∈ S, (A j)ᶜ) :=
  (h.isDependencyDigraph hm fun _ => ∅).measureReal_inter_biInter_compl_eq_mul hi
    (disjoint_empty_right _)

-- The lower bound is attained, including when the family is empty.
example [Fintype ι] (h : iIndepSet A μ) (hm : ∀ i, MeasurableSet (A i)) :
    μ.real (⋂ i, (A i)ᶜ) = ∏ i, (1 - μ.real (A i)) := by
  have := h.isProbabilityMeasure
  have hind := (iIndepSet_iff_iIndep _ _).mp h
  rw [measureReal_def, hind.meas_iInter (s := fun i => (A i)ᶜ)
    (fun i => (measurableSet_generateFrom rfl).compl), ENNReal.toReal_prod]
  simp only [← measureReal_def, probReal_compl_eq_one_sub (hm _)]

end Independent

section Pairwise

/-- The first bit is true, the second bit is true, and the bits have even sum, respectively. -/
def parityEvent (i : Fin 3) : Finset (Bool × Bool) :=
  univ.filter fun ω => ![ω.1, ω.2, ω.1 == ω.2] i

/-- Membership in each of the three events on two bits. -/
@[simp]
theorem mem_parityEvent {ω : Bool × Bool} {i : Fin 3} :
    ω ∈ parityEvent i ↔ ![ω.1, ω.2, ω.1 == ω.2] i = true := by
  simp [parityEvent]

/-- Each of the three events occurs on two of the four equally likely outcomes. -/
@[simp]
theorem measureReal_parityEvent (i : Fin 3) :
    (uniformOn (Set.univ : Set (Bool × Bool))).real (parityEvent i) = 1 / 2 := by
  have h : ∀ j, #(parityEvent j) = 2 := by decide
  rw [uniformOn_univ_real_finset, h]
  norm_num

/-- Any two distinct events of the triple are independent. -/
theorem pairwise_indepSet_parityEvent :
    Pairwise fun i j =>
      IndepSet (parityEvent i : Set (Bool × Bool)) (parityEvent j) (uniformOn Set.univ) := by
  intro i j hij
  have h : ∀ a b, a ≠ b → #(parityEvent a ∩ parityEvent b) = 1 := by decide
  apply (indepSet_iff_measure_inter_eq_mul .of_discrete .of_discrete _).mpr
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
      (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)), ENNReal.toReal_mul]
  simp only [← measureReal_def, measureReal_parityEvent, ← coe_inter]
  rw [uniformOn_univ_real_finset, h i j hij]
  norm_num

/-- When the first two events are avoided, even parity is certain. The joint probability
is `1/4`, twice the product of the probabilities. -/
theorem not_isDependencyDigraph_parityEvent_empty :
    ¬IsDependencyDigraph (uniformOn (Set.univ : Set (Bool × Bool)))
      (fun i => ↑(parityEvent i)) (fun _ => ∅) := by
  intro h
  have heq := h.measureReal_inter_biInter_compl_eq_mul (i := 2) (S := {0, 1})
    (by decide) (disjoint_empty_right _)
  have havoid : (⋂ j ∈ ({0, 1} : Finset (Fin 3)), (parityEvent j : Set (Bool × Bool))ᶜ) =
      {(false, false)} := by
    ext ⟨x, y⟩
    simp
  have hsub : {(false, false)} ⊆ (parityEvent 2 : Set (Bool × Bool)) :=
    Set.singleton_subset_iff.mpr (by decide)
  rw [havoid, Set.inter_eq_self_of_subset_right hsub, measureReal_parityEvent] at heq
  norm_num [measureReal_def, uniformOn_univ] at heq

/-- The putative lower bound `1/8` from the three weights `1/2` fails. -/
theorem measureReal_iInter_compl_parityEvent_lt_prod :
    (uniformOn (Set.univ : Set (Bool × Bool))).real (⋂ i, (parityEvent i : Set (Bool × Bool))ᶜ) <
      ∏ i : Fin 3, (1 - (uniformOn (Set.univ : Set (Bool × Bool))).real (parityEvent i)) := by
  have hcover : (⋂ i, (parityEvent i : Set (Bool × Bool))ᶜ) = ∅ := by
    ext ⟨x, y⟩
    cases x <;> cases y <;> simp [Fin.forall_fin_succ]
  norm_num [hcover]

end Pairwise

section Complementary

-- With no arcs the marginal bounds all hold, but avoiding the other event doubles
-- the chance of seeing this one. The singleton test fails for each index.
example (i : Bool) :
    (uniformOn Set.univ).real {i} = 1 / 2 ∧
      (1 / 2) * (uniformOn Set.univ).real ({!i}ᶜ : Set Bool) <
        (uniformOn Set.univ).real ({i} ∩ ({!i}ᶜ : Set Bool)) := by
  simp only [Bool.compl_singleton, Bool.not_not, Set.inter_self, measureReal_def, uniformOn_univ]
  norm_num

-- Counting the other event as a neighbour makes the digraph valid. Here d = 1 and
-- p = 1/2, so p (d + 1) = 1, yet the avoidance probability is zero.
example :
    IsDependencyDigraph (uniformOn Set.univ) (fun i : Bool => {i}) (fun i => {!i}) ∧
    (∀ i : Bool, (uniformOn Set.univ).real {i} * (#({!i} : Finset Bool) + 1 : ℝ) = 1) ∧
    uniformOn Set.univ (⋂ i : Bool, ({i}ᶜ : Set Bool)) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · refine isDependencyDigraph_iff.mpr fun i => ?_
    have hempty : {j : Bool | j ≠ i ∧ j ∉ ({!i} : Finset Bool)} = ∅ := by
      ext j
      cases i <;> cases j <;> simp
    rw [hempty, Set.image_empty, generateFrom_empty]
    exact indep_bot_right _
  · intro i
    rw [measureReal_def, uniformOn_univ]
    norm_num
  · rw [← Set.compl_iUnion, Set.iUnion_of_singleton, Set.compl_univ, measure_empty]

end Complementary

end TauCeti.Examples.LovaszLocalLemma
