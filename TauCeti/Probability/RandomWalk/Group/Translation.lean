/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.MarkovProperty
public import TauCeti.Probability.MarkovChain.RandomWalk
public import TauCeti.Probability.Process.Tail.ShiftInvariant

/-!
# Translating the starting point of a random walk

The random walk `Measure.multiplicativeWalk μ` moves from `a` to `a * b` with `b ∼ μ`, so it
multiplies on the right, and left multiplication by a fixed `x` commutes with its steps. Hence the
walk started from `x * y` is the image of the walk started from `y` under left multiplication by
`x` in every coordinate. On a group every state is a left translate of every other, so a question
about the path law of the walk from one state is a question about the path law from any state.

Left multiplication in every coordinate commutes with the shift of path space, so it pulls tail
events back to tail events and shift-invariant events back to shift-invariant events. Therefore
the path tail σ-algebra, and the shift-invariant σ-algebra, is trivial for the walk from one state
exactly when it is trivial for the walk from any other state. Criteria for the Liouville property
of a random walk on a group, such as the theorem of Kaimanovich, Vershik and Derriennic, are proved
for the walk from the identity and transferred to every starting state in this way.

## Main results

* `MeasureTheory.Measure.map_mul_left_markovChainLaw_multiplicativeWalk`: the image of the walk
  started from a law `ν` under left multiplication by `x` is the walk started from the translate
  of `ν`; `map_mul_left_markovChainLaw_multiplicativeWalk_dirac` is the case of a point start.
* `Measure.forall_pathTail_markovChainLaw_multiplicativeWalk_dirac_eq_zero_or_one_iff`: on a
  group, the tail σ-algebra is trivial for the walk from `x` iff it is trivial from `y`.
* `Measure.forall_invariants_markovChainLaw_multiplicativeWalk_dirac_eq_zero_or_one_iff`: the
  same for the shift-invariant σ-algebra.

Each result has an additive form for `Measure.additiveWalk`.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  §14.2, proof of Theorem 14.20.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability

namespace MeasureTheory.Measure

section Semigroup

variable {M : Type*} [MeasurableSpace M] [Semigroup M] [MeasurableMul₂ M]

/-- **Translating the start of a random walk.** Left multiplication by `x` in every coordinate
carries the walk with step law `μ` started from the law `ν` to the walk started from the
translate of `ν` by `x`, because the walk multiplies by its steps on the right. -/
@[to_additive map_add_left_markovChainLaw_additiveWalk
  /-- **Translating the start of a random walk.** Adding `x` in every coordinate carries the walk
  with step law `μ` started from the law `ν` to the walk started from the translate of `ν` by
  `x`. -/]
theorem map_mul_left_markovChainLaw_multiplicativeWalk (μ : Measure M) [IsProbabilityMeasure μ]
    (ν : Measure M) (x : M) :
    (markovChainLaw ν μ.multiplicativeWalk).map (fun ω n => x * ω n) =
      markovChainLaw (ν.map (x * ·)) μ.multiplicativeWalk := by
  refine ν.markovChainLaw_map_comp _ _ (measurable_const_mul x) fun y => ?_
  rw [multiplicativeWalk_apply, multiplicativeWalk_apply,
    map_map (measurable_const_mul x) (measurable_const_mul y)]
  simp only [Function.comp_def, mul_assoc]

/-- **Translating the start of a random walk, from a point.** Left multiplication by `x` in every
coordinate carries the walk started from `y` to the walk started from `x * y`. -/
@[to_additive map_add_left_markovChainLaw_additiveWalk_dirac
  /-- **Translating the start of a random walk, from a point.** Adding `x` in every coordinate
  carries the walk started from `y` to the walk started from `x + y`. -/]
theorem map_mul_left_markovChainLaw_multiplicativeWalk_dirac (μ : Measure M)
    [IsProbabilityMeasure μ] (x y : M) :
    (markovChainLaw (dirac y) μ.multiplicativeWalk).map (fun ω n => x * ω n) =
      markovChainLaw (dirac (x * y)) μ.multiplicativeWalk := by
  rw [map_mul_left_markovChainLaw_multiplicativeWalk, map_dirac' (measurable_const_mul x)]

end Semigroup

section Group

variable {G : Type*} [MeasurableSpace G] [Group G] [MeasurableMul₂ G]

/-- Triviality of a σ-algebra `m` on path space passes from the walk started at `y` to the walk
started at `x`, provided left multiplication in every coordinate pulls `m`-events back to
`m`-events. -/
@[to_additive markovChainLaw_additiveWalk_dirac_eq_zero_or_one_of_forall
  /-- Triviality of a σ-algebra `m` on path space passes from the walk started at `y` to the walk
  started at `x`, provided adding a constant in every coordinate pulls `m`-events back to
  `m`-events. -/]
private theorem markovChainLaw_multiplicativeWalk_dirac_eq_zero_or_one_of_forall
    {m : MeasurableSpace (ℕ → G)} (hm : m ≤ MeasurableSpace.pi)
    (hmul : ∀ g : G, Measurable[m, m] fun (ω : ℕ → G) n => g * ω n)
    (μ : Measure G) [IsProbabilityMeasure μ] {x y : G}
    (h : ∀ A, MeasurableSet[m] A →
      markovChainLaw (dirac y) μ.multiplicativeWalk A = 0 ∨
        markovChainLaw (dirac y) μ.multiplicativeWalk A = 1)
    {A : Set (ℕ → G)} (hA : MeasurableSet[m] A) :
    markovChainLaw (dirac x) μ.multiplicativeWalk A = 0 ∨
      markovChainLaw (dirac x) μ.multiplicativeWalk A = 1 := by
  rw [← inv_mul_cancel_right x y, ← map_mul_left_markovChainLaw_multiplicativeWalk_dirac,
    map_apply (by fun_prop) (hm A hA)]
  exact h _ (hmul _ hA)

/-- **Triviality of the tail σ-algebra of a random walk on a group does not depend on the start.**
The path tail σ-algebra is trivial for the walk started from `x` exactly when it is trivial for the
walk started from `y`. -/
@[to_additive forall_pathTail_markovChainLaw_additiveWalk_dirac_eq_zero_or_one_iff
  /-- **Triviality of the tail σ-algebra of a random walk on an additive group does not depend on
  the start.** The path tail σ-algebra is trivial for the walk started from `x` exactly when it is
  trivial for the walk started from `y`. -/]
theorem forall_pathTail_markovChainLaw_multiplicativeWalk_dirac_eq_zero_or_one_iff (μ : Measure G)
    [IsProbabilityMeasure μ] (x y : G) :
    (∀ A, MeasurableSet[pathTail G] A →
      markovChainLaw (dirac x) μ.multiplicativeWalk A = 0 ∨
        markovChainLaw (dirac x) μ.multiplicativeWalk A = 1) ↔
    (∀ A, MeasurableSet[pathTail G] A →
      markovChainLaw (dirac y) μ.multiplicativeWalk A = 0 ∨
        markovChainLaw (dirac y) μ.multiplicativeWalk A = 1) := by
  have hm : pathTail G ≤ MeasurableSpace.pi :=
    tailProcess_le_ambient 0 fun k _ => measurable_pi_apply k
  have hmul (g : G) : Measurable[pathTail G, pathTail G] fun (ω : ℕ → G) n => g * ω n :=
    measurable_pathTail_of_semiconj (by fun_prop) fun _ => rfl
  exact ⟨fun h _ hA =>
      markovChainLaw_multiplicativeWalk_dirac_eq_zero_or_one_of_forall hm hmul μ h hA,
    fun h _ hA => markovChainLaw_multiplicativeWalk_dirac_eq_zero_or_one_of_forall hm hmul μ h hA⟩

/-- **Triviality of the shift-invariant σ-algebra of a random walk on a group does not depend on
the start.** The shift-invariant σ-algebra of path space is trivial for the walk started from `x`
exactly when it is trivial for the walk started from `y`. -/
@[to_additive forall_invariants_markovChainLaw_additiveWalk_dirac_eq_zero_or_one_iff
  /-- **Triviality of the shift-invariant σ-algebra of a random walk on an additive group does not
  depend on the start.** The shift-invariant σ-algebra of path space is trivial for the walk
  started from `x` exactly when it is trivial for the walk started from `y`. -/]
theorem forall_invariants_markovChainLaw_multiplicativeWalk_dirac_eq_zero_or_one_iff (μ : Measure G)
    [IsProbabilityMeasure μ] (x y : G) :
    (∀ A, MeasurableSet[MeasurableSpace.invariants (shift G)] A →
      markovChainLaw (dirac x) μ.multiplicativeWalk A = 0 ∨
        markovChainLaw (dirac x) μ.multiplicativeWalk A = 1) ↔
    (∀ A, MeasurableSet[MeasurableSpace.invariants (shift G)] A →
      markovChainLaw (dirac y) μ.multiplicativeWalk A = 0 ∨
        markovChainLaw (dirac y) μ.multiplicativeWalk A = 1) := by
  have hm := MeasurableSpace.invariants_le (shift G)
  have hmul (g : G) : Measurable[MeasurableSpace.invariants (shift G),
      MeasurableSpace.invariants (shift G)] fun (ω : ℕ → G) n => g * ω n :=
    MeasurableSpace.measurable_invariants_of_semiconj (by fun_prop) fun _ => rfl
  exact ⟨fun h _ hA =>
      markovChainLaw_multiplicativeWalk_dirac_eq_zero_or_one_of_forall hm hmul μ h hA,
    fun h _ hA => markovChainLaw_multiplicativeWalk_dirac_eq_zero_or_one_of_forall hm hmul μ h hA⟩

end Group

end MeasureTheory.Measure
