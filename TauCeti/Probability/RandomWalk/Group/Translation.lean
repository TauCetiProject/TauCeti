/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.RandomWalk
public import TauCeti.Probability.MarkovChain.MarkovProperty
public import TauCeti.Probability.Process.Tail.ShiftInvariant
import TauCeti.Probability.Process.Tail.Comap

/-!
# Left translation of the path law of a random walk

The random walk with increment law `μ` multiplies its position on the right by independent
increments of law `μ` (`MeasureTheory.Measure.multiplicativeWalk`). Multiplying every position on
the left by a fixed `x` therefore gives again a walk with the same increments. On path space this
says that the coordinatewise left translation `ω ↦ (x * ω n)ₙ` carries the path law `ℙ_ν` of the
walk started from the law `ν` to the path law started from the translate `ν.map (x * ·)`. In
particular, the walk started at `x` is the left translate by `x` of the walk started at `1`.

Coordinatewise left translation pulls tail events back to tail events, because it acts on each
coordinate separately, and it pulls shift-invariant events back to shift-invariant events, because
it commutes with the shift. On a group it is invertible, so images of such events are again such
events. Hence whether a σ-algebra of path space that is preserved by these translations is trivial
under the walk (each of its events has probability `0` or `1`) does not depend on where the walk
starts. This holds for the tail σ-algebra and for the shift-invariant σ-algebra. A zero-one law
proved for the walk started at the identity, where the path law is described by the convolution
powers of `μ`, therefore holds from every starting point.

## Main results

All declarations are in the namespace `MeasureTheory.Measure`.

* `markovChainLaw_multiplicativeWalk_map_mul_left`: the coordinatewise left
  translate by `x` of the path law from `ν` is the path law from `ν.map (x * ·)`.
* `markovChainLaw_dirac_multiplicativeWalk_map_mul_left`: the coordinatewise left translate by `x`
  of the path law from the point `y` is the path law from `x * y`.
* `markovChainLaw_dirac_multiplicativeWalk_eq_map`: the path law from `x`
  is the coordinatewise left translate by `x` of the path law from `1`.
* `markovChainLaw_map_mul_left_multiplicativeWalk_apply`: on a group, the
  same identity evaluated at an arbitrary, not necessarily measurable, set of paths.
* `forall_markovChainLaw_map_mul_left_multiplicativeWalk_eq_zero_or_one_iff`
  and `forall_markovChainLaw_dirac_multiplicativeWalk_eq_zero_or_one_iff`:
  on a group, a σ-algebra of path space preserved by coordinatewise left translations is trivial
  under the walk from `ν.map (x * ·)` exactly when it is trivial under the walk from `ν`, and
  trivial under the walk from `x` exactly when it is trivial under the walk from `y`.
* `forall_pathTail_markovChainLaw_dirac_multiplicativeWalk_eq_zero_or_one_iff` and
  `forall_invariants_markovChainLaw_dirac_multiplicativeWalk_eq_zero_or_one_iff`:
  the tail σ-algebra, and the shift-invariant σ-algebra, are trivial under the walk from `x`
  exactly when they are trivial under the walk from `y`.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  Chapter 14, for random walks on groups and the tail and invariant σ-algebras of their paths; the
  change of starting point is used in §14.2, proof of Theorem 14.20.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability

namespace MeasureTheory.Measure

section Semigroup

variable {α : Type*} [MeasurableSpace α] [Semigroup α] [MeasurableMul₂ α]
  (μ : Measure α) [IsProbabilityMeasure μ]

/-- **Left translation of a random walk.** Multiplying every position of the walk on the left by
`x` carries the path law of the walk started from `ν` to the path law of the walk started from the
left translate of `ν` by `x`. -/
@[to_additive markovChainLaw_additiveWalk_map_add_left
  /-- **Translation of a random walk.** Adding `x` to every position of the walk carries the
  path law of the walk started from `ν` to the path law of the walk started from the translate of
  `ν` by `x`. -/]
theorem markovChainLaw_multiplicativeWalk_map_mul_left (ν : Measure α) (x : α) :
    (markovChainLaw ν μ.multiplicativeWalk).map (fun ω n => x * ω n) =
      markovChainLaw (ν.map (x * ·)) μ.multiplicativeWalk :=
  ν.markovChainLaw_map_comp _ _ (measurable_const_mul x) (μ.multiplicativeWalk_map_mul_left x)

/-- **Left translation of a random walk started from a point.** Multiplying every position of the
walk on the left by `x` carries the path law of the walk started at `y` to the path law of the walk
started at `x * y`. -/
@[to_additive markovChainLaw_dirac_additiveWalk_map_add_left
  /-- **Translation of a random walk started from a point.** Adding `x` to every position of the
  walk carries the path law of the walk started at `y` to the path law of the walk started at
  `x + y`. -/]
theorem markovChainLaw_dirac_multiplicativeWalk_map_mul_left (x y : α) :
    (markovChainLaw (dirac y) μ.multiplicativeWalk).map (fun ω n => x * ω n) =
      markovChainLaw (dirac (x * y)) μ.multiplicativeWalk := by
  rw [markovChainLaw_multiplicativeWalk_map_mul_left, map_dirac' (measurable_const_mul x)]

end Semigroup

section Monoid

variable {α : Type*} [MeasurableSpace α] [Monoid α] [MeasurableMul₂ α]
  (μ : Measure α) [IsProbabilityMeasure μ]

/-- The random walk started at `x` is the left translate by `x` of the random walk started at the
identity. -/
@[to_additive markovChainLaw_dirac_additiveWalk_eq_map
  /-- The random walk started at `x` is the translate by `x` of the random walk started at
  zero. -/]
theorem markovChainLaw_dirac_multiplicativeWalk_eq_map (x : α) :
    markovChainLaw (dirac x) μ.multiplicativeWalk =
      (markovChainLaw (dirac 1) μ.multiplicativeWalk).map (fun ω n => x * ω n) := by
  rw [markovChainLaw_dirac_multiplicativeWalk_map_mul_left, mul_one]

end Monoid

section Group

variable {G : Type*} [MeasurableSpace G] [Group G] [MeasurableMul₂ G]
  (μ : Measure G) [IsProbabilityMeasure μ]

/-- On a group, the walk started from the left translate of `ν` by `x` gives every set `A` of
paths, measurable or not, the probability that the walk started from `ν` gives to its preimage
under the coordinatewise left translation `ω ↦ (x * ω n)ₙ`. -/
@[to_additive markovChainLaw_map_add_left_additiveWalk_apply
  /-- On an additive group, the walk started from the translate of `ν` by `x` gives every set
  `A` of paths, measurable or not, the probability that the walk started from `ν` gives to its
  preimage under the coordinatewise translation `ω ↦ (x + ω n)ₙ`. -/]
theorem markovChainLaw_map_mul_left_multiplicativeWalk_apply (ν : Measure G) (x : G)
    (A : Set (ℕ → G)) :
    markovChainLaw (ν.map (x * ·)) μ.multiplicativeWalk A =
      markovChainLaw ν μ.multiplicativeWalk ((fun ω n => x * ω n) ⁻¹' A) := by
  -- The measurable equivalence `e` acts on each coordinate by `x * ·`, so its pushforwards can
  -- be evaluated at arbitrary sets.
  let e := MeasurableEquiv.piCongrRight fun _ : ℕ => MeasurableEquiv.mulLeft x
  have he : ⇑e = fun ω n => x * ω n := rfl
  rw [← markovChainLaw_multiplicativeWalk_map_mul_left, ← he]
  exact e.map_apply A

/-- **Triviality is invariant under left translation of the initial law.** Let `m` be a σ-algebra
of path space for which every coordinatewise left translation `ω ↦ (x * ω n)ₙ` is measurable. Then
every event of `m` has probability `0` or `1` under the walk started from the left translate of `ν`
by `x` exactly when this holds under the walk started from `ν`. -/
@[to_additive forall_markovChainLaw_map_add_left_additiveWalk_eq_zero_or_one_iff
  /-- **Triviality is invariant under translation of the initial law.** Let `m` be a σ-algebra
  of path space for which every coordinatewise translation `ω ↦ (x + ω n)ₙ` is measurable. Then
  every event of `m` has probability `0` or `1` under the walk started from the translate of `ν` by
  `x` exactly when this holds under the walk started from `ν`. -/]
theorem forall_markovChainLaw_map_mul_left_multiplicativeWalk_eq_zero_or_one_iff
    {m : MeasurableSpace (ℕ → G)}
    (htrans : ∀ x : G, Measurable[m, m] fun (ω : ℕ → G) n => x * ω n) (ν : Measure G) (x : G) :
    (∀ A, MeasurableSet[m] A → markovChainLaw (ν.map (x * ·)) μ.multiplicativeWalk A = 0 ∨
        markovChainLaw (ν.map (x * ·)) μ.multiplicativeWalk A = 1) ↔
      ∀ A, MeasurableSet[m] A → markovChainLaw ν μ.multiplicativeWalk A = 0 ∨
        markovChainLaw ν μ.multiplicativeWalk A = 1 := by
  -- Triviality passes from the walk started from `ν'` to the walk started from its translate.
  have key (ν' : Measure G) (y : G)
      (h : ∀ A, MeasurableSet[m] A → markovChainLaw ν' μ.multiplicativeWalk A = 0 ∨
        markovChainLaw ν' μ.multiplicativeWalk A = 1) (A : Set (ℕ → G))
      (hA : MeasurableSet[m] A) :
      markovChainLaw (ν'.map (y * ·)) μ.multiplicativeWalk A = 0 ∨
        markovChainLaw (ν'.map (y * ·)) μ.multiplicativeWalk A = 1 := by
    rw [markovChainLaw_map_mul_left_multiplicativeWalk_apply]
    exact h _ (htrans y hA)
  refine ⟨fun h A hA => ?_, fun h => key ν x h⟩
  -- Translating back by `x⁻¹` recovers the walk started from `ν`.
  have hν : (ν.map (x * ·)).map (x⁻¹ * ·) = ν := by
    rw [map_map (measurable_const_mul _) (measurable_const_mul _)]
    simp [Function.comp_def]
  simpa only [hν] using key _ x⁻¹ h A hA

/-- **Triviality does not depend on the starting point.** Let `m` be a σ-algebra of path space for
which every coordinatewise left translation `ω ↦ (x * ω n)ₙ` is measurable. Then every event of
`m` has probability `0` or `1` under the walk started at `x` exactly when this holds under the
walk started at `y`. -/
@[to_additive forall_markovChainLaw_dirac_additiveWalk_eq_zero_or_one_iff
  /-- **Triviality does not depend on the starting point.** Let `m` be a σ-algebra of path space
  for which every coordinatewise translation `ω ↦ (x + ω n)ₙ` is measurable. Then every event of
  `m` has probability `0` or `1` under the walk started at `x` exactly when this holds under the
  walk started at `y`. -/]
theorem forall_markovChainLaw_dirac_multiplicativeWalk_eq_zero_or_one_iff
    {m : MeasurableSpace (ℕ → G)}
    (htrans : ∀ x : G, Measurable[m, m] fun (ω : ℕ → G) n => x * ω n) (x y : G) :
    (∀ A, MeasurableSet[m] A → markovChainLaw (dirac x) μ.multiplicativeWalk A = 0 ∨
        markovChainLaw (dirac x) μ.multiplicativeWalk A = 1) ↔
      ∀ A, MeasurableSet[m] A → markovChainLaw (dirac y) μ.multiplicativeWalk A = 0 ∨
        markovChainLaw (dirac y) μ.multiplicativeWalk A = 1 := by
  have hx : dirac x = (dirac y).map ((x * y⁻¹) * ·) := by
    rw [map_dirac' (measurable_const_mul _), inv_mul_cancel_right]
  rw [hx]
  exact forall_markovChainLaw_map_mul_left_multiplicativeWalk_eq_zero_or_one_iff μ htrans _ _

/-- **The tail σ-algebra is trivial from every start or from none.** For a random walk on a group,
every tail event has probability `0` or `1` under the walk started at `x` exactly when this holds
under the walk started at `y`. -/
@[to_additive forall_pathTail_markovChainLaw_dirac_additiveWalk_eq_zero_or_one_iff
  /-- **The tail σ-algebra is trivial from every start or from none.** For a random walk on an
  additive group, every tail event has probability `0` or `1` under the walk started at `x`
  exactly when this holds under the walk started at `y`. -/]
theorem forall_pathTail_markovChainLaw_dirac_multiplicativeWalk_eq_zero_or_one_iff (x y : G) :
    (∀ A, MeasurableSet[pathTail G] A → markovChainLaw (dirac x) μ.multiplicativeWalk A = 0 ∨
        markovChainLaw (dirac x) μ.multiplicativeWalk A = 1) ↔
      ∀ A, MeasurableSet[pathTail G] A → markovChainLaw (dirac y) μ.multiplicativeWalk A = 0 ∨
        markovChainLaw (dirac y) μ.multiplicativeWalk A = 1 :=
  forall_markovChainLaw_dirac_multiplicativeWalk_eq_zero_or_one_iff μ
    (fun z => measurable_pathTail_comp (measurable_const_mul z)) x y

/-- **The shift-invariant σ-algebra is trivial from every start or from none.** For a random walk
on a group, every shift-invariant event has probability `0` or `1` under the walk started at `x`
exactly when this holds under the walk started at `y`. -/
@[to_additive forall_invariants_markovChainLaw_dirac_additiveWalk_eq_zero_or_one_iff
  /-- **The shift-invariant σ-algebra is trivial from every start or from none.** For a random
  walk on an additive group, every shift-invariant event has probability `0` or `1` under the
  walk started at `x` exactly when this holds under the walk started at `y`. -/]
theorem forall_invariants_markovChainLaw_dirac_multiplicativeWalk_eq_zero_or_one_iff
    (x y : G) :
    (∀ A, MeasurableSet[MeasurableSpace.invariants (shift G)] A →
        markovChainLaw (dirac x) μ.multiplicativeWalk A = 0 ∨
          markovChainLaw (dirac x) μ.multiplicativeWalk A = 1) ↔
      ∀ A, MeasurableSet[MeasurableSpace.invariants (shift G)] A →
        markovChainLaw (dirac y) μ.multiplicativeWalk A = 0 ∨
          markovChainLaw (dirac y) μ.multiplicativeWalk A = 1 :=
  -- Coordinatewise left translation commutes with the shift.
  forall_markovChainLaw_dirac_multiplicativeWalk_eq_zero_or_one_iff μ
    (fun z => MeasurableSpace.measurable_invariants_of_semiconj (by fun_prop) fun _ => rfl) x y

end Group

end MeasureTheory.Measure
