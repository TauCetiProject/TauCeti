/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import TauCeti.MeasureTheory.Constructions.BorelSpace.MvPolynomial

/-!
# Bisection of measures and finite sets by polynomials

A polynomial `f` *bisects* a measure `μ` on `σ → R` when each of its two open sides,
`MvPolynomial.posSet f` and `MvPolynomial.negSet f`, carries at most half of the total mass of
`μ`; it bisects a finite set `S` when each open side contains at most half of the points of `S`.
The mass on the zero set of `f` is not counted on either side. This inequality form, rather than
equality of the two sides, is the right notion for measures with atoms and for finite sets: on
`ℝ` the polynomial `x` bisects the three points `-1, 0, 1`, with one point on each side.

The polynomial ham sandwich theorem of Stone and Tukey provides, for few enough measures, one
nonzero polynomial of bounded degree bisecting all of them, and polynomial partitioning iterates
it on the pieces cut out by previous polynomials.

## Main declarations

* `MvPolynomial.Bisects f μ`: `f` bisects the measure `μ`.
* `MvPolynomial.BisectsFinset f S`: `f` bisects the finite set `S`.
* `MvPolynomial.bisectsFinset_iff_bisects_sum_dirac`: bisecting a finite set is bisecting its
  counting measure `∑ x ∈ S, dirac x`, which gives each set the number of points of `S` in it
  (`TauCeti.sum_dirac_apply_eq_card_filter`).
* `MvPolynomial.bisects_iff_measure_posSet_eq_measure_negSet`: for a finite measure that does not
  charge the zero set, bisecting means that the two open sides have equal measure.
* `MvPolynomial.Bisects.neg`, `MvPolynomial.Bisects.smul`, `MvPolynomial.bisects_zero`: bisection
  is preserved by nonzero scalars, and the zero polynomial bisects every measure; likewise
  `MvPolynomial.BisectsFinset.neg`, `MvPolynomial.BisectsFinset.smul` and
  `MvPolynomial.bisectsFinset_zero` for finite sets.

## References

* Larry Guth and Nets Hawk Katz, *On the Erdős distinct distances problem in the plane*,
  Ann. of Math. 181 (2015), §4.
* Haim Kaplan, Jiří Matoušek and Micha Sharir, *Simple proofs of classical theorems in discrete
  geometry via the Guth–Katz polynomial partitioning technique*, Discrete Comput. Geom. 48 (2012),
  §2.
-/

public section

open MeasureTheory Set
open scoped ENNReal Finset

namespace TauCeti

/-- The counting measure `∑ x ∈ S, dirac x` of a finite set `S` gives each set `A` the number of
points of `S` in `A`. -/
theorem sum_dirac_apply_eq_card_filter {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (S : Finset X) (A : Set X) [DecidablePred (· ∈ A)] :
    (∑ x ∈ S, Measure.dirac x) A = #{x ∈ S | x ∈ A} := by
  simp [Measure.dirac_apply, Set.indicator_apply]

end TauCeti

namespace MvPolynomial

variable {σ R : Type*}

section Defs

variable [CommSemiring R]

/-- The polynomial `f` bisects the measure `μ`: each of the open sides `posSet f` and `negSet f`
has at most half of the total mass of `μ`. -/
structure Bisects [LT R] {_ : MeasurableSpace (σ → R)} (f : MvPolynomial σ R)
    (μ : Measure (σ → R)) : Prop where
  /-- The positive side of `f` has at most half of the mass. -/
  two_mul_measure_posSet_le : 2 * μ (posSet f) ≤ μ univ
  /-- The negative side of `f` has at most half of the mass. -/
  two_mul_measure_negSet_le : 2 * μ (negSet f) ≤ μ univ

/-- The polynomial `f` bisects the finite set `S`: at most half of the points of `S` lie where `f`
is positive, and at most half lie where `f` is negative. -/
structure BisectsFinset [LT R] [DecidableLT R] (f : MvPolynomial σ R) (S : Finset (σ → R)) :
    Prop where
  /-- At most half of the points of `S` lie where `f` is positive. -/
  two_mul_card_pos_le : 2 * #{x ∈ S | 0 < eval x f} ≤ #S
  /-- At most half of the points of `S` lie where `f` is negative. -/
  two_mul_card_neg_le : 2 * #{x ∈ S | eval x f < 0} ≤ #S

theorem bisects_iff [LT R] {_ : MeasurableSpace (σ → R)} {f : MvPolynomial σ R}
    {μ : Measure (σ → R)} :
    Bisects f μ ↔ 2 * μ (posSet f) ≤ μ univ ∧ 2 * μ (negSet f) ≤ μ univ :=
  ⟨fun h => ⟨h.two_mul_measure_posSet_le, h.two_mul_measure_negSet_le⟩, fun h => ⟨h.1, h.2⟩⟩

theorem bisectsFinset_iff [LT R] [DecidableLT R] {f : MvPolynomial σ R} {S : Finset (σ → R)} :
    BisectsFinset f S ↔
      2 * #{x ∈ S | 0 < eval x f} ≤ #S ∧ 2 * #{x ∈ S | eval x f < 0} ≤ #S :=
  ⟨fun h => ⟨h.two_mul_card_pos_le, h.two_mul_card_neg_le⟩, fun h => ⟨h.1, h.2⟩⟩

/-- A polynomial bisects a finite set exactly when it bisects the counting measure of the set,
the sum of the Dirac masses at its points. -/
theorem bisectsFinset_iff_bisects_sum_dirac [LT R] [DecidableLT R] [MeasurableSpace (σ → R)]
    [MeasurableSingletonClass (σ → R)] {f : MvPolynomial σ R} {S : Finset (σ → R)} :
    BisectsFinset f S ↔ Bisects f (∑ x ∈ S, Measure.dirac x) := by
  classical
  rw [bisectsFinset_iff, bisects_iff, TauCeti.sum_dirac_apply_eq_card_filter,
    TauCeti.sum_dirac_apply_eq_card_filter, TauCeti.sum_dirac_apply_eq_card_filter]
  simp only [mem_posSet, mem_negSet, mem_univ, Finset.filter_true]
  norm_cast

/-- The zero polynomial bisects every measure, since both of its open sides are empty. This is
why the bisection theorems ask for a nonzero polynomial. -/
@[simp]
theorem bisects_zero [Preorder R] {_ : MeasurableSpace (σ → R)} (μ : Measure (σ → R)) :
    Bisects (0 : MvPolynomial σ R) μ :=
  ⟨by simp, by simp⟩

/-- The zero polynomial bisects every finite set. -/
@[simp]
theorem bisectsFinset_zero [Preorder R] [DecidableLT R] (S : Finset (σ → R)) :
    BisectsFinset (0 : MvPolynomial σ R) S :=
  ⟨by simp, by simp⟩

end Defs

section Ring

variable [CommRing R] {_ : MeasurableSpace (σ → R)} {f : MvPolynomial σ R} {μ : Measure (σ → R)}

section PartialOrder

variable [PartialOrder R] [IsOrderedAddMonoid R]

theorem Bisects.neg (h : Bisects f μ) : Bisects (-f) μ :=
  ⟨by simpa using h.two_mul_measure_negSet_le, by simpa using h.two_mul_measure_posSet_le⟩

@[simp]
theorem bisects_neg_iff : Bisects (-f) μ ↔ Bisects f μ :=
  ⟨fun h => by simpa using h.neg, Bisects.neg⟩

theorem BisectsFinset.neg [DecidableLT R] {S : Finset (σ → R)} (h : BisectsFinset f S) :
    BisectsFinset (-f) S :=
  ⟨by simpa using h.two_mul_card_neg_le, by simpa using h.two_mul_card_pos_le⟩

@[simp]
theorem bisectsFinset_neg_iff [DecidableLT R] {S : Finset (σ → R)} :
    BisectsFinset (-f) S ↔ BisectsFinset f S :=
  ⟨fun h => by simpa using h.neg, BisectsFinset.neg⟩

end PartialOrder

variable [LinearOrder R] [IsStrictOrderedRing R] {c : R}

theorem bisects_smul_iff (hc : c ≠ 0) : Bisects (c • f) μ ↔ Bisects f μ := by
  rcases hc.lt_or_gt with hc | hc
  · simp only [bisects_iff, posSet_smul_of_neg hc, negSet_smul_of_neg hc, and_comm]
  · simp only [bisects_iff, posSet_smul_of_pos hc, negSet_smul_of_pos hc]

theorem Bisects.smul (h : Bisects f μ) (hc : c ≠ 0) : Bisects (c • f) μ :=
  (bisects_smul_iff hc).2 h

theorem bisectsFinset_smul_iff [DecidableLT R] {S : Finset (σ → R)} (hc : c ≠ 0) :
    BisectsFinset (c • f) S ↔ BisectsFinset f S := by
  rcases hc.lt_or_gt with hc | hc
  · simp [bisectsFinset_iff, smul_eval, mul_pos_iff, mul_neg_iff, hc, hc.not_gt, and_comm]
  · simp [bisectsFinset_iff, smul_eval, mul_neg_iff, hc, hc.not_gt]

theorem BisectsFinset.smul [DecidableLT R] {S : Finset (σ → R)} (h : BisectsFinset f S)
    (hc : c ≠ 0) : BisectsFinset (c • f) S :=
  (bisectsFinset_smul_iff hc).2 h

end Ring

section Measure

variable [CommSemiring R] [TopologicalSpace R] [IsTopologicalSemiring R] [LinearOrder R]
  [OrderClosedTopology R] [MeasurableSpace (σ → R)] [OpensMeasurableSpace (σ → R)]

/-- If a finite measure does not charge the zero set of `f`, then `f` bisects it exactly when its
two open sides have equal measure. -/
theorem bisects_iff_measure_posSet_eq_measure_negSet {f : MvPolynomial σ R}
    {μ : Measure (σ → R)} [IsFiniteMeasure μ] (hf : μ (zeroSet f) = 0) :
    Bisects f μ ↔ μ (posSet f) = μ (negSet f) := by
  have huniv : μ univ = μ (posSet f) + μ (negSet f) := by
    rw [← measure_add_measure_compl (measurableSet_zeroSet f), hf, zero_add, compl_zeroSet,
      measure_union (disjoint_posSet_negSet f) (measurableSet_negSet f)]
  rw [bisects_iff, huniv, two_mul, two_mul, ENNReal.add_le_add_iff_left (measure_ne_top _ _),
    ENNReal.add_le_add_iff_right (measure_ne_top _ _), le_antisymm_iff]

end Measure

/-! On the line, `x` bisects `{-1, 0, 1}` with one point on each side, but not `{1, 2}`, which
the polynomial `2x - 3` bisects. -/

example : BisectsFinset (X 0 : MvPolynomial (Fin 1) ℤ) {![-1], ![0], ![1]} := by
  simp [bisectsFinset_iff, Finset.filter_insert, Finset.filter_singleton]

example : ¬BisectsFinset (X 0 : MvPolynomial (Fin 1) ℤ) {![1], ![2]} := by
  simp [bisectsFinset_iff, Finset.filter_insert]

example : BisectsFinset (2 • X 0 - 3 : MvPolynomial (Fin 1) ℤ) {![1], ![2]} := by
  simp [bisectsFinset_iff, Finset.filter_insert, Finset.filter_singleton]

end MvPolynomial
