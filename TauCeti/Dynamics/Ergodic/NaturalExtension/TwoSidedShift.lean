/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.NaturalExtension.HistoryLaw
public import TauCeti.Dynamics.SymbolicDynamics.Basic
public import TauCeti.MeasureTheory.Constructions.FullShift.Shift
public import TauCeti.Probability.Process.PathLaw.Basic
public import TauCeti.Probability.Ergodic.Bernoulli.Shift
import TauCeti.Probability.ProductMeasure

/-!
# Histories of the one-sided shift are two-sided paths

A compatible backward history of the one-sided shift `TauCeti.Probability.shift A` on `ℕ → A` is a
sequence of one-sided paths `x k` with `x (k + 1) (n + 1) = x k n`; it is the same thing as one
two-sided path `y : ℤ → A`, read from time `-k` onward in its `k`-th coordinate,
`x k n = y (n - k)`. This file builds that correspondence as an everywhere-defined measurable
equivalence `TauCeti.twoSidedPathHistory`, from `ℤ → A` to
`NaturalExtensionSpace (Probability.shift A)`, which conjugates the two-sided shift
`SymbolicDynamics.FullShift.shift 1` to the forward map of histories and sends a path to its
restriction to `ℕ` under the present projection.

For a probability `ν` on `ℤ → A` invariant under the two-sided shift, its restriction to `ℕ`
(read from any coordinate, `TauCeti.restrictNat`) is invariant under the one-sided shift
(`TauCeti.measurePreserving_shift_map_restrictNat`), and on a standard Borel alphabet the
equivalence carries `ν` to the history law of that restriction
(`TauCeti.measurePreserving_twoSidedPathHistory`): the natural extension of the one-sided shift of
`ν` is the two-sided shift of `ν`. This applies to the Bernoulli laws.

Conversely, every probability `μ` on `ℕ → A` invariant under the one-sided shift has a two-sided
law `TauCeti.twoSidedLaw hT` on `ℤ → A`: the history law of its one-sided shift, read on two-sided
paths. It is invariant under the two-sided shift, restricts to `μ` on `ℕ`, and is the only such
measure (`TauCeti.eq_twoSidedLaw`).

## Main definitions

* `TauCeti.twoSidedPathHistory`: the measurable equivalence between two-sided paths and histories
  of the one-sided shift.
* `TauCeti.twoSidedLaw hT`: the two-sided law of a shift-invariant probability on `ℕ → A`.

## Main results

* `TauCeti.naturalExtensionForward_twoSidedPathHistory`: the conjugacy of the shifts.
* `TauCeti.naturalExtensionProjection_twoSidedPathHistory`: the present of the history of `y` is
  the restriction of `y` to `ℕ`.
* `TauCeti.measurePreserving_twoSidedPathHistory`: the equivalence carries every shift-invariant
  probability to the history law of its restriction.
* `TauCeti.measurePreserving_shift_twoSidedLaw`, `TauCeti.map_restrictNat_twoSidedLaw`,
  `TauCeti.eq_twoSidedLaw`: the two-sided law is shift-invariant, restricts to `μ`, and is
  characterized by these two properties.
* `TauCeti.measurePreserving_twoSidedPathHistory_infinitePi`: the case of an i.i.d. law.
-/

public section

open MeasureTheory

namespace TauCeti

open SymbolicDynamics.FullShift

variable {A : Type*} [MeasurableSpace A]

omit [MeasurableSpace A] in
/-- The coordinates of a history of the one-sided shift are constant along diagonals:
`x (k + j) (n + j) = x k n`. -/
theorem naturalExtensionCoordinate_add_apply_add (x : NaturalExtensionSpace (Probability.shift A))
    (k n j : ℕ) :
    naturalExtensionCoordinate (k + j) x (n + j) = naturalExtensionCoordinate k x n := by
  rw [← naturalExtensionCoordinate_iterate_apply x k j, Probability.shift_iterate_apply]

/-- **Two-sided paths are histories of the one-sided shift.** The path `y : ℤ → A` corresponds to
the history whose `k`-th coordinate is `n ↦ y (n - k)`; a history `x` corresponds to the path
whose value at `m` is `x (-m).toNat m.toNat`. -/
def twoSidedPathHistory : (ℤ → A) ≃ᵐ NaturalExtensionSpace (Probability.shift A) where
  toFun y := ⟨fun k n ↦ y (n - k), mem_naturalExtensionHistories.2 fun k ↦ by
    funext n
    simp only [Probability.shift_apply]
    congr 1
    push_cast
    ring⟩
  invFun x m := naturalExtensionCoordinate (-m).toNat x m.toNat
  left_inv y := by
    funext m
    simp only [naturalExtensionCoordinate_mk, Int.toNat_sub_toNat_neg]
  right_inv x := by
    refine naturalExtensionSpace_ext fun k ↦ funext fun n ↦ ?_
    rw [naturalExtensionCoordinate_mk]
    dsimp only
    -- `(k, n)` lies on the diagonal through `((k - n).toNat, (n - k).toNat)`, at offset
    -- `min k n`.
    have h := naturalExtensionCoordinate_add_apply_add x (-((n : ℤ) - k)).toNat
      ((n : ℤ) - k).toNat (min k n)
    rwa [show (-((n : ℤ) - k)).toNat + min k n = k by omega,
      show ((n : ℤ) - k).toNat + min k n = n by omega, eq_comm] at h
  measurable_toFun := by
    refine Measurable.subtype_mk (measurable_pi_iff.2 fun k ↦ measurable_pi_iff.2 fun n ↦ ?_)
    exact measurable_pi_apply _
  measurable_invFun := measurable_pi_iff.2 fun _ ↦ (measurable_naturalExtensionCoordinate _).eval

@[simp]
theorem naturalExtensionCoordinate_twoSidedPathHistory (y : ℤ → A) (k n : ℕ) :
    naturalExtensionCoordinate k (twoSidedPathHistory y) n = y (n - k) := by
  simp [twoSidedPathHistory]

@[simp]
theorem twoSidedPathHistory_symm_apply (x : NaturalExtensionSpace (Probability.shift A)) (m : ℤ) :
    twoSidedPathHistory.symm x m = naturalExtensionCoordinate (-m).toNat x m.toNat :=
  (rfl)

/-- The present of the history of a two-sided path is its restriction to `ℕ`. -/
theorem naturalExtensionProjection_twoSidedPathHistory (y : ℤ → A) :
    naturalExtensionProjection (twoSidedPathHistory y) = restrictNat 0 y := by
  funext n
  simp

/-- **Conjugacy of the shifts.** The equivalence conjugates the two-sided shift to the forward
map of histories. -/
@[simp]
theorem naturalExtensionForward_twoSidedPathHistory (y : ℤ → A) :
    naturalExtensionForward (twoSidedPathHistory y) = twoSidedPathHistory (shift (1 : ℤ) y) := by
  refine naturalExtensionSpace_ext fun k ↦ funext fun n ↦ ?_
  cases k with
  | zero =>
    simp only [naturalExtensionCoordinate_zero_forward, Probability.shift_apply,
      naturalExtensionCoordinate_twoSidedPathHistory, shift_apply]
    congr 1
    push_cast
    ring
  | succ k =>
    simp only [naturalExtensionCoordinate_succ_forward,
      naturalExtensionCoordinate_twoSidedPathHistory, shift_apply]
    congr 1
    push_cast
    ring

/-- The equivalence conjugates the inverse two-sided shift to the backward map of histories. -/
@[simp]
theorem naturalExtensionBackward_twoSidedPathHistory (y : ℤ → A) :
    naturalExtensionBackward (twoSidedPathHistory y) = twoSidedPathHistory (shift (-1 : ℤ) y) := by
  refine naturalExtensionSpace_ext fun k ↦ funext fun n ↦ ?_
  simp only [naturalExtensionCoordinate_backward, naturalExtensionCoordinate_twoSidedPathHistory,
    shift_apply]
  congr 1
  push_cast
  ring

variable [StandardBorelSpace A]

/-- **The natural extension of the one-sided shift of a stationary law is its two-sided shift.**
For a measure `ν` on `ℤ → A` invariant under the two-sided shift, whose restriction `μ` to `ℕ` is
a probability, the equivalence `twoSidedPathHistory` carries `ν` to the history law of the
one-sided shift with law `μ`. -/
theorem measurePreserving_twoSidedPathHistory {ν : Measure (ℤ → A)} {μ : Measure (ℕ → A)}
    [IsProbabilityMeasure μ]
    (hT : MeasurePreserving (Probability.shift A) μ μ)
    (hν : MeasurePreserving (shift (1 : ℤ)) ν ν) (hμ : ν.map (restrictNat 0) = μ) :
    MeasurePreserving twoSidedPathHistory ν (naturalExtensionHistoryLaw hT) := by
  have hm : Measurable (twoSidedPathHistory (A := A)) := twoSidedPathHistory.measurable
  have hinv : MeasurePreserving (shift (-1 : ℤ)) ν ν := by
    have he : MeasurePreserving (shiftEquiv (A := A) (1 : ℤ)) ν ν := by
      rwa [coe_shiftEquiv]
    simpa only [coe_shiftEquiv_symm] using he.symm
  refine ⟨hm, eq_naturalExtensionHistoryLaw_of_backward _ ⟨measurable_naturalExtensionBackward, ?_⟩
    ⟨measurable_naturalExtensionProjection, ?_⟩⟩
  · exact (MeasurePreserving.of_semiconj (hm.measurePreserving ν) hinv
      (fun y ↦ (naturalExtensionBackward_twoSidedPathHistory y).symm)
      measurable_naturalExtensionBackward).map_eq
  · rw [Measure.map_map measurable_naturalExtensionProjection hm, ← hμ]
    congr 1
    exact funext naturalExtensionProjection_twoSidedPathHistory

section TwoSidedLaw

variable {μ : Measure (ℕ → A)} [IsProbabilityMeasure μ]

/-- The two-sided law of a probability `μ` on `ℕ → A` invariant under the one-sided shift: the
history law of the one-sided shift with law `μ`, read on two-sided paths through
`twoSidedPathHistory`. -/
noncomputable def twoSidedLaw (hT : MeasurePreserving (Probability.shift A) μ μ) :
    Measure (ℤ → A) :=
  (naturalExtensionHistoryLaw hT).map twoSidedPathHistory.symm

theorem twoSidedLaw_def (hT : MeasurePreserving (Probability.shift A) μ μ) :
    twoSidedLaw hT = (naturalExtensionHistoryLaw hT).map twoSidedPathHistory.symm :=
  (rfl)

/-- The two-sided law is a probability. -/
instance isProbabilityMeasure_twoSidedLaw (hT : MeasurePreserving (Probability.shift A) μ μ) :
    IsProbabilityMeasure (twoSidedLaw hT) :=
  (Measure.isProbabilityMeasure_map_iff twoSidedPathHistory.symm.measurable.aemeasurable).2
    inferInstance

/-- The equivalence `twoSidedPathHistory` carries the two-sided law of `μ` to the history law of
the one-sided shift with law `μ`. -/
theorem measurePreserving_twoSidedPathHistory_twoSidedLaw
    (hT : MeasurePreserving (Probability.shift A) μ μ) :
    MeasurePreserving twoSidedPathHistory (twoSidedLaw hT) (naturalExtensionHistoryLaw hT) := by
  have h : MeasurePreserving twoSidedPathHistory.symm (naturalExtensionHistoryLaw hT)
      (twoSidedLaw hT) :=
    ⟨twoSidedPathHistory.symm.measurable, rfl⟩
  simpa only [MeasurableEquiv.symm_symm] using h.symm

/-- The two-sided shift preserves the two-sided law. -/
theorem measurePreserving_shift_twoSidedLaw (hT : MeasurePreserving (Probability.shift A) μ μ) :
    MeasurePreserving (shift (1 : ℤ)) (twoSidedLaw hT) (twoSidedLaw hT) := by
  have he := measurePreserving_twoSidedPathHistory_twoSidedLaw hT
  have h := (he.symm _).comp ((measurePreserving_naturalExtensionForward hT).comp he)
  convert h using 1
  funext y
  simp

/-- The restriction of the two-sided law of `μ` to the times `0, 1, 2, …` is `μ`. -/
theorem map_restrictNat_twoSidedLaw (hT : MeasurePreserving (Probability.shift A) μ μ) :
    (twoSidedLaw hT).map (restrictNat 0) = μ := by
  have h := (measurePreserving_naturalExtensionProjection hT).comp
    (measurePreserving_twoSidedPathHistory_twoSidedLaw hT)
  refine Eq.trans ?_ h.map_eq
  congr 1
  exact (funext naturalExtensionProjection_twoSidedPathHistory).symm

/-- **Uniqueness of the two-sided law.** A measure on two-sided paths invariant under the
two-sided shift, whose restriction to the times `0, 1, 2, …` is `μ`, is the two-sided law of
`μ`. -/
theorem eq_twoSidedLaw (hT : MeasurePreserving (Probability.shift A) μ μ) {ν : Measure (ℤ → A)}
    (hν : MeasurePreserving (shift (1 : ℤ)) ν ν) (h₀ : ν.map (restrictNat 0) = μ) :
    ν = twoSidedLaw hT := by
  rw [twoSidedLaw_def, ← (measurePreserving_twoSidedPathHistory hT hν h₀).map_eq,
    MeasurableEquiv.map_symm_map]

end TwoSidedLaw

/-- **Check.** For the i.i.d. law of a probability `p` on a standard Borel alphabet, the
equivalence `twoSidedPathHistory` carries the two-sided Bernoulli law to the history law of the
one-sided Bernoulli shift: the natural extension of the one-sided Bernoulli shift is the two-sided
Bernoulli shift. -/
theorem measurePreserving_twoSidedPathHistory_infinitePi (p : Measure A) [IsProbabilityMeasure p] :
    MeasurePreserving twoSidedPathHistory (Measure.infinitePi fun _ : ℤ ↦ p)
      (naturalExtensionHistoryLaw
        (Measure.ergodic_shift_infinitePi_const p).toMeasurePreserving) :=
  measurePreserving_twoSidedPathHistory _ (measurePreserving_shift p (1 : ℤ)) <| by
    convert (measurePreserving_infinitePi_comp_of_injective (fun _ : ℤ ↦ p)
      Nat.cast_injective).map_eq using 2
    funext y n
    simp

end TauCeti
