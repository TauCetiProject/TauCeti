/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.NaturalExtension.HistoryLaw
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

For a probability `ν` on `ℤ → A` invariant under the two-sided shift, its restriction to `ℕ` is
invariant under the one-sided shift (`TauCeti.measurePreserving_shift_map_restrictNat`), and on a
standard Borel alphabet the equivalence carries `ν` to the history law of that restriction
(`TauCeti.measurePreserving_twoSidedPathHistory`): the natural extension of the one-sided shift of
`ν` is the two-sided shift of `ν`. This applies to the Bernoulli laws
(ClassicalErgodicTheory §0.7).

## Main definitions

* `TauCeti.twoSidedPathHistory`: the measurable equivalence between two-sided paths and histories
  of the one-sided shift.

## Main results

* `TauCeti.naturalExtensionForward_twoSidedPathHistory`: the conjugacy of the shifts.
* `TauCeti.naturalExtensionProjection_twoSidedPathHistory`: the present of the history of `y` is
  the restriction of `y` to `ℕ`.
* `TauCeti.measurePreserving_twoSidedPathHistory`: the equivalence carries every shift-invariant
  probability to the history law of its restriction.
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
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← ih, ← naturalExtensionCoordinate_succ_apply x (k + j), ← add_assoc, ← add_assoc,
      Probability.shift_apply]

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
  rw [twoSidedPathHistory, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, naturalExtensionCoordinate_mk]

@[simp]
theorem twoSidedPathHistory_symm_apply (x : NaturalExtensionSpace (Probability.shift A)) (m : ℤ) :
    twoSidedPathHistory.symm x m = naturalExtensionCoordinate (-m).toNat x m.toNat :=
  (rfl)

/-- The present of the history of a two-sided path is its restriction to `ℕ`. -/
theorem naturalExtensionProjection_twoSidedPathHistory (y : ℤ → A) :
    naturalExtensionProjection (twoSidedPathHistory y) = fun n : ℕ ↦ y n := by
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

/-- Restricting a two-sided path to `ℕ` intertwines the two-sided and the one-sided shift, so the
restriction of a shift-invariant law is invariant under the one-sided shift. -/
theorem measurePreserving_shift_map_restrictNat {ν : Measure (ℤ → A)}
    (hν : MeasurePreserving (shift (1 : ℤ)) ν ν) :
    MeasurePreserving (Probability.shift A) (ν.map fun y (n : ℕ) ↦ y n)
      (ν.map fun y (n : ℕ) ↦ y n) := by
  have hr : Measurable fun (y : ℤ → A) (n : ℕ) ↦ y n :=
    measurable_pi_iff.2 fun n ↦ measurable_pi_apply _
  refine ⟨Probability.measurable_shift, ?_⟩
  rw [Measure.map_map Probability.measurable_shift hr]
  have h : (Probability.shift A ∘ fun (y : ℤ → A) (n : ℕ) ↦ y n) =
      (fun (y : ℤ → A) (n : ℕ) ↦ y n) ∘ shift (1 : ℤ) := by
    funext y n
    simp only [Function.comp_apply, Probability.shift_apply, shift_apply]
    congr 1
    push_cast
    ring
  rw [h, ← Measure.map_map hr hν.measurable, hν.map_eq]

variable [StandardBorelSpace A]

/-- **The natural extension of the one-sided shift of a stationary law is its two-sided shift.**
For a measure `ν` on `ℤ → A` invariant under the two-sided shift, whose restriction `μ` to `ℕ` is
a probability, the equivalence `twoSidedPathHistory` carries `ν` to the history law of the
one-sided shift with law `μ`. -/
theorem measurePreserving_twoSidedPathHistory {ν : Measure (ℤ → A)} {μ : Measure (ℕ → A)}
    [IsProbabilityMeasure μ]
    (hT : MeasurePreserving (Probability.shift A) μ μ)
    (hν : MeasurePreserving (shift (1 : ℤ)) ν ν) (hμ : ν.map (fun y (n : ℕ) ↦ y n) = μ) :
    MeasurePreserving twoSidedPathHistory ν (naturalExtensionHistoryLaw hT) := by
  have hm : Measurable (twoSidedPathHistory (A := A)) := twoSidedPathHistory.measurable
  have hinv : MeasurePreserving (shift (-1 : ℤ)) ν ν := by
    have he : MeasurePreserving (shiftEquiv (A := A) (1 : ℤ)) ν ν := by
      rwa [coe_shiftEquiv]
    simpa only [coe_shiftEquiv_symm] using he.symm
  refine ⟨hm, eq_naturalExtensionHistoryLaw_of_backward _ ⟨measurable_naturalExtensionBackward, ?_⟩
    ⟨measurable_naturalExtensionProjection, ?_⟩⟩
  · rw [Measure.map_map measurable_naturalExtensionBackward hm]
    have h : naturalExtensionBackward ∘ twoSidedPathHistory =
        twoSidedPathHistory (A := A) ∘ shift (-1 : ℤ) :=
      funext naturalExtensionBackward_twoSidedPathHistory
    rw [h, ← Measure.map_map hm hinv.measurable, hinv.map_eq]
  · rw [Measure.map_map measurable_naturalExtensionProjection hm, ← hμ]
    congr 1
    exact funext naturalExtensionProjection_twoSidedPathHistory

/-- **Check.** For the i.i.d. law of a probability `p` on a standard Borel alphabet, the
equivalence `twoSidedPathHistory` carries the two-sided Bernoulli law to the history law of the
one-sided Bernoulli shift: the natural extension of the one-sided Bernoulli shift is the two-sided
Bernoulli shift. -/
theorem measurePreserving_twoSidedPathHistory_infinitePi (p : Measure A) [IsProbabilityMeasure p] :
    MeasurePreserving twoSidedPathHistory (Measure.infinitePi fun _ : ℤ ↦ p)
      (naturalExtensionHistoryLaw
        (Measure.ergodic_shift_infinitePi_const p).toMeasurePreserving) :=
  measurePreserving_twoSidedPathHistory _ (measurePreserving_shift p (1 : ℤ))
    (measurePreserving_infinitePi_comp_of_injective (fun _ : ℤ ↦ p) Nat.cast_injective).map_eq

end TauCeti
