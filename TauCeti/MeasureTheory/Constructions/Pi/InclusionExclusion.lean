/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import TauCeti.MeasureTheory.Constructions.Cylinder.FullShift
import TauCeti.Combinatorics.Enumerative.Inversion

/-!
# Laws on `α → Bool` by inclusion–exclusion

The cylinders `FullShift.cylinder A (fun _ ↦ true)` prescribe the value `true` at each
coordinate in `A`. Their masses determine a finite measure on `α → Bool` by
`TauCeti.measure_ext_of_cylinder_true`.

For a finite index type and prescribed masses `a A`, inclusion–exclusion gives the mass
`allTrueAtom a B = ∑_{U ⊇ B} (-1)^|U \ B| a U` of the event that exactly the coordinates in `B`
are `true`. If these atoms are nonnegative, the law `allTrueLaw a` with these atoms gives every
all-true cylinder on `A` the mass `a A` (`TauCeti.allTrueLaw_cylinder_true`).

## Main definitions

* `TauCeti.allTrueAtom`, `TauCeti.allTrueLaw`: the inclusion–exclusion atoms and the law with
  these atoms.

## Main results

* `TauCeti.allTrueLaw_cylinder_true`: inclusion–exclusion.

Adapted from B. Braams, `lean-MSSS`, `MSSS/StochasticGeometry/ClosedSetCapacity.lean`
(<https://github.com/bjbraams/lean-MSSS>).
-/

public section

noncomputable section

open MeasureTheory Set SymbolicDynamics

namespace TauCeti

/-- The inclusion–exclusion mass `∑_{U ⊇ B} (-1)^|U \ B| a U` of the event that exactly the
coordinates in `B` are `true`, for prescribed masses `a A` of the all-true cylinders on `A`. -/
def allTrueAtom {α : Type*} [Fintype α] [DecidableEq α] (a : Finset α → ℝ) (B : Finset α) : ℝ :=
  ∑ U with B ⊆ U, ((-1 : ℤ) ^ (U \ B).card) • a U

theorem allTrueAtom_def {α : Type*} [Fintype α] [DecidableEq α] (a : Finset α → ℝ)
    (B : Finset α) : allTrueAtom a B = ∑ U with B ⊆ U, ((-1 : ℤ) ^ (U \ B).card) • a U :=
  (rfl)

/-- The law on `α → Bool` with the masses `allTrueAtom a B` at the indicators of the sets `B`. -/
def allTrueLaw {α : Type*} [Fintype α] [DecidableEq α] (a : Finset α → ℝ) :
    Measure (α → Bool) :=
  ∑ B : Finset α, ENNReal.ofReal (allTrueAtom a B) • Measure.dirac (fun i ↦ decide (i ∈ B))

theorem allTrueLaw_def {α : Type*} [Fintype α] [DecidableEq α] (a : Finset α → ℝ) :
    allTrueLaw a =
      ∑ B : Finset α, ENNReal.ofReal (allTrueAtom a B) • Measure.dirac (fun i ↦ decide (i ∈ B)) :=
  (rfl)

/-- **Inclusion–exclusion.** If the atoms indexed by supersets of `A` are nonnegative,
`allTrueLaw a` gives the all-true cylinder on `A` the mass `a A`. -/
theorem allTrueLaw_cylinder_true {α : Type*} [Fintype α] [DecidableEq α] {a : Finset α → ℝ}
    (A : Finset α) (h : ∀ B, A ⊆ B → 0 ≤ allTrueAtom a B) :
    allTrueLaw a (FullShift.cylinder A (fun _ ↦ true)) = ENNReal.ofReal (a A) := by
  have hmem (B : Finset α) :
      (fun i ↦ decide (i ∈ B)) ∈ FullShift.cylinder A (fun _ ↦ true) ↔ A ⊆ B := by
    simp [FullShift.mem_cylinder, Finset.subset_iff]
  simp only [allTrueLaw, FunLike.coe_sum, Finset.sum_apply, smul_apply,
    Measure.dirac_apply' _ (FullShift.measurableSet_cylinder _ _), smul_eq_mul]
  classical
  simp only [Set.indicator_apply, hmem, Pi.one_apply, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter,
    ← ENNReal.ofReal_sum_of_nonneg fun B hB ↦ h B (Finset.mem_filter.mp hB).2,
    (Finset.sum_superset_eq_iff (allTrueAtom a) a).2 (fun _ ↦ rfl) A]

end TauCeti
