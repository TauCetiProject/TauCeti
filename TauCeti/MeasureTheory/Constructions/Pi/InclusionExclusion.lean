/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Combinatorics.Enumerative.Inversion

/-!
# Laws on `α → Bool` by inclusion–exclusion

The events `allTrue A = {b | ∀ i ∈ A, b i = true}`, for finite sets `A` of coordinates (the
`Set.pi` over `A` of the sets `{true}`), are measurable, closed under intersection, and generate
the product σ-algebra on `α → Bool`; so finite measures on `α → Bool` are determined by their
values on them (`TauCeti.measure_eq_of_forall_allTrue_eq`).

For a finite index type and prescribed masses `a A`, inclusion–exclusion gives the mass
`allTrueAtom a B = ∑_{U ⊇ B} (-1)^|U \ B| a U` of the event that exactly the coordinates in `B`
are `true`. If these atoms are nonnegative, the law `allTrueLaw a` with these atoms gives every
event `allTrue A` the mass `a A` (`TauCeti.allTrueLaw_allTrue`).

## Main definitions

* `TauCeti.allTrue`: the event that all coordinates indexed by a finite set are `true`.
* `TauCeti.allTrueAtom`, `TauCeti.allTrueLaw`: the inclusion–exclusion atoms and the law with
  these atoms.

## Main results

* `TauCeti.generateFrom_allTrue`: the events `allTrue A` generate the product σ-algebra.
* `TauCeti.measure_eq_of_forall_allTrue_eq`: finite measures agreeing on them are equal.
* `TauCeti.allTrueLaw_allTrue`: inclusion–exclusion.

Adapted from B. Braams, `lean-MSSS`, `MSSS/StochasticGeometry/ClosedSetCapacity.lean`
(<https://github.com/bjbraams/lean-MSSS>).
-/

public section

noncomputable section

open MeasureTheory Set

namespace TauCeti

/-- The event `{b | ∀ i ∈ A, b i = true}` that all coordinates indexed by `A` are `true`, as a
`Set.pi`, whose API applies to it. -/
abbrev allTrue {α : Type*} (A : Finset α) : Set (α → Bool) :=
  (A : Set α).pi fun _ ↦ {true}

/-- The events `allTrue A` are measurable. -/
theorem measurableSet_allTrue {α : Type*} (A : Finset α) : MeasurableSet (allTrue A) :=
  .pi A.countable_toSet fun _ _ ↦ measurableSet_singleton _

/-- The events `allTrue A` generate the product σ-algebra on `α → Bool`. -/
theorem generateFrom_allTrue (α : Type*) :
    (inferInstance : MeasurableSpace (α → Bool)) =
      MeasurableSpace.generateFrom (range (allTrue (α := α))) := by
  let m := MeasurableSpace.generateFrom (range (allTrue (α := α)))
  have heval (i : α) : Measurable[m] (fun b : α → Bool ↦ b i) := by
    refine measurable_to_bool ?_
    have he : allTrue {i} = (fun b : α → Bool ↦ b i) ⁻¹' {true} := by
      rw [allTrue, Finset.coe_singleton, singleton_pi]
    exact he ▸ MeasurableSpace.measurableSet_generateFrom (mem_range_self {i})
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
  · exact iSup_le fun i ↦ measurable_iff_comap_le.mp (heval i)
  · rintro _ ⟨A, rfl⟩
    exact measurableSet_allTrue A

/-- Finite measures on `α → Bool` are determined by their values on the events `allTrue A`. -/
theorem measure_eq_of_forall_allTrue_eq {α : Type*} {μ ν : Measure (α → Bool)}
    [IsFiniteMeasure μ] (h : ∀ A : Finset α, μ (allTrue A) = ν (allTrue A)) : μ = ν := by
  classical
  have hp : IsPiSystem (range (allTrue (α := α))) := by
    rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩ _
    exact ⟨A ∪ B, by rw [allTrue, Finset.coe_union, union_pi]⟩
  exact ext_of_generate_finite _ (generateFrom_allTrue α) hp (by rintro _ ⟨A, rfl⟩; exact h A)
    (by simpa [allTrue] using h ∅)

/-- The inclusion–exclusion mass `∑_{U ⊇ B} (-1)^|U \ B| a U` of the event that exactly the
coordinates in `B` are `true`, for prescribed masses `a A` of the events `allTrue A`. -/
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

/-- **Inclusion–exclusion.** If all atoms `allTrueAtom a B` are nonnegative, the law
`allTrueLaw a` gives the event `allTrue A` the mass `a A`. -/
theorem allTrueLaw_allTrue {α : Type*} [Fintype α] [DecidableEq α] {a : Finset α → ℝ}
    (h : ∀ B, 0 ≤ allTrueAtom a B) (A : Finset α) :
    allTrueLaw a (allTrue A) = ENNReal.ofReal (a A) := by
  have hmem (B : Finset α) : (fun i ↦ decide (i ∈ B)) ∈ allTrue A ↔ A ⊆ B := by
    simp [Set.mem_pi, Finset.subset_iff]
  simp only [allTrueLaw, FunLike.coe_sum, Finset.sum_apply, smul_apply,
    Measure.dirac_apply' _ (measurableSet_allTrue A), smul_eq_mul]
  classical
  simp only [Set.indicator_apply, hmem, Pi.one_apply, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter, ← ENNReal.ofReal_sum_of_nonneg fun B _ ↦ h B,
    (Finset.sum_superset_eq_iff (allTrueAtom a) a).2 (fun _ ↦ rfl) A]

end TauCeti
