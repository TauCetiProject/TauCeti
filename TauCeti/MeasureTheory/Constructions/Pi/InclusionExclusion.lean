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

The events `allTrue A = {b | ∀ i ∈ A, b i = true}`, for finite sets `A` of coordinates, are
measurable, closed under intersection, and generate the product σ-algebra on `α → Bool`; so finite
measures on `α → Bool` are determined by their values on them
(`TauCeti.measure_eq_of_forall_allTrue_eq`).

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

/-- The event `{b | ∀ i ∈ A, b i = true}` that all coordinates indexed by `A` are `true`. -/
def allTrue {α : Type*} (A : Finset α) : Set (α → Bool) :=
  {b | ∀ i ∈ A, b i = true}

@[simp]
theorem mem_allTrue {α : Type*} {A : Finset α} {b : α → Bool} :
    b ∈ allTrue A ↔ ∀ i ∈ A, b i = true :=
  Iff.rfl

/-- No condition is imposed by the empty set of coordinates. -/
@[simp]
theorem allTrue_empty {α : Type*} : allTrue (∅ : Finset α) = univ := by
  ext b
  simp

/-- The events `allTrue A` are measurable. -/
theorem measurableSet_allTrue {α : Type*} (A : Finset α) :
    MeasurableSet (allTrue A) := by
  have : allTrue A = ⋂ i ∈ A, (fun b : α → Bool ↦ b i) ⁻¹' {true} := by
    ext b
    simp
  rw [this]
  exact Finset.measurableSet_biInter A fun i _ ↦ measurable_pi_apply i (measurableSet_singleton _)

/-- All coordinates in `A ∪ B` are `true` when all those in `A` and all those in `B` are. -/
theorem allTrue_union {α : Type*} [DecidableEq α] (A B : Finset α) :
    allTrue (A ∪ B) = allTrue A ∩ allTrue B := by
  ext b
  simp only [mem_allTrue, Finset.mem_union, mem_inter_iff]
  exact ⟨fun h ↦ ⟨fun i hi ↦ h i (.inl hi), fun i hi ↦ h i (.inr hi)⟩,
    fun ⟨hA, hB⟩ i hi ↦ hi.elim (hA i) (hB i)⟩

/-- `b ∈ allTrue {i}` means `b i = true`. -/
theorem mem_allTrue_singleton {α : Type*} (i : α) (b : α → Bool) :
    b ∈ allTrue {i} ↔ b i = true := by
  simp

/-- The events `allTrue A` generate the product σ-algebra on `α → Bool`. -/
theorem generateFrom_allTrue (α : Type*) :
    (inferInstance : MeasurableSpace (α → Bool)) =
      MeasurableSpace.generateFrom (range (allTrue (α := α))) := by
  let m := MeasurableSpace.generateFrom (range (allTrue (α := α)))
  have heval (i : α) : Measurable[m] (fun b : α → Bool ↦ b i) := by
    refine measurable_to_bool ?_
    have he : (fun b : α → Bool ↦ b i) ⁻¹' {true} = allTrue {i} := by
      ext b
      simp
    rw [he]
    exact MeasurableSpace.measurableSet_generateFrom (mem_range_self {i})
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
    exact ⟨A ∪ B, allTrue_union A B⟩
  refine Measure.ext_of_generateFrom_of_iUnion _ (fun _ : ℕ ↦ univ) (generateFrom_allTrue α) hp
    (iUnion_const _) (fun _ ↦ ⟨∅, by simp⟩) (fun _ ↦ measure_ne_top _ _) ?_
  rintro _ ⟨A, rfl⟩
  exact h A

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
    simp [Finset.subset_iff]
  simp only [allTrueLaw, FunLike.coe_sum, Finset.sum_apply, smul_apply,
    Measure.dirac_apply' _ (measurableSet_allTrue A), smul_eq_mul]
  classical
  simp only [Set.indicator_apply, hmem, Pi.one_apply, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter, ← ENNReal.ofReal_sum_of_nonneg fun B _ ↦ h B,
    (Finset.sum_superset_eq_iff (allTrueAtom a) a).2 (fun _ ↦ rfl) A]

end TauCeti
