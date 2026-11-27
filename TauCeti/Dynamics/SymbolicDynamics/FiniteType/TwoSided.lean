/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.UniformSpace.Pi
public import TauCeti.Dynamics.SymbolicDynamics.FiniteType

/-!
# Two-sided one-step subshifts of finite type

For a relation `A : α → α → Bool` on an alphabet `α`, the two-sided one-step subshift of finite
type `TauCeti.sftTwoSided A ⊆ ℤ → α` consists of the configurations `x` with `A (x k) (x (k + 1))`
for every `k : ℤ`; the two-sided shift maps it into itself. Restricting a configuration to the
coordinates `n : ℕ` maps it into the one-sided subshift `TauCeti.sftOneSided A`, and if every
symbol has a predecessor this map is onto: a point of `sftOneSided A` extends to the left by
choosing predecessors.

## Main definitions

* `TauCeti.sftTwoSided A`: the two-sided one-step subshift of finite type of `A`.

## Main results

* `TauCeti.mapsTo_shift_sftTwoSided`: the shift maps `sftTwoSided A` into itself.
* `TauCeti.semiconj_restrictNat`, `TauCeti.uniformContinuous_restrictNat`: restriction to the
  coordinates `n : ℕ` is a uniformly continuous semiconjugacy between the shifts.
* `TauCeti.image_restrictNat_sftTwoSided`: if every symbol has a predecessor, restricting to the
  coordinates `n : ℕ` maps `sftTwoSided A` onto `sftOneSided A`.
-/

public section

open Set SymbolicDynamics.FullShift

namespace TauCeti

variable {α : Type*}

/-- The two-sided one-step subshift of finite type of a relation `A`: the configurations `x` with
`A (x k) (x (k + 1))` for every `k : ℤ`. -/
def sftTwoSided (A : α → α → Bool) : Set (ℤ → α) :=
  {x | ∀ k, A (x k) (x (k + 1))}

@[simp]
theorem mem_sftTwoSided {A : α → α → Bool} {x : ℤ → α} :
    x ∈ sftTwoSided A ↔ ∀ k, A (x k) (x (k + 1)) :=
  Iff.rfl

/-- The relation that is always true defines the two-sided full shift. -/
@[simp]
theorem sftTwoSided_true : sftTwoSided (fun _ _ ↦ true : α → α → Bool) = univ := by
  ext x
  simp

/-- The two-sided shift maps a subshift of finite type into itself. -/
theorem mapsTo_shift_sftTwoSided (A : α → α → Bool) :
    MapsTo (shift (1 : ℤ)) (sftTwoSided A) (sftTwoSided A) := by
  intro x hx
  rw [mem_sftTwoSided] at hx ⊢
  intro k
  simpa [shift_apply, add_assoc] using hx (1 + k)

/-- Restricting a two-sided configuration to the coordinates `n : ℕ`. -/
def restrictNat (x : ℤ → α) : ℕ → α := fun n ↦ x n

@[simp]
theorem restrictNat_apply (x : ℤ → α) (n : ℕ) : restrictNat x n = x n :=
  (rfl)

/-- Restriction to the coordinates `n : ℕ` intertwines the two-sided and one-sided shifts. -/
theorem semiconj_restrictNat :
    Function.Semiconj (restrictNat (α := α)) (shift (1 : ℤ)) (shift (1 : ℕ)) := by
  intro x
  funext m
  simp [shift_apply]

/-- Restriction to the coordinates `n : ℕ` is uniformly continuous. -/
theorem uniformContinuous_restrictNat [UniformSpace α] :
    UniformContinuous (restrictNat (α := α)) :=
  Pi.uniformContinuous_precomp' _ ((↑) : ℕ → ℤ)

/-- Restriction to the coordinates `n : ℕ` maps `sftTwoSided A` into `sftOneSided A`. -/
theorem restrictNat_mem_sftOneSided {A : α → α → Bool} {x : ℤ → α} (hx : x ∈ sftTwoSided A) :
    restrictNat x ∈ sftOneSided A :=
  mem_sftOneSided.2 fun k ↦ by simpa using hx k

/-- If every symbol has a predecessor, every point of `sftOneSided A` is the restriction of a
point of `sftTwoSided A`. -/
theorem exists_mem_sftTwoSided_restrictNat_eq {A : α → α → Bool} (hcol : ∀ j, ∃ i, A i j)
    {y : ℕ → α} (hy : y ∈ sftOneSided A) :
    ∃ x ∈ sftTwoSided A, restrictNat x = y := by
  choose g hg using hcol
  -- Extend `y` to the left by iterated predecessors of `y 0`.
  let x : ℤ → α := fun m ↦ if 0 ≤ m then y m.toNat else g^[(-m).toNat] (y 0)
  have hneg (m : ℤ) (hm : m ≤ 0) : x m = g^[(-m).toNat] (y 0) := by
    rcases hm.lt_or_eq with hm | rfl
    · simp [x, hm.not_ge]
    · simp [x]
  refine ⟨x, mem_sftTwoSided.2 fun m ↦ ?_, funext fun n ↦ by simp [x]⟩
  rcases lt_or_ge m 0 with hm | hm
  · rw [hneg m hm.le, hneg (m + 1) (by omega),
      show (-m).toNat = (-(m + 1)).toNat + 1 by omega, Function.iterate_succ_apply']
    exact hg _
  · have hm1 : 0 ≤ m + 1 := by omega
    simp only [x, hm, hm1, ↓reduceIte, show (m + 1).toNat = m.toNat + 1 by omega]
    exact mem_sftOneSided.1 hy _

/-- If every symbol has a predecessor, restricting to the coordinates `n : ℕ` maps
`sftTwoSided A` onto `sftOneSided A`. -/
theorem image_restrictNat_sftTwoSided {A : α → α → Bool} (hcol : ∀ j, ∃ i, A i j) :
    restrictNat '' sftTwoSided A = sftOneSided A := by
  refine Subset.antisymm ?_ fun y hy ↦ exists_mem_sftTwoSided_restrictNat_eq hcol hy
  rintro _ ⟨x, hx, rfl⟩
  exact restrictNat_mem_sftOneSided hx

end TauCeti
