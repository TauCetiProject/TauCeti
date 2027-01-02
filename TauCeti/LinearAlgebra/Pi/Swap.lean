/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Logic.Equiv.Basic
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Tactic.Abel

/-!
# Coordinate transpositions

A transposition fixes the families with equal entries at the two indices. In general it moves the
difference of the two entries from one index to the other. Over a ring, the displacement is a
multiple of the difference of the corresponding coordinate vectors. This identifies the direction
that occurs in divided differences across a reflecting hyperplane. On a line in this direction the
transposition is a reflection.
-/

public section

namespace TauCeti

/-- A family is fixed by a transposition exactly when the two entries agree. -/
@[simp]
theorem comp_swap_eq_self_iff {ι α : Sort*} [DecidableEq ι] {x : ι → α} {i j : ι} :
    x ∘ Equiv.swap i j = x ↔ x i = x j := by
  refine ⟨fun h ↦ ?_, fun h ↦ funext (Equiv.apply_swap_eq_self h)⟩
  simpa using congrFun h j

/-- The difference between a family and its transposition has the difference of the two entries at
the first index, its negative at the second, and zero elsewhere. -/
theorem sub_comp_swap_eq_single_sub_single {ι M : Type*} [DecidableEq ι] [AddGroup M] (x : ι → M)
    (i j : ι) :
    x - x ∘ Equiv.swap i j = Pi.single i (x i - x j) - Pi.single j (x i - x j) := by
  rcases eq_or_ne i j with rfl | hij
  · simp
  funext l
  rcases eq_or_ne l i with rfl | hli
  · simp [hij]
  rcases eq_or_ne l j with rfl | hlj
  · simp [hli]
  · simp [hli, hlj, Equiv.swap_apply_of_ne_of_ne]

/-- The difference between a vector and its transposition is the coordinate difference
times `eᵢ - eⱼ`. -/
theorem sub_comp_swap {ι R : Type*} [DecidableEq ι] [NonAssocRing R] (x : ι → R) (i j : ι) :
    x - x ∘ Equiv.swap i j = (x i - x j) • (Pi.single i 1 - Pi.single j 1) := by
  rw [sub_comp_swap_eq_single_sub_single]
  ext l
  simp [mul_sub, Pi.single_apply]

/-- The transposition of `i` and `j` reflects the line through `x` in the direction `eⱼ - eᵢ`: it
exchanges the points with the parameters `k` and `xᵢ - xⱼ - k`. -/
theorem add_smul_single_sub_single_comp_swap {ι R : Type*} [DecidableEq ι] [NonAssocRing R]
    (x : ι → R) (k : R) (i j : ι) :
    (x + k • (Pi.single j 1 - Pi.single i 1)) ∘ Equiv.swap i j =
      x + (x i - x j - k) • (Pi.single j 1 - Pi.single i 1) := by
  funext l
  rcases eq_or_ne i j with rfl | hij
  · simp
  rcases eq_or_ne l i with rfl | hli
  · simp [hij]
    abel
  rcases eq_or_ne l j with rfl | hlj
  · simp [hli]
    abel
  · simp [hli, hlj, Equiv.swap_apply_of_ne_of_ne]

end TauCeti
