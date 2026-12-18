/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ACL.Basic

/-!
# Cubic windows for point processes

`TauCeti.cube d n` is the closed cube `[-n, n]^d` in `ℝ^d`, viewed as a coordinate box.
It is compact, measurable and bounded, and has volume `(2n)^d` (`TauCeti.volume_cube`).
In dimension zero it is the whole space (`TauCeti.cube_zero_left`); at radius zero it is
`{0}` (`TauCeti.cube_zero_right`).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

/-! ### Cubes -/

section Cube

variable {d n : ℕ} {x : EuclideanSpace ℝ (Fin d)}

/-- The closed cube `[-n, n]^d` in `ℝ^d`. -/
def cube (d n : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x i ∈ Icc (-(n : ℝ)) n}

@[simp]
theorem mem_cube : x ∈ cube d n ↔ ∀ i, x i ∈ Icc (-(n : ℝ)) n :=
  Iff.rfl

/-- Cubes are nested as the radius increases. -/
theorem cube_mono (d : ℕ) : Monotone (cube d) := by
  intro m n hmn x hx
  exact mem_cube.2 fun i ↦ Icc_subset_Icc (neg_le_neg (Nat.cast_le.2 hmn))
    (Nat.cast_le.2 hmn) (mem_cube.1 hx i)

/-- Every bounded set in Euclidean space is contained in a cube of natural radius. -/
theorem _root_.Bornology.IsBounded.exists_subset_cube
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : Bornology.IsBounded s) :
    ∃ n, s ⊆ cube d n := by
  obtain ⟨C, hC⟩ := hs.exists_norm_le
  obtain ⟨n, hn⟩ := exists_nat_ge C
  refine ⟨n, fun x hx ↦ mem_cube.2 fun i ↦ ?_⟩
  apply abs_le.1
  simpa only [Real.norm_eq_abs] using
    (PiLp.norm_apply_le x i).trans ((hC x hx).trans hn)

/-- The cube is the closed coordinate box with constant endpoints. -/
theorem cube_eq_coordinateBox (d n : ℕ) :
    cube d n = coordinateBox (fun _ ↦ -(n : ℝ)) (fun _ ↦ (n : ℝ)) := by
  ext x
  simp

theorem isClosed_cube (d n : ℕ) : IsClosed (cube d n) := by
  rw [cube_eq_coordinateBox]
  exact isClosed_coordinateBox _ _

/-- The cube is measurable, being closed. -/
theorem measurableSet_cube (d n : ℕ) : MeasurableSet (cube d n) := by
  rw [cube_eq_coordinateBox]
  exact measurableSet_coordinateBox _ _

theorem isCompact_cube (d n : ℕ) : IsCompact (cube d n) := by
  rw [cube_eq_coordinateBox]
  exact isCompact_coordinateBox _ _

theorem isBounded_cube (d n : ℕ) : Bornology.IsBounded (cube d n) :=
  (isCompact_cube d n).isBounded

/-- The cube `[-n, n]^d` has Lebesgue measure `(2n)^d`. -/
@[simp]
theorem volume_cube (d n : ℕ) : volume (cube d n) = (2 * n : ℝ≥0∞) ^ d := by
  rw [cube_eq_coordinateBox, volume_coordinateBox]
  simp [← two_mul, ENNReal.ofReal_mul]

/-- In dimension `0`, where `ℝ^0` is a point, every cube is the whole space. -/
@[simp]
theorem cube_zero_left (n : ℕ) : cube 0 n = univ :=
  eq_univ_of_forall fun _ ↦ mem_cube.2 finZeroElim

/-- The cube of side `0` is the origin. -/
@[simp]
theorem cube_zero_right (d : ℕ) : cube d 0 = {0} := by
  ext x
  simp only [mem_cube, Nat.cast_zero, neg_zero, Icc_self, mem_singleton_iff]
  exact ⟨fun h ↦ by ext i; simpa using h i, fun h i ↦ by simp [h]⟩

end Cube

end TauCeti
