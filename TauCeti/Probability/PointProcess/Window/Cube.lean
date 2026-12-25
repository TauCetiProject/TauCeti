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

`TauCeti.unitCube d` is the half-open unit cube `[0, 1)^d`, the reference window of a stationary
point process; it is measurable with volume `1` (`TauCeti.volume_unitCube`) and has nonempty
interior (`TauCeti.interior_unitCube_nonempty`).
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

/-! ### The half-open unit cube -/

section UnitCube

variable {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}

/-- The half-open unit cube `[0, 1)^d` in `ℝ^d`. Its integer translates tile `ℝ^d`. -/
def unitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x i ∈ Ico (0 : ℝ) 1}

@[simp]
theorem mem_unitCube : x ∈ unitCube d ↔ ∀ i, x i ∈ Ico (0 : ℝ) 1 :=
  Iff.rfl

/-- The unit cube is the preimage of the product of the intervals `[0, 1)` under the coordinate
map. -/
theorem unitCube_eq_preimage (d : ℕ) :
    unitCube d = WithLp.ofLp ⁻¹' Set.pi univ fun _ : Fin d ↦ Ico (0 : ℝ) 1 := by
  ext x
  simp

theorem measurableSet_unitCube (d : ℕ) : MeasurableSet (unitCube d) := by
  rw [unitCube_eq_preimage]
  exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).preimage (by fun_prop)

/-- The unit cube has Lebesgue measure `1`. -/
@[simp]
theorem volume_unitCube (d : ℕ) : volume (unitCube d) = 1 := by
  rw [unitCube_eq_preimage, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).nullMeasurableSet, Real.volume_pi_Ico]
  simp

/-- The unit cube has nonempty interior: it contains the open cube `(0, 1)^d`. -/
theorem interior_unitCube_nonempty (d : ℕ) : (interior (unitCube d)).Nonempty := by
  have hopen : IsOpen (WithLp.ofLp ⁻¹' Set.pi univ fun _ : Fin d ↦ Ioo (0 : ℝ) 1) :=
    (isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo).preimage (PiLp.continuous_ofLp 2 _)
  refine ⟨WithLp.toLp 2 fun _ ↦ 2⁻¹, interior_maximal (fun y hy ↦ ?_) hopen ?_⟩
  · exact mem_unitCube.2 fun i ↦ Ioo_subset_Ico_self (hy i (mem_univ i))
  · exact fun i _ ↦ ⟨by norm_num, by norm_num⟩

end UnitCube

end TauCeti
