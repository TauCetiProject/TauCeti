/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Topology.Homotopy.HomotopyGroup
public import TauCeti.Geometry.Manifold.Instances.Icc.CollaredSmoothTransition

/-!
# A collar of the cube

The coordinatewise collared smooth transition sends an open neighbourhood of the cube
boundary into the boundary. Its coordinatewise straight-line homotopy preserves the boundary,
so precomposition with the collar deforms a based cube map relative to the boundary.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, §18.3.
* The loop-family formalizations in `frenzymath/lean-eval-submissions` and
  `frenzymath/PoincareConjecture`.
-/

public noncomputable section

open Set

namespace TauCeti

/-- The coordinatewise straight-line homotopy from the identity to the cube collar. -/
def cubeCollarHomotopy (ι : Type*) :
    C(unitInterval × (ι → unitInterval), ι → unitInterval) :=
  ⟨fun z i ↦ collaredSmoothTransitionLineMapUnit z.1 (z.2 i),
    continuous_pi fun i ↦ continuous_collaredSmoothTransitionLineMapUnit.comp
      (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))⟩

/-- Each coordinate follows the collared straight-line homotopy on the interval. -/
@[simp]
theorem cubeCollarHomotopy_apply {ι : Type*} (t : unitInterval) (z : ι → unitInterval) (i : ι) :
    cubeCollarHomotopy ι (t, z) i = collaredSmoothTransitionLineMapUnit t (z i) :=
  (rfl)

/-- The cube collar homotopy starts at the identity. -/
@[simp]
theorem cubeCollarHomotopy_zero {ι : Type*} (z : ι → unitInterval) :
    cubeCollarHomotopy ι (0, z) = z := by
  funext i
  exact collaredSmoothTransitionLineMapUnit_zero_left (z i)

/-- The cube collar homotopy preserves the boundary at every time. -/
theorem cubeCollarHomotopy_mem_boundary {ι : Type*} (t : unitInterval)
    {z : ι → unitInterval} (hz : z ∈ Cube.boundary ι) :
    cubeCollarHomotopy ι (t, z) ∈ Cube.boundary ι := by
  rcases hz with ⟨i, hi | hi⟩
  · exact ⟨i, Or.inl (by simp [hi])⟩
  · exact ⟨i, Or.inr (by simp [hi])⟩

/-- The open collar of the cube boundary where a coordinate lies outside `[1 / 4, 3 / 4]`. -/
def cubeCollarOpen (ι : Type*) : Set (ι → unitInterval) :=
  {z | ∃ i, (z i : ℝ) < 1 / 4 ∨ 3 / 4 < (z i : ℝ)}

/-- Membership in the open collar is witnessed by a coordinate near an endpoint. -/
@[simp]
theorem mem_cubeCollarOpen {ι : Type*} {z : ι → unitInterval} :
    z ∈ cubeCollarOpen ι ↔ ∃ i, (z i : ℝ) < 1 / 4 ∨ 3 / 4 < (z i : ℝ) :=
  Iff.rfl

/-- The collar is open in the cube. -/
theorem isOpen_cubeCollarOpen (ι : Type*) : IsOpen (cubeCollarOpen ι) := by
  have heq : cubeCollarOpen ι = ⋃ i : ι,
      {z : ι → unitInterval | (z i : ℝ) < 1 / 4} ∪ {z | 3 / 4 < (z i : ℝ)} := by
    ext z
    simp
  rw [heq]
  exact isOpen_iUnion fun i ↦
    (isOpen_lt (continuous_subtypeVal.comp (continuous_apply i)) continuous_const).union
      (isOpen_lt continuous_const (continuous_subtypeVal.comp (continuous_apply i)))

/-- The open collar contains the cube boundary. -/
theorem boundary_subset_cubeCollarOpen (ι : Type*) :
    Cube.boundary ι ⊆ cubeCollarOpen ι := by
  rintro z ⟨i, hi | hi⟩
  · exact ⟨i, Or.inl (by rw [hi]; norm_num)⟩
  · exact ⟨i, Or.inr (by rw [hi]; norm_num)⟩

/-- The cube collar applies the collared smooth transition to each coordinate. -/
def cubeCollar (ι : Type*) : C((ι → unitInterval), ι → unitInterval) :=
  (cubeCollarHomotopy ι).comp ⟨fun z ↦ (1, z), continuous_const.prodMk continuous_id⟩

/-- The cube collar is the endpoint of the cube collar homotopy. -/
@[simp]
theorem cubeCollarHomotopy_one {ι : Type*} (z : ι → unitInterval) :
    cubeCollarHomotopy ι (1, z) = cubeCollar ι z :=
  (rfl)

/-- The collar reparametrizes each coordinate by the collared smooth transition. -/
@[simp]
theorem cubeCollar_apply {ι : Type*} (z : ι → unitInterval) (i : ι) :
    cubeCollar ι z i = collaredSmoothTransitionUnit (z i : ℝ) :=
  collaredSmoothTransitionLineMapUnit_one_left (z i)

/-- The cube collar sends its open neighbourhood of the boundary into the boundary. -/
theorem cubeCollar_mem_boundary_of_mem_cubeCollarOpen {ι : Type*} {z : ι → unitInterval}
    (hz : z ∈ cubeCollarOpen ι) : cubeCollar ι z ∈ Cube.boundary ι := by
  rcases (mem_cubeCollarOpen.mp hz) with ⟨i, hi | hi⟩
  · exact ⟨i, Or.inl ((cubeCollar_apply z i).trans
      (collaredSmoothTransitionUnit_eq_zero_of_le hi.le))⟩
  · exact ⟨i, Or.inr ((cubeCollar_apply z i).trans
      (collaredSmoothTransitionUnit_eq_one_of_ge hi.le))⟩

/-- The cube collar preserves the boundary. -/
theorem cubeCollar_mem_boundary {ι : Type*} {z : ι → unitInterval}
    (hz : z ∈ Cube.boundary ι) : cubeCollar ι z ∈ Cube.boundary ι :=
  cubeCollar_mem_boundary_of_mem_cubeCollarOpen (boundary_subset_cubeCollarOpen ι hz)

/-- A cube map constant on the boundary is homotopic relative to the boundary to
its precomposition with the collar. -/
def cubeCollarHomotopyRel {ι X : Type*} [TopologicalSpace X]
    (f : C((ι → unitInterval), X)) (x : X) (hf : ∀ z ∈ Cube.boundary ι, f z = x) :
    f.HomotopyRel (f.comp (cubeCollar ι)) (Cube.boundary ι) :=
  ⟨⟨f.comp (cubeCollarHomotopy ι),
    fun z ↦ congrArg f (cubeCollarHomotopy_zero z), fun _ ↦ rfl⟩,
    fun t _ hp ↦ (hf _ (cubeCollarHomotopy_mem_boundary t hp)).trans (hf _ hp).symm⟩

/-- The relative homotopy evaluates the map at the corresponding point of the cube collar. -/
@[simp]
theorem cubeCollarHomotopyRel_apply {ι X : Type*} [TopologicalSpace X]
    (f : C((ι → unitInterval), X)) (x : X) (hf : ∀ z ∈ Cube.boundary ι, f z = x)
    (t : unitInterval) (z : ι → unitInterval) :
    cubeCollarHomotopyRel f x hf (t, z) = f (cubeCollarHomotopy ι (t, z)) :=
  (rfl)

end TauCeti

end
