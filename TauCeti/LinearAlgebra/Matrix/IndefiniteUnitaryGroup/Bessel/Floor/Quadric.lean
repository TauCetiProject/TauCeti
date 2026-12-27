/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Basic
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Form

/-!
# The quadrics of the floors

Let `h = splitGram ϱ T` be the split form on `R^{SplitIndex ϱ μ}` and `V_b` the span of the basis
vectors of floor at least `b`. The **quadric of floor `b`** with norm `c`
(`TauCeti.floorQuadric ϱ b T c`) is the set of the vectors `y ∈ V_b` with `h(y, y) = c`.

## Main definitions

* `TauCeti.floorQuadric`: the quadric of floor `b` with norm `c`.

## Main results

* `TauCeti.mulVec_mem_floorQuadric`: the fixer `H_b` of the basis vectors of floor below `b` maps
  each quadric of floor `b` into itself.
* `TauCeti.frameOrbitPoint_mem_floorQuadric`: for `l ∈ H_b`, the point `l⁻¹ f_b` of the frame
  vector `f_b` lies on the quadric of floor `b` with norm `h(f_b, f_b)`.

## Attribution

Adapted from the riemann-hypothesis project
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0),
file `src/New/Spanning/Frames/FiberMeasures.lean`, declaration `New.Floors.lastVectorQuadric` (the
quadric of the top floor `b = ϱ`, here `TauCeti.floorQuadric` for every floor), and file
`src/New/Spanning/Frames/TopFloor.lean`, declarations
`New.Floors.IntegralPlace.IsLargeLatticeData.mulVec_mem_lastVectorQuadric` and
`New.Floors.IntegralPlace.IsLargeLatticeData.orbitPoint_mem_lastVectorQuadric`, which descend from
grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Matrix

namespace TauCeti

variable {R : Type*} [CommRing R] [StarRing R]

section SplitIndex

variable {μ : Type*} [Fintype μ]

/-- The **quadric of floor `b`** with norm `c`: the vectors `y` whose coordinates of floor below `b`
vanish and whose norm `h(y, y)` for the split form `h = splitGram ϱ T` is `c`. -/
def floorQuadric (ϱ b : ℕ) (T : Matrix μ μ R) (c : R) : Set (SplitIndex ϱ μ → R) :=
  {y | (∀ i, splitFloor i < b → y i = 0) ∧ star y ⬝ᵥ splitGram ϱ T *ᵥ y = c}

@[simp]
theorem mem_floorQuadric {ϱ b : ℕ} {T : Matrix μ μ R} {c : R} {y : SplitIndex ϱ μ → R} :
    y ∈ floorQuadric ϱ b T c ↔
      (∀ i, splitFloor i < b → y i = 0) ∧ star y ⬝ᵥ splitGram ϱ T *ᵥ y = c :=
  Iff.rfl

end SplitIndex

variable {ϱ b : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R}

/-- The fixer `H_b` of the basis vectors of floor below `b` maps each quadric of floor `b` into
itself. -/
theorem mulVec_mem_floorQuadric {l : unitaryGroupOf (splitGram ϱ T)}
    (hl : l ∈ floorFixingSubgroup ϱ T b) {c : R} {y : BesselIndex ϱ κ → R}
    (hy : y ∈ floorQuadric ϱ b T c) :
    ((l : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) *ᵥ y ∈
      floorQuadric ϱ b T c := by
  by_cases hb : b ≤ ϱ
  · refine ⟨fun i hi ↦ ?_, ?_⟩
    · have h_row (j : BesselIndex ϱ κ) := apply_row_of_mem_floorFixingSubgroup hb hl
        ((splitFloor_lt_iff_besselFloor_lt hb i).1 hi) j
      simp [mulVec, dotProduct, h_row, Matrix.one_apply, hy.1 i hi]
    · rw [mem_unitaryGroupOf_iff_forall_dotProduct.1 l.property y y]
      exact hy.2
  · -- Above the top floor every coordinate has floor below `b`, so `y = 0`.
    have h_lt (i : BesselIndex ϱ κ) : splitFloor i < b := by
      rcases i with a | i | a
      · simpa using a.isLt.trans_le (show ϱ ≤ b by omega)
      · simp only [splitFloor_middle]
        omega
      · simpa using a.isLt.trans_le (show ϱ ≤ b by omega)
    have hy₀ : y = 0 := funext fun i ↦ hy.1 i (h_lt i)
    subst hy₀
    rwa [mulVec_zero]

/-- For `l ∈ H_b`, the point `l⁻¹ f_b` of the frame vector `f_b` lies on the quadric of floor `b`
with norm `h(f_b, f_b)`. -/
theorem frameOrbitPoint_mem_floorQuadric {b : Fin (ϱ + 1)} {l : unitaryGroupOf (splitGram ϱ T)}
    (hl : l ∈ floorFixingSubgroup ϱ T b) :
    frameOrbitPoint b l ∈
      floorQuadric ϱ b T (splitGram ϱ T (besselFrame b) (besselFrame b)) := by
  rw [frameOrbitPoint_def]
  refine mulVec_mem_floorQuadric (inv_mem hl)
    ⟨fun i hi ↦ Pi.single_eq_of_ne ?_ 1, by simp⟩
  rintro rfl
  rw [splitFloor_lt_iff_besselFloor_lt b.is_le, besselFloor_besselFrame] at hi
  exact lt_irrefl _ hi

end TauCeti
