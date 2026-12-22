/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.OddGluedBasis

/-!
# The projection defect of an odd glued string

In the split coordinates of `oddGluedBasis`, projection to the string kills the ordinary
and the last definite coordinates. In glued coordinates it additionally transfers the
last definite coefficient to the middle string coordinate, divided by the level. Thus the
last coefficient modulo the level detects whether a projected lattice vector already
belongs to the lattice. This is the obstruction between the projected and intersected
string lattices.

For the residue obstruction in the glued string lattice, see
`New.Grading.SpansLattice.odd_and_exists_place_of_notMem_latticeMinus` in
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/blob/72fead1/grh/src/New/UpperBound/Seesaw/StandardLines.lean).
-/

public section

open Matrix

namespace TauCeti

variable {R X : Type*} [DecidableEq X]

/-- The diagonal projection to the string in the split layout of `oddGluedBasis`. -/
def oddGluedStringProjection [Zero R] [One R] (r : ℕ) :
    Matrix (SplitIndex r (X ⊕ Fin 2)) (SplitIndex r (X ⊕ Fin 2)) R :=
  diagonal fun
    | .inr (.inl (.inl _)) => 0
    | .inr (.inl (.inr i)) => if i = 0 then 1 else 0
    | _ => 1

/-- The diagonal mask for string projection in the split layout. -/
theorem oddGluedStringProjection_def [Zero R] [One R] (r : ℕ) :
    oddGluedStringProjection (X := X) (R := R) r = diagonal fun
      | .inr (.inl (.inl _)) => 0
      | .inr (.inl (.inr i)) => if i = 0 then 1 else 0
      | _ => 1 := by
  rfl

/-- A projection entry is `1` on the string diagonal and `0` elsewhere. -/
@[simp]
theorem oddGluedStringProjection_apply [Zero R] [One R] (r : ℕ)
    (i j : SplitIndex r (X ⊕ Fin 2)) :
    oddGluedStringProjection (R := R) r i j = if i = j then
      match i with
      | .inr (.inl (.inl _)) => 0
      | .inr (.inl (.inr k)) => if k = 0 then 1 else 0
      | _ => 1
    else 0 := by
  rw [oddGluedStringProjection_def, diagonal_apply]

/-- In split coordinates, projection keeps the two outer blocks and the middle string
coordinate and erases the entire definite block. -/
@[simp]
theorem oddGluedStringProjection_mulVec [Semiring R] [Fintype X] (r : ℕ)
    (v : SplitIndex r (X ⊕ Fin 2) → R) (i : SplitIndex r (X ⊕ Fin 2)) :
    (oddGluedStringProjection r *ᵥ v) i =
      match i with
      | .inr (.inl (.inl _)) => 0
      | .inr (.inl (.inr j)) => if j = 0 then v i else 0
      | _ => v i := by
  rw [oddGluedStringProjection, mulVec_diagonal]
  rcases i with _ | (_ | _) | _ <;> simp [ite_mul]

variable [Fintype X]

-- These are the middle string and the last definite coordinate in the split layout.
local notation "mid" => Sum.inr (Sum.inl (Sum.inr (0 : Fin 2)))
local notation "last" => Sum.inr (Sum.inl (Sum.inr (1 : Fin 2)))

/-- Expressing the string projection in the glued basis adds one off-diagonal entry:
`↑π⁻¹ * star (↑π⁻¹ : R)` in the middle-string row and last-definite column. -/
@[simp]
theorem oddGluedStringProjection_mul_oddGluedBasis [Semiring R] [StarMul R]
    (r : ℕ) (u : unitary R) (π : Rˣ) :
    oddGluedStringProjection r * oddGluedBasis (X := X) r u π =
      oddGluedBasis r u π * (oddGluedStringProjection r +
        Matrix.single mid last (↑π⁻¹ * star (↑π⁻¹ : R))) := by
  rw [mul_add, oddGluedStringProjection]
  ext i j
  rw [diagonal_mul, Matrix.add_apply, mul_diagonal]
  by_cases hj : j = last
  · subst j
    rw [mul_single_apply_same]
    rcases i with _ | (_ | k) | _
    · simp
    · simp
    · fin_cases k <;> simp
    · simp
  · rw [mul_single_apply_of_ne _ _ _ _ _ hj, add_zero]
    rcases i with _ | (_ | i) | _ <;> rcases j with _ | (_ | j) | _ <;>
      (try fin_cases i) <;> (try fin_cases j) <;> simp_all

/-- A vector with integral glued coordinates still has integral glued coordinates after
projection to the string precisely when its last definite coefficient is divisible by the
level `a = π * star π`. -/
theorem exists_oddGluedBasis_mulVec_eq_projection_iff_dvd [CommRing R] [StarMul R]
    {O : Subring R} {a : O}
    (r : ℕ) (u : unitary R) (π : Rˣ) (ha : (a : R) = (π : R) * star (π : R))
    (v : SplitIndex r (X ⊕ Fin 2) → O) :
    (∃ w : SplitIndex r (X ⊕ Fin 2) → O,
      oddGluedBasis r u π *ᵥ (fun i ↦ (w i : R)) =
        oddGluedStringProjection r *ᵥ (oddGluedBasis r u π *ᵥ (fun i ↦ (v i : R)))) ↔
      a ∣ v last := by
  let d : R := ↑π⁻¹ * star (↑π⁻¹ : R)
  have had : (a : R) * d = 1 := by
    rw [ha]
    have hπ := (star π).mul_inv
    rw [Units.coe_star, Units.coe_star_inv] at hπ
    dsimp [d]
    linear_combination (π : R) * (↑π⁻¹ : R) * hπ + π.mul_inv
  let M := oddGluedBasis (X := X) r u π
  let P : Matrix (SplitIndex r (X ⊕ Fin 2)) _ R := oddGluedStringProjection r
  let z : SplitIndex r (X ⊕ Fin 2) → R := fun i ↦ v i
  have hsingle : Matrix.single (mid : SplitIndex r (X ⊕ Fin 2)) last d *ᵥ z =
      Pi.single mid (d * v last) := by
    simp only [single_mulVec_eq, ← Pi.single_smul', smul_eq_mul, mul_one, z]
  have hproj : P *ᵥ (M *ᵥ z) = M *ᵥ (P *ᵥ z + Pi.single mid (d * v last)) := by
    calc
      _ = (P * M) *ᵥ z := mulVec_mulVec z P M
      _ = (M * (P + Matrix.single mid last d)) *ᵥ z :=
        congrArg (· *ᵥ z) (oddGluedStringProjection_mul_oddGluedBasis r u π)
      _ = _ := by rw [← mulVec_mulVec, add_mulVec, hsingle]
  have hM : Function.Injective (M.mulVec) :=
    Matrix.mulVec_injective_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det M).2 (isUnit_det_oddGluedBasis r u π))
  have hcoord (i : SplitIndex r (X ⊕ Fin 2)) : (P *ᵥ z) i ∈ O := by
    rcases i with _ | (_ | i) | _ <;> (try fin_cases i) <;> simp [P, z]
  rw [hproj]
  constructor
  · rintro ⟨w, hw⟩
    have hv := congrFun (hM hw) mid
    have hb : (w mid - v mid : O) * a = v last := by
      apply Subtype.ext
      simp only [P, z, oddGluedStringProjection_mulVec, Pi.add_apply, Pi.single_eq_same] at hv
      have he : (w mid : R) - v mid = d * v last := eq_sub_of_add_eq' hv.symm |>.symm
      calc
        _ = (d * (v last : R)) * a := by
          have hsub : ((w mid - v mid : O) : R) = (w mid : R) - v mid :=
            map_sub O.subtype _ _
          rw [Subring.coe_mul, hsub, he]
        _ = v last := by linear_combination (v last : R) * had
    exact ⟨w mid - v mid, by rw [mul_comm a]; exact hb.symm⟩
  · rintro ⟨t, ht⟩
    have hd : d * (v last : R) = t := by
      rw [ht, Subring.coe_mul, ← mul_assoc, mul_comm d (a : R), had, one_mul]
    let y : SplitIndex r (X ⊕ Fin 2) → R := P *ᵥ z + Pi.single mid (d * (v last : R))
    refine ⟨fun i ↦ ⟨y i, ?_⟩, rfl⟩
    have hs : (Pi.single (M := fun _ : SplitIndex r (X ⊕ Fin 2) ↦ R) mid (t : R)) i ∈ O := by
      by_cases hi : i = mid <;> simp [hi]
    simpa only [y, Pi.add_apply, hd] using O.add_mem (hcoord i) hs

end TauCeti
