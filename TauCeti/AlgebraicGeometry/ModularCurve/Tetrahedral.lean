/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.LevelThreeLine
public import TauCeti.GroupTheory.TriangleGroup.Polyhedral
import TauCeti.RingTheory.Invariant.PowerBasis

/-!
# The tetrahedral action on the level-three line

The two substitutions of the level-three normal form of Katz and Mazur
(*Arithmetic Moduli of Elliptic Curves*, §2.2.11) generate a copy of the alternating
group on four letters. The identification specifies the permutations corresponding to
both substitutions, so one can compare actions on the coordinate of the level-three line.

We use `TriangleGroup.equivAlternatingGroupOfGenerators` for the identification.
The triangle presentation gives a surjection. The power basis over the invariant ring
forces the image to have at least twelve elements, even in characteristic two.
-/

public section

open Polynomial Equiv

namespace TauCeti.LevelThreeRing

variable {R : Type*} [CommRing R] {ζ : R} (hζ : ζ ^ 2 + ζ + 1 = 0) (h3 : IsUnit (3 : R))

local notation "σ" => addTwoDivSubOneAut h3
local notation "τ" => rotationAut ζ (pow_three_eq_one_of_sq_add_add_one_eq_zero hζ)

private theorem rotationAut_mul_addTwoDivSubOneAut_pow_three : (τ * σ) ^ 3 = 1 := by
  have ht := rotationAut_pow_three ζ (pow_three_eq_one_of_sq_add_add_one_eq_zero hζ)
  have hs : σ * σ = 1 := AlgEquiv.ext (addTwoDivSubOneAut_addTwoDivSubOneAut h3)
  calc
    _ = τ * (σ * τ * σ) * τ * σ := by simp [pow_succ, mul_assoc]
    _ = τ ^ 3 * σ * τ ^ 3 * σ := by
      rw [addTwoDivSubOneAut_mul_rotationAut_mul_addTwoDivSubOneAut hζ h3]
      simp [pow_succ, mul_assoc]
    _ = 1 := by simp [ht, hs]

variable [Nontrivial R]

private theorem twelve_le_natCard_tetrahedralGroup :
    12 ≤ Nat.card (tetrahedralGroup ζ hζ h3) := by
  have := isInvariant_tetrahedralGroup hζ h3
  rw [← powerBasis_dim R]
  exact (powerBasis R).dim_le_natCard_of_isInvariant _

/-- Identify the substitutions over the level-three invariant line with the even
permutations of four letters, using the generators of `TriangleGroup.equivTetrahedral`. -/
noncomputable def tetrahedralGroupEquiv :
    tetrahedralGroup ζ hζ h3 ≃* alternatingGroup (Fin 4) :=
  TriangleGroup.equivAlternatingGroupOfGenerators (p := σ) (q := τ)
    (by rw [sq]; exact AlgEquiv.ext (addTwoDivSubOneAut_addTwoDivSubOneAut h3))
    (rotationAut_pow_three _ _) (rotationAut_mul_addTwoDivSubOneAut_pow_three hζ h3)
    (by rw [tetrahedralGroup_eq_closure, Set.pair_comm])
    (twelve_le_natCard_tetrahedralGroup hζ h3)

/-- The involution corresponds to the double transposition `(01)(23)`. -/
@[simp]
theorem tetrahedralGroupEquiv_addTwoDivSubOneAut :
    (tetrahedralGroupEquiv hζ h3 ⟨σ, addTwoDivSubOneAut_mem_tetrahedralGroup hζ h3⟩ :
      Perm (Fin 4)) = swap 0 1 * swap 2 3 := by
  simp [tetrahedralGroupEquiv]

/-- The rotation corresponds to the three-cycle `(012)`. -/
@[simp]
theorem tetrahedralGroupEquiv_rotationAut :
    (tetrahedralGroupEquiv hζ h3 ⟨τ, rotationAut_mem_tetrahedralGroup hζ h3⟩ :
      Perm (Fin 4)) = ([0, 1, 2] : List (Fin 4)).formPerm := by
  simp [tetrahedralGroupEquiv]

/-- The twelve substitutions of the level-three line are distinct. -/
@[simp]
theorem natCard_tetrahedralGroup : Nat.card (tetrahedralGroup ζ hζ h3) = 12 := by
  rw [Nat.card_congr (tetrahedralGroupEquiv hζ h3).toEquiv, nat_card_alternatingGroup,
    Nat.card_fin]
  decide

end TauCeti.LevelThreeRing
