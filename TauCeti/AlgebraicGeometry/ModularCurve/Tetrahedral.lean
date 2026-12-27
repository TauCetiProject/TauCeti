/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.LevelThreeLine
public import TauCeti.GroupTheory.TriangleGroup.Polyhedral
import TauCeti.Algebra.Group.Subgroup.Finite
import TauCeti.RingTheory.Invariant.PowerBasis

/-!
# The tetrahedral action on the level-three line

The two substitutions of the level-three normal form of Katz and Mazur
(*Arithmetic Moduli of Elliptic Curves*, §2.2.11) generate a copy of the alternating
group on four letters. The identification specifies the permutations corresponding to
both substitutions, so one can compare actions on the coordinate of the level-three line.

The construction follows `TriangleGroup.nonempty_closure_mulEquiv_alternatingGroup`,
keeping the map on generators and deriving the order bound from the invariant ring.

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

private noncomputable def substitutionRep :
    TriangleGroup 2 3 3 →* (LevelThreeRing R ≃ₐ[R[X]] LevelThreeRing R) :=
  TriangleGroup.lift σ τ (τ * σ)⁻¹
    (by rw [sq]; exact AlgEquiv.ext (addTwoDivSubOneAut_addTwoDivSubOneAut h3))
    (rotationAut_pow_three _ _)
    (by rw [inv_pow, rotationAut_mul_addTwoDivSubOneAut_pow_three hζ h3, inv_one])
    (by rw [mul_assoc, inv_mul_cancel])

private theorem range_substitutionRep :
    (substitutionRep hζ h3).range = tetrahedralGroup ζ hζ h3 := by
  rw [TriangleGroup.range_eq_closure, substitutionRep, TriangleGroup.lift_x,
    TriangleGroup.lift_y, tetrahedralGroup_eq_closure, Set.pair_comm]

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
  have := TriangleGroup.finite_two_three_three
  ((substitutionRep hζ h3).mulEquivOfRangeEq (range_substitutionRep hζ h3)
    (TriangleGroup.natCard_two_three_three.le.trans
      (twelve_le_natCard_tetrahedralGroup hζ h3))).symm.trans TriangleGroup.equivTetrahedral

private theorem tetrahedralGroupEquiv_apply_of_eq (g : tetrahedralGroup ζ hζ h3)
    (t : TriangleGroup 2 3 3) (ht : substitutionRep hζ h3 t = g.val) :
    (tetrahedralGroupEquiv hζ h3 g : Perm (Fin 4)) = TriangleGroup.tetrahedralRep t := by
  have := TriangleGroup.finite_two_three_three
  unfold tetrahedralGroupEquiv
  rw [MulEquiv.trans_apply, TriangleGroup.coe_equivTetrahedral_apply]
  congr 1
  rw [MulEquiv.symm_apply_eq]
  exact Subtype.ext (by rw [MonoidHom.coe_mulEquivOfRangeEq_apply, ht])

/-- The involution corresponds to the double transposition `(01)(23)`. -/
@[simp]
theorem tetrahedralGroupEquiv_addTwoDivSubOneAut :
    (tetrahedralGroupEquiv hζ h3 ⟨σ, addTwoDivSubOneAut_mem_tetrahedralGroup hζ h3⟩ :
      Perm (Fin 4)) = swap 0 1 * swap 2 3 := by
  rw [← TriangleGroup.tetrahedralRep_x]
  exact tetrahedralGroupEquiv_apply_of_eq hζ h3 _ _ (by simp [substitutionRep])

/-- The rotation corresponds to the three-cycle `(012)`. -/
@[simp]
theorem tetrahedralGroupEquiv_rotationAut :
    (tetrahedralGroupEquiv hζ h3 ⟨τ, rotationAut_mem_tetrahedralGroup hζ h3⟩ :
      Perm (Fin 4)) = ([0, 1, 2] : List (Fin 4)).formPerm := by
  rw [← TriangleGroup.tetrahedralRep_y]
  exact tetrahedralGroupEquiv_apply_of_eq hζ h3 _ _ (by simp [substitutionRep])

/-- The twelve substitutions of the level-three line are distinct. -/
@[simp]
theorem natCard_tetrahedralGroup : Nat.card (tetrahedralGroup ζ hζ h3) = 12 := by
  rw [Nat.card_congr (tetrahedralGroupEquiv hζ h3).toEquiv, nat_card_alternatingGroup,
    Nat.card_fin]
  decide

end TauCeti.LevelThreeRing
