/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.ExtendedAffine
public import TauCeti.GroupTheory.DoubleCoset.Map
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.BruhatCell

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

/-!
# Iwahori cells of permutation matrices

For an embedding of a local ring `R` into a commutative ring `K`, write `I` for the image of
the standard Iwahori subgroup of `GLₙ(R)` in `GLₙ(K)`. For a permutation matrix `P_w`, the
left cosets in `I P_w I` identify by reduction with the ordinary Bruhat cell `B P_w B / B`
over the residue field.

This gives coordinates indexed by the inversions of `w⁻¹`, using
`TauCeti.unitriangularInversionGroupEquivBruhatCell` and
`TauCeti.unitriangularInversionGroupEquivFun`. For a finite residue field of order `q`,
the cell has `q ^ ℓ(w)` points. The finite Weyl group length of a permutation agrees with
its Iwahori–Weyl length at zero translation.
-/

public section

open Matrix IsLocalRing DoubleCoset
open scoped Pointwise

namespace TauCeti

variable {ι : Type*} [Fintype ι] [LinearOrder ι]
  {R K : Type*} [CommRing R] [IsLocalRing R] [CommRing K]

/-- The cell `I g I / I` in the left coset space of the image of the standard Iwahori. -/
def iwahoriCell (f : R →+* K) (g : GL ι K) :
    Set (GL ι K ⧸ (iwahori ι R).map (GeneralLinearGroup.map f)) :=
  QuotientGroup.mk '' doubleCoset g ((iwahori ι R).map (GeneralLinearGroup.map f))
    ((iwahori ι R).map (GeneralLinearGroup.map f))

/-- The Iwahori cell is the image of its double coset in the left coset space. -/
theorem iwahoriCell_def (f : R →+* K) (g : GL ι K) :
    iwahoriCell f g =
      QuotientGroup.mk '' doubleCoset g ((iwahori ι R).map (GeneralLinearGroup.map f))
        ((iwahori ι R).map (GeneralLinearGroup.map f)) :=
  (rfl)

/-- A left coset belongs to the Iwahori cell of `g` exactly when its representative lies in
`I g I`. -/
@[simp]
theorem mk_mem_iwahoriCell_iff (f : R →+* K) (g x : GL ι K) :
    QuotientGroup.mk x ∈ iwahoriCell f g ↔
      x ∈ doubleCoset g ((iwahori ι R).map (GeneralLinearGroup.map f))
        ((iwahori ι R).map (GeneralLinearGroup.map f)) := by
  have hmul := Submonoid.coe_mul_self_eq ((iwahori ι R).map (GeneralLinearGroup.map f)).toSubmonoid
  rw [Subgroup.coe_toSubmonoid] at hmul
  rw [iwahoriCell_def, ← Set.mem_preimage, QuotientGroup.preimage_image_mk_eq_mul,
    doubleCoset, mul_assoc, hmul]

/-- Reduction of integral representatives identifies the left cosets in the Iwahori double
coset of a permutation matrix with the corresponding residue-field Bruhat cell. -/
noncomputable def iwahoriPermutationCellEquivBruhatCell (f : R →+* K)
    (hf : Function.Injective f) (w : Equiv.Perm ι) :
    iwahoriCell f (permutationGL w) ≃ bruhatCell (ResidueField R) w :=
  let r := GeneralLinearGroup.map (n := ι) (residue R)
  let B := upperTriangularGroup ι (ResidueField R)
  let hB : B.comap r = iwahori ι R := comap_generalLinearGroupMap_residue_upperTriangularGroup
  let hr := GeneralLinearGroup.map_surjective (n := ι) (residue R) residue_surjective
  let extend := leftCosetsEquivOfComap (GeneralLinearGroup.map f) (H := iwahori ι R) rfl
    (Subgroup.comap_map_eq_self_of_injective (GeneralLinearGroup.map_injective hf) (iwahori ι R))
    (map_permutationGL f w)
  let reduce := leftCosetsEquivOfComap r (H := iwahori ι R)
    (hB ▸ Subgroup.map_comap_eq_self_of_surjective hr B) hB (map_permutationGL (residue R) w)
  (Equiv.subtypeEquivRight (Set.ext_iff.mp (iwahoriCell_def f (permutationGL w)))).trans
    (extend.symm.trans
      (reduce.trans (Equiv.subtypeEquivRight (Set.ext_iff.mp (bruhatCell_def w).symm))))

/-- On a representative over `R`, the permutation-cell equivalence reduces the matrix
entrywise to the residue field. -/
@[simp]
theorem coe_iwahoriPermutationCellEquivBruhatCell_mk (f : R →+* K)
    (hf : Function.Injective f) (w : Equiv.Perm ι) {g : GL ι R}
    (hg : g ∈ doubleCoset (permutationGL w) (iwahori ι R) (iwahori ι R)) :
    (iwahoriPermutationCellEquivBruhatCell f hf w
      ⟨QuotientGroup.mk (GeneralLinearGroup.map f g), (mk_mem_iwahoriCell_iff _ _ _).2
        (map_permutationGL f w ▸ map_mem_doubleCoset (GeneralLinearGroup.map f)
          (fun _ ↦ Subgroup.mem_map_of_mem _) (fun _ ↦ Subgroup.mem_map_of_mem _) hg)⟩ :
      GL ι (ResidueField R) ⧸ upperTriangularGroup ι (ResidueField R)) =
      QuotientGroup.mk (GeneralLinearGroup.map (residue R) g) := by
  simp only [iwahoriPermutationCellEquivBruhatCell, Equiv.trans_apply,
    Equiv.subtypeEquivRight_apply_coe]
  let e := leftCosetsEquivOfComap (GeneralLinearGroup.map f) (H := iwahori ι R) rfl
    (Subgroup.comap_map_eq_self_of_injective (GeneralLinearGroup.map_injective hf) (iwahori ι R))
    (map_permutationGL f w)
  let I := (iwahori ι R).map (GeneralLinearGroup.map f)
  have he (x : (QuotientGroup.mk : GL ι K → GL ι K ⧸ I) '' doubleCoset (permutationGL w) I I)
      (hx : x.val = QuotientGroup.mk (GeneralLinearGroup.map f g)) :
      e.symm x = ⟨QuotientGroup.mk g, Set.mem_image_of_mem _ hg⟩ :=
    (Equiv.symm_apply_eq e).2 (Subtype.ext (hx.trans
      (coe_leftCosetsEquivOfComap_mk (GeneralLinearGroup.map f) rfl
        (Subgroup.comap_map_eq_self_of_injective (GeneralLinearGroup.map_injective hf) _)
        (map_permutationGL f w) hg).symm))
  rw [he _ rfl]
  exact coe_leftCosetsEquivOfComap_mk _ _ _ _ hg

/-- The coordinates of an Iwahori permutation cell are indexed by the inversions of the
inverse permutation and take arbitrary values in the residue field. -/
noncomputable def iwahoriPermutationCellEquivFun (f : R →+* K)
    (hf : Function.Injective f) (w : Equiv.Perm ι) :
    iwahoriCell f (permutationGL w) ≃
      (Finset.univ.inversions ⇑w.symm → ResidueField R) :=
  (iwahoriPermutationCellEquivBruhatCell f hf w).trans
    ((unitriangularInversionGroupEquivBruhatCell (ResidueField R) w).symm.trans
      (unitriangularInversionGroupEquivFun (ResidueField R) w))

/-- The coordinates of a coset whose reduction is `j P_w B` are the inversion entries of
the upper-unitriangular matrix `j`. -/
theorem iwahoriPermutationCellEquivFun_apply_of_reduction (f : R →+* K)
    (hf : Function.Injective f) (w : Equiv.Perm ι) (x : iwahoriCell f (permutationGL w))
    (j : unitriangularInversionGroup (ResidueField R) w)
    (hx : (iwahoriPermutationCellEquivBruhatCell f hf w x :
      GL ι (ResidueField R) ⧸ upperTriangularGroup ι (ResidueField R)) =
      QuotientGroup.mk ((j : GL ι (ResidueField R)) * permutationGL w))
    (p : Finset.univ.inversions ⇑w.symm) :
    iwahoriPermutationCellEquivFun f hf w x p =
      ((j : GL ι (ResidueField R)) : Matrix ι ι (ResidueField R)) p.val.1 p.val.2 := by
  have h : iwahoriPermutationCellEquivBruhatCell f hf w x =
      unitriangularInversionGroupEquivBruhatCell (ResidueField R) w j :=
    Subtype.ext (hx.trans (coe_unitriangularInversionGroupEquivBruhatCell_apply w j).symm)
  simp only [iwahoriPermutationCellEquivFun, Equiv.trans_apply, h, Equiv.symm_apply_apply,
    unitriangularInversionGroupEquivFun_apply]

/-- The Iwahori double coset of a permutation matrix contains `q ^ ℓ(w)` left cosets
when the residue field has `q` elements. Here `ℓ(w)` is the Coxeter length of the permutation.
With an infinite residue field, `Nat.card` is zero for cells of positive length. -/
theorem natCard_iwahoriCell_permutationGL {n : ℕ} (f : R →+* K)
    (hf : Function.Injective f) (w : Equiv.Perm (Fin n)) :
    Nat.card (iwahoriCell f (permutationGL w)) =
      Nat.card (ResidueField R) ^ (permCoxeterSystem n).length w := by
  rw [Nat.card_congr (iwahoriPermutationCellEquivBruhatCell f hf w),
    natCard_bruhatCell_eq_pow_length]

universe u in
/-- The permutation-cell count expressed with the length on the split Iwahori–Weyl group. -/
theorem natCard_iwahoriCell_permutationGL_eq_pow_iwahoriWeylLength {n : ℕ}
    [DecidableEq (GeneralLinear.diagonalRootDatum.{u} (n + 1)).rationalRootSystem.Component]
    (f : R →+* K) (hf : Function.Injective f) (w : Equiv.Perm (Fin (n + 1))) :
    Nat.card (iwahoriCell f (permutationGL w)) = Nat.card (ResidueField R) ^
      (GeneralLinear.diagonalRootBase n).iwahoriWeylLength
        (GeneralLinear.diagonalExtendedAffineWeylGroupMulEquiv.{u} _ (.inr w)) := by
  rw [GeneralLinear.iwahoriWeylLength_diagonalExtendedAffineWeylGroupMulEquiv_inr,
    natCard_iwahoriCell_permutationGL f hf]

end TauCeti
