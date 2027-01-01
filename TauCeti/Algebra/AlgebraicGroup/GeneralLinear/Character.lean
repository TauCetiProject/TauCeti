/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.MultiplicativeMatrix
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.SmoothConnected
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Commutator

/-!
# The characters of the general linear group

Over a domain `R`, every character of the group scheme `GLₙ`, that is, every homomorphism
`GLₙ → 𝔾ₘ`, is an integral power of the determinant. Characters are given by group-like elements of
the coordinate Hopf algebra. For `n ≠ 0` the exponent is unique, so the character group of `GLₙ` is
infinite cyclic. For `n = 0` the group is trivial and the determinant is `1`.

The value of a character at a matrix over a field depends only on the determinant, because the
special linear group over a field has no nontrivial characters. So a character is determined by its
restriction to the matrices `diag(z, 1, …, 1)`, which is a power of `z`. This is applied to the
generic matrix over the field of fractions of the coordinate ring. Over a field and for `n ≠ 0` the
factorization through the determinant is also a case of
`CommHopfAlgCat.Hom.existsUnique_comp_determinantCoordinateMap`.

## Main results

* `TauCeti.GeneralLinear.exists_eq_determinantGroupLike_zpow`: every character is a power of the
  determinant.
* `TauCeti.GeneralLinear.determinantGroupLike_zpow_injective`: the exponent is unique for `n ≠ 0`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, II.1.
-/

public section

open Matrix WithConv
open scoped LaurentPolynomial

namespace TauCeti.GeneralLinear

universe u

variable {R : Type u} [CommRing R]

/-- The restriction of the determinant to the matrices `diag(z, 1, …, 1)` is the coordinate `z`. -/
private theorem mapGroupLike_coordinateBialgHomOfDiagonal_mulSingle (n : ℕ) :
    (coordinateBialgHomOfDiagonal R
      (Pi.mulSingle (0 : Fin (n + 1)) (MultiplicativeGroup.groupLikeT R))).mapGroupLike
        (determinantGroupLike R (n + 1)) = MultiplicativeGroup.groupLikeT R := by
  rw [mapGroupLike_coordinateBialgHomOfDiagonal, Finset.prod_pi_mulSingle']
  simp

/-- **Every character of `GLₙ` over a domain is a power of the determinant.** -/
theorem exists_eq_determinantGroupLike_zpow [IsDomain R] {n : ℕ}
    (χ : GroupLike R (coordinateHopfAlgebra R n)) :
    ∃ k : ℤ, χ = determinantGroupLike R n ^ k := by
  -- It suffices to compare values at the generic point `x`, over the field of fractions `F`.
  let F := FractionRing (coordinateHopfAlgebra R n)
  let x : WithConv (coordinateHopfAlgebra R n →ₐ[R] F) :=
    toConv (IsScalarTower.toAlgHom R (coordinateHopfAlgebra R n) F)
  suffices h : ∃ k : ℤ, χ.characterValue F x = (determinantGroupLike R n).characterValue F x ^ k by
    obtain ⟨k, hk⟩ := h
    refine ⟨k, GroupLike.val_injective <| IsFractionRing.injective (coordinateHopfAlgebra R n) F ?_⟩
    simpa only [GroupLike.val_characterValue, x, ofConv_toConv, IsScalarTower.coe_toAlgHom'] using
      congrArg Units.val (hk.trans (GroupLike.characterValue_zpow _ k x).symm)
  cases n with
  | zero =>
    have hx : x = 1 := (pointsMulEquiv 0).injective (Subsingleton.elim _ _)
    exact ⟨0, by rw [hx, map_one, zpow_zero]⟩
  | succ n =>
    let φ := coordinateBialgHomOfDiagonal R
      (Pi.mulSingle (0 : Fin (n + 1)) (MultiplicativeGroup.groupLikeT R))
    obtain ⟨k, hk⟩ := MultiplicativeGroup.exists_eq_groupLikeT_zpow (φ.mapGroupLike χ)
    refine ⟨k, ?_⟩
    -- `φ(y) = diag(z, 1, …, 1)` has the same determinant `z` as the generic matrix.
    let y := (MultiplicativeGroup.pointsMulEquiv (R := R)).symm
      ((determinantGroupLike R (n + 1)).characterValue F x)
    have hy : (determinantGroupLike R (n + 1)).characterValue F (φ.mapDomain y) =
        (determinantGroupLike R (n + 1)).characterValue F x := by
      rw [GroupLike.characterValue_mapDomain,
        mapGroupLike_coordinateBialgHomOfDiagonal_mulSingle,
        MultiplicativeGroup.characterValue_groupLikeT, MulEquiv.apply_symm_apply]
    have hdet : pointsMulEquiv (n + 1) (x / φ.mapDomain y) ∈
        (GeneralLinearGroup.det : GL (Fin (n + 1)) F →* Fˣ).ker := by
      rw [MonoidHom.mem_ker, ← characterValue_determinantGroupLike, map_div, hy, div_self']
    rw [← SpecialLinearGroup.range_toGL_eq_ker_det] at hdet
    obtain ⟨s, hs⟩ := hdet
    have h := SpecialLinearGroup.map_toGL_eq_one
      ((χ.characterValue F).comp (pointsMulEquiv (R := R) (n + 1)).symm.toMonoidHom) s
    rw [hs, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply, map_div,
      div_eq_one] at h
    rw [h, GroupLike.characterValue_mapDomain, hk, GroupLike.characterValue_zpow,
      MultiplicativeGroup.characterValue_groupLikeT, MulEquiv.apply_symm_apply]

/-- **The powers of the determinant of `GLₙ` are distinct** for `n ≠ 0`. -/
theorem determinantGroupLike_zpow_injective [Nontrivial R] (n : ℕ) [NeZero n] :
    Function.Injective fun k : ℤ ↦ determinantGroupLike R n ^ k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  intro k l h
  have h' := congrArg (coordinateBialgHomOfDiagonal R
    (Pi.mulSingle (0 : Fin (n + 1)) (MultiplicativeGroup.groupLikeT R))).mapGroupLike h
  simp only [map_zpow, mapGroupLike_coordinateBialgHomOfDiagonal_mulSingle] at h'
  have hT := congrArg GroupLike.val h'
  rw [MultiplicativeGroup.groupLikeT_zpow_val, MultiplicativeGroup.groupLikeT_zpow_val] at hT
  -- `LaurentPolynomial.T k` is by definition the monomial `single k 1`.
  exact AddMonoidAlgebra.single_left_injective one_ne_zero hT

end TauCeti.GeneralLinear
