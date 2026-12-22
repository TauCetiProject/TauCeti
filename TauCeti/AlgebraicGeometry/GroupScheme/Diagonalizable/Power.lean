/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Diagonalizable
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Points

/-!
# Power maps of diagonalizable group schemes

Let `M` be a finitely generated abelian group and `S` a scheme. Multiplication by `n` on the
character group `M` induces the `n`-th power map of the diagonalizable group scheme `D_S(M)`: a
point `x` of `D_S(M)` with values in a scheme over `S` is carried to `x ^ n`
(`TauCeti.GroupScheme.comp_diagonalizableMap_nsmul_id`). In particular `D_S(M)` is killed by every
`n` which kills `M` (`TauCeti.GroupScheme.diagonalizable_pow_eq_one_of_nsmul_eq_zero`); no
hypothesis on `S` is needed.

Over an affine base a point with values in a ring `A` is a homomorphism from `M` to `Aˣ`, on which
multiplication by `n` on `M` acts as the `n`-th power. The general case is the base change of the
universal point over `Spec ℤ`.

## References

* M. Demazure, A. Grothendieck et al., *Schémas en groupes* (SGA 3), Exp. I, 4.4 and Exp. VIII, 2:
  diagonalizable group schemes.
-/

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped MonObj Obj

universe u

namespace TauCeti.GroupScheme

/-- Over an affine base, the `n`-th power on the character group induces the `n`-th power of the
universal point. -/
private theorem groupSchemeMap_powMonoidHom (R : Type u) [CommRing R] (G : FGCommGrpCat.{u})
    (n : ℕ) :
    (DiagonalizableGroup.groupSchemeMap R
        (FGCommGrpCat.ofHom (powMonoidHom n : G →* G))).hom.hom =
      𝟙 (DiagonalizableGroup.groupScheme R G).X ^ n := by
  let A := MonoidAlgebra R G
  let e : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)) ⟶
      (DiagonalizableGroup.groupScheme R G).X :=
    (eqToHom (DiagonalizableGroup.groupScheme_def R G).symm).hom.hom
  have : IsIso e := inferInstanceAs
    (IsIso ((Grp.forget _).map (eqToHom (DiagonalizableGroup.groupScheme_def R G).symm)))
  rw [← cancel_epi e, MonObj.comp_pow, Category.comp_id]
  apply (DiagonalizableGroup.schemePointsMulEquiv (R := R) (A := A) G).injective
  rw [DiagonalizableGroup.schemePointsMulEquiv_groupSchemeMap, map_pow]
  ext g
  simp

variable {S : Scheme.{u}} {M : Type u} [AddCommGroup M] [AddGroup.FG M]

/-- **Multiplication by `n` on `M` induces the `n`-th power map of `D_S(M)`.** -/
theorem diagonalizableMap_nsmul_id (n : ℕ) :
    (diagonalizableMap S (n • AddMonoidHom.id M)).hom.hom = 𝟙 (diagonalizable S M).X ^ n := by
  have h : AddMonoidHom.toMultiplicative (n • AddMonoidHom.id M) =
      (powMonoidHom n : Multiplicative M →* Multiplicative M) :=
    MonoidHom.ext fun _ ↦ Multiplicative.toAdd.injective (by simp)
  have key : (Over.pullback (specULiftZIsTerminal.from S)).map
      (DiagonalizableGroup.groupSchemeMap (ULift.{u} ℤ)
        (FGCommGrpCat.ofHom (powMonoidHom n : FGCommGrpCat.of (Multiplicative M) →* _))).hom.hom =
          𝟙 _ ^ n := by
    rw [groupSchemeMap_powMonoidHom, ← Functor.homMonoidHom_apply, map_pow,
      Functor.homMonoidHom_apply, CategoryTheory.Functor.map_id]
  rw [diagonalizableMap_def, h, Functor.mapGrp_map_hom_hom]
  -- `(diagonalizable S M).X` is the base change of `Spec ℤ[M]` by `Functor.mapGrp_obj_X`; `rw`
  -- cannot replace it, as both sides have types depending on it and `mapGrp` is not reducible
  exact key

/-- The homomorphism induced by multiplication by `n` on `M` carries a point `x` of `D_S(M)` to
`x ^ n`. -/
theorem comp_diagonalizableMap_nsmul_id {T : Over S} (x : T ⟶ (diagonalizable S M).X) (n : ℕ) :
    x ≫ (diagonalizableMap S (n • AddMonoidHom.id M)).hom.hom = x ^ n := by
  rw [diagonalizableMap_nsmul_id, MonObj.comp_pow, Category.comp_id]

/-- **`D_S(M)` is killed by every `n` which kills `M`.** -/
theorem diagonalizable_pow_eq_one_of_nsmul_eq_zero {n : ℕ} (hn : ∀ m : M, n • m = 0) {T : Over S}
    (x : T ⟶ (diagonalizable S M).X) : x ^ n = 1 := by
  have h : n • AddMonoidHom.id M = 0 • AddMonoidHom.id M :=
    AddMonoidHom.ext fun m ↦ by simpa using hn m
  rw [← comp_diagonalizableMap_nsmul_id, h, comp_diagonalizableMap_nsmul_id, pow_zero]

end TauCeti.GroupScheme
