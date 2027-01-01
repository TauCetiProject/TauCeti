/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Points.Basic
public import TauCeti.AlgebraicGeometry.AbelianVariety.Product
import TauCeti.CategoryTheory.Monoidal.Cartesian.Mon

/-!
# The points of a product of abelian varieties

For abelian varieties `A` and `B` over a field `K` and a scheme `T` over `K`, the group `(A × B)(T)`
is the product of the groups `A(T)` and `B(T)`, by the two projections
(`TauCeti.AlgebraicGeometry.AbelianVariety.prodPointsAddEquiv`). For a `K`-algebra `L` and
`T = Spec L`, this is the statement for `L`-valued points
(`TauCeti.AlgebraicGeometry.AbelianVariety.Points.prodEquiv`).
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

namespace TauCeti.AlgebraicGeometry.AbelianVariety

variable {K : Type u} [Field K]

/-- The points of `A × B` with values in a scheme `T` over `K`, written additively, are the pairs of
points of `A` and `B`: a point goes to its images under the two projections. -/
noncomputable def prodPointsAddEquiv (A B : AbelianVariety K) (T : Over (Spec (.of K))) :
    Additive (T ⟶ (prod A B).toOver) ≃+ Additive (T ⟶ A.toOver) × Additive (T ⟶ B.toOver) :=
  have : IsMonHom (eqToIso (prod_toOver A B)).hom := ⟨prod_one A B, prod_mul A B⟩
  ((Hom.mulEquivCongrRight (eqToIso (prod_toOver A B)) T).trans
    (homMulEquivToProd T A.toOver B.toOver)).toAdditive.trans (AddEquiv.prodAdditive _ _)

/-- A point of `A × B` corresponds to its images under the two projections. -/
@[simp]
theorem prodPointsAddEquiv_apply (A B : AbelianVariety K) (T : Over (Spec (.of K)))
    (x : Additive (T ⟶ (prod A B).toOver)) :
    prodPointsAddEquiv A B T x = (.ofMul (x.toMul ≫ Hom.toOverHom (prod.fst A B)),
      .ofMul (x.toMul ≫ Hom.toOverHom (prod.snd A B))) := by
  have : IsMonHom (eqToIso (prod_toOver A B)).hom := ⟨prod_one A B, prod_mul A B⟩
  -- `Hom.mulEquivCongrRight` is defined through the Yoneda embedding; it is postcomposition.
  have h : Hom.mulEquivCongrRight (eqToIso (prod_toOver A B)) T x.toMul =
      x.toMul ≫ eqToHom (prod_toOver A B) := Hom.mulEquivCongrRight_apply _ T x.toMul
  simp [prodPointsAddEquiv, h]

/-- A pair of points of `A` and `B` corresponds to the point of `A × B` that they lift to. -/
@[simp]
theorem prodPointsAddEquiv_symm_apply (A B : AbelianVariety K) (T : Over (Spec (.of K)))
    (p : Additive (T ⟶ A.toOver) × Additive (T ⟶ B.toOver)) :
    (prodPointsAddEquiv A B T).symm p =
      .ofMul (CartesianMonoidalCategory.lift p.1.toMul p.2.toMul ≫
        eqToHom (prod_toOver A B).symm) := by
  rw [AddEquiv.symm_apply_eq, prodPointsAddEquiv_apply]
  exact Prod.ext (Additive.toMul.injective (by simp)) (Additive.toMul.injective (by simp))

namespace Points

variable (A B : AbelianVariety K) (L : Type u) [CommRing L] [Algebra K L]

/-- **The points of a product of abelian varieties** are the pairs of points of the two factors. It
is the case `T = Spec L` of `TauCeti.AlgebraicGeometry.AbelianVariety.prodPointsAddEquiv`. -/
noncomputable def prodEquiv : (prod A B).Points L ≃+ A.Points L × B.Points L :=
  prodPointsAddEquiv A B _

variable {A B L}

/-- The components of a point of a product are its images under the two projections. -/
@[simp]
theorem prodEquiv_apply (P : (prod A B).Points L) :
    prodEquiv A B L P = (mapHom L (prod.fst A B) P, mapHom L (prod.snd A B) P) :=
  (prodPointsAddEquiv_apply A B _ P).trans <| Prod.ext
    (Additive.toMul.injective (toMul_mapHom _ P).symm)
    (Additive.toMul.injective (toMul_mapHom _ P).symm)

@[simp]
theorem mapHom_fst_prodEquiv_symm (P : A.Points L × B.Points L) :
    mapHom L (prod.fst A B) ((prodEquiv A B L).symm P) = P.1 :=
  congrArg Prod.fst ((prodEquiv_apply _).symm.trans ((prodEquiv A B L).apply_symm_apply P))

@[simp]
theorem mapHom_snd_prodEquiv_symm (P : A.Points L × B.Points L) :
    mapHom L (prod.snd A B) ((prodEquiv A B L).symm P) = P.2 :=
  congrArg Prod.snd ((prodEquiv_apply _).symm.trans ((prodEquiv A B L).apply_symm_apply P))

end Points

end TauCeti.AlgebraicGeometry.AbelianVariety
