/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Points.Basic
public import TauCeti.AlgebraicGeometry.AbelianVariety.Product

/-!
# The points of a product of abelian varieties

For abelian varieties `A` and `B` over a field `K` and a `K`-algebra `L`, the group `(A × B)(L)` is
the product of the groups `A(L)` and `B(L)`, by the maps on points of the two projections
(`TauCeti.AlgebraicGeometry.AbelianVariety.Points.prodEquiv`).
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

namespace TauCeti.AlgebraicGeometry.AbelianVariety.Points

variable {K : Type u} [Field K] (A B : AbelianVariety K) (L : Type u) [CommRing L] [Algebra K L]

/-- **The points of a product of abelian varieties** are the pairs of points of the two factors. -/
noncomputable def prodEquiv : (prod A B).Points L ≃+ A.Points L × B.Points L where
  toFun P := (mapHom L (prod.fst A B) P, mapHom L (prod.snd A B) P)
  invFun P := .ofMul (CartesianMonoidalCategory.lift P.1.toMul P.2.toMul ≫
    eqToHom (prod_toOver A B).symm)
  left_inv P := Additive.toMul.injective <| prod.toOver_hom_ext (by simp) (by simp)
  right_inv P := Prod.ext (Additive.toMul.injective (by simp)) (Additive.toMul.injective (by simp))
  map_add' P Q := by simp only [map_add, Prod.mk_add_mk]

variable {A B L}

/-- The components of a point of a product are its images under the two projections. -/
@[simp]
theorem prodEquiv_apply (P : (prod A B).Points L) :
    prodEquiv A B L P = (mapHom L (prod.fst A B) P, mapHom L (prod.snd A B) P) :=
  (rfl)

@[simp]
theorem mapHom_fst_prodEquiv_symm (P : A.Points L × B.Points L) :
    mapHom L (prod.fst A B) ((prodEquiv A B L).symm P) = P.1 :=
  congrArg Prod.fst ((prodEquiv A B L).apply_symm_apply P)

@[simp]
theorem mapHom_snd_prodEquiv_symm (P : A.Points L × B.Points L) :
    mapHom L (prod.snd A B) ((prodEquiv A B L).symm P) = P.2 :=
  congrArg Prod.snd ((prodEquiv A B L).apply_symm_apply P)

end TauCeti.AlgebraicGeometry.AbelianVariety.Points
