/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.TopComplement
public import TauCeti.AlgebraicGeometry.VectorBundle.Functoriality

/-!
# Pullback along inverse maps and the complement of the unit ideal
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

open TauCeti.AlgebraicGeometry

/-- Restricting a finite locally free sheaf to `X ∖ V(⊤)` and pulling back along
`(topComplIso X).inv` is naturally isomorphic to the identity functor. -/
def pullbackTopComplCompInv (X : Scheme.{u}) :
    FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι (⊤ : X.IdealSheafData).support.compl) ⋙
        FiniteLocallyFreeSheaf.pullback (topComplIso X).inv ≅
      𝟭 (FiniteLocallyFreeSheaf X) :=
  FiniteLocallyFreeSheaf.pullbackCompIsoId (by
    rw [← topComplIso_hom, (topComplIso X).inv_hom_id])

/-- Pullback along the inverse followed by restriction recovers the original sheaf. -/
def pullbackTopComplInvComp (X : Scheme.{u}) :
    FiniteLocallyFreeSheaf.pullback (topComplIso X).inv ⋙
      FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι (⊤ : X.IdealSheafData).support.compl) ≅
      𝟭 _ :=
  FiniteLocallyFreeSheaf.pullbackCompIsoId (by
    rw [← topComplIso_hom, (topComplIso X).hom_inv_id])

/-- The forward component of `pullbackTopComplCompInv` is the pullback composition comparison. -/
@[simp] lemma pullbackTopComplCompInv_hom_app (X : Scheme.{u})
    (E : FiniteLocallyFreeSheaf X) :
    (pullbackTopComplCompInv X).hom.app E =
      (FiniteLocallyFreeSheaf.pullbackCompIsoId (by
        rw [← topComplIso_hom, (topComplIso X).inv_hom_id])).hom.app E := (rfl)

/-- The inverse component of `pullbackTopComplCompInv` is the pullback composition comparison. -/
@[simp] lemma pullbackTopComplCompInv_inv_app (X : Scheme.{u})
    (E : FiniteLocallyFreeSheaf X) :
    (pullbackTopComplCompInv X).inv.app E =
      (FiniteLocallyFreeSheaf.pullbackCompIsoId (by
        rw [← topComplIso_hom, (topComplIso X).inv_hom_id])).inv.app E := (rfl)

/-- The forward component of `pullbackTopComplInvComp` is the pullback composition comparison. -/
@[simp] lemma pullbackTopComplInvComp_hom_app (X : Scheme.{u})
    (E : FiniteLocallyFreeSheaf ((⊤ : X.IdealSheafData).support.compl : Scheme.{u})) :
    (pullbackTopComplInvComp X).hom.app E =
      (FiniteLocallyFreeSheaf.pullbackCompIsoId (by
        rw [← topComplIso_hom, (topComplIso X).hom_inv_id])).hom.app E := (rfl)

/-- The inverse component of `pullbackTopComplInvComp` is the pullback composition comparison. -/
@[simp] lemma pullbackTopComplInvComp_inv_app (X : Scheme.{u})
    (E : FiniteLocallyFreeSheaf ((⊤ : X.IdealSheafData).support.compl : Scheme.{u})) :
    (pullbackTopComplInvComp X).inv.app E =
      (FiniteLocallyFreeSheaf.pullbackCompIsoId (by
        rw [← topComplIso_hom, (topComplIso X).hom_inv_id])).inv.app E := (rfl)

/-- Pullback along the inverse open isomorphism, with restriction as its inverse equivalence. -/
@[expose]
def pullbackTopComplEquiv (X : Scheme.{u}) :
    FiniteLocallyFreeSheaf ((⊤ : X.IdealSheafData).support.compl : Scheme.{u}) ≌
      FiniteLocallyFreeSheaf X :=
  CategoryTheory.Equivalence.mk (FiniteLocallyFreeSheaf.pullback (topComplIso X).inv)
    (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι (⊤ : X.IdealSheafData).support.compl))
    (pullbackTopComplInvComp X).symm (pullbackTopComplCompInv X)

end AlgebraicGeometry.Scheme
