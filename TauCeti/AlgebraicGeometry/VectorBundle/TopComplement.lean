/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
public import TauCeti.AlgebraicGeometry.VectorBundle.Functoriality

/-!
# Pullback along inverse maps and the complement of the unit ideal
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

/-- Two successive pullbacks recover the original sheaf when the maps compose to the identity. -/
def pullbackCompIsoId {X Y : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ X} (h : f ≫ g = 𝟙 X) :
    pullback g ⋙ pullback f ≅ 𝟭 _ :=
  pullbackComp f g ≪≫ eqToIso (congrArg (fun k ↦ pullback k) h) ≪≫ pullbackId X

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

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

end AlgebraicGeometry.Scheme
