/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Classified
public import TauCeti.AlgebraicGeometry.IdealSheaf.Sections.Basic

/-!
# The Grassmannian classifying map of a family of sections

Suppose restriction from the pullback of the quasi-coherent ambient direct image to the direct
image of the restricted coefficients is an epimorphism. If the latter is finite locally free
of constant rank, the quotient defines a Grassmannian point. For a proper closed family over
a locally Noetherian base, one can obtain these target conditions from finite presentation,
base flatness, first-cohomology vanishing on fibres above closed points of each chart of an
affine cover, and constant fibre section rank.

## References

* N. Nitsure, *Construction of Hilbert and Quot schemes* (2005), arXiv:math/0504590, §5,
  for the construction of Grassmannian points by restriction of twisted sections.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

noncomputable section

variable {S T P P' : Scheme.{u}} {p : P ⟶ S} {g : T ⟶ S} {p' : P' ⟶ T} {g' : P' ⟶ P}
  (w : CommSq g' p' p g) (I : P'.IdealSheafData)

variable (M : P.Modules)

local notation "F(" J ", " h ")" => (Scheme.IdealSheafData.subschemeι J ≫ h)
local notation "C(" J ", " h ", " N ")" =>
  Functor.obj (Scheme.Modules.pullback (Scheme.IdealSheafData.subschemeι J))
    (Functor.obj (Scheme.Modules.pullback h) N)

variable [((pushforward p).obj M).IsQuasicoherent] [Epi (I.closedFamilySectionRestriction w M)]
  (hF : isFiniteLocallyFree T ((pushforward F(I, p')).obj C(I, g', M)))
  {q : ℕ} (hq : ∀ t, FiniteLocallyFreeSheaf.rank ⟨_, hF⟩ t = q)

/-- Restriction classifies a closed family when it is epi, the ambient direct image is
quasi-coherent and the restricted direct image is finite locally free of constant rank. -/
def closedFamilySectionClassifyingHom : T ⟶ grassmannian ((pushforward p).obj M) q :=
  Scheme.Modules.Hom.grassmannianClassifyingHom (Q := ⟨_, hF⟩)
    (I.closedFamilySectionRestriction w M) hq

/-- The closed family classifier uses the direct image of the restricted coefficients. -/
theorem closedFamilySectionClassifyingHom_def :
    I.closedFamilySectionClassifyingHom w M hF hq =
      Scheme.Modules.Hom.grassmannianClassifyingHom (Q := ⟨_, hF⟩)
        (I.closedFamilySectionRestriction w M) hq := (rfl)

/-- The Grassmannian point of a closed test family lies over its ambient base map. -/
@[reassoc (attr := simp)]
theorem closedFamilySectionClassifyingHom_toBase :
    I.closedFamilySectionClassifyingHom w M hF hq ≫
      grassmannianToBase ((pushforward p).obj M) q = g := by
  exact Scheme.Modules.Hom.grassmannianClassifyingHom_toBase (Q := ⟨_, hF⟩)
    (I.closedFamilySectionRestriction w M) hq

/-- The classified quotient is the direct image of the coefficient sheaf on the closed family. -/
def closedFamilySectionClassifyingHomQuotientIso :
    (g.grassmannianClassifiedQuotient
      (I.closedFamilySectionClassifyingHom w M hF hq)
      (I.closedFamilySectionClassifyingHom_toBase w M hF hq)).obj ≅
    (pushforward F(I, p')).obj C(I, g', M) :=
  Scheme.Modules.Hom.grassmannianClassifiedQuotientIso (Q := ⟨_, hF⟩)
    (I.closedFamilySectionRestriction w M) hq

/-- The classified quotient map identifies with the closed family restriction. -/
@[reassoc (attr := simp)]
theorem grassmannianClassifiedQuotientπ_closedFamilySectionClassifyingHomQuotientIso_hom :
    g.grassmannianClassifiedQuotientπ
      (I.closedFamilySectionClassifyingHom w M hF hq)
      (I.closedFamilySectionClassifyingHom_toBase w M hF hq) ≫
        (I.closedFamilySectionClassifyingHomQuotientIso w M hF hq).hom =
    I.closedFamilySectionRestriction w M :=
  Scheme.Modules.Hom.grassmannianClassifiedQuotientπ_grassmannianClassifiedQuotientIso_hom
    (Q := ⟨_, hF⟩) (I.closedFamilySectionRestriction w M) hq

/-- A quotient of the same rank that factors through the restriction quotient determines the
same point. -/
theorem closedFamilySectionClassifyingHom_eq_of_comp_eq {Q : FiniteLocallyFreeSheaf T}
    (r : (Scheme.Modules.pullback g).obj ((pushforward p).obj M) ⟶ Q.obj)
    [Epi r] (hrank : ∀ t, Q.rank t = q)
    (e : (pushforward F(I, p')).obj C(I, g', M) ⟶ Q.obj)
    (he : I.closedFamilySectionRestriction w M ≫ e = r) :
    I.closedFamilySectionClassifyingHom w M hF hq =
      r.grassmannianClassifyingHom hrank :=
  Scheme.Modules.Hom.grassmannianClassifyingHom_eq_of_comp_eq (Q := ⟨_, hF⟩)
    (I.closedFamilySectionRestriction w M) hq r hrank e he

/-- The closed family and a quotient of the same rank define the same Grassmannian point
exactly when their section quotients are isomorphic compatibly with restriction. -/
theorem closedFamilySectionClassifyingHom_eq_iff_exists_iso {Q : FiniteLocallyFreeSheaf T}
    (r : (Scheme.Modules.pullback g).obj ((pushforward p).obj M) ⟶ Q.obj)
    [Epi r] (hrank : ∀ t, Q.rank t = q) :
    I.closedFamilySectionClassifyingHom w M hF hq =
      r.grassmannianClassifyingHom hrank ↔
    ∃ e : (pushforward F(I, p')).obj C(I, g', M) ≅ Q.obj,
      I.closedFamilySectionRestriction w M ≫ e.hom = r :=
  Scheme.Modules.Hom.grassmannianClassifyingHom_eq_iff_exists_iso (Q := ⟨_, hF⟩)
    (q := I.closedFamilySectionRestriction w M) hq r hrank

/-- Two closed families determine the same point exactly when their section quotients are
isomorphic compatibly with restriction. -/
theorem closedFamilySectionClassifyingHom_eq_closedFamilySectionClassifyingHom_iff_exists_iso
    (J : P'.IdealSheafData) [Epi (J.closedFamilySectionRestriction w M)]
    (hF' : isFiniteLocallyFree T ((pushforward F(J, p')).obj C(J, g', M)))
    (hq' : ∀ t, FiniteLocallyFreeSheaf.rank ⟨_, hF'⟩ t = q) :
    I.closedFamilySectionClassifyingHom w M hF hq =
      J.closedFamilySectionClassifyingHom w M hF' hq' ↔
    ∃ e : (pushforward F(I, p')).obj C(I, g', M) ≅ (pushforward F(J, p')).obj C(J, g', M),
      I.closedFamilySectionRestriction w M ≫ e.hom = J.closedFamilySectionRestriction w M :=
  I.closedFamilySectionClassifyingHom_eq_iff_exists_iso w M hF hq
    (Q := ⟨_, hF'⟩) (J.closedFamilySectionRestriction w M) hq'

end

end AlgebraicGeometry.Scheme.IdealSheafData
