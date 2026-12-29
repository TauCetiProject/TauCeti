/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.CenterQuotient
import TauCeti.Algebra.AlgebraicGroup.Isogeny.Central

/-!
# Isogenies identify adjoint forms

An isogeny between semisimple affine groups in characteristic zero induces a canonical
isomorphism between their represented center quotients. Thus the adjoint form is independent
of the representative in an isogeny class. The comparison commutes with the quotient
projections, is uniquely determined by that equation, and respects identity and composition.

An isogeny is central in characteristic zero, so the comparison is a case of the invariance of
adjoint groups under central covers,
`TauCeti.reductiveCommHopfAlgProperty.centerQuotientIsoOfIsCentral`.
No centrality hypothesis on the given isogeny or splitting hypothesis on the groups is needed.

The laws are those of `TauCeti.FiniteTypeCommHopfAlgCat.centerQuotientCongr`, and centrality is
the theorem from `Isogeny.Central`.

## References

* J. S. Milne, *Algebraic Groups* (2017), §21, adjoint groups and isogenies.
* T. A. Springer, *Linear Algebraic Groups*, §9.6.
-/

public section

open CategoryTheory

namespace TauCeti.semisimpleCommHopfAlgProperty

universe u

variable {k : Type u} [Field k] [CharZero k]
  {H K L : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- An isogeny from a semisimple affine group in characteristic zero canonically identifies the
represented center quotients of source and target, which are their adjoint forms. In coordinates
`f : H ⟶ K` the source is the group of `K`; the target is then semisimple too. -/
noncomputable def centerQuotientIsoOfIsIsogeny
    (hK : semisimpleCommHopfAlgProperty k K)
    (f : H.obj ⟶ K.obj) (hf : CommHopfAlgCat.IsIsogeny f) :
    H.centerQuotient.obj ≅ K.centerQuotient.obj :=
  hK.reductive.centerQuotientIsoOfIsCentral f hf.injective
    (hf.isCentralIsogeny_of_charZero hK.geometricallyConnected).isCentral_kernelHopfIdeal

/-- The comparison between adjoint forms intertwines the isogeny and the quotient
projections. This equation characterizes its forward coordinate morphism. -/
@[reassoc (attr := simp)]
theorem centerQuotientIsoOfIsIsogeny_hom_comp
    (hK : semisimpleCommHopfAlgProperty k K)
    (f : H.obj ⟶ K.obj) (hf : CommHopfAlgCat.IsIsogeny f) :
    (hK.centerQuotientIsoOfIsIsogeny f hf).hom ≫ K.centerQuotientι =
      H.centerQuotientι ≫ f :=
  FiniteTypeCommHopfAlgCat.centerQuotientCongr_hom_comp_centerQuotientι f _ _

/-- The inverse comparison also intertwines the quotient projections and the isogeny. -/
@[reassoc (attr := simp)]
theorem centerQuotientIsoOfIsIsogeny_inv_comp
    (hK : semisimpleCommHopfAlgProperty k K)
    (f : H.obj ⟶ K.obj) (hf : CommHopfAlgCat.IsIsogeny f) :
    (hK.centerQuotientIsoOfIsIsogeny f hf).inv ≫ H.centerQuotientι ≫ f =
      K.centerQuotientι :=
  FiniteTypeCommHopfAlgCat.centerQuotientCongr_inv_comp_centerQuotientι_comp f _ _

/-- The adjoint-form comparison is uniquely determined by its compatibility with the
quotient projections. -/
theorem centerQuotientIsoOfIsIsogeny_hom_unique
    (hK : semisimpleCommHopfAlgProperty k K)
    (f : H.obj ⟶ K.obj) (hf : CommHopfAlgCat.IsIsogeny f)
    (g : H.centerQuotient.obj ⟶ K.centerQuotient.obj)
    (hg : g ≫ K.centerQuotientι = H.centerQuotientι ≫ f) :
    g = (hK.centerQuotientIsoOfIsIsogeny f hf).hom :=
  FiniteTypeCommHopfAlgCat.eq_centerQuotientCongr_hom f _ _ hg

/-- The identity isogeny induces the identity comparison of adjoint forms. -/
@[simp]
theorem centerQuotientIsoOfIsIsogeny_id
    (hH : semisimpleCommHopfAlgProperty k H) :
    hH.centerQuotientIsoOfIsIsogeny (𝟙 H.obj) (CommHopfAlgCat.isIsogeny_id H.obj) =
      Iso.refl H.centerQuotient.obj :=
  FiniteTypeCommHopfAlgCat.centerQuotientCongr_id

/-- Composing the comparisons of adjoint forms gives the comparison for the composite
isogeny. -/
@[simp]
theorem centerQuotientIsoOfIsIsogeny_trans
    (hK : semisimpleCommHopfAlgProperty k K)
    (hL : semisimpleCommHopfAlgProperty k L)
    (f : H.obj ⟶ K.obj) (g : K.obj ⟶ L.obj)
    (hf : CommHopfAlgCat.IsIsogeny f) (hg : CommHopfAlgCat.IsIsogeny g) :
    (hK.centerQuotientIsoOfIsIsogeny f hf).trans
        (hL.centerQuotientIsoOfIsIsogeny g hg) =
      hL.centerQuotientIsoOfIsIsogeny (f ≫ g) (hf.comp hg) :=
  (FiniteTypeCommHopfAlgCat.centerQuotientCongr_comp g _ _ f _ _).symm

/-- Composing the forward coordinate morphisms gives the comparison for the composite
isogeny. -/
@[reassoc (attr := simp)]
theorem centerQuotientIsoOfIsIsogeny_hom_comp_hom
    (hK : semisimpleCommHopfAlgProperty k K)
    (hL : semisimpleCommHopfAlgProperty k L)
    (f : H.obj ⟶ K.obj) (g : K.obj ⟶ L.obj)
    (hf : CommHopfAlgCat.IsIsogeny f) (hg : CommHopfAlgCat.IsIsogeny g) :
    (hK.centerQuotientIsoOfIsIsogeny f hf).hom ≫
        (hL.centerQuotientIsoOfIsIsogeny g hg).hom =
      (hL.centerQuotientIsoOfIsIsogeny (f ≫ g) (hf.comp hg)).hom :=
  congrArg Iso.hom (hK.centerQuotientIsoOfIsIsogeny_trans hL f g hf hg)

/-- Composing the inverse coordinate morphisms gives the inverse comparison for the
composite isogeny. -/
@[reassoc (attr := simp)]
theorem centerQuotientIsoOfIsIsogeny_inv_comp_inv
    (hK : semisimpleCommHopfAlgProperty k K)
    (hL : semisimpleCommHopfAlgProperty k L)
    (f : H.obj ⟶ K.obj) (g : K.obj ⟶ L.obj)
    (hf : CommHopfAlgCat.IsIsogeny f) (hg : CommHopfAlgCat.IsIsogeny g) :
    (hL.centerQuotientIsoOfIsIsogeny g hg).inv ≫
        (hK.centerQuotientIsoOfIsIsogeny f hf).inv =
      (hL.centerQuotientIsoOfIsIsogeny (f ≫ g) (hf.comp hg)).inv :=
  congrArg Iso.inv (hK.centerQuotientIsoOfIsIsogeny_trans hL f g hf hg)

end TauCeti.semisimpleCommHopfAlgProperty
