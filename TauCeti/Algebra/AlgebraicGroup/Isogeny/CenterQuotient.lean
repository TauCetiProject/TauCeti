/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Center.RepresentableQuotient
public import TauCeti.Algebra.AlgebraicGroup.Connected.CommHopfAlgCat
import TauCeti.Algebra.AlgebraicGroup.Isogeny.FiniteCenter

/-!
# Isogenies identify center quotients

An isogeny `G → H` of connected affine groups in characteristic zero induces a canonical
isomorphism `G/Z(G) ≅ H/Z(H)` between their represented center quotients. For semisimple groups
these are the adjoint forms, so the adjoint form is independent of the representative in an isogeny
class. The comparison commutes with the quotient projections, is uniquely determined by that
equation, and respects identity and composition.

The inverse image of `Z(H)` is `Z(G)` by
`TauCeti.CommHopfAlgCat.IsIsogeny.map_centerDefiningIdeal_eq`,
so this is a case of `TauCeti.FiniteTypeCommHopfAlgCat.centerQuotientCongr`. No centrality
hypothesis on the isogeny is needed. For quotient homomorphisms with central kernel of positive
dimension see `TauCeti.reductiveCommHopfAlgProperty.centerQuotientIsoOfIsCentral`.

## References

* J. S. Milne, *Algebraic Groups* (2017), §21, adjoint groups and isogenies.
* T. A. Springer, *Linear Algebraic Groups*, §9.6.
-/

public section

open CategoryTheory

namespace TauCeti.FiniteTypeCommHopfAlgCat

universe u

variable {k : Type u} [Field k] [CharZero k] {G H L : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- The kernel of `G → H → H/Z(H)` is the center of `G`, for an isogeny `G → H` of connected groups
in characteristic zero. -/
theorem kernelHopfIdeal_centerQuotientι_comp_of_isIsogeny (f : H.obj ⟶ G.obj)
    (hf : CommHopfAlgCat.IsIsogeny f) (hG : geometricallyConnectedCommHopfAlgProperty k G.obj) :
    CommHopfAlgCat.kernelHopfIdeal (H.centerQuotientι ≫ f) =
      CommHopfAlgCat.centerDefiningIdeal G.obj := by
  rw [CommHopfAlgCat.kernelHopfIdeal_comp, H.kernelHopfIdeal_centerQuotientι_eq,
    hf.map_centerDefiningIdeal_eq hG]

/-- **An isogeny of connected groups in characteristic zero identifies the center quotients.** In
coordinates `f : H ⟶ G` the source of the isogeny is the group of `G`. The coordinate arrow goes
from the functions on `H/Z(H)` to the functions on `G/Z(G)`. -/
noncomputable def centerQuotientIsoOfIsIsogeny (f : H.obj ⟶ G.obj)
    (hf : CommHopfAlgCat.IsIsogeny f) (hG : geometricallyConnectedCommHopfAlgProperty k G.obj) :
    H.centerQuotient.obj ≅ G.centerQuotient.obj :=
  centerQuotientCongr f (H.faithfullyFlat_centerQuotientι_comp f hf.injective)
    (kernelHopfIdeal_centerQuotientι_comp_of_isIsogeny f hf hG)

section centerQuotientIsoOfIsIsogeny

variable (f : H.obj ⟶ G.obj) (hf : CommHopfAlgCat.IsIsogeny f)
  (hG : geometricallyConnectedCommHopfAlgProperty k G.obj)

/-- The comparison of center quotients intertwines the isogeny and the quotient projections. -/
@[reassoc (attr := simp)]
theorem centerQuotientIsoOfIsIsogeny_hom_comp :
    (centerQuotientIsoOfIsIsogeny f hf hG).hom ≫ G.centerQuotientι = H.centerQuotientι ≫ f :=
  centerQuotientCongr_hom_comp_centerQuotientι f _ _

/-- The inverse comparison also intertwines the quotient projections and the isogeny. -/
@[reassoc (attr := simp)]
theorem centerQuotientIsoOfIsIsogeny_inv_comp :
    (centerQuotientIsoOfIsIsogeny f hf hG).inv ≫ H.centerQuotientι ≫ f = G.centerQuotientι :=
  centerQuotientCongr_inv_comp_centerQuotientι_comp f _ _

/-- The comparison of center quotients is uniquely determined by its compatibility with the quotient
projections. -/
theorem centerQuotientIsoOfIsIsogeny_hom_unique {g : H.centerQuotient.obj ⟶ G.centerQuotient.obj}
    (hg : g ≫ G.centerQuotientι = H.centerQuotientι ≫ f) :
    g = (centerQuotientIsoOfIsIsogeny f hf hG).hom :=
  centerQuotientCongr_hom_unique f _ _ hg

/-- The identity isogeny induces the identity comparison of center quotients. -/
@[simp]
theorem centerQuotientIsoOfIsIsogeny_id :
    centerQuotientIsoOfIsIsogeny (𝟙 G.obj) (CommHopfAlgCat.isIsogeny_id G.obj) hG = Iso.refl _ :=
  centerQuotientCongr_id

/-- The comparisons of center quotients respect composition of isogenies. -/
theorem centerQuotientIsoOfIsIsogeny_comp (g : L.obj ⟶ H.obj) (hg : CommHopfAlgCat.IsIsogeny g) :
    centerQuotientIsoOfIsIsogeny (g ≫ f) (hg.comp hf) hG =
      centerQuotientIsoOfIsIsogeny g hg (.of_injective (f.hom : H.obj →ₐ[k] G.obj) hf.injective hG) ≪≫
        centerQuotientIsoOfIsIsogeny f hf hG :=
  centerQuotientCongr_comp f _ _ g _ _

end centerQuotientIsoOfIsIsogeny

end TauCeti.FiniteTypeCommHopfAlgCat
