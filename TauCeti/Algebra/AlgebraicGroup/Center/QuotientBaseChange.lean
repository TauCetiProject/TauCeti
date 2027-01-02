/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Center.RepresentableQuotient
public import TauCeti.Algebra.AlgebraicGroup.FiniteType.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Center.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Center.Functoriality
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.BaseChange
import TauCeti.RingTheory.RingHom.FaithfullyFlat

/-!
# Base change of the adjoint group

Let `G` be an affine group of finite type over a field `k`, with center `Z`, and let `L` be a
commutative `k`-algebra. The base change `G_L → (G/Z)_L` of the projection is again faithfully flat,
and its kernel is the center of `G_L`. If `L` is a field, this identifies `(G/Z)_L` with the
quotient of `G_L` by its center. So the adjoint group of a form of `G` is a form of the adjoint
group of `G`: an isomorphism `ψ : G_L ≅ G'_L` induces an isomorphism `(G/Z)_L ≅ (G'/Z')_L`.

## Main definitions

* `TauCeti.FiniteTypeCommHopfAlgCat.centerQuotientBaseChangeIso`: the isomorphism
  `(G/Z)_L ≅ G_L/Z(G_L)`, for an extension `L` of the base field.
* `TauCeti.FiniteTypeCommHopfAlgCat.centerQuotientIsoOver`: the isomorphism `(G/Z)_L ≅ (G'/Z')_L`
  induced by an isomorphism `G_L ≅ G'_L`.

## Main results

* `TauCeti.FiniteTypeCommHopfAlgCat.faithfullyFlat_baseChangeMap_centerQuotientι` and
  `TauCeti.FiniteTypeCommHopfAlgCat.kernelHopfIdeal_baseChangeMap_centerQuotientι`: the base
  change of the projection is faithfully flat with kernel the center.

## References

* J. S. Milne, *Algebraic Groups* (2017), §§1.k and 5.c.
* B. Conrad, *Reductive Group Schemes* (2014), §3.3.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.FiniteTypeCommHopfAlgCat

universe u

variable {k : Type u} [Field k]

private theorem isCentral_kernelHopfIdeal_centerQuotientι_comp_hom
    {H K : FiniteTypeCommHopfAlgCat.{u, u} k} (e : K.obj ≅ H.obj) :
    (CommHopfAlgCat.kernelHopfIdeal (K.centerQuotientι ≫ e.hom)).IsCentral := by
  refine CommHopfAlgCat.isCentral_kernelHopfIdeal_comp _
    K.isCentral_kernelHopfIdeal_centerQuotientι e.hom ?_
  have he : e.hom.hom.comp e.inv.hom = BialgHom.id k H.obj := by
    rw [← _root_.CommHopfAlgCat.hom_comp, e.inv_hom_id, CommHopfAlgCat.hom_id_eq_bialgHom_id]
  have h := HopfIdeal.map_mono e.hom.hom <|
    CommHopfAlgCat.map_centerDefiningIdeal_le e.inv (ConcreteCategory.bijective_of_isIso e.inv).1
  simpa only [HopfIdeal.map_map, he, HopfIdeal.map_id] using h

variable (L : Type u) (H : FiniteTypeCommHopfAlgCat.{u, u} k)

section Ring

variable [CommRing L] [Algebra k L]

/-- The base change of the projection `G → G/Z` is faithfully flat. -/
theorem faithfullyFlat_baseChangeMap_centerQuotientι :
    (CommHopfAlgCat.baseChangeMap (K := L)
      H.centerQuotientι).hom.toAlgHom.toRingHom.FaithfullyFlat := by
  rw [CommHopfAlgCat.hom_baseChangeMap, Bialgebra.TensorProduct.map_toAlgHom, BialgHom.id_toAlgHom]
  exact RingHom.FaithfullyFlat.tensorProductMap (.of_bijective Function.bijective_id)
    H.faithfullyFlat_centerQuotientι

/-- The kernel of the base change of the projection `G → G/Z` is the center. -/
theorem kernelHopfIdeal_baseChangeMap_centerQuotientι :
    CommHopfAlgCat.kernelHopfIdeal (CommHopfAlgCat.baseChangeMap (K := L) H.centerQuotientι) =
      CommHopfAlgCat.centerDefiningIdeal (CommHopfAlgCat.baseChange (K := L) H.obj) := by
  rw [← CommHopfAlgCat.baseChangeHopfIdeal_kernelHopfIdeal, kernelHopfIdeal_centerQuotientι_eq,
    CommHopfAlgCat.baseChangeHopfIdeal_centerDefiningIdeal]

/-- The kernel of the base change of the projection `G → G/Z` is central. -/
theorem isCentral_kernelHopfIdeal_baseChangeMap_centerQuotientι :
    (CommHopfAlgCat.kernelHopfIdeal
      (CommHopfAlgCat.baseChangeMap (K := L) H.centerQuotientι)).IsCentral := by
  rw [kernelHopfIdeal_baseChangeMap_centerQuotientι]
  exact CommHopfAlgCat.isCentral_centerDefiningIdeal _

end Ring

variable [Field L] [Algebra k L]

/-- **Formation of the adjoint group commutes with extension of the base field.** In coordinates,
this is the isomorphism `(G/Z)_L ≅ G_L/Z(G_L)`. -/
noncomputable def centerQuotientBaseChangeIso :
    CommHopfAlgCat.baseChange (K := L) H.centerQuotient.obj ≅
      (baseChange (K := L) H).centerQuotient.obj :=
  let _ := isIso_liftCenterQuotient_of_faithfullyFlat (H := baseChange (K := L) H)
    (CommHopfAlgCat.baseChangeMap (K := L) H.centerQuotientι)
    (H.faithfullyFlat_baseChangeMap_centerQuotientι L)
    (H.kernelHopfIdeal_baseChangeMap_centerQuotientι L)
  asIso (liftCenterQuotient (H := baseChange (K := L) H)
    (CommHopfAlgCat.baseChangeMap (K := L) H.centerQuotientι)
    (H.kernelHopfIdeal_baseChangeMap_centerQuotientι L).le)

/-- The comparison isomorphism commutes with the projections from `G_L`. -/
@[reassoc (attr := simp)]
theorem centerQuotientBaseChangeIso_hom_comp_centerQuotientι :
    (centerQuotientBaseChangeIso L H).hom ≫ (baseChange (K := L) H).centerQuotientι =
      CommHopfAlgCat.baseChangeMap (K := L) H.centerQuotientι :=
  liftCenterQuotient_comp_centerQuotientι ..

variable {L H} {K : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- An isomorphism `G_L ≅ G'_L` induces an isomorphism `(G/Z)_L ≅ (G'/Z')_L`, given here in
coordinates. The adjoint group of a form of `G` is a form of the adjoint group of `G`. -/
noncomputable def centerQuotientIsoOver
    (e : CommHopfAlgCat.baseChange (K := L) K.obj ≅ CommHopfAlgCat.baseChange (K := L) H.obj) :
    CommHopfAlgCat.baseChange (K := L) K.centerQuotient.obj ≅
      CommHopfAlgCat.baseChange (K := L) H.centerQuotient.obj :=
  centerQuotientBaseChangeIso L K ≪≫
    centerQuotientIsoOfFaithfullyFlat (K := baseChange (K := L) K) (H := baseChange (K := L) H)
      e.hom
      (faithfullyFlat_centerQuotientι_comp _ _ (ConcreteCategory.bijective_of_isIso e.hom).1)
      (isCentral_kernelHopfIdeal_centerQuotientι_comp_hom (K := baseChange (K := L) K)
        (H := baseChange (K := L) H) e) ≪≫
      (centerQuotientBaseChangeIso L H).symm

/-- The induced isomorphism of adjoint groups commutes with the projections. -/
@[reassoc (attr := simp)]
theorem centerQuotientIsoOver_hom_comp_baseChangeMap
    (e : CommHopfAlgCat.baseChange (K := L) K.obj ≅ CommHopfAlgCat.baseChange (K := L) H.obj) :
    (centerQuotientIsoOver e).hom ≫ CommHopfAlgCat.baseChangeMap (K := L) H.centerQuotientι =
      CommHopfAlgCat.baseChangeMap (K := L) K.centerQuotientι ≫ e.hom := by
  rw [centerQuotientIsoOver, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Category.assoc, ← centerQuotientBaseChangeIso_hom_comp_centerQuotientι L H,
    Iso.inv_hom_id_assoc, centerQuotientIsoOfFaithfullyFlat_hom_comp_centerQuotientι,
    centerQuotientBaseChangeIso_hom_comp_centerQuotientι_assoc]

/-- The inverse of the induced isomorphism of adjoint groups commutes with the projections. -/
@[reassoc (attr := simp)]
theorem centerQuotientIsoOver_inv_comp_baseChangeMap
    (e : CommHopfAlgCat.baseChange (K := L) K.obj ≅ CommHopfAlgCat.baseChange (K := L) H.obj) :
    (centerQuotientIsoOver e).inv ≫ CommHopfAlgCat.baseChangeMap (K := L) K.centerQuotientι =
      CommHopfAlgCat.baseChangeMap (K := L) H.centerQuotientι ≫ e.inv := by
  rw [Iso.inv_comp_eq, centerQuotientIsoOver_hom_comp_baseChangeMap_assoc, e.hom_inv_id,
    Category.comp_id]

end TauCeti.FiniteTypeCommHopfAlgCat
