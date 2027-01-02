/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Homomorphism
public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Dual.Group
import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.IsomorphismTheorem

/-!
# Functoriality of the dual group

Let `G` be a reductive group with an absolute root datum `D`, and let `K` be a field of
characteristic zero. The dual group of `G` over `K` is chosen by an existence theorem, for each `D`
separately. This file compares the choices for a fixed `K`.

An isomorphism `g` of the based root data of `D` and `D'` gives an isomorphism of the dual groups
over `K`. The groups `G` and `G'` may live over different fields. The isomorphism is the only one
which respects the pinnings and is dual to `g` on the root data. If `D` and `D'` belong to the same
group, then the canonical equivalence `TauCeti.AbsoluteRootData.comparison` can be used for `g`, so
the dual group does not depend on the maximal torus and the Borel subgroup.

The ranks of the two dual pinnings are the ranks of two different lattices. They are equal, but not
by definition, so this file uses `IsPinnedHom` in place of `IsPinnedIso`.

## Main definitions

* `TauCeti.AbsoluteRootData.dualGroupCongr`: the isomorphism of dual groups given by an isomorphism
  of based root data.

## Main results

* `TauCeti.AbsoluteRootData.isPinnedHom_dualGroupCongr` and
  `TauCeti.AbsoluteRootData.eq_dualGroupCongr`: the characterization of `dualGroupCongr`.
* `TauCeti.AbsoluteRootData.dualGroupCongr_id`, `TauCeti.AbsoluteRootData.dualGroupCongr_trans` and
  `TauCeti.AbsoluteRootData.dualGroupCongr_symm`: functoriality.
* `TauCeti.AbsoluteRootData.coordinate_hom_comp_dualGroupCongr_hom`: `dualGroupCongr` commutes with
  the lifts of corresponding actions, so it induces an isomorphism of L-groups.

## References

* A. Borel, *Automorphic L-functions*, §2.
* K. Buzzard and T. Gee, *The conjectural connections between automorphic representations and Galois
  representations*, §2.1.
* B. Conrad, *Reductive Group Schemes* (2014), Theorem 6.1.17.
-/

public section

noncomputable section

open CategoryTheory Module TauCeti.CommHopfAlgCat TauCeti.SplitMaximalTorus.RootModel

namespace TauCeti.AbsoluteRootData

universe u u' u'' v

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}
  {k' : Type u'} [Field k'] {H' : FiniteTypeCommHopfAlgCat.{u', u'} k'}
  {k'' : Type u''} [Field k''] {H'' : FiniteTypeCommHopfAlgCat.{u'', u''} k''}
  {ι X Y ι' X' Y' ι'' X'' Y'' : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X']
  [AddCommGroup Y'] [AddCommGroup X''] [AddCommGroup Y'']
  {D : AbsoluteRootData H ι X Y} {D' : AbsoluteRootData H' ι' X' Y'}
  {D'' : AbsoluteRootData H'' ι'' X'' Y''} (K : Type v) [Field K] [CharZero K]
  {g : D.rootDatum.Equiv D'.rootDatum} (hg : D.base.map g = D'.base)

/-- **The dual group is functorial for isomorphisms of based root data**: the isomorphism of the
dual groups of `D` and `D'` which is pinned over the inverse of the dual of `g`. It is an
isomorphism of coordinate Hopf algebras. On coweights, the characters of the dual tori, it is the
isomorphism `Y ≅ Y'` given by `g`. -/
def dualGroupCongr : D.dualGroup K ≅ D'.dualGroup K :=
  ((D.dualRootModel K).existsUnique_iso_isPinnedHom (D'.dualRootModel K)
    (RootPairing.Equiv.symm _ _ g.flip) (by rw [← D.base.flip_map, hg])).choose

/-- The isomorphism of dual groups respects the pinnings. -/
theorem isPinnedHom_dualGroupCongr :
    (D.dualRootModel K).IsPinnedHom (D'.dualRootModel K)
      (RootPairing.Equiv.symm _ _ g.flip).toHom (dualGroupCongr K hg).hom :=
  ((D.dualRootModel K).existsUnique_iso_isPinnedHom (D'.dualRootModel K)
    (RootPairing.Equiv.symm _ _ g.flip) (by rw [← D.base.flip_map, hg])).choose_spec.1

/-- **Uniqueness of the isomorphism of dual groups.** -/
theorem eq_dualGroupCongr {e : D.dualGroup K ≅ D'.dualGroup K}
    (he : (D.dualRootModel K).IsPinnedHom (D'.dualRootModel K)
      (RootPairing.Equiv.symm _ _ g.flip).toHom e.hom) : e = dualGroupCongr K hg :=
  Iso.ext (he.eq (isPinnedHom_dualGroupCongr K hg))

/-- **The isomorphism of dual groups on the dual tori.** The point of `t : Y' → Rˣ` goes to the
composite of `t` with the isomorphism `Y ≅ Y'` of coweights given by `g`. -/
@[simp↓]
theorem mapDomain_dualGroupCongr_hom_torusPoints {R : Type*} [CommSemiring R] [Algebra K R]
    (t : Multiplicative Y' →* Rˣ) :
    BialgHom.mapDomain (dualGroupCongr K hg).hom.hom ((D'.dualRootModel K).torusPoints t) =
      (D.dualRootModel K).torusPoints
        (t.comp g.coweightEquiv.symm.toAddMonoidHom.toMultiplicative) := by
  have hw : (RootPairing.Equiv.symm _ _ g.flip).toHom.weightMap =
      g.coweightEquiv.symm.toLinearMap := by
    rw [← RootPairing.Equiv.coe_weightEquiv, RootPairing.Equiv.weightEquiv_symm_flip]
  rw [(isPinnedHom_dualGroupCongr K hg).mapDomain_torusPoints, hw]

/-- The identity of the based root datum gives the identity of the dual group. -/
@[simp]
theorem dualGroupCongr_id :
    dualGroupCongr K (g := RootPairing.Equiv.id D.rootDatum) D.base.map_id = Iso.refl _ := by
  refine (eq_dualGroupCongr K _ ?_).symm
  rw [RootPairing.Equiv.flip_id, RootPairing.Equiv.symm_id]
  exact (IsPinnedIso.refl _).isPinnedHom

/-- The isomorphisms of dual groups compose. -/
@[simp]
theorem dualGroupCongr_trans {g' : D'.rootDatum.Equiv D''.rootDatum}
    (hg' : D'.base.map g' = D''.base) :
    dualGroupCongr K hg ≪≫ dualGroupCongr K hg' =
      dualGroupCongr K (g := RootPairing.Equiv.comp g' g)
        (by rw [RootPairing.Base.map_comp, hg, hg']) := by
  refine eq_dualGroupCongr K _ ?_
  rw [RootPairing.Equiv.flip_comp, RootPairing.Equiv.symm_comp, RootPairing.Equiv.toHom_comp]
  exact (isPinnedHom_dualGroupCongr K hg').comp (isPinnedHom_dualGroupCongr K hg)

/-- The inverse of the isomorphism of dual groups is given by the inverse of `g`. -/
@[simp]
theorem dualGroupCongr_symm :
    (dualGroupCongr K hg).symm =
      dualGroupCongr K (g := RootPairing.Equiv.symm _ _ g) (by rw [← hg, D.base.map_symm_map]) := by
  have h := dualGroupCongr_trans K hg (g' := RootPairing.Equiv.symm _ _ g)
    (by rw [← hg, D.base.map_symm_map])
  simp only [RootPairing.Equiv.symm_comp_self, dualGroupCongr_id] at h
  rw [← Iso.trans_refl (dualGroupCongr K hg).symm, ← h, Iso.symm_self_id_assoc]

/-- **The inverse isomorphism of dual groups on the dual tori.** The point of `t : Y → Rˣ` goes to
the composite of `t` with the isomorphism `Y' ≅ Y` of coweights given by `g`. This is the direction
in which `TauCeti.Langlands.LGroup.congr` evaluates the isomorphism. -/
@[simp↓]
theorem mapDomain_dualGroupCongr_inv_torusPoints {R : Type*} [CommSemiring R] [Algebra K R]
    (t : Multiplicative Y →* Rˣ) :
    BialgHom.mapDomain (dualGroupCongr K hg).inv.hom ((D.dualRootModel K).torusPoints t) =
      (D'.dualRootModel K).torusPoints
        (t.comp g.coweightEquiv.toAddMonoidHom.toMultiplicative) := by
  rw [← Iso.symm_hom, dualGroupCongr_symm, mapDomain_dualGroupCongr_hom_torusPoints,
    RootPairing.Equiv.coweightEquiv_symm, LinearEquiv.symm_symm]

/-- **The isomorphism of dual groups is equivariant.** Let `a` and `a'` be actions on the based root
data which correspond under `g`. Then the isomorphism commutes with the lifts of the dual actions to
pinned automorphisms of the dual groups. So it induces an isomorphism of L-groups, by
`TauCeti.Langlands.LGroup.congr`. -/
theorem coordinate_hom_comp_dualGroupCongr_hom {Q : Type*} [Monoid Q] {a : Q →* D.base.basedAut}
    {a' : Q →* D'.base.basedAut} (L : (D.dualRootModel K).PinnedAction (D.base.dualGaloisAction a))
    (L' : (D'.dualRootModel K).PinnedAction (D'.base.dualGaloisAction a')) {q : Q}
    (ha : (a' q : D'.rootDatum.Aut) = g.autCongr (a q : D.rootDatum.Aut)) :
    (L.coordinate q).asIso.hom ≫ (dualGroupCongr K hg).hom =
      (dualGroupCongr K hg).hom ≫ (L'.coordinate q).asIso.hom := by
  refine (isPinnedHom_dualGroupCongr K hg).coordinate_hom_comp L L' ?_
  rw [D.base.coe_dualGaloisAction_of_autCongr a g ha, RootPairing.Equiv.autCongr_toHom_comp]

end TauCeti.AbsoluteRootData
