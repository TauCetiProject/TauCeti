/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Dual.Congr
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Points.Iso
import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.IsomorphismTheorem

/-!
# Change of the coefficient field of the dual group

Let `G` be a reductive group with an absolute root datum `D`, and let `K'` be an extension of a
field `K` of characteristic zero. The dual groups of `G` over `K` and over `K'` are chosen
separately. The base change to `K'` of the dual group over `K` is the dual group over `K'`, by
exactly one isomorphism which respects the pinnings and is the identity on the root data. These
isomorphisms are compatible with towers of fields and with the isomorphisms
`TauCeti.AbsoluteRootData.dualGroupCongr` given by isomorphisms of based root data.

## Main definitions

* `TauCeti.AbsoluteRootData.dualGroupBaseChangeIso`: the base change of the dual group over `K` is
  the dual group over `K'`.

## Main results

* `TauCeti.AbsoluteRootData.isPinnedIso_dualGroupBaseChangeIso` and
  `TauCeti.AbsoluteRootData.eq_dualGroupBaseChangeIso`: the characterization of
  `dualGroupBaseChangeIso`.
* `TauCeti.AbsoluteRootData.dualGroupBaseChangeIso_trans`: compatibility with towers of fields.
* `TauCeti.AbsoluteRootData.dualGroupBaseChangeIso_naturality`: the comparison commutes with
  `dualGroupCongr`.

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

universe u u' v

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}
  {k' : Type u'} [Field k'] {H' : FiniteTypeCommHopfAlgCat.{u', u'} k'}
  {ι X Y ι' X' Y' : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X'] [AddCommGroup Y']
  {D : AbsoluteRootData H ι X Y} {D' : AbsoluteRootData H' ι' X' Y'} (K : Type v) [Field K]
  [CharZero K] {g : D.rootDatum.Equiv D'.rootDatum} (hg : D.base.map g = D'.base)

variable (D) (K' K'' : Type v) [Field K'] [CharZero K'] [Algebra K K'] [Field K''] [CharZero K'']
  [Algebra K K''] [Algebra K' K''] [IsScalarTower K K' K'']

/-- **The dual group over an extension field is the base change of the dual group.** This is the
isomorphism of coordinate Hopf algebras which respects the pinnings and is the identity on the based
root data. -/
def dualGroupBaseChangeIso :
    CommHopfAlgCat.baseChange (K := K') (D.dualGroup K) ≅ D.dualGroup K' :=
  (((D.dualRootModel K).baseChange K').existsUnique_isPinnedIso (D.dualRootModel K')
    (RootPairing.Equiv.id D.rootDatum.flip) D.base.flip.map_id).choose

/-- The comparison of the dual groups over `K` and `K'` respects the pinnings. -/
theorem isPinnedIso_dualGroupBaseChangeIso :
    ((D.dualRootModel K).baseChange K').IsPinnedIso (D.dualRootModel K')
      (RootPairing.Equiv.id D.rootDatum.flip) (D.dualGroupBaseChangeIso K K') :=
  (((D.dualRootModel K).baseChange K').existsUnique_isPinnedIso (D.dualRootModel K')
    (RootPairing.Equiv.id D.rootDatum.flip) D.base.flip.map_id).choose_spec.1

variable {D K K'} in
/-- **Uniqueness of the comparison of the dual groups over `K` and `K'`.** -/
theorem eq_dualGroupBaseChangeIso
    {e : CommHopfAlgCat.baseChange (K := K') (D.dualGroup K) ≅ D.dualGroup K'}
    (he : ((D.dualRootModel K).baseChange K').IsPinnedIso (D.dualRootModel K')
      (RootPairing.Equiv.id D.rootDatum.flip) e) : e = D.dualGroupBaseChangeIso K K' :=
  he.eq (D.isPinnedIso_dualGroupBaseChangeIso K K')

/-- The comparison of the dual groups over `K` and `K'` identifies the points of the dual tori with
the same coordinates in `Y → Rˣ`. -/
@[simp↓]
theorem mapDomain_dualGroupBaseChangeIso_hom_torusPoints {R : Type*} [CommSemiring R] [Algebra K R]
    [Algebra K' R] [IsScalarTower K K' R] (t : Multiplicative Y →* Rˣ) :
    BialgHom.mapDomain (D.dualGroupBaseChangeIso K K').hom.hom
        ((D.dualRootModel K').torusPoints t) =
      AlgHom.baseChangePointsMulEquiv (K := K') ((D.dualRootModel K).torusPoints t) := by
  rw [(D.isPinnedIso_dualGroupBaseChangeIso K K').mapDomain_torusPoints,
    (D.dualRootModel K).baseChange_torusPoints K', RootPairing.Equiv.weightEquiv_id]
  exact congrArg (fun s ↦ AlgHom.baseChangePointsMulEquiv ((D.dualRootModel K).torusPoints s))
    (MonoidHom.ext fun y ↦ by simp)

/-- The inverse of the comparison takes the base change of the point of `t : Y → Rˣ` of the dual
torus over `K` to the point of `t` of the dual torus over `K'`. -/
@[simp↓]
theorem mapDomain_dualGroupBaseChangeIso_inv_torusPoints {R : Type*} [CommSemiring R] [Algebra K R]
    [Algebra K' R] [IsScalarTower K K' R] (t : Multiplicative Y →* Rˣ) :
    BialgHom.mapDomain (D.dualGroupBaseChangeIso K K').inv.hom
        (AlgHom.baseChangePointsMulEquiv (K := K') ((D.dualRootModel K).torusPoints t)) =
      (D.dualRootModel K').torusPoints t := by
  rw [← mapDomain_dualGroupBaseChangeIso_hom_torusPoints, mapDomain_inv_mapDomain_hom]

/-- For `K' = K` the comparison is the identification `K ⊗[K] A ≅ A`. -/
@[simp]
theorem dualGroupBaseChangeIso_self :
    D.dualGroupBaseChangeIso K K = (D.dualGroup K).baseChangeSelfIso := by
  have h := (D.dualRootModel K).isPinnedIso_baseChange_self.symm_of_id
  rw [Iso.symm_symm_eq] at h
  exact (eq_dualGroupBaseChangeIso h).symm

/-- **The comparisons of dual groups are compatible with towers of fields** `K → K' → K''`. -/
theorem dualGroupBaseChangeIso_trans :
    (baseChangeTowerIso K K'' (D.dualGroup K)).symm ≪≫
        (baseChangeFunctor (K := K'')).mapIso (D.dualGroupBaseChangeIso K K') ≪≫
          D.dualGroupBaseChangeIso K' K'' =
      D.dualGroupBaseChangeIso K K'' := by
  have h := (D.isPinnedIso_dualGroupBaseChangeIso K K').isPinnedHom.baseChange_trans
    (D.isPinnedIso_dualGroupBaseChangeIso K' K'').isPinnedHom
  rw [← RootPairing.Equiv.toHom_comp, RootPairing.Equiv.id_comp] at h
  refine Iso.ext (.trans ?_ (h.eq (D.isPinnedIso_dualGroupBaseChangeIso K K'').isPinnedHom))
  rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, baseChangeFunctor_map]

variable {D}

/-- **The comparison of the dual groups over `K` and `K'` is natural in the based root datum.** -/
@[reassoc]
theorem dualGroupBaseChangeIso_naturality :
    CommHopfAlgCat.baseChangeMap (K := K') (dualGroupCongr K hg).hom ≫
        (D'.dualGroupBaseChangeIso K K').hom =
      (D.dualGroupBaseChangeIso K K').hom ≫ (dualGroupCongr K' hg).hom := by
  have h₁ := (D'.isPinnedIso_dualGroupBaseChangeIso K K').isPinnedHom.comp
    ((isPinnedHom_dualGroupCongr K hg).baseChange K')
  have h₂ := (isPinnedHom_dualGroupCongr K' hg).comp
    (D.isPinnedIso_dualGroupBaseChangeIso K K').isPinnedHom
  rw [← RootPairing.Equiv.toHom_comp, RootPairing.Equiv.comp_id] at h₁
  rw [← RootPairing.Equiv.toHom_comp, RootPairing.Equiv.id_comp] at h₂
  exact h₁.eq h₂

end TauCeti.AbsoluteRootData
