/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.ClassFunction.InnerTwist.Basic
public import TauCeti.AlgebraicGeometry.Pullback.SpecMap
public import TauCeti.AlgebraicGeometry.Quotient.Conjugation

/-!
# The conjugacy quotient isomorphism of an inner twist

When the automorphisms of `L` over `k` have fixed field the base field, the
class-function pullback gives an isomorphism of the affine conjugation quotients over the base
field. Its inverse is induced by the inverse pullback. The isomorphism respects identity
and composition and is invariant under precomposition by inner conjugation. The evaluation
formula gives its action on the quotient image of any geometric point. The existing
`TauCeti.HopfAlgebra.IsSemisimplePoint.mapDomain` applies to the transported semisimple points.
-/

public section

open CategoryTheory AlgebraicGeometry TensorProduct
open TauCeti.CommHopfAlgCat TauCeti.HopfAlgebra
open scoped TensorProduct

namespace TauCeti.GaloisPoints

universe u

section Comparison

variable {k : Type u} [CommRing k]

private noncomputable def conjugationQuotientSpecIso (J : _root_.CommHopfAlgCat.{u} k) :
    Over.mk (eqToHom (conjugationQuotient_eq_spec_classFunctions k J) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k (classFunctions k J)))) ≅
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k (classFunctions k J)))) :=
  Over.isoMk (eqToIso (conjugationQuotient_eq_spec_classFunctions k J)) (by simp)

private theorem conjugationQuotientSpecIso_hom_left (J : _root_.CommHopfAlgCat.{u} k) :
    (conjugationQuotientSpecIso J).hom.left =
      eqToHom (conjugationQuotient_eq_spec_classFunctions k J) := by
  calc
    _ = (eqToIso (conjugationQuotient_eq_spec_classFunctions k J)).hom :=
      Over.isoMk_hom_left ..
    _ = _ := eqToIso.hom _

private theorem conjugationQuotientSpecIso_inv_left (J : _root_.CommHopfAlgCat.{u} k) :
    (conjugationQuotientSpecIso J).inv.left =
      eqToHom (conjugationQuotient_eq_spec_classFunctions k J).symm := by
  calc
    _ = (eqToIso (conjugationQuotient_eq_spec_classFunctions k J)).inv :=
      Over.isoMk_inv_left ..
    _ = _ := eqToIso.inv _

end Comparison

variable {k L : Type u} [Field k] [Field L] [Algebra k L]
variable [Algebra.IsInvariant k L (L ≃ₐ[k] L)]
variable {H H' : _root_.CommHopfAlgCat.{u} k}
variable {e : baseChange (K := L) H' ≅ baseChange (K := L) H}

/-- An inner twist over a field extension `L/k` whose `k`-automorphisms have fixed field `k`
induces an isomorphism of the conjugation quotients over that base. -/
noncomputable def conjugationQuotientInnerTwistIso (he : IsInnerTwist e) :
    Over.mk (eqToHom (conjugationQuotient_eq_spec_classFunctions k H) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k (classFunctions k H)))) ≅
    Over.mk (eqToHom (conjugationQuotient_eq_spec_classFunctions k H') ≫
      Spec.map (CommRingCat.ofHom (algebraMap k (classFunctions k H')))) :=
  conjugationQuotientSpecIso H ≪≫
    (TauCeti.AlgebraicGeometry.overSpecIsoOfAlgEquiv (classFunctionsInnerTwistEquiv he)).symm ≪≫
    (conjugationQuotientSpecIso H').symm

/-- Under the identifications with spectra of class functions, the underlying morphism for an
inner twist is the spectrum of the descended pullback when the automorphisms of `L` over `k` have
fixed field `k`. -/
@[simp]
theorem conjugationQuotientInnerTwistIso_hom_left (he : IsInnerTwist e) :
    (conjugationQuotientInnerTwistIso he).hom.left =
      eqToHom (conjugationQuotient_eq_spec_classFunctions k H) ≫
        Spec.map (CommRingCat.ofHom (classFunctionsInnerTwistEquiv he).toRingHom) ≫
        eqToHom (conjugationQuotient_eq_spec_classFunctions k H').symm := by
  simp only [conjugationQuotientInnerTwistIso, Iso.trans_hom, Iso.symm_hom,
    Over.comp_left, conjugationQuotientSpecIso_hom_left, conjugationQuotientSpecIso_inv_left,
    TauCeti.AlgebraicGeometry.overSpecIsoOfAlgEquiv_inv_left]

/-- Under the identifications with spectra of class functions, the inverse underlying morphism is
the spectrum of the inverse descended pullback, when the automorphisms of `L` over `k` have fixed
field `k`. -/
@[simp]
theorem conjugationQuotientInnerTwistIso_inv_left (he : IsInnerTwist e) :
    (conjugationQuotientInnerTwistIso he).inv.left =
      eqToHom (conjugationQuotient_eq_spec_classFunctions k H') ≫
        Spec.map (CommRingCat.ofHom (classFunctionsInnerTwistEquiv he.symm).toRingHom) ≫
        eqToHom (conjugationQuotient_eq_spec_classFunctions k H).symm := by
  rw [← classFunctionsInnerTwistEquiv_symm he]
  simp only [conjugationQuotientInnerTwistIso, Iso.trans_inv, Iso.symm_inv,
    Over.comp_left, conjugationQuotientSpecIso_hom_left, conjugationQuotientSpecIso_inv_left,
    TauCeti.AlgebraicGeometry.overSpecIsoOfAlgEquiv_hom_left, Category.assoc]

/-- If the automorphisms of `L` over `k` have fixed field `k`, the identity twist induces the
identity isomorphism of conjugation quotients. -/
@[simp]
theorem conjugationQuotientInnerTwistIso_refl :
    conjugationQuotientInnerTwistIso (isInnerTwist_refl L H) = Iso.refl _ := by
  apply Iso.ext
  apply Over.OverMorphism.ext
  simp [classFunctionsInnerTwistEquiv_refl]

/-- If the automorphisms of `L` over `k` have fixed field `k`, the isomorphism of conjugation
quotients for a composite of two inner twists is the composite of their quotient isomorphisms. -/
theorem conjugationQuotientInnerTwistIso_trans
    {H'' : _root_.CommHopfAlgCat.{u} k}
    {e' : baseChange (K := L) H'' ≅ baseChange (K := L) H'}
    (he : IsInnerTwist e) (he' : IsInnerTwist e') :
    conjugationQuotientInnerTwistIso (he.trans he') =
      conjugationQuotientInnerTwistIso he ≪≫ conjugationQuotientInnerTwistIso he' := by
  apply Iso.ext
  apply Over.OverMorphism.ext
  simp only [Iso.trans_hom, Over.comp_left, conjugationQuotientInnerTwistIso_hom_left,
    Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [classFunctionsInnerTwistEquiv_trans he he', ← Spec.map_comp_assoc]
  have hcomp :
      ((classFunctionsInnerTwistEquiv he').trans (classFunctionsInnerTwistEquiv he)).toRingHom =
        (classFunctionsInnerTwistEquiv he).toRingHom.comp
          (classFunctionsInnerTwistEquiv he').toRingHom :=
    AlgEquiv.toRingHom_trans _ _
  rw [hcomp, CommRingCat.ofHom_comp]

/-- If the automorphisms of `L` over `k` have fixed field `k`, precomposing an inner twist of
groups by conjugation by an `L`-point does not change the induced quotient isomorphism. On
coordinate algebras the conjugation is postcomposed. -/
theorem conjugationQuotientInnerTwistIso_trans_conjIso (he : IsInnerTwist e)
    (g : GaloisPoints k H L) :
    conjugationQuotientInnerTwistIso ((isInnerTwist_conjIso g).trans he) =
      conjugationQuotientInnerTwistIso he := by
  apply Iso.ext
  apply Over.OverMorphism.ext
  rw [conjugationQuotientInnerTwistIso_hom_left, conjugationQuotientInnerTwistIso_hom_left,
    classFunctionsInnerTwistEquiv_trans_conjIso he g]

/-- If the automorphisms of `L` over `k` have fixed field `k`, projecting an `L`-algebra point of
an inner twist and then applying the quotient isomorphism gives the projection of the twisted
point. The point of `H` over `L` takes values in a commutative `L`-algebra `A`, and both
projections are the canonical conjugation quotient maps. -/
@[reassoc]
theorem conjugationQuotientMap_comp_conjugationQuotientInnerTwistIso_hom_left
    {A : Type u} [CommRing A] [Algebra L A] (he : IsInnerTwist e)
    (g : (L ⊗[k] H) →ₐ[L] A) :
    Spec.map (CommRingCat.ofHom (g.toRingHom.comp
      (Algebra.TensorProduct.includeRight (R := k) (A := L) (B := H)).toRingHom)) ≫
        conjugationQuotientMap k H ≫ (conjugationQuotientInnerTwistIso he).hom.left =
      Spec.map (CommRingCat.ofHom ((g.comp e.hom.hom.toAlgHom).toRingHom.comp
        (Algebra.TensorProduct.includeRight (R := k) (A := L) (B := H')).toRingHom)) ≫
          conjugationQuotientMap k H' := by
  apply (cancel_mono (eqToHom (conjugationQuotient_eq_spec_classFunctions k H'))).mp
  simp only [Category.assoc, conjugationQuotientInnerTwistIso_hom_left,
    conjugationQuotientMap_comp_eqToHom_assoc, conjugationQuotientMap_comp_eqToHom]
  simp only [eqToHom_trans, eqToHom_refl, Category.comp_id, ← Spec.map_comp]
  congr 1
  ext f
  exact apply_classFunctionsInnerTwistEquiv he g f

end TauCeti.GaloisPoints
