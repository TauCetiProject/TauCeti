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
formula gives its action on the quotient image of a point with values in a commutative
`L`-algebra.
-/

public section

open CategoryTheory AlgebraicGeometry TensorProduct
open TauCeti.CommHopfAlgCat TauCeti.HopfAlgebra
open scoped TensorProduct

namespace TauCeti.GaloisPoints

universe u

variable {k L : Type u} [Field k] [Field L] [Algebra k L]
variable [Algebra.IsInvariant k L (L ≃ₐ[k] L)]
variable {H H' : _root_.CommHopfAlgCat.{u} k}
variable {e : baseChange (K := L) H' ≅ baseChange (K := L) H}

/-- An inner twist over a field extension `L/k` whose `k`-automorphisms have fixed field `k`
induces an isomorphism of the conjugation quotients over that base. -/
noncomputable def conjugationQuotientInnerTwistIso (he : IsInnerTwist e) :
    conjugationQuotientOver k H ≅ conjugationQuotientOver k H' :=
  conjugationQuotientOverSpecClassFunctionsIso k H ≪≫
    (TauCeti.AlgebraicGeometry.overSpecIsoOfAlgEquiv (classFunctionsInnerTwistEquiv he)).symm ≪≫
    (conjugationQuotientOverSpecClassFunctionsIso k H').symm

/-- Under the identifications with spectra of class functions, the underlying morphism for an
inner twist is the spectrum of the descended pullback when the automorphisms of `L` over `k` have
fixed field `k`. -/
@[simp]
theorem conjugationQuotientInnerTwistIso_hom_left (he : IsInnerTwist e) :
    (conjugationQuotientInnerTwistIso he).hom.left =
      (conjugationQuotientSpecClassFunctionsIso k H).hom ≫
        Spec.map (CommRingCat.ofHom (classFunctionsInnerTwistEquiv he).toRingHom) ≫
        (conjugationQuotientSpecClassFunctionsIso k H').inv := by
  simp only [conjugationQuotientInnerTwistIso, Iso.trans_hom, Iso.symm_hom,
    Over.comp_left, conjugationQuotientOverSpecClassFunctionsIso_hom_left,
    conjugationQuotientOverSpecClassFunctionsIso_inv_left,
    TauCeti.AlgebraicGeometry.overSpecIsoOfAlgEquiv_inv_left]

/-- Under the identifications with spectra of class functions, the inverse underlying morphism is
the spectrum of the inverse descended pullback, when the automorphisms of `L` over `k` have fixed
field `k`. -/
@[simp]
theorem conjugationQuotientInnerTwistIso_inv_left (he : IsInnerTwist e) :
    (conjugationQuotientInnerTwistIso he).inv.left =
      (conjugationQuotientSpecClassFunctionsIso k H').hom ≫
        Spec.map (CommRingCat.ofHom (classFunctionsInnerTwistEquiv he.symm).toRingHom) ≫
        (conjugationQuotientSpecClassFunctionsIso k H).inv := by
  rw [← classFunctionsInnerTwistEquiv_symm he]
  simp only [conjugationQuotientInnerTwistIso, Iso.trans_inv, Iso.symm_inv,
    Over.comp_left, conjugationQuotientOverSpecClassFunctionsIso_hom_left,
    conjugationQuotientOverSpecClassFunctionsIso_inv_left,
    TauCeti.AlgebraicGeometry.overSpecIsoOfAlgEquiv_hom_left, Category.assoc]

/-- If the automorphisms of `L` over `k` have fixed field `k`, the inverse of the quotient
isomorphism induced by an inner twist is the quotient isomorphism of its inverse twist. -/
@[simp]
theorem conjugationQuotientInnerTwistIso_symm (he : IsInnerTwist e) :
    (conjugationQuotientInnerTwistIso he).symm = conjugationQuotientInnerTwistIso he.symm := by
  apply Iso.ext
  apply Over.OverMorphism.ext
  simp only [Iso.symm_hom, conjugationQuotientInnerTwistIso_inv_left,
    conjugationQuotientInnerTwistIso_hom_left]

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
    Category.assoc, Iso.inv_hom_id_assoc]
  rw [classFunctionsInnerTwistEquiv_trans he he', ← Spec.map_comp_assoc]
  have hcomp :
      ((classFunctionsInnerTwistEquiv he').trans (classFunctionsInnerTwistEquiv he)).toRingHom =
        (classFunctionsInnerTwistEquiv he).toRingHom.comp
          (classFunctionsInnerTwistEquiv he').toRingHom :=
    AlgEquiv.toRingHom_trans _ _
  rw [hcomp, CommRingCat.ofHom_comp]

/-- If the automorphisms of `L` over `k` have fixed field `k`, precomposing an inner twist of
groups by conjugation by an `L`-point of `H` preserves the induced quotient isomorphism. On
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
  simp only [conjugationQuotientInnerTwistIso_hom_left,
    conjugationQuotientMap_comp_conjugationQuotientSpecClassFunctionsIso_hom_assoc]
  rw [← specAlgebraMap_comp_conjugationQuotientSpecClassFunctionsIso_inv k H']
  simp only [Spec.algebraMap, Category.assoc, ← Spec.map_comp_assoc]
  apply congrArg (fun m ↦ Spec.map m ≫ (conjugationQuotientSpecClassFunctionsIso k H').inv)
  ext f
  exact apply_classFunctionsInnerTwistEquiv he g f

end TauCeti.GaloisPoints
