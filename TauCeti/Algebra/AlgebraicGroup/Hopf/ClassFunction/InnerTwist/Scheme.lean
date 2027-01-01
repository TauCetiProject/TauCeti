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

When the automorphisms of the splitting field have fixed field the base field, the
class-function pullback gives an isomorphism of the affine conjugation quotients over the base
field. The evaluation formula for class functions gives its action on the quotient image of
a geometric point. Semisimplicity is preserved by `TauCeti.HopfAlgebra.IsSemisimplePoint.mapDomain`.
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

/-- An inner twist over a splitting field whose automorphisms fix precisely the base field
induces an isomorphism of the conjugation quotients over that base. -/
noncomputable def conjugationQuotientInnerTwistIso (he : IsInnerTwist e) :
    Over.mk (eqToHom (conjugationQuotient_eq_spec_classFunctions k H) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k (classFunctions k H)))) ≅
    Over.mk (eqToHom (conjugationQuotient_eq_spec_classFunctions k H') ≫
      Spec.map (CommRingCat.ofHom (algebraMap k (classFunctions k H')))) :=
  let comparison (J : _root_.CommHopfAlgCat.{u} k) :
      Over.mk (eqToHom (conjugationQuotient_eq_spec_classFunctions k J) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k (classFunctions k J)))) ≅
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k (classFunctions k J)))) :=
    Over.isoMk (eqToIso (conjugationQuotient_eq_spec_classFunctions k J)) (by simp)
  comparison H ≪≫
    (TauCeti.AlgebraicGeometry.overSpecIsoOfAlgEquiv (classFunctionsInnerTwistEquiv he)).symm ≪≫
    (comparison H').symm

/-- Under the identifications with spectra of class functions, the underlying morphism for
an inner twist is the spectrum of the descended pullback when the splitting-field
automorphisms have fixed field `k`. -/
@[simp]
theorem conjugationQuotientInnerTwistIso_hom_left (he : IsInnerTwist e) :
    (conjugationQuotientInnerTwistIso he).hom.left =
      eqToHom (conjugationQuotient_eq_spec_classFunctions k H) ≫
        Spec.map (CommRingCat.ofHom (classFunctionsInnerTwistEquiv he).toRingHom) ≫
        eqToHom (conjugationQuotient_eq_spec_classFunctions k H').symm := by
  simp [conjugationQuotientInnerTwistIso, Over.isoMk,
    TauCeti.AlgebraicGeometry.overSpecIsoOfAlgEquiv_inv_left]
  -- The left projections of the comparison isomorphisms are the two equality transports.
  rfl

/-- If the splitting-field automorphisms have fixed field `k`, projecting an `L`-algebra
point of an inner twist and then applying the quotient isomorphism gives the projection of
the twisted point. The point takes values in a commutative `L`-algebra `A`, and both projections
are the canonical conjugation quotient maps. -/
@[reassoc]
theorem conjugationQuotientInnerTwistIso_hom_left_on_points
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
