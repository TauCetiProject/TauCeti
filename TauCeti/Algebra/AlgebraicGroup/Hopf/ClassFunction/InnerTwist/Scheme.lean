/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.ClassFunction.InnerTwist.Basic
public import TauCeti.AlgebraicGeometry.Pullback.SpecMap

/-!
# The conjugacy quotient isomorphism of an inner twist

The class-function pullback of an inner twist defines an isomorphism of affine schemes over the
base field. It takes the quotient image of a geometric point to the quotient image of its
twist, hence in particular takes the image of its semisimple conjugacy class to that of its
twist. Semisimplicity is preserved by `TauCeti.HopfAlgebra.IsSemisimplePoint.mapDomain`.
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

/-- The isomorphism of the affine conjugacy quotients over the base field induced by an
inner twist. -/
noncomputable def conjugacyQuotientInnerTwistIso (he : IsInnerTwist e) :
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k (classFunctions k H)))) ≅
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k (classFunctions k H')))) :=
  (TauCeti.AlgebraicGeometry.overSpecIsoOfAlgEquiv (classFunctionsInnerTwistEquiv he)).symm

/-- The underlying morphism of schemes is the spectrum of the descended pullback. -/
theorem conjugacyQuotientInnerTwistIso_hom_left (he : IsInnerTwist e) :
    (conjugacyQuotientInnerTwistIso he).hom.left =
      Spec.map (CommRingCat.ofHom (classFunctionsInnerTwistEquiv he).toRingHom) := by
  rw [conjugacyQuotientInnerTwistIso, Iso.symm_hom,
    TauCeti.AlgebraicGeometry.overSpecIsoOfAlgEquiv_inv_left]

/-- On geometric points, evaluating a descended pullback gives the quotient image of the
twisted point. In particular this gives the image of a geometric semisimple conjugacy class. -/
theorem apply_classFunctionsInnerTwistEquiv {A : Type*} [Semiring A] [Algebra L A]
    (he : IsInnerTwist e) (g : (L ⊗[k] H) →ₐ[L] A) (f : classFunctions k H') :
    g ((1 : L) ⊗ₜ[k] (classFunctionsInnerTwistEquiv he f : H)) =
      (g.comp e.hom.hom.toAlgHom) ((1 : L) ⊗ₜ[k] (f : H')) := by
  rw [one_tmul_classFunctionsInnerTwistEquiv_apply, AlgHom.comp_apply, BialgHom.coe_toAlgHom]

end TauCeti.GaloisPoints
