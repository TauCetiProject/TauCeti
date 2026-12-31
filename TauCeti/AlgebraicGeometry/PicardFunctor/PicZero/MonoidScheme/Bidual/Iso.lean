/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.MonoidScheme.Bidual.Isogeny
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.MonoidScheme.Bidual.Triangle
import TauCeti.AlgebraicGeometry.GroupScheme.Separated
import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.MonoidScheme.Kernel.Trivial
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.AlgebraicGeometry.GroupScheme.CentralIsogeny.Isomorphism

/-!
# Biduality for represented Picard-zero functors of abelian varieties

For an abelian variety over a field, the switched family induces an isomorphism to the
represented bidual under the stated geometric and dimension bounds. The triangle identity
gives injectivity of dual pullback, and kernel characters then detect triviality of the kernel.

## References

* J. S. Milne, *Abelian Varieties*, I §8, Theorem 8.9 (biduality) and §9, Theorem 9.1
  (kernel of the dual isogeny).
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory MonObj Opposite Topology
  TauCeti.AlgebraicGeometry TauCeti.GroupScheme Over.Hom

universe u

namespace CategoryTheory.Functor.RepresentableBy

variable {k : Type u} [Field k] {G P Q R : Over (Spec (.of k))} [GrpObj G]
  [IsProper G.hom] [GeometricallyIntegral G.hom]
  [IsProper Q.hom] [GeometricallyIntegral Q.hom] [IsProper R.hom]
  [IsReduced R.left] [IrreducibleSpace R.left]
  (hP : (rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat).RepresentableBy P)
  (hQ : let := CommGrpObj.ofRepresentableBy P _ hP
    (rigidifiedPicardZeroFunctor P ⋙ forget CommGrpCat).RepresentableBy Q)
  (hR : let := CommGrpObj.ofRepresentableBy P _ hP
    let := CommGrpObj.ofRepresentableBy Q _ hQ
    (rigidifiedPicardZeroFunctor Q ⋙ forget CommGrpCat).RepresentableBy R)

include hR in
/-- The switched universal family induces biduality under the geometric and dimension
hypotheses on the successive Picard-zero representatives. -/
theorem isIso_rigidifiedPicardZeroBidualMap_of_field
    (hQdim : topologicalKrullDim Q.left ≤ topologicalKrullDim G.left)
    (hRdim : topologicalKrullDim R.left ≤ topologicalKrullDim P.left) :
    IsIso (hP.rigidifiedPicardZeroBidualMap hQ) := by
  let := CommGrpObj.ofRepresentableBy P _ hP
  let := CommGrpObj.ofRepresentableBy Q _ hQ
  have : IsSeparated P.hom := isSeparated_of_grpObj P
  have : IsCommMonObj G := isCommMonObj_of_isProper_of_geometricallyIntegral G
  let d := hP.rigidifiedPicardZeroBidualMap hQ
  have : IsMonHom d := hP.isMonHom_rigidifiedPicardZeroBidualMap_of_field hQ
  have hd := hP.isIsogeny_rigidifiedPicardZeroBidualMap hQ hQdim
  let r := hP.rigidifiedPicardZeroPullbackMap hR d
  have : CompactSpace R.left := QuasiCompact.compactSpace_of_compactSpace R.hom
  have : IsIso r := hP.isIso_rigidifiedPicardZeroPullbackMap_rigidifiedPicardZeroBidualMap hQ hR
    (topologicalKrullDim_ne_top_of_locallyOfFiniteType R.hom) hRdim
  have hinj (T : Over (Spec (.of k))) :
      Function.Injective ((d.rigidifiedPicardZeroFunctorPullback).app (op T)) := by
    apply Function.Injective.of_comp_right (g := hR.homEquiv' (X := T))
    · have he : (d.rigidifiedPicardZeroFunctorPullback.app (op T)) ∘ hR.homEquiv' =
          hP.homEquiv' ∘ (fun a : T ⟶ R ↦ a ≫ r) :=
        funext fun a ↦ (hP.homEquiv'_comp_rigidifiedPicardZeroPullbackMap hR d a).symm
      rw [he]
      exact hP.homEquiv'.injective.comp fun _ _ h ↦ (cancel_mono r).mp h
    · exact hR.homEquiv'.surjective
  have := isIso_kernel_structure_of_picardZeroPullback_injective hd hinj
  have : Mono (Grp.homMk (A := Grp.mk G) (B := Grp.mk Q) d).hom.hom.left :=
    scheme_mono_of_iso_kernel_structure (Grp.homMk (A := Grp.mk G) (B := Grp.mk Q) d)
  have := hd.isIso_of_mono
  exact (Grp.forget _).map_isIso (Grp.homMk (A := Grp.mk G) (B := Grp.mk Q) d)

end CategoryTheory.Functor.RepresentableBy
