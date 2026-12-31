/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Isogeny.Basic
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.MonoidScheme.Bidual.Mumford
import TauCeti.AlgebraicGeometry.GroupScheme.Separated
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Dimension
import TauCeti.AlgebraicGeometry.AbelianVariety.Projectivity
import TauCeti.AlgebraicGeometry.LineBundle.Cube.Theorem

/-!
# The bidual morphism is an isogeny

For an abelian variety over a field, a proper geometrically integral
bidual of dimension at most that of the source gives an isogeny. The Mumford factorization
provides finiteness for the switched-family map of Milne, *Abelian Varieties*, I, Theorem 8.9.
The isogeny criterion allows us to apply kernel character descent.
-/

public section

open AlgebraicGeometry CategoryTheory MonObj Topology TauCeti.AlgebraicGeometry TauCeti.GroupScheme

namespace CategoryTheory.Functor.RepresentableBy

universe u

variable {k : Type u} [Field k] {G P Q : Over (Spec (.of k))} [GrpObj G]
  [IsProper G.hom] [GeometricallyIntegral G.hom]
  [IsProper Q.hom] [GeometricallyIntegral Q.hom]
  (hP : (rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat).RepresentableBy P)
  (hQ : let := CommGrpObj.ofRepresentableBy P _ hP
    (rigidifiedPicardZeroFunctor P ⋙ forget CommGrpCat).RepresentableBy Q)

/-- A represented bidual morphism is an isogeny when the bidual is proper, geometrically
integral, and of dimension at most that of the original abelian variety. -/
theorem isIsogeny_rigidifiedPicardZeroBidualMap
    (hdim : topologicalKrullDim Q.left ≤ topologicalKrullDim G.left) :
    let := CommGrpObj.ofRepresentableBy P _ hP
    let := CommGrpObj.ofRepresentableBy Q _ hQ
    let d := hP.rigidifiedPicardZeroBidualMap hQ
    letI : IsMonHom d := hP.isMonHom_rigidifiedPicardZeroBidualMap_of_field hQ
    IsIsogeny (Grp.homMk (A := Grp.mk G) (B := Grp.mk Q) d) := by
  let := CommGrpObj.ofRepresentableBy P _ hP
  let := CommGrpObj.ofRepresentableBy Q _ hQ
  have : IsSeparated P.hom := isSeparated_of_grpObj P
  have : IsCommMonObj G := isCommMonObj_of_isProper_of_geometricallyIntegral G
  dsimp only
  let d := hP.rigidifiedPicardZeroBidualMap hQ
  have : IsMonHom d := hP.isMonHom_rigidifiedPicardZeroBidualMap_of_field hQ
  obtain ⟨c, hc⟩ := (AbelianVariety.ofGeometricallyIntegral G).exists_isAmple
  have hG : (AbelianVariety.ofGeometricallyIntegral G).toScheme = G.left :=
    congrArg Over.left (AbelianVariety.ofGeometricallyIntegral_toOver G)
  obtain ⟨c, ha⟩ : ∃ c : LineBundleClass G.left, c.IsAmple := hG ▸ ⟨c, hc⟩
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective c
  let A : AbelianVariety k := ⟨G, inferInstance, inferInstance, inferInstance⟩
  let B : AbelianVariety k := ⟨Q, inferInstance, inferInstance, inferInstance⟩
  let i : A ⟶ B := AbelianVariety.Hom.mk' d (IsMonHom.one_hom d) (IsMonHom.mul_hom d)
  have hi : AbelianVariety.Hom.toSchemeHom i = d.left :=
    AbelianVariety.Hom.toSchemeHom_mk' (A := A) (B := B) d
      (IsMonHom.one_hom d) (IsMonHom.mul_hom d)
  have hc : LineBundleClass.cubeClass (LineBundleClass.mk L) = 1 :=
    LineBundleClass.cubeClass_eq_one (G := G) (LineBundleClass.mk L)
  have hfd : IsFinite d.left := hP.isFinite_rigidifiedPicardZeroBidualMap hQ hc ha
  have : IsFinite (AbelianVariety.Hom.toSchemeHom i) := hi.symm ▸ hfd
  have hiso : AbelianVariety.IsIsogeny i := AbelianVariety.isIsogeny_of_isFinite i hdim
  exact (TauCeti.GroupScheme.isIsogeny_iff _).2 ⟨hfd, hi ▸ hiso.flat, hi ▸ hiso.surjective⟩

end CategoryTheory.Functor.RepresentableBy
