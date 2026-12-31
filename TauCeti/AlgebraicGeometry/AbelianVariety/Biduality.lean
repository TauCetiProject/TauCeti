/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Iso
public import TauCeti.AlgebraicGeometry.AbelianVariety.PicardZero
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.MonoidScheme.Bidual.Iso

/-!
# Biduality of abelian varieties with supplied Picard-zero representatives

The switched universal family gives an isomorphism of abelian varieties once the successive
Picard-zero representatives have the geometry and dimension predicted by the Picard theorem.
The group law on the bidual is the law induced by representability.

## References

* J. S. Milne, *Abelian Varieties*, I §8, Theorem 8.9, on switching the Poincaré family;
  see also §9, Theorem 9.1, for the kernel of the dual isogeny.
-/

public section

open AlgebraicGeometry CategoryTheory MonObj Topology TauCeti.GroupScheme
  TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AbelianVariety

namespace CategoryTheory.Functor.RepresentableBy

universe u

noncomputable section

variable {k : Type u} [Field k] {A : AbelianVariety k} {P Q R : Over (Spec (.of k))}
  [IsProper Q.hom] [GeometricallyIntegral Q.hom]
  [IsProper R.hom] [IsReduced R.left] [IrreducibleSpace R.left]
  (hP : (rigidifiedPicardZeroFunctor A.toOver ⋙ forget CommGrpCat).RepresentableBy P)
  (hQ : letI := CommGrpObj.ofRepresentableBy P _ hP
    (rigidifiedPicardZeroFunctor P ⋙ forget CommGrpCat).RepresentableBy Q)

private def bidualHom :
    letI := CommGrpObj.ofRepresentableBy P _ hP
    A ⟶ representedPicardZero hQ := by
  letI := CommGrpObj.ofRepresentableBy P _ hP
  letI := CommGrpObj.ofRepresentableBy Q _ hQ
  let d := hP.rigidifiedPicardZeroBidualMap hQ
  haveI : IsMonHom d := hP.isMonHom_rigidifiedPicardZeroBidualMap_of_field hQ
  let g : CommGrp.mk A.toOver ⟶ CommGrp.mk Q :=
    InducedCategory.homMk (Grp.homMk d)
  exact InducedCategory.homMk (g ≫ eqToHom hQ.commGrpMk_representedPicardZero_toOver.symm)

private theorem toOverHom_bidualHom :
    letI := CommGrpObj.ofRepresentableBy P _ hP
    Hom.toOverHom (bidualHom hP hQ) =
      hP.rigidifiedPicardZeroBidualMap hQ ≫ eqToHom hQ.representedPicardZero_toOver.symm := by
  let := CommGrpObj.ofRepresentableBy P _ hP
  let := CommGrpObj.ofRepresentableBy Q _ hQ
  rw [bidualHom]
  -- The forgetful functor sends the transported group map to the transported scheme map.
  change (CommGrp.forget _).map (_ ≫ _) = _
  simp only [Functor.map_comp, eqToHom_map]
  rfl

/-- An abelian variety is isomorphic to its represented bidual by the switched universal family.
The bound on `R` is the dimension bound for the bidual of the represented dual `P`. -/
def bidualIso (hR : letI := CommGrpObj.ofRepresentableBy P _ hP
      letI := CommGrpObj.ofRepresentableBy Q _ hQ
      (rigidifiedPicardZeroFunctor Q ⋙ forget CommGrpCat).RepresentableBy R)
    (hQdim : topologicalKrullDim Q.left ≤ A.dim)
    (hRdim : topologicalKrullDim R.left ≤ topologicalKrullDim P.left) :
    letI := CommGrpObj.ofRepresentableBy P _ hP
    A ≅ representedPicardZero hQ := by
  letI := CommGrpObj.ofRepresentableBy P _ hP
  letI := CommGrpObj.ofRepresentableBy Q _ hQ
  let f := bidualHom hP hQ
  haveI : IsIso (hP.rigidifiedPicardZeroBidualMap hQ) :=
    hP.isIso_rigidifiedPicardZeroBidualMap_of_field hQ hR hQdim hRdim
  have : IsIso (Hom.toOverFunctor.map f) := by
    -- The slice map formula gives this functor image as a composite of isomorphisms.
    change IsIso (Hom.toOverHom f)
    rw [toOverHom_bidualHom]
    infer_instance
  have := isIso_of_reflects_iso f Hom.toOverFunctor
  exact asIso f

/-- The forward map is the underlying scheme morphism which classifies the switched family. -/
@[simp]
theorem toSchemeHom_bidualIso_hom (hR : letI := CommGrpObj.ofRepresentableBy P _ hP
      letI := CommGrpObj.ofRepresentableBy Q _ hQ
      (rigidifiedPicardZeroFunctor Q ⋙ forget CommGrpCat).RepresentableBy R)
    (hQdim : topologicalKrullDim Q.left ≤ A.dim)
    (hRdim : topologicalKrullDim R.left ≤ topologicalKrullDim P.left) :
    letI := CommGrpObj.ofRepresentableBy P _ hP
    Hom.toSchemeHom (hP.bidualIso hQ hR hQdim hRdim).hom ≫
        eqToHom hQ.representedPicardZero_toScheme =
      (hP.rigidifiedPicardZeroBidualMap hQ).left := by
  let := CommGrpObj.ofRepresentableBy P _ hP
  rw [bidualIso, asIso_hom]
  -- Compute the underlying scheme map via the left component of the transported slice map.
  change (Hom.toOverHom (bidualHom hP hQ)).left ≫
    eqToHom hQ.representedPicardZero_toScheme = _
  rw [toOverHom_bidualHom, Over.comp_left, Over.eqToHom_left]
  simp

end

end CategoryTheory.Functor.RepresentableBy
