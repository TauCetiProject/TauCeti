/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.MonoidScheme.Bidual.Basic
public import Mathlib.Topology.KrullDimension
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.AlgebraicGeometry.Morphisms.Separated

/-!
# The triangular identity for the Picard bidual morphisms

For three successive Picard-zero representatives, the bidual map of the dual is a
section of pullback along the original bidual homomorphism. If the third representative is
separated over the base, reduced and irreducible, with finite Krull dimension at most that
of the first, this makes the pullback invertible, as needed to detect the original kernel.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory MonObj Opposite Topology
  TauCeti.AlgebraicGeometry TauCeti.GroupScheme Over.Hom

namespace CategoryTheory.Functor.RepresentableBy

universe u

variable {S : Scheme.{u}} {G P Q R : Over S} [MonObj G]
  (hP : (rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat).RepresentableBy P)
  (hQ : letI := CommGrpObj.ofRepresentableBy P _ hP
    (rigidifiedPicardZeroFunctor P ⋙ forget CommGrpCat).RepresentableBy Q)
  (hR : letI := CommGrpObj.ofRepresentableBy P _ hP
    letI := CommGrpObj.ofRepresentableBy Q _ hQ
    (rigidifiedPicardZeroFunctor Q ⋙ forget CommGrpCat).RepresentableBy R)

/-- The bidual morphism of the represented dual is a section of the pullback morphism
induced by the original bidual morphism. -/
@[reassoc (attr := simp)]
theorem rigidifiedPicardZeroBidualMap_triangle :
    letI := CommGrpObj.ofRepresentableBy P _ hP
    letI := CommGrpObj.ofRepresentableBy Q _ hQ
    let d := hP.rigidifiedPicardZeroBidualMap hQ
    ∀ [IsMonHom d],
      hQ.rigidifiedPicardZeroBidualMap hR ≫ hP.rigidifiedPicardZeroPullbackMap hR d = 𝟙 P := by
  let := CommGrpObj.ofRepresentableBy P _ hP
  let := CommGrpObj.ofRepresentableBy Q _ hQ
  intro d hdmon
  have hd := hP.toLineBundleClass_homEquiv'_comp_rigidifiedPicardZeroBidualMap hQ (𝟙 G)
  rw [Category.id_comp, baseChangeMap_id, Category.id_comp, hQ.toLineBundleClass_homEquiv'] at hd
  apply hP.homEquiv'.injective
  apply toLineBundleClass_ι_injective G P
  -- Evaluate the composite used in the injectivity lemma at both represented points.
  change RigidifiedLineBundleClass.toLineBundleClass ((rigidifiedPicardZeroFunctorι G).app (op P)
      (hP.homEquiv' (hQ.rigidifiedPicardZeroBidualMap hR ≫
        hP.rigidifiedPicardZeroPullbackMap hR d))) =
    RigidifiedLineBundleClass.toLineBundleClass ((rigidifiedPicardZeroFunctorι G).app (op P)
      (hP.homEquiv' (𝟙 P)))
  rw [hQ.toLineBundleClass_homEquiv'_comp_rigidifiedPicardZeroBidualMap_pullback hR hP d,
    hP.toLineBundleClass_homEquiv', ← LineBundleClass.pullback_comp, hd]
  have htwice : (pullbackSymmetry P.hom G.hom).hom ≫
      (pullbackSymmetry G.hom P.hom).hom = 𝟙 _ := by
    apply pullback.hom_ext <;> simp
  rw [LineBundleClass.pullback_comp, htwice, baseChangeMap_id]

/-- The dual of the bidual morphism is invertible when its section has at least the dimension
of the reduced, irreducible third dual. -/
theorem isIso_rigidifiedPicardZeroPullbackMap_rigidifiedPicardZeroBidualMap
    [IsSeparated R.hom]
    [IsReduced R.left] [IrreducibleSpace R.left]
    (hfin : topologicalKrullDim R.left ≠ ⊤)
    (hdim : topologicalKrullDim R.left ≤ topologicalKrullDim P.left) :
    letI := CommGrpObj.ofRepresentableBy P _ hP
    letI := CommGrpObj.ofRepresentableBy Q _ hQ
    let d := hP.rigidifiedPicardZeroBidualMap hQ
    ∀ [IsMonHom d], IsIso (hP.rigidifiedPicardZeroPullbackMap hR d) := by
  let := CommGrpObj.ofRepresentableBy P _ hP
  let := CommGrpObj.ofRepresentableBy Q _ hQ
  intro d hdmon
  let r := hP.rigidifiedPicardZeroPullbackMap hR d
  let s := hQ.rigidifiedPicardZeroBidualMap hR
  have hsr : s.left ≫ r.left = 𝟙 P.left := by
    exact congrArg Over.Hom.left (hP.rigidifiedPicardZeroBidualMap_triangle hQ hR)
  have : IsSeparated (r.left ≫ P.hom) := r.w.symm ▸ inferInstanceAs (IsSeparated R.hom)
  have : IsSeparated r.left := IsSeparated.of_comp r.left P.hom
  have : IsClosedImmersion s.left := s.left.isClosedImmersion_of_comp_eq_id hsr
  have : IsDominant s.left :=
    s.left.isDominant_of_locallyQuasiFinite_of_topologicalKrullDim_le hfin hdim
  have hr : IsIso r.left := isIso_of_isDominant_of_comp_eq_id hsr
  have : IsIso ((Over.forget S).map r) := hr
  exact isIso_of_reflects_iso r (Over.forget S)

end CategoryTheory.Functor.RepresentableBy
