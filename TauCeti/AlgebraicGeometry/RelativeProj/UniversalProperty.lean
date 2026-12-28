/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Classifying
public import TauCeti.AlgebraicGeometry.RelativeProj.ProjectiveBundle
import TauCeti.AlgebraicGeometry.ProjectiveBundle.UniversalProperty

/-!
# Invertible quotients and maps to relative Proj

Let `A` be a graded quasi-coherent algebra on `S` generated in degree one, and let `f : T ⟶ S`.
An invertible quotient of `f^* A₁` determines a classifying map `T ⟶ P(A₁)`.
The theorem `existsUnique_relativeProj_iff_ker_le` specializes
`projectiveBundle.existsUnique_lift_classifyingMap_iff_ker_le` to the canonical closed immersion
`relativeProjToProjectiveBundle`. Writing `i` for this immersion and `b` for the classifying map,
the quotient comes from a unique map to `Proj_S(A)` over `f` precisely when
`i.ker ≤ b.ker` as ideal sheaves on `P(A₁)`.
-/

public section

open CategoryTheory

universe u

namespace TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra

open _root_.AlgebraicGeometry ProjectiveBundles projectiveBundle

variable {S T : Scheme.{u}} (A : GradedQuasicoherentAlgebra S) (h : A.obj.IsGeneratedInDegreeOne)

/-- An invertible quotient `q : f^* A₁ ⟶ L` comes from a unique map to `Proj_S(A)` over `f` if
and only if its classifying map kills the ideal sheaf of `Proj_S(A)` in `P(A₁)`. The isomorphism
of quotient lines must identify the pulled-back tautological quotient with `q`. -/
theorem existsUnique_relativeProj_iff_ker_le {f : T ⟶ S} (L : InvertibleSheaf T)
    (q : ((QuasicoherentSheaf.pullback f).obj (degreeOne.obj A)).obj ⟶ L.obj) [Epi q] :
    (∃! a : {a : T ⟶ A.obj.relativeProj // a ≫ A.obj.relativeProjToBase = f},
      ∃ e : (quotientLine (degreeOne.obj A)
          (a.val ≫ A.relativeProjToProjectiveBundle h)).obj ≅ L.obj,
        quotientOfMap (degreeOne.obj A) (f := f) (a := a.val ≫ A.relativeProjToProjectiveBundle h)
          (by rw [Category.assoc, relativeProjToProjectiveBundle_projection, a.property]) ≫ e.hom =
          (QuasicoherentSheaf.pullbackCompιIso f).inv.app (degreeOne.obj A) ≫ q) ↔
      (A.relativeProjToProjectiveBundle h).ker ≤ (classifyingMap f (degreeOne.obj A) L q).ker :=
  existsUnique_lift_classifyingMap_iff_ker_le (degreeOne.obj A) (A.relativeProjToProjectiveBundle h)
    (A.relativeProjToProjectiveBundle_projection h) L q

end TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra
