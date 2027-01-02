/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineSpace.Ring.BaseChange
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.Scaling.Pullback
public import TauCeti.AlgebraicGeometry.RelativeSpec.BaseChange.Points
public import TauCeti.AlgebraicGeometry.RelativeSpec.Contraction

/-!
# Base change of the contraction of a relative spectrum

Let `A = ⨁ₙ Aₙ` be a graded quasicoherent algebra on a scheme `X` and `g : Y ⟶ X` a morphism. The
relative spectrum of the pulled-back graded algebra `g^* A = ⨁ₙ g^* Aₙ` is the base change of
`Spec_X (⨁ₙ Aₙ)`. This file proves that the projection `Spec_Y (⨁ₙ g^* Aₙ) ⟶ Spec_X (⨁ₙ Aₙ)` is
compatible with the actions of the affine lines over `Y` and `X` and, if `𝒪_X ⟶ A₀` is an
isomorphism, with the vertices.

## Main declarations

* `TauCeti.AlgebraicGeometry.gradedRelativeSpecPullbackFst A g`: the projection, with
  `isPullback_gradedRelativeSpecPullbackFst` and `bijective_map_comp_gradedRelativeSpecPullbackFst`.
* `TauCeti.AlgebraicGeometry.map_smul_comp_gradedRelativeSpecPullbackFst`: it is equivariant for the
  contractions.
* `TauCeti.AlgebraicGeometry.map_toUnit_comp_gradedRelativeSpecVertex_comp_gradedRelativeSpecPullbackFst`:
  it maps the vertex to the vertex.

## References

* W. Fulton, *Intersection Theory*, Appendix B.5.
-/

public section

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry GradedQuasicoherentAlgebra

universe u

noncomputable section

variable {X Y : Scheme.{u}} (A : GradedQuasicoherentAlgebra X) (g : Y ⟶ X)

/-- The projection `Spec_Y (⨁ₙ g^* Aₙ) ⟶ Spec_X (⨁ₙ Aₙ)` of the base change along `g : Y ⟶ X` of the
relative spectrum of a graded quasicoherent algebra, as a morphism of schemes over `X`. -/
def gradedRelativeSpecPullbackFst :
    (Over.map g).obj ((MorphismProperty.Over.forget _ _ Y).obj ((relativeSpec Y).obj
        (op (toQuasicoherentAlgebra.obj ((GradedQuasicoherentAlgebra.pullback g).obj A))))) ⟶
      (MorphismProperty.Over.forget _ _ X).obj
        ((relativeSpec X).obj (op (toQuasicoherentAlgebra.obj A))) :=
  relativeSpecOverMap ((pullbackToQuasicoherentAlgebraIso g).hom.app A)

lemma gradedRelativeSpecPullbackFst_def : gradedRelativeSpecPullbackFst A g =
    relativeSpecOverMap ((pullbackToQuasicoherentAlgebraIso g).hom.app A) :=
  (rfl)

/-- `Spec_Y (⨁ₙ g^* Aₙ)` is the base change of `Spec_X (⨁ₙ Aₙ)`. -/
lemma isPullback_gradedRelativeSpecPullbackFst :
    IsPullback (gradedRelativeSpecPullbackFst A g).left
      (toQuasicoherentAlgebra.obj ((GradedQuasicoherentAlgebra.pullback g).obj
        A)).obj.relativeSpecToBase
      (toQuasicoherentAlgebra.obj A).obj.relativeSpecToBase g :=
  isPullback_relativeSpecOverMap g _

/-- The points of `Spec_Y (⨁ₙ g^* Aₙ)` over `T ⟶ Y` are the points of `Spec_X (⨁ₙ Aₙ)` over
`T ⟶ Y ⟶ X`. -/
lemma bijective_map_comp_gradedRelativeSpecPullbackFst (T : Over Y) :
    Function.Bijective fun t : T ⟶ (MorphismProperty.Over.forget _ _ Y).obj ((relativeSpec Y).obj
        (op (toQuasicoherentAlgebra.obj ((GradedQuasicoherentAlgebra.pullback g).obj A)))) ↦
      (Over.map g).map t ≫ gradedRelativeSpecPullbackFst A g :=
  bijective_map_comp_relativeSpecOverMap g _ T

open scoped CommRingObj in
/-- **The contraction commutes with base change.** The projection
`Spec_Y (⨁ₙ g^* Aₙ) ⟶ Spec_X (⨁ₙ Aₙ)` sends `a • t` to the image of `t` scaled by the image of `a`
under the projection `𝔸¹_Y ⟶ 𝔸¹_X`. -/
@[simp]
theorem map_smul_comp_gradedRelativeSpecPullbackFst {T : Over Y}
    (a : T ⟶ 𝔸(PUnit.{u + 1}; Y).asOver Y)
    (t : T ⟶ (MorphismProperty.Over.forget _ _ Y).obj ((relativeSpec Y).obj
      (op (toQuasicoherentAlgebra.obj ((GradedQuasicoherentAlgebra.pullback g).obj A))))) :
    (Over.map g).map (a • t) ≫ gradedRelativeSpecPullbackFst A g =
      ((Over.map g).map a ≫ AffineSpace.asOverMap PUnit.{u + 1} g) •
        ((Over.map g).map t ≫ gradedRelativeSpecPullbackFst A g) := by
  rw [Hom.smul_def, Hom.smul_def, smul_gradedRelativeSpec, smul_gradedRelativeSpec]
  apply relativeSpecHomIso_hom_app_app_injective
  rw [relativeSpecHomIso_hom_app_app_lift_comp_gradedRelativeSpecSMul,
    AffineSpace.homAsOverEquiv_map_comp_asOverMap, gradedRelativeSpecPullbackFst_def,
    relativeSpecHomIso_hom_app_app_map_comp_relativeSpecOverMap,
    relativeSpecHomIso_hom_app_app_map_comp_relativeSpecOverMap,
    relativeSpecHomIso_hom_app_app_lift_comp_gradedRelativeSpecSMul]
  exact pullbackHomEquiv_comp_scaleHom g A T.hom _ _

open scoped CommRingObj in
/-- **The vertex commutes with base change.** The projection
`Spec_Y (⨁ₙ g^* Aₙ) ⟶ Spec_X (⨁ₙ Aₙ)` maps the vertex over `Y` to the vertex over `X`. -/
theorem map_toUnit_comp_gradedRelativeSpecVertex_comp_gradedRelativeSpecPullbackFst
    [IsIso A.obj.toMon.one] (T : Over Y) :
    (Over.map g).map (toUnit T ≫
        gradedRelativeSpecVertex ((GradedQuasicoherentAlgebra.pullback g).obj A)) ≫
        gradedRelativeSpecPullbackFst A g =
      toUnit ((Over.map g).obj T) ≫ gradedRelativeSpecVertex A := by
  -- the vertex is the contraction by `0` of any point, for instance of itself
  have h := map_smul_comp_gradedRelativeSpecPullbackFst A g (0 : T ⟶ 𝔸(PUnit.{u + 1}; Y).asOver Y)
    (toUnit T ≫ gradedRelativeSpecVertex ((GradedQuasicoherentAlgebra.pullback g).obj A))
  rwa [zero_smul_eq_toUnit_comp_gradedRelativeSpecVertex, AffineSpace.map_zero_comp_asOverMap,
    zero_smul_eq_toUnit_comp_gradedRelativeSpecVertex] at h

end

end TauCeti.AlgebraicGeometry
