/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.GradedPullback
public import TauCeti.AlgebraicGeometry.RelativeSpec.Contraction.BaseChange
public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Grading
public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Group

/-!
# Base change of the group scheme of a symmetric algebra

Let `F` be a quasicoherent sheaf on a scheme `X` and `g : Y ⟶ X` a morphism. The linear scheme
`𝕍(g^* F) = Spec_Y (Sym (g^* F))` is the base change of `𝕍(F) = Spec_X (Sym F)`. This file proves
that the projection `𝕍(g^* F) ⟶ 𝕍(F)` is additive on points, for the group structures over `Y` and
`X`, and compatible with the contractions by the affine lines over `Y` and `X`.

## Main declarations

* `TauCeti.AlgebraicGeometry.symmetricAlgebraRelativeSpecOverMap F g`: the projection.
* `TauCeti.AlgebraicGeometry.map_add_comp_symmetricAlgebraRelativeSpecOverMap`: it is additive.
* `TauCeti.AlgebraicGeometry.map_smul_comp_symmetricAlgebraRelativeSpecOverMap`: it is equivariant
  for the contractions.

## References

* [Stacks Project, Section 27.6](https://stacks.math.columbia.edu/tag/01M1)
-/

public section

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory

open scoped MonObj AddMonObj

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry GradedQuasicoherentAlgebra

universe u

noncomputable section

variable {X Y : Scheme.{u}} (F : QuasicoherentSheaf X) (g : Y ⟶ X)

/-- The projection `𝕍(g^* F) ⟶ 𝕍(F)` of the base change along `g : Y ⟶ X` of the linear scheme of a
quasicoherent sheaf `F`, as a morphism of schemes over `X`. -/
def symmetricAlgebraRelativeSpecOverMap :
    (Over.map g).obj ((MorphismProperty.Over.forget _ _ Y).obj ((relativeSpec Y).obj
        (op ((symmetricAlgebra Y).obj ((QuasicoherentSheaf.pullback g).obj F))))) ⟶
      (MorphismProperty.Over.forget _ _ X).obj
        ((relativeSpec X).obj (op ((symmetricAlgebra X).obj F))) :=
  relativeSpecOverMap (pullbackSymmetricAlgebraIso g F).hom

lemma symmetricAlgebraRelativeSpecOverMap_def : symmetricAlgebraRelativeSpecOverMap F g =
    relativeSpecOverMap (pullbackSymmetricAlgebraIso g F).hom :=
  (rfl)

/-- `𝕍(g^* F)` is the base change of `𝕍(F)`. -/
lemma isPullback_symmetricAlgebraRelativeSpecOverMap :
    IsPullback (symmetricAlgebraRelativeSpecOverMap F g).left
      ((symmetricAlgebra Y).obj ((QuasicoherentSheaf.pullback g).obj F)).obj.relativeSpecToBase
      ((symmetricAlgebra X).obj F).obj.relativeSpecToBase g :=
  isPullback_relativeSpecOverMap g _

/-- The points of `𝕍(g^* F)` over `T ⟶ Y` are the points of `𝕍(F)` over `T ⟶ Y ⟶ X`. -/
lemma bijective_map_comp_symmetricAlgebraRelativeSpecOverMap (T : Over Y) :
    Function.Bijective fun t : T ⟶ (MorphismProperty.Over.forget _ _ Y).obj ((relativeSpec Y).obj
        (op ((symmetricAlgebra Y).obj ((QuasicoherentSheaf.pullback g).obj F)))) ↦
      (Over.map g).map t ≫ symmetricAlgebraRelativeSpecOverMap F g :=
  bijective_map_comp_relativeSpecOverMap g _ T

/-- The module map `F ⟶ (q ≫ g)_* 𝒪_T` of the image in `𝕍(F)` of a point `t` of `𝕍(g^* F)` over
`q : T ⟶ Y` is the transpose of the module map `g^* F ⟶ q_* 𝒪_T` of `t`. -/
lemma relativeSpecSymmetricAlgebraHomEquiv_map_comp {T : Over Y}
    (t : T ⟶ (MorphismProperty.Over.forget _ _ Y).obj ((relativeSpec Y).obj
      (op ((symmetricAlgebra Y).obj ((QuasicoherentSheaf.pullback g).obj F))))) :
    relativeSpecSymmetricAlgebraHomEquiv F ((Over.map g).obj T)
        ((Over.map g).map t ≫ symmetricAlgebraRelativeSpecOverMap F g) =
      (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
        (eqToHom (QuasicoherentSheaf.pullback_obj_obj g F).symm ≫
          relativeSpecSymmetricAlgebraHomEquiv _ T t) ≫
        (Scheme.Modules.pushforwardComp T.hom g).hom.app _ := by
  rw [relativeSpecSymmetricAlgebraHomEquiv_apply, relativeSpecSymmetricAlgebraHomEquiv_apply]
  have h := relativeSpecHomIso_hom_app_app_map_comp_relativeSpecOverMap g
    (pullbackSymmetricAlgebraIso g F).hom t
  rw [relativeSpecHomIso_hom_app_app, relativeSpecHomIso_hom_app_app] at h
  let χ := ((symmetricAlgebra Y).obj
    ((QuasicoherentSheaf.pullback g).obj F)).obj.relativeSpecHomEquiv T.hom ⟨t.left, Over.w t⟩
  refine (congrArg (fun φ ↦ symmetricAlgebraι F ≫ φ.hom.hom) h).trans ?_
  -- the pullback of the inclusion `F ⟶ Sym F` is the inclusion `g^* F ⟶ Sym (g^* F)`
  have h₁ : (Scheme.Modules.pullback g).map (symmetricAlgebraι F) ≫
      eqToHom (QuasicoherentAlgebra.pullback_obj_X g _).symm ≫
        ((pullbackSymmetricAlgebraIso g F).hom.hom.hom.hom ≫ χ.hom.hom) =
      eqToHom (QuasicoherentSheaf.pullback_obj_obj g F).symm ≫ symmetricAlgebraι _ ≫ χ.hom.hom := by
    have h₀ := (eqToIso (QuasicoherentSheaf.pullback_obj_obj g F)).eq_inv_comp.2
      (pullback_map_symmetricAlgebraι_comp_pullbackSymmetricAlgebraIso_hom g F)
    exact ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm).trans
      ((congrArg (· ≫ χ.hom.hom) h₀).trans (Category.assoc _ _ _))
  have h₂ : symmetricAlgebraι F ≫ (QuasicoherentAlgebra.pullbackHomEquiv g _ _
      ((pullbackSymmetricAlgebraIso g F).hom.hom ≫ χ)).hom.hom =
      (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
        (eqToHom (QuasicoherentSheaf.pullback_obj_obj g F).symm ≫ symmetricAlgebraι _ ≫
          χ.hom.hom) := by
    rw [QuasicoherentAlgebra.pullbackHomEquiv_apply_hom_hom]
    exact (Adjunction.homEquiv_naturality_left _ _ _).symm.trans (congrArg _ h₁)
  exact (Category.assoc _ _ _).symm.trans (congrArg₂ (· ≫ ·) h₂
    (Scheme.Hom.pushforwardStructureAlgebraCompIso_hom_hom_hom T.hom g))

/-- **The group structure commutes with base change.** The projection `𝕍(g^* F) ⟶ 𝕍(F)` is additive
on points. -/
theorem map_add_comp_symmetricAlgebraRelativeSpecOverMap {T : Over Y}
    (a b : T ⟶ (MorphismProperty.Over.forget _ _ Y).obj ((relativeSpec Y).obj
      (op ((symmetricAlgebra Y).obj ((QuasicoherentSheaf.pullback g).obj F))))) :
    (Over.map g).map (a + b) ≫ symmetricAlgebraRelativeSpecOverMap F g =
      (Over.map g).map a ≫ symmetricAlgebraRelativeSpecOverMap F g +
        (Over.map g).map b ≫ symmetricAlgebraRelativeSpecOverMap F g := by
  apply (relativeSpecSymmetricAlgebraHomEquiv F _).injective
  rw [relativeSpecSymmetricAlgebraHomEquiv_add, relativeSpecSymmetricAlgebraHomEquiv_map_comp,
    relativeSpecSymmetricAlgebraHomEquiv_map_comp, relativeSpecSymmetricAlgebraHomEquiv_map_comp,
    relativeSpecSymmetricAlgebraHomEquiv_add]
  -- transposition along `g` and composition are additive in the module map `g^* F ⟶ q_* 𝒪_T`
  have key {M : X.Modules} {M' N : Y.Modules} {N' : X.Modules}
      (e : (Scheme.Modules.pullback g).obj M ⟶ M') (φ ψ : M' ⟶ N)
      (k : (Scheme.Modules.pushforward g).obj N ⟶ N') :
      (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _ (e ≫ (φ + ψ)) ≫ k =
        (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _ (e ≫ φ) ≫ k +
          (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _ (e ≫ ψ) ≫ k := by
    simp only [Adjunction.homEquiv_unit, Preadditive.comp_add, Functor.map_add,
      Preadditive.add_comp]
  exact key _ _ _ _

open scoped CommRingObj in
/-- **The contraction of a linear scheme commutes with base change.** The projection
`𝕍(g^* F) ⟶ 𝕍(F)` sends `c • e` to the image of `e` scaled by the image of `c` under the projection
`𝔸¹_Y ⟶ 𝔸¹_X`. -/
theorem map_smul_comp_symmetricAlgebraRelativeSpecOverMap {T : Over Y}
    (c : T ⟶ 𝔸(PUnit.{u + 1}; Y).asOver Y)
    (e : T ⟶ (MorphismProperty.Over.forget _ _ Y).obj ((relativeSpec Y).obj
      (op ((symmetricAlgebra Y).obj ((QuasicoherentSheaf.pullback g).obj F))))) :
    (Over.map g).map (c • e) ≫ symmetricAlgebraRelativeSpecOverMap F g =
      ((Over.map g).map c ≫ AffineSpace.asOverMap PUnit.{u + 1} g) •
        ((Over.map g).map e ≫ symmetricAlgebraRelativeSpecOverMap F g) := by
  have h : symmetricAlgebraRelativeSpecOverMap F g =
      (Over.map g).map ((MorphismProperty.Over.forget _ _ Y).map ((relativeSpec Y).map
        (toQuasicoherentAlgebra.map (pullbackGradedSymmetricAlgebraIso g F).hom).op)) ≫
        gradedRelativeSpecOverMap ((gradedSymmetricAlgebra X).obj F) g := by
    rw [symmetricAlgebraRelativeSpecOverMap_def, gradedRelativeSpecOverMap_def,
      ← relativeSpecOverMap_comp,
      pullbackToQuasicoherentAlgebraIso_hom_app_comp_map_pullbackGradedSymmetricAlgebraIso_hom]
  rw [h, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, IsModHom.map_smul]
  exact map_smul_comp_gradedRelativeSpecOverMap _ g c _

end

end TauCeti.AlgebraicGeometry
