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

* `TauCeti.AlgebraicGeometry.isPullback_relativeSpecSymmetricAlgebraPullbackFst`,
  `TauCeti.AlgebraicGeometry.bijective_map_comp_relativeSpecSymmetricAlgebraPullbackFst`: the
  projection `relativeSpecSymmetricAlgebraPullbackFst g F` is a base change, on schemes and on
  points.
* `TauCeti.AlgebraicGeometry.map_add_comp_relativeSpecSymmetricAlgebraPullbackFst`: it is additive.
* `TauCeti.AlgebraicGeometry.map_smul_comp_relativeSpecSymmetricAlgebraPullbackFst`: it is
  equivariant for the contractions.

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

variable {X Y : Scheme.{u}} (g : Y ⟶ X) (F : QuasicoherentSheaf X)

/-- The projection `𝕍(g^* F) ⟶ 𝕍(F)` is the morphism of relative spectra over `g` given by the
isomorphism `g^* (Sym F) ≅ Sym (g^* F)`. -/
lemma relativeSpecSymmetricAlgebraPullbackFst_eq_relativeSpecOverMap :
    relativeSpecSymmetricAlgebraPullbackFst g F =
      relativeSpecOverMap (pullbackSymmetricAlgebraIso g F).hom :=
  Over.OverMorphism.ext <| (relativeSpecSymmetricAlgebraPullbackFst_left g F).trans
    (relativeSpecOverMap_left g _).symm

/-- `𝕍(g^* F)` is the base change of `𝕍(F)`. -/
lemma isPullback_relativeSpecSymmetricAlgebraPullbackFst :
    IsPullback (relativeSpecSymmetricAlgebraPullbackFst g F).left
      ((symmetricAlgebra Y).obj ((QuasicoherentSheaf.pullback g).obj F)).obj.relativeSpecToBase
      ((symmetricAlgebra X).obj F).obj.relativeSpecToBase g := by
  rw [relativeSpecSymmetricAlgebraPullbackFst_eq_relativeSpecOverMap]
  exact isPullback_relativeSpecOverMap g _

/-- The points of `𝕍(g^* F)` over `T ⟶ Y` are the points of `𝕍(F)` over `T ⟶ Y ⟶ X`. -/
lemma bijective_map_comp_relativeSpecSymmetricAlgebraPullbackFst (T : Over Y) :
    Function.Bijective fun t : T ⟶ (MorphismProperty.Over.forget _ _ Y).obj ((relativeSpec Y).obj
        (op ((symmetricAlgebra Y).obj ((QuasicoherentSheaf.pullback g).obj F)))) ↦
      (Over.map g).map t ≫ relativeSpecSymmetricAlgebraPullbackFst g F := by
  rw [relativeSpecSymmetricAlgebraPullbackFst_eq_relativeSpecOverMap]
  exact bijective_map_comp_relativeSpecOverMap g _ T

/-- **The group structure commutes with base change.** The projection `𝕍(g^* F) ⟶ 𝕍(F)` is additive
on points. -/
theorem map_add_comp_relativeSpecSymmetricAlgebraPullbackFst {T : Over Y}
    (a b : T ⟶ (MorphismProperty.Over.forget _ _ Y).obj ((relativeSpec Y).obj
      (op ((symmetricAlgebra Y).obj ((QuasicoherentSheaf.pullback g).obj F))))) :
    (Over.map g).map (a + b) ≫ relativeSpecSymmetricAlgebraPullbackFst g F =
      (Over.map g).map a ≫ relativeSpecSymmetricAlgebraPullbackFst g F +
        (Over.map g).map b ≫ relativeSpecSymmetricAlgebraPullbackFst g F := by
  apply (relativeSpecSymmetricAlgebraHomEquiv F _).injective
  rw [relativeSpecSymmetricAlgebraHomEquiv_add,
    relativeSpecSymmetricAlgebraHomEquiv_map_comp_relativeSpecSymmetricAlgebraPullbackFst,
    relativeSpecSymmetricAlgebraHomEquiv_map_comp_relativeSpecSymmetricAlgebraPullbackFst,
    relativeSpecSymmetricAlgebraHomEquiv_map_comp_relativeSpecSymmetricAlgebraPullbackFst,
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
theorem map_smul_comp_relativeSpecSymmetricAlgebraPullbackFst {T : Over Y}
    (c : T ⟶ 𝔸(PUnit.{u + 1}; Y).asOver Y)
    (e : T ⟶ (MorphismProperty.Over.forget _ _ Y).obj ((relativeSpec Y).obj
      (op ((symmetricAlgebra Y).obj ((QuasicoherentSheaf.pullback g).obj F))))) :
    (Over.map g).map (c • e) ≫ relativeSpecSymmetricAlgebraPullbackFst g F =
      ((Over.map g).map c ≫ AffineSpace.asOverMap PUnit.{u + 1} g) •
        ((Over.map g).map e ≫ relativeSpecSymmetricAlgebraPullbackFst g F) := by
  have h : relativeSpecSymmetricAlgebraPullbackFst g F =
      (Over.map g).map ((MorphismProperty.Over.forget _ _ Y).map ((relativeSpec Y).map
        (toQuasicoherentAlgebra.map (pullbackGradedSymmetricAlgebraIso g F).hom).op)) ≫
        gradedRelativeSpecOverMap ((gradedSymmetricAlgebra X).obj F) g := by
    rw [relativeSpecSymmetricAlgebraPullbackFst_eq_relativeSpecOverMap,
      gradedRelativeSpecOverMap_def, ← relativeSpecOverMap_comp,
      pullbackToQuasicoherentAlgebraIso_hom_app_comp_map_pullbackGradedSymmetricAlgebraIso_hom]
  rw [h, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, IsModHom.map_smul]
  exact map_smul_comp_gradedRelativeSpecOverMap _ g c _

end

end TauCeti.AlgebraicGeometry
