/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineSpace.Ring.BaseChange
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.Pullback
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

variable {X Y : Scheme.{u}}

section Scaling

variable (g : Y ⟶ X) (A : GradedQuasicoherentAlgebra X) {T : Scheme.{u}} (q : T ⟶ Y)

/-- On the summand `Aₙ`, the transpose along `g` of an algebra map out of `⨁ₙ g^* Aₙ` is the
transpose of its restriction to the summand `g^* Aₙ`. -/
private lemma ιTotal_comp_pullbackHomEquiv
    (φ : (toQuasicoherentAlgebra.obj ((GradedQuasicoherentAlgebra.pullback g).obj A)).obj ⟶
      q.pushforwardStructureAlgebra) (n : ℕ) :
    ιTotal A n ≫ (QuasicoherentAlgebra.pullbackHomEquiv g _ _
        (((pullbackToQuasicoherentAlgebraIso g).hom.app A).hom ≫ φ)).hom.hom =
      (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
        (eqToHom (pullback_obj_obj_X g A n).symm ≫
          ιTotal ((GradedQuasicoherentAlgebra.pullback g).obj A) n ≫ φ.hom.hom) := by
  let e := eqToHom (QuasicoherentAlgebra.pullback_obj_X g (toQuasicoherentAlgebra.obj A)).symm
  let p := ((pullbackToQuasicoherentAlgebraIso g).hom.app A).hom.hom.hom
  rw [QuasicoherentAlgebra.pullbackHomEquiv_apply_hom_hom]
  -- By naturality of the adjunction, the claim is about the restriction of `φ` to `g^* Aₙ`. The
  -- composites mix the `Y.Modules` and underlying sheaf category instances, which `simp` and `rw`
  -- do not identify, so the reassociations are applied as terms.
  refine (Adjunction.homEquiv_naturality_left _ _ _).symm.trans (congrArg _ ?_)
  calc (Scheme.Modules.pullback g).map (ιTotal A n) ≫ e ≫ p ≫ φ.hom.hom
    _ = ((Scheme.Modules.pullback g).map (ιTotal A n) ≫ e ≫ p) ≫ φ.hom.hom :=
      (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm
    _ = (eqToHom (pullback_obj_obj_X g A n).symm ≫
          ιTotal ((GradedQuasicoherentAlgebra.pullback g).obj A) n) ≫ φ.hom.hom :=
      congrArg (· ≫ φ.hom.hom)
        (pullback_map_ιTotal_pullbackToQuasicoherentAlgebraIso_hom_app g A n)
    _ = _ := Category.assoc _ _ _

/-- Transposing along `g` the scaling of an algebra map `⨁ₙ g^* Aₙ ⟶ q_* 𝒪_T` by a function `c` is
scaling the transposed algebra map `⨁ₙ Aₙ ⟶ (q ≫ g)_* 𝒪_T` by `c`. -/
lemma pullbackHomEquiv_comp_scaleHom
    (ψ : (toQuasicoherentAlgebra.obj ((GradedQuasicoherentAlgebra.pullback g).obj A)).obj ⟶
      q.pushforwardStructureAlgebra)
    (c : Γ(T, ⊤)) :
    QuasicoherentAlgebra.pullbackHomEquiv g _ _
        (((pullbackToQuasicoherentAlgebraIso g).hom.app A).hom ≫ scaleHom _ q ψ c) ≫
          (q.pushforwardStructureAlgebraCompIso g).hom =
      scaleHom A (q ≫ g) (QuasicoherentAlgebra.pullbackHomEquiv g _ _
        (((pullbackToQuasicoherentAlgebraIso g).hom.app A).hom ≫ ψ) ≫
          (q.pushforwardStructureAlgebraCompIso g).hom) c := by
  -- Restricted to the summand `Aₙ`, both sides are the transpose of `g^* Aₙ ⟶ q_* 𝒪_T` followed by
  -- multiplication by `c ^ n`: on the left by `ιTotal_scaleHom` over `Y` and naturality of the
  -- adjunction, on the right by `ιTotal_scaleHom` over `X`.
  refine CommMon.hom_ext _ _ (toQuasicoherentAlgebra_hom_ext fun n ↦ ?_)
  let adj := Scheme.Modules.pullbackPushforwardAdjunction g
  let σ := Scheme.Modules.globalSectionsSmul (𝟙_ T.Modules) (c ^ n)
  let e := eqToHom (pullback_obj_obj_X g A n).symm
  -- The types of the following morphisms fix the modules underlying the function algebras, so that
  -- `rw` can reassociate their composites.
  let N := (Scheme.Modules.pushforward g).obj q.pushforwardStructureAlgebra.X
  let M := (q ≫ g).pushforwardStructureAlgebra.X
  let σq : q.pushforwardStructureAlgebra.X ⟶ q.pushforwardStructureAlgebra.X :=
    (Scheme.Modules.pushforward q).map σ
  let σqg : M ⟶ M := (Scheme.Modules.pushforward (q ≫ g)).map σ
  let k : N ⟶ M := (Scheme.Modules.pushforwardComp q g).hom.app _
  let i : A.obj.X n ⟶ (toQuasicoherentAlgebra.obj A).obj.X := ιTotal A n
  -- the restriction of an algebra map `φ` to `g^* Aₙ`, and the transpose of `φ`
  let r (φ : (toQuasicoherentAlgebra.obj ((GradedQuasicoherentAlgebra.pullback g).obj A)).obj ⟶
      q.pushforwardStructureAlgebra) :
      ((GradedQuasicoherentAlgebra.pullback g).obj A).obj.X n ⟶ q.pushforwardStructureAlgebra.X :=
    ιTotal ((GradedQuasicoherentAlgebra.pullback g).obj A) n ≫ φ.hom.hom
  let w (φ : (toQuasicoherentAlgebra.obj ((GradedQuasicoherentAlgebra.pullback g).obj A)).obj ⟶
      q.pushforwardStructureAlgebra) : (toQuasicoherentAlgebra.obj A).obj.X ⟶ N :=
    (QuasicoherentAlgebra.pullbackHomEquiv g _ _
      (((pullbackToQuasicoherentAlgebraIso g).hom.app A).hom ≫ φ)).hom.hom
  have hk : (Scheme.Modules.pushforward g).map σq ≫ k = k ≫ σqg :=
    (Scheme.Modules.pushforwardComp q g).hom.naturality σ
  have hr : r (scaleHom _ q ψ c) = r ψ ≫ σq :=
    (ιTotal_scaleHom _ q ψ c n).trans (Category.assoc _ _ _).symm
  have hw φ : i ≫ w φ = adj.homEquiv _ _ (e ≫ r φ) := ιTotal_comp_pullbackHomEquiv g A q φ n
  have transpose : i ≫ w (scaleHom _ q ψ c) =
      (i ≫ w ψ) ≫ (Scheme.Modules.pushforward g).map σq := by
    rw [hw, hw, hr, ← adj.homEquiv_naturality_right, Category.assoc]
  refine Eq.trans ?_ (ιTotal_scaleHom A (q ≫ g) _ c n).symm
  rw [CommMon.comp_hom, CommMon.comp_hom, Scheme.Hom.pushforwardStructureAlgebraCompIso_hom_hom_hom]
  change i ≫ w (scaleHom _ q ψ c) ≫ k = i ≫ (w ψ ≫ k) ≫ σqg
  rw [reassoc_of% transpose, hk, Category.assoc]

end Scaling

variable (A : GradedQuasicoherentAlgebra X) (g : Y ⟶ X)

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
