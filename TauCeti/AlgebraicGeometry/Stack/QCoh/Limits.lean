/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Flat
public import TauCeti.AlgebraicGeometry.Stack.Algebraic
public import TauCeti.AlgebraicGeometry.Stack.QCoh.Cover

import TauCeti.AlgebraicGeometry.AlgebraicSpace.AtlasRelation
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Pullback
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Smooth
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pullback.Flat
import TauCeti.AlgebraicGeometry.Sites.Big.Sheafify
import TauCeti.AlgebraicGeometry.Stack.IsomGroupoid.Property
import TauCeti.AlgebraicGeometry.Stack.LocallyEssSurj
import TauCeti.CategoryTheory.Sites.Descent.Discrete.LocallyBijective
import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Cocone.Limits
import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Isom.KernelPair

/-!
# Finite limits of quasi-coherent modules on an algebraic stack

Let `X` be a stack in groupoids over schemes with a presentation `X ≃ [U/R]` by a groupoid `(U, R)`
in algebraic spaces whose source and target `s t : R ⟶ U` are flat, where `U` is a scheme. Then
quasi-coherent modules on `X` have finite limits, and these are computed on `U`: evaluation at the
object of `X(U)` given by `U ⟶ X` preserves them. In particular the kernel of a morphism has as
value on `U` the kernel of the value on `U`. This applies to every algebraic stack and every smooth
atlas, and to every morphism `x : U ⟶ X` from a scheme which is representable by algebraic spaces,
flat, and through which every object of `X` factors fppf locally.

Evaluation at an object `x` of `X(T)` for which `T ⟶ X` is not flat does not preserve kernels. On
the stack of `Spec ℤ` the kernel of multiplication by `2` on the structure sheaf is zero, but the
value of this morphism at `Spec 𝔽₂ ⟶ Spec ℤ` is zero.

Evaluation at `U ⟶ X` reflects isomorphisms for every presentation, flat or not.

## Implementation notes

A quasi-coherent module on `X` is a quasi-coherent module on `U` with descent data on `R`, and a
limit of descent data is the limit of the underlying modules if pullback along `s`, `t` and the
target of the second arrow on `R ×_U R` preserves it
(`TauCeti.CategoryTheory.GroupoidObject.Cocone.hasLimit_of_preservesLimit`). If `R` is an algebraic
space and not a scheme, limits of quasi-coherent modules on `R` are again computed on an étale
atlas `W ⟶ R`, whose groupoid consists of schemes. So the argument is used twice: for an algebraic
space, and then for a stack.

## Main declarations

In the namespace `TauCeti.AlgebraicGeometry.Stacks.QCoh`:

* `hasFiniteLimits_of_presentation` and `preservesFiniteLimits_evaluation_of_presentation`: finite
  limits for a presentation with flat source and target, and
  `reflectsIsomorphisms_evaluation_of_presentation`.
* `hasFiniteLimits_of_flat` and `preservesFiniteLimits_evaluation_of_flat`: finite limits for a flat
  covering `x : U ⟶ X` by a scheme, and `reflectsIsomorphisms_evaluation`.
* `hasFiniteLimits_of_isAlgebraicStack`, `preservesFiniteLimits_evaluation_of_smoothAtlas` and
  `reflectsIsomorphisms_evaluation_of_smoothAtlas`: the case of algebraic stacks.

## References

* [Stacks Project, Lemma 96.15.1](https://stacks.math.columbia.edu/tag/06WV)
* [Stacks Project, Lemma 78.12.6](https://stacks.math.columbia.edu/tag/06VZ)
-/

public section

open CategoryTheory Limits Opposite Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans
open TauCeti.CategoryTheory (GroupoidObject)
open TauCeti.CategoryTheory.GroupoidObject (toPseudofunctor)

universe u

namespace TauCeti.AlgebraicGeometry.Stacks.QCoh

open _root_.AlgebraicGeometry StackInGroupoids StackInGroupoids.Hom Spaces
open TauCeti.AlgebraicGeometry.Descent (qcohPseudofunctor)

section Presheaf

variable {P Q : SchemePresheaf.{u}}

/-- The value of a quasi-coherent module on a presheaf `P` at a morphism `w : W ⟶ P` from a
scheme, as a functor. -/
private noncomputable abbrev eval {W : Scheme.{u}} (w : yoneda.obj W ⟶ P) :
    (ofPresheaf.{u + 1} P ⟶ qcohPseudofunctor.{u}) ⥤ QuasicoherentSheaf W :=
  StrongTrans.sectionEvaluation.{u + 1} qcohPseudofunctor.{u} (a := .mk (op W)) (yonedaEquiv w)

/-- An étale atlas `w : W ⟶ P` on which finite limits of quasi-coherent modules are computed and
isomorphisms are detected. -/
private structure IsExactAtlas {W : Scheme.{u}} (w : yoneda.obj W ⟶ P) : Prop where
  etaleAtlas : EtaleAtlas w
  hasFiniteLimits : HasFiniteLimits (ofPresheaf.{u + 1} P ⟶ qcohPseudofunctor.{u})
  preservesFiniteLimits : PreservesFiniteLimits (eval w)
  reflectsIsomorphisms : (eval w).ReflectsIsomorphisms

/-- The section given by the isomorphism of a representation is the universal section. -/
private lemma yonedaEquiv_toIso_hom {U : Scheme.{u}} (hP : P.RepresentableBy U) :
    yonedaEquiv hP.toIso.hom = hP.homEquiv (𝟙 U) := by
  simp [yonedaEquiv_apply, Functor.RepresentableBy.toIso, Functor.representableByEquiv]

/-- A scheme which represents a presheaf is an exact atlas of it. -/
private lemma IsExactAtlas.of_representableBy {U : Scheme.{u}} (hP : P.RepresentableBy U) :
    IsExactAtlas hP.toIso.hom := by
  have h := StrongTrans.isEquivalence_sectionEvaluation.{u + 1} qcohPseudofunctor.{u} hP
  rw [← yonedaEquiv_toIso_hom] at h
  have : (eval hP.toIso.hom).IsEquivalence := h
  exact
    { etaleAtlas := .of_isIso _
      hasFiniteLimits := ⟨fun _ _ _ ↦
        Adjunction.hasLimitsOfShape_of_equivalence (eval hP.toIso.hom)⟩
      preservesFiniteLimits := inferInstance
      reflectsIsomorphisms := inferInstance }

/-- Pullback of quasi-coherent modules along a flat morphism to a scheme preserves finite limits, if
finite limits on the source are computed on an étale atlas. -/
private lemma IsExactAtlas.preservesFiniteLimits_precomp {W V : Scheme.{u}}
    {w : yoneda.obj W ⟶ P} (hw : IsExactAtlas w) (hQ : Q.RepresentableBy V) {α : P ⟶ Q}
    (hα : FlatSpace α) :
    PreservesFiniteLimits (precomp qcohPseudofunctor.{u} (ofPresheafMap.{u + 1} α)) := by
  let f : W ⟶ V := hQ.homEquiv.symm (α.app (op W) (yonedaEquiv w))
  have hf : α.app (op W) (yonedaEquiv w) = hQ.homEquiv f := (Equiv.apply_symm_apply _ _).symm
  have hwf : w ≫ α = yoneda.map f ≫ hQ.toIso.hom := by
    refine yonedaEquiv.injective ?_
    rw [yonedaEquiv_comp, hf, yonedaEquiv_comp, yonedaEquiv_yoneda_map]
    simp [Functor.RepresentableBy.toIso, Functor.representableByEquiv]
  have : Flat f := (FlatSpace.iff_of_etaleAtlas hw.etaleAtlas
    (EtaleAtlas.of_isIso hQ.toIso.hom).etale hwf).1 hα
  have := hw.hasFiniteLimits
  have := hw.preservesFiniteLimits
  have := hw.reflectsIsomorphisms
  have hV := (IsExactAtlas.of_representableBy hQ).preservesFiniteLimits
  have hfV : hQ.homEquiv f = Q.map f.op (yonedaEquiv hQ.toIso.hom) := by
    rw [yonedaEquiv_toIso_hom]
    exact hQ.homEquiv_eq f
  have : PreservesFiniteLimits (qcohPseudofunctor.{u}.map f.op.toLoc).toFunctor := by
    rw [Descent.qcohPseudofunctor_map_toFunctor]
    exact QuasicoherentSheaf.preservesFiniteLimits_pullback_of_flat f
  have h₁ : PreservesFiniteLimits (StrongTrans.sectionEvaluation.{u + 1} qcohPseudofunctor.{u}
      (a := .mk (op W)) (Q.map f.op (yonedaEquiv hQ.toIso.hom))) :=
    have : PreservesFiniteLimits (StrongTrans.sectionEvaluation.{u + 1} qcohPseudofunctor.{u}
        (a := .mk (op V)) (yonedaEquiv hQ.toIso.hom)) := hV
    have := comp_preservesFiniteLimits (StrongTrans.sectionEvaluation.{u + 1}
      qcohPseudofunctor.{u} (a := .mk (op V)) (yonedaEquiv hQ.toIso.hom))
        (qcohPseudofunctor.{u}.map f.op.toLoc).toFunctor
    preservesFiniteLimits_of_natIso (StrongTrans.evaluationMapIso qcohPseudofunctor.{u} f.op.toLoc
      ((ofPresheaf.objEquiv (op V)).symm (yonedaEquiv hQ.toIso.hom))).symm
  rw [← hfV, ← hf] at h₁
  -- Precomposition with `α` followed by evaluation at `w` is evaluation at `w ≫ α`.
  have : PreservesFiniteLimits
      (precomp qcohPseudofunctor.{u} (ofPresheafMap.{u + 1} α) ⋙ eval w) := h₁
  exact preservesFiniteLimits_of_reflects_of_preserves _ (eval w)

/-- The functor of values on `U` of quasi-coherent modules on a groupoid `𝒢` whose presheaf of
objects is represented by `U`. -/
private noncomputable abbrev coconeEval {𝒢 : GroupoidObject.{u} Scheme.{u}} {U : Scheme.{u}}
    (hX : 𝒢.X.RepresentableBy U) :
    GroupoidObject.Cocone.{u + 1} 𝒢 qcohPseudofunctor.{u} ⥤ QuasicoherentSheaf U :=
  GroupoidObject.Cocone.forget 𝒢 qcohPseudofunctor.{u} ⋙ eval hX.toIso.hom

private lemma reflectsIsomorphisms_coconeEval {𝒢 : GroupoidObject.{u} Scheme.{u}}
    {U : Scheme.{u}} (hX : 𝒢.X.RepresentableBy U) : (coconeEval hX).ReflectsIsomorphisms :=
  have := (IsExactAtlas.of_representableBy hX).reflectsIsomorphisms
  reflectsIsomorphisms_comp _ _

/-- Finite limits of quasi-coherent modules on a groupoid with flat source and target are computed
on the scheme of objects, if finite limits on the presheaves of arrows and of composable pairs of
arrows are computed on étale atlases. -/
private lemma exact_cocone {𝒢 : GroupoidObject.{u} Scheme.{u}} {U : Scheme.{u}}
    (hX : 𝒢.X.RepresentableBy U) {V Z : Scheme.{u}} {v : yoneda.obj V ⟶ 𝒢.R}
    (hv : IsExactAtlas v) {E : SchemePresheaf.{u}} {p q : E ⟶ 𝒢.R}
    (hpq : IsPullback p q 𝒢.t 𝒢.s) {z : yoneda.obj Z ⟶ E} (hz : IsExactAtlas z)
    (hs : FlatSpace 𝒢.s) (ht : FlatSpace 𝒢.t) :
    HasFiniteLimits (GroupoidObject.Cocone.{u + 1} 𝒢 qcohPseudofunctor.{u}) ∧
      PreservesFiniteLimits (coconeEval hX) := by
  have := hv.preservesFiniteLimits_precomp hX hs
  have := hv.preservesFiniteLimits_precomp hX ht
  have := hz.preservesFiniteLimits_precomp hX
    ((ht.of_isPullback hpq ⟨_, v, hv.etaleAtlas⟩).comp ht)
  have hU := IsExactAtlas.of_representableBy hX
  have := hU.hasFiniteLimits
  have := hU.preservesFiniteLimits
  have : PreservesFiniteLimits (GroupoidObject.Cocone.forget.{u + 1} 𝒢 qcohPseudofunctor.{u}) :=
    ⟨fun _ _ _ ↦ ⟨fun {D} ↦ GroupoidObject.Cocone.preservesLimit_forget D hpq⟩⟩
  exact ⟨⟨fun _ _ _ ↦ ⟨fun D ↦ GroupoidObject.Cocone.hasLimit_of_preservesLimit D hpq⟩⟩,
    comp_preservesFiniteLimits _ _⟩

end Presheaf

section Presentation

variable {𝒢 : GroupoidObject.{u} Scheme.{u}}
  [(toPseudofunctor.{u + 1} 𝒢).IsPrestack Scheme.fppfTopology] {X : StackInGroupoids.{u}}
  (p : Stack.quotient Scheme.fppfTopology 𝒢 ⟶ X.toSchPseudofunctor)
  [∀ T, (p.app T).toFunctor.IsEquivalence] {U : Scheme.{u}} (hX : 𝒢.X.RepresentableBy U)

/-- The value on `U` of the cocone of a quasi-coherent module on `X ≃ [U/R]` is its value at
`U ⟶ [U/R] ≃ X`. -/
private lemma quotientEquiv_functor_comp_coconeEval :
    (quotientEquiv p).functor ⋙ coconeEval hX =
      evaluation (((Stack.quotient.π Scheme.fppfTopology 𝒢 ≫ p).app (.mk (op U))).toFunctor.obj
        ((ofPresheaf.objEquiv.{u + 1} (op U)).symm (hX.homEquiv (𝟙 U)))) := by
  rw [← yonedaEquiv_toIso_hom, quotientEquiv_functor, Stack.quotient.π_def]
  rfl

/-- Isomorphisms of quasi-coherent modules on `X ≃ [U/R]` are detected on `U`. No flatness is
needed. -/
theorem reflectsIsomorphisms_evaluation_of_presentation :
    (evaluation (((Stack.quotient.π Scheme.fppfTopology 𝒢 ≫ p).app (.mk (op U))).toFunctor.obj
      ((ofPresheaf.objEquiv.{u + 1} (op U)).symm (hX.homEquiv (𝟙 U))))).ReflectsIsomorphisms := by
  have := reflectsIsomorphisms_coconeEval hX
  rw [← quotientEquiv_functor_comp_coconeEval]
  exact reflectsIsomorphisms_comp _ _

/-- Transfer of finite limits from a groupoid to a stack with a presentation by it. -/
private lemma exact_of_exact_cocone
    (h : HasFiniteLimits (GroupoidObject.Cocone.{u + 1} 𝒢 qcohPseudofunctor.{u}) ∧
      PreservesFiniteLimits (coconeEval hX)) :
    HasFiniteLimits (QCoh X) ∧ PreservesFiniteLimits
      (evaluation (((Stack.quotient.π Scheme.fppfTopology 𝒢 ≫ p).app (.mk (op U))).toFunctor.obj
        ((ofPresheaf.objEquiv.{u + 1} (op U)).symm (hX.homEquiv (𝟙 U))))) := by
  obtain ⟨_, _⟩ := h
  rw [← quotientEquiv_functor_comp_coconeEval]
  exact ⟨⟨fun _ _ _ ↦ Adjunction.hasLimitsOfShape_of_equivalence (quotientEquiv p).functor⟩,
    comp_preservesFiniteLimits _ _⟩

end Presentation

section Cover

variable {X : StackInGroupoids.{u}} {U : Scheme.{u}} (x : (ofScheme U).Hom X)
  [hx : StrongTrans.IsLocallyEssSurj (F := (ofScheme U).toSchPseudofunctor)
    (G := X.toSchPseudofunctor) x Scheme.fppfTopology]

/-- The morphism from the quotient of `U` by the groupoid of isomorphisms of `x`. -/
private noncomputable abbrev coverDesc :
    Stack.quotient Scheme.fppfTopology (isomGroupoid (U := Scheme.fppfTopology.yoneda.obj U) x) ⟶
      X.toSchPseudofunctor :=
  Stack.quotient.isomDesc (P := (Scheme.fppfTopology.yoneda.obj U).obj) Scheme.fppfTopology x

include hx in
private lemma isEquivalence_coverDesc_app (T : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    ((coverDesc x).app T).toFunctor.IsEquivalence :=
  -- The source of `x` is the stack of the presheaf represented by `U`, by definition of `ofScheme`.
  have : StrongTrans.IsLocallyEssSurj
      (F := ofPresheaf.{u + 1} (Scheme.fppfTopology.yoneda.obj U).obj) x Scheme.fppfTopology := hx
  Stack.quotient.isEquivalence_isomDesc_app (P := (Scheme.fppfTopology.yoneda.obj U).obj)
    Scheme.fppfTopology x T

/-- The object of `X(U)` given by the presentation `coverDesc x` is the one given by `x`. -/
private noncomputable def coverDescObjIso :
    ((Stack.quotient.π Scheme.fppfTopology
        (isomGroupoid (U := Scheme.fppfTopology.yoneda.obj U) x) ≫
          coverDesc x).app (.mk (op U))).toFunctor.obj ((ofPresheaf.objEquiv.{u + 1} (op U)).symm
            ((isomGroupoidRepresentableBy x).homEquiv (𝟙 U))) ≅
      (x.app (.mk (op U))).toFunctor.obj ((ofScheme.objEquiv U U).symm (𝟙 U)) :=
  have h : (ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj U) (op U)).symm
      ((isomGroupoidRepresentableBy x).homEquiv (𝟙 U)) = (ofScheme.objEquiv U U).symm (𝟙 U) := by
    rw [ofScheme.objEquiv_eq_ofPresheaf_objEquiv, isomGroupoidRepresentableBy_homEquiv]
    rfl
  eqToIso (congrArg ((Stack.quotient.π Scheme.fppfTopology
    (isomGroupoid (U := Scheme.fppfTopology.yoneda.obj U) x) ≫
      coverDesc x).app (.mk (op U))).toFunctor.obj h) ≪≫ coverObjIso x

/-- **Isomorphisms of quasi-coherent modules on a stack are detected on a covering**: if every
object of `X` factors fppf locally through a morphism `x : U ⟶ X` from a scheme, a morphism of
quasi-coherent modules on `X` is an isomorphism if its value at `x` is. No flatness is needed. -/
theorem reflectsIsomorphisms_evaluation :
    (evaluation ((x.app (.mk (op U))).toFunctor.obj
      ((ofScheme.objEquiv U U).symm (𝟙 U)))).ReflectsIsomorphisms :=
  have := isPrestack_toPseudofunctor_isomGroupoid_ofScheme x
  have := isEquivalence_coverDesc_app x
  have := reflectsIsomorphisms_evaluation_of_presentation (coverDesc x)
    (isomGroupoidRepresentableBy x)
  reflectsIsomorphisms_of_iso (evaluationCongr (coverDescObjIso x))

/-- Transfer of finite limits from the groupoid of a covering to the stack. -/
private lemma exact_cover_of_exact_cocone
    (h : HasFiniteLimits (GroupoidObject.Cocone.{u + 1}
        (isomGroupoid (U := Scheme.fppfTopology.yoneda.obj U) x) qcohPseudofunctor.{u}) ∧
      PreservesFiniteLimits (coconeEval (isomGroupoidRepresentableBy x))) :
    HasFiniteLimits (QCoh X) ∧ PreservesFiniteLimits
      (evaluation ((x.app (.mk (op U))).toFunctor.obj ((ofScheme.objEquiv U U).symm (𝟙 U)))) := by
  have := isPrestack_toPseudofunctor_isomGroupoid_ofScheme x
  have := isEquivalence_coverDesc_app x
  obtain ⟨h₁, h₂⟩ := exact_of_exact_cocone (coverDesc x) (isomGroupoidRepresentableBy x) h
  exact ⟨h₁, preservesFiniteLimits_of_natIso (evaluationCongr (coverDescObjIso x))⟩

end Cover

section AlgebraicSpace

/-- Finite limits of quasi-coherent modules on an algebraic space are computed on an étale
atlas. -/
private lemma exists_isExactAtlas {P : SchemePresheaf.{u}} (hP : IsAlgebraicSpace P) :
    ∃ (W : Scheme.{u}) (w : yoneda.obj W ⟶ P), IsExactAtlas w := by
  obtain ⟨W, w, hw⟩ := hP.exists_etaleAtlas
  refine ⟨W, w, ?_⟩
  let F : Sheaf Scheme.fppfTopology.{u} (Type u) := ⟨P, hP.isSheaf⟩
  -- The stacks of `W` and of `P` are the discrete pseudofunctors of these presheaves by definition.
  let x : (ofScheme W).Hom (ofSheaf F) := ofPresheafMap.{u + 1} w
  have hsq : IsPullback (isomGroupoid x).s (isomGroupoid x).t w w :=
    GroupoidObject.isom.isKernelPair_ofPresheafMap w
  have := hw.isLocallySurjective
  have hx : StrongTrans.IsLocallyEssSurj (F := (ofScheme W).toSchPseudofunctor)
      (G := (ofSheaf F).toSchPseudofunctor) x Scheme.fppfTopology :=
    isLocallyEssSurj_ofPresheafMap.{u + 1} Scheme.fppfTopology w
  have hW : ∃ (V : Scheme.{u}) (b : yoneda.obj V ⟶ yoneda.obj W), EtaleAtlas b :=
    ⟨W, 𝟙 _, .of_isIso _⟩
  have hwflat : FlatSpace w := by
    refine (FlatSpace.iff_presheaf ⟨W, w, hw⟩ hw.relativelyRepresentable).2
      ⟨hw.relativelyRepresentable, fun _ _ g fst snd sq ↦ ?_⟩
    have := hw.etale.property g fst snd sq
    infer_instance
  have hs : FlatSpace (isomGroupoid x).s := hwflat.of_isPullback hsq.flip hW
  have ht : FlatSpace (isomGroupoid x).t := hwflat.of_isPullback hsq hW
  have : (isomGroupoid x).X.IsRepresentable := (isomGroupoidRepresentableBy x).isRepresentable
  have hR : (isomGroupoid x).R.IsRepresentable :=
    hw.relativelyRepresentable.isRepresentable_of_isPullback hsq
  have hpq := IsPullback.of_hasPullback (isomGroupoid x).t (isomGroupoid x).s
  have hE : (Limits.pullback (isomGroupoid x).t (isomGroupoid x).s).IsRepresentable :=
    (Functor.relativelyRepresentable.of_isRepresentable _).isRepresentable_of_isPullback hpq
  obtain ⟨h₁, h₂⟩ := exact_cover_of_exact_cocone x (exact_cocone (isomGroupoidRepresentableBy x)
    (.of_representableBy (isomGroupoid x).R.representableBy) hpq
    (.of_representableBy (Limits.pullback (isomGroupoid x).t (isomGroupoid x).s).representableBy)
    hs ht)
  have h₃ := reflectsIsomorphisms_evaluation x
  have e : (ofScheme.objEquiv W W).symm (𝟙 W) =
      (ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj W) (op W)).symm (𝟙 W) := by
    rw [ofScheme.objEquiv_eq_ofPresheaf_objEquiv]
    rfl
  rw [e] at h₂ h₃
  -- The object of the stack of `P` given by `x` is the section of `P` given by `w`, by definition.
  exact ⟨hw, h₁, h₂, h₃⟩

/-- Finite limits of quasi-coherent modules on a groupoid in algebraic spaces with flat source and
target are computed on the scheme of objects. -/
private lemma exact_cocone_of_isAlgebraicSpace {𝒢 : GroupoidObject.{u} Scheme.{u}}
    {U : Scheme.{u}} (hX : 𝒢.X.RepresentableBy U) (hR : IsAlgebraicSpace 𝒢.R)
    (hs : FlatSpace 𝒢.s) (ht : FlatSpace 𝒢.t) :
    HasFiniteLimits (GroupoidObject.Cocone.{u + 1} 𝒢 qcohPseudofunctor.{u}) ∧
      PreservesFiniteLimits (coconeEval hX) := by
  have hU : IsAlgebraicSpace 𝒢.X := (IsAlgebraicSpace.yoneda_obj U).of_iso hX.toIso
  have hpq := IsPullback.of_hasPullback 𝒢.t 𝒢.s
  obtain ⟨_, _, hv⟩ := exists_isExactAtlas hR
  obtain ⟨_, _, hz⟩ := exists_isExactAtlas
    (isAlgebraicSpace_of_isPullback hpq hR hR hU.isSheaf hU.representableDiagonal)
  exact exact_cocone hX hv hpq hz hs ht

end AlgebraicSpace

section Flat

variable {X : StackInGroupoids.{u}} {U : Scheme.{u}} (x : (ofScheme U).Hom X)
  [hx : StrongTrans.IsLocallyEssSurj (F := (ofScheme U).toSchPseudofunctor)
    (G := X.toSchPseudofunctor) x Scheme.fppfTopology]

private lemma exact_of_flat (hflat : RepresentableProperty FlatSpace x) :
    HasFiniteLimits (QCoh X) ∧ PreservesFiniteLimits
      (evaluation ((x.app (.mk (op U))).toFunctor.obj ((ofScheme.objEquiv U U).symm (𝟙 U)))) :=
  exact_cover_of_exact_cocone x <| exact_cocone_of_isAlgebraicSpace (isomGroupoidRepresentableBy x)
    (isAlgebraicSpace_isomGroupoid_R (U := Scheme.fppfTopology.yoneda.obj U)
      hflat.isRepresentableBySpaces (IsAlgebraicSpace.yoneda_obj U))
    (prop_isomGroupoid_s hflat) (prop_isomGroupoid_t hflat)

/-- **Quasi-coherent modules on a stack with a flat covering have finite limits**: here
`x : U ⟶ X` is a morphism from a scheme which is representable by algebraic spaces and flat, and
every object of `X` factors through it fppf locally. -/
theorem hasFiniteLimits_of_flat (hflat : RepresentableProperty FlatSpace x) :
    HasFiniteLimits (QCoh X) :=
  (exact_of_flat x hflat).1

/-- **Finite limits of quasi-coherent modules on a stack are computed on a flat covering**
`x : U ⟶ X` by a scheme: evaluation at `x` preserves them. -/
theorem preservesFiniteLimits_evaluation_of_flat (hflat : RepresentableProperty FlatSpace x) :
    PreservesFiniteLimits
      (evaluation ((x.app (.mk (op U))).toFunctor.obj ((ofScheme.objEquiv U U).symm (𝟙 U)))) :=
  (exact_of_flat x hflat).2

end Flat

section Algebraic

variable {X : StackInGroupoids.{u}} {U : Scheme.{u}}
  {a : (ofScheme U).toSchPseudofunctor ⟶ X.toSchPseudofunctor}

private lemma flatSpace_of_smoothAtlas (ha : SmoothAtlas a) : RepresentableProperty FlatSpace a :=
  ha.smoothSpace.of_le fun _ _ _ h ↦ h.flatSpace

/-- Quasi-coherent modules on a stack with a smooth atlas have finite limits. -/
theorem hasFiniteLimits_of_smoothAtlas (ha : SmoothAtlas a) : HasFiniteLimits (QCoh X) :=
  have := ha.isLocallyEssSurj
  hasFiniteLimits_of_flat a (flatSpace_of_smoothAtlas ha)

/-- **Quasi-coherent modules on an algebraic stack have finite limits** (Stacks,
Lemma 96.15.1 (06WV)). -/
theorem hasFiniteLimits_of_isAlgebraicStack (hX : IsAlgebraicStack X) :
    HasFiniteLimits (QCoh X) :=
  have ⟨_, _, ha⟩ := hX.atlas
  hasFiniteLimits_of_smoothAtlas ha

/-- Finite limits of quasi-coherent modules on a stack are computed on a smooth atlas. -/
theorem preservesFiniteLimits_evaluation_of_smoothAtlas (ha : SmoothAtlas a) :
    PreservesFiniteLimits
      (evaluation ((a.app (.mk (op U))).toFunctor.obj ((ofScheme.objEquiv U U).symm (𝟙 U)))) :=
  have := ha.isLocallyEssSurj
  preservesFiniteLimits_evaluation_of_flat a (flatSpace_of_smoothAtlas ha)

/-- Isomorphisms of quasi-coherent modules on a stack are detected on a smooth atlas. -/
theorem reflectsIsomorphisms_evaluation_of_smoothAtlas (ha : SmoothAtlas a) :
    (evaluation ((a.app (.mk (op U))).toFunctor.obj
      ((ofScheme.objEquiv U U).symm (𝟙 U)))).ReflectsIsomorphisms :=
  have := ha.isLocallyEssSurj
  reflectsIsomorphisms_evaluation a

end Algebraic

section Presentation

variable {𝒢 : GroupoidObject.{u} Scheme.{u}}
  [(toPseudofunctor.{u + 1} 𝒢).IsPrestack Scheme.fppfTopology] {X : StackInGroupoids.{u}}
  (p : Stack.quotient Scheme.fppfTopology 𝒢 ⟶ X.toSchPseudofunctor)
  [∀ T, (p.app T).toFunctor.IsEquivalence] {U : Scheme.{u}} (hX : 𝒢.X.RepresentableBy U)

include hX in
/-- The presheaf of arrows is an algebraic space: it is a sheaf because `𝒢` defines a prestack, and
it has an étale atlas by the definition of flat morphisms. -/
private lemma isAlgebraicSpace_R (hs : FlatSpace 𝒢.s) : IsAlgebraicSpace 𝒢.R := by
  obtain ⟨_, _, _, _, _, ha, -⟩ := EtaleLocal.iff_exists_square.1 (flatSpace_def ▸ hs)
  have hU := ((IsAlgebraicSpace.yoneda_obj U).of_iso hX.toIso).isSheaf
  exact .of_etaleAtlas ((isSheaf_iff_isSheaf_of_type _ _).2 (GroupoidObject.isSheaf_R.{u + 1}
    (G := 𝒢) ((isSheaf_iff_isSheaf_of_type _ _).1 hU))) ha

include p hX in
/-- **Quasi-coherent modules on a stack with a flat presentation have finite limits**: here
`X ≃ [U/R]` for a groupoid `𝒢 = (U, R)` with `U` a scheme and with flat source and target. The
flatness includes that `R` has an étale atlas, so `R` is an algebraic space. -/
theorem hasFiniteLimits_of_presentation (hs : FlatSpace 𝒢.s) (ht : FlatSpace 𝒢.t) :
    HasFiniteLimits (QCoh X) :=
  (exact_of_exact_cocone p hX
    (exact_cocone_of_isAlgebraicSpace hX (isAlgebraicSpace_R hX hs) hs ht)).1

/-- **Finite limits of quasi-coherent modules on `X ≃ [U/R]` are computed on `U`** if the source and
target of the groupoid are flat: evaluation at the object of `X(U)` given by `U ⟶ [U/R] ≃ X`
preserves them. This functor is the one of
`TauCeti.AlgebraicGeometry.Stacks.QCoh.presentationEquiv_functor_comp_forget`. -/
theorem preservesFiniteLimits_evaluation_of_presentation (hs : FlatSpace 𝒢.s)
    (ht : FlatSpace 𝒢.t) :
    PreservesFiniteLimits
      (evaluation (((Stack.quotient.π Scheme.fppfTopology 𝒢 ≫ p).app (.mk (op U))).toFunctor.obj
        ((ofPresheaf.objEquiv.{u + 1} (op U)).symm (hX.homEquiv (𝟙 U))))) :=
  (exact_of_exact_cocone p hX
    (exact_cocone_of_isAlgebraicSpace hX (isAlgebraicSpace_R hX hs) hs ht)).2

end Presentation

end TauCeti.AlgebraicGeometry.Stacks.QCoh
