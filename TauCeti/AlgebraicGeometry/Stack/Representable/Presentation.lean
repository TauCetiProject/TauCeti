/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.Representable.SchemeProperty
public import TauCeti.AlgebraicGeometry.Stack.TwoFiberProduct
public import TauCeti.AlgebraicGeometry.Stack.Yoneda
public import TauCeti.CategoryTheory.Bicategory.Functor.ModuliFunctor
import TauCeti.CategoryTheory.Sites.Descent.Discrete.Moduli

/-!
# 2-fibre products of sheaves over a stack are sheaves

A stack in groupoids over schemes whose fibres are thin, with `u`-small sets of isomorphism
classes, is the stack in setoids of an fppf sheaf, the sheaf of isomorphism classes of its objects
(`StackInGroupoids.exists_ofSheaf_of_isThin`). In particular, for morphisms `y : H ⟶ Y` and
`f : G ⟶ Y` from fppf sheaves to a stack in groupoids `Y`, the 2-fibre product `H ×_Y G` is the
stack in setoids of an fppf sheaf (`StackInGroupoids.exists_ofSheaf_twoFiberProduct`): an object
over `T` is a triple of a section of `H`, a section of `G` and an isomorphism of their images in
`Y`, and it has no automorphisms.

So the question whether `f` is representable by algebraic spaces is a question about a sheaf `F`
over `h_T`, for each `y : h_T ⟶ Y`. This file also describes the change of `F` along a morphism of
schemes `g : T' ⟶ T`: the pullback `h_{T'} ×_{h_T} F` presents the 2-fibre product of `g ≫ y`
with `f` (`StackInGroupoids.exists_presentation_pullback`). This is used to descend properties of
`f`.

## Main results

In the namespace `TauCeti.AlgebraicGeometry.StackInGroupoids`:

* `exists_ofSheaf_of_isThin`: a stack in groupoids with thin fibres and small sets of isomorphism
  classes is the stack in setoids of an fppf sheaf.
* `exists_ofSheaf_twoFiberProduct`: a 2-fibre product of fppf sheaves over a stack in groupoids is
  the stack in setoids of an fppf sheaf.
* `exists_presentation_pullback`: the base change of such a presentation along a morphism of
  schemes.
-/

public section

open CategoryTheory Bicategory Limits Opposite
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry TauCeti.Stack

universe u

/-- Replacing the first leg of a 2-fibre product by an isomorphic morphism gives an equivalent
2-fibre product, compatibly with the first projections. -/
lemma exists_isEquivalence_twoFiberProduct_of_iso {P Q R : SchPseudofunctor.{u}} {z z' : P ⟶ R}
    (e : z ≅ z') (f : Q ⟶ R) :
    ∃ ψ : twoFiberProduct.{u + 1, u} z f ⟶ twoFiberProduct.{u + 1, u} z' f,
      (∀ S, (ψ.app S).toFunctor.IsEquivalence) ∧
        Nonempty (ψ ≫ twoFiberProduct.fst.{u + 1, u} z' f ≅
          twoFiberProduct.fst.{u + 1, u} z f) := by
  have (S : LocallyDiscrete Scheme.{u}ᵒᵖ) : ((𝟙 P : P ⟶ P).app S).toFunctor.IsEquivalence := by
    rw [Pseudofunctor.StrongTrans.categoryStruct_id_app, Cat.Hom.id_toFunctor]
    infer_instance
  let m := twoFiberProduct.mapRight.{u + 1, u} f (𝟙 P) (e ≪≫ (λ_ z').symm)
  refine ⟨twoFiberProduct.swap.{u + 1, u} z f ≫ m ≫ twoFiberProduct.swap.{u + 1, u} f z',
    fun S ↦ inferInstance, ⟨?_⟩⟩
  exact α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _ ≪≫
    whiskerLeftIso m (twoFiberProduct.swapCompFst.{u + 1, u} f z') ≪≫
      twoFiberProduct.mapRightCompSnd.{u + 1, u} f (𝟙 P) (e ≪≫ (λ_ z').symm) ≪≫ ρ_ _) ≪≫
        twoFiberProduct.swapCompSnd.{u + 1, u} z f

namespace StackInGroupoids

/-- **Stacks in setoids are sheaves.** A stack in groupoids over schemes whose fibres are thin, and
have `u`-small sets of isomorphism classes, is equivalent to the stack in setoids of an fppf
sheaf. -/
theorem exists_ofSheaf_of_isThin (X : StackInGroupoids.{u})
    [∀ a, Quiver.IsThin (X.toSchPseudofunctor.obj a)]
    [FunctorToTypes.Small.{u} X.toSchPseudofunctor.moduliFunctor] :
    ∃ (F : Sheaf Scheme.fppfTopology.{u} (Type u))
      (φ : (ofSheaf F).toSchPseudofunctor ⟶ X.toSchPseudofunctor),
      ∀ S, (φ.app S).toFunctor.IsEquivalence := by
  let ψ := Pseudofunctor.toModuliPresheaf.{u + 1} X.toSchPseudofunctor
  have hF := (Pseudofunctor.isStack_ofPresheaf_iff.{u + 1} _ Scheme.fppfTopology).1
    ((Pseudofunctor.isStack_iff_of_isEquivalence ψ fun _ ↦ inferInstance).1 X.isStack)
  let E := ψ.equivalenceOfIsEquivalence
  exact ⟨⟨_, (isSheaf_iff_isSheaf_of_type _ _).2 hF⟩, E.inv, fun S ↦ E.isEquivalence_inv_app S⟩

variable {Y : StackInGroupoids.{u}} {G H : Sheaf Scheme.fppfTopology.{u} (Type u)}

/-- The isomorphism classes of the objects over `T` of a 2-fibre product of fppf sheaves over a
stack in groupoids form a `u`-small set. -/
private lemma small_moduliFunctor_twoFiberProduct (y : Hom (ofSheaf H) Y) (f : Hom (ofSheaf G) Y)
    (T : Scheme.{u}ᵒᵖ) :
    Small.{u} ((twoFiberProduct y f).toSchPseudofunctor.moduliFunctor.obj T) := by
  let A (h : H.obj.obj T) := (y.app (.mk T)).toFunctor.obj ((ofSheaf.objEquiv H T.unop).symm h)
  let B (g : G.obj.obj T) := (f.app (.mk T)).toFunctor.obj ((ofSheaf.objEquiv G T.unop).symm g)
  refine small_of_surjective (f := fun p : Σ (h : H.obj.obj T) (g : G.obj.obj T), A h ≅ B g ↦
    (twoFiberProduct y f).toSchPseudofunctor.moduliClass (U := T)
      ⟨(ofSheaf.objEquiv H T.unop).symm p.1, (ofSheaf.objEquiv G T.unop).symm p.2.1, p.2.2⟩)
    fun c ↦ ?_
  obtain ⟨⟨h, g, e⟩, rfl⟩ :=
    (twoFiberProduct y f).toSchPseudofunctor.moduliClass_surjective T c
  obtain ⟨h, rfl⟩ := (ofSheaf.objEquiv H T.unop).symm.surjective h
  obtain ⟨g, rfl⟩ := (ofSheaf.objEquiv G T.unop).symm.surjective g
  exact ⟨⟨h, g, e⟩, rfl⟩

/-- **2-fibre products of sheaves over a stack are sheaves.** For morphisms `y : H ⟶ Y` and
`f : G ⟶ Y` from fppf sheaves to a stack in groupoids, the 2-fibre product `H ×_Y G` is equivalent
to the stack in setoids of an fppf sheaf `F`, and its first projection is induced by a morphism of
sheaves `F ⟶ H`. -/
theorem exists_ofSheaf_twoFiberProduct (y : Hom (ofSheaf H) Y) (f : Hom (ofSheaf G) Y) :
    ∃ (F : Sheaf Scheme.fppfTopology.{u} (Type u))
      (φ : (ofSheaf F).toSchPseudofunctor ⟶ Stack.twoFiberProduct.{u + 1, u} y f) (α : F ⟶ H),
      (∀ S, (φ.app S).toFunctor.IsEquivalence) ∧
        φ ≫ Stack.twoFiberProduct.fst.{u + 1, u} y f = ofSheafMap α := by
  have (a : LocallyDiscrete Scheme.{u}ᵒᵖ) :
      Quiver.IsThin ((twoFiberProduct y f).toSchPseudofunctor.obj a) := fun x x' ↦
    ⟨fun _ _ ↦ CategoricalPullback.hom_ext
      (Subsingleton.elim
        (α := ((show (ofSheaf H).toSchPseudofunctor.obj a from x.fst) ⟶ x'.fst)) _ _)
      (Subsingleton.elim
        (α := ((show (ofSheaf G).toSchPseudofunctor.obj a from x.snd) ⟶ x'.snd)) _ _)⟩
  have : FunctorToTypes.Small.{u} (twoFiberProduct y f).toSchPseudofunctor.moduliFunctor :=
    small_moduliFunctor_twoFiberProduct y f
  obtain ⟨F, φ, hφ⟩ := exists_ofSheaf_of_isThin (twoFiberProduct y f)
  obtain ⟨α, hα⟩ := exists_ofSheafMap_eq (φ ≫ Stack.twoFiberProduct.fst.{u + 1, u} y f)
  exact ⟨F, φ, α, hφ, hα⟩

/-- **Change of base of a presentation.** Let the sheaf `F` present the 2-fibre product `T ×_Y X` of
`y : h_T ⟶ Y` and `f : X ⟶ Y`, with projection `α : F ⟶ h_T`. For a morphism of schemes `g : T' ⟶ T`
and `z : h_{T'} ⟶ Y` isomorphic to the composite of `g` and `y`, the sheaf `h_{T'} ×_{h_T} F`, with
its projection to `h_{T'}`, presents `T' ×_Y X`. -/
theorem exists_presentation_pullback {X Y : SchPseudofunctor.{u}} {f : X ⟶ Y} {T T' : Scheme.{u}}
    {y : (ofScheme T).toSchPseudofunctor ⟶ Y} {F : Sheaf Scheme.fppfTopology.{u} (Type u)}
    (φ : (ofSheaf F).toSchPseudofunctor ⟶ Stack.twoFiberProduct.{u + 1, u} y f)
    (hφ : ∀ S, (φ.app S).toFunctor.IsEquivalence) {α : F ⟶ Scheme.fppfTopology.yoneda.obj T}
    (hα : φ ≫ Stack.twoFiberProduct.fst.{u + 1, u} y f = ofSheafMap α) (g : T' ⟶ T)
    {z : (ofScheme T').toSchPseudofunctor ⟶ Y}
    (e : (ofSheafMap (Scheme.fppfTopology.yoneda.map g) : (ofScheme T').toSchPseudofunctor ⟶
      (ofScheme T).toSchPseudofunctor) ≫ y ≅ z) :
    ∃ φ' : (ofSheaf (pullback (Scheme.fppfTopology.yoneda.map g) α)).toSchPseudofunctor ⟶
        Stack.twoFiberProduct.{u + 1, u} z f,
      (∀ S, (φ'.app S).toFunctor.IsEquivalence) ∧
        φ' ≫ Stack.twoFiberProduct.fst.{u + 1, u} z f = ofSheafMap (pullback.fst _ _) := by
  let γ : (ofScheme T').toSchPseudofunctor ⟶ (ofScheme T).toSchPseudofunctor :=
    ofSheafMap (Scheme.fppfTopology.yoneda.map g)
  -- The pullback of sheaves presents the 2-fibre product of `γ` and `ofSheafMap α`, which is that
  -- of `γ` and the first projection of `T ×_Y X`, that is, of `γ ≫ y` and `f`.
  have hp := IsPullback.of_hasPullback (Scheme.fppfTopology.yoneda.map g) α
  let l := Stack.twoFiberProduct.lift.{u + 1, u} γ (ofSheafMap α) _ _ (ofSheafMapCompIsoOfEq hp.w)
  have hl (S : LocallyDiscrete Scheme.{u}ᵒᵖ) : (l.app S).toFunctor.IsEquivalence :=
    (isPullback_iff_isEquivalence_lift_ofSheafMap_app _).1 hp S.as.unop
  let m := Stack.twoFiberProduct.mapRight.{u + 1, u} γ φ (eqToIso hα.symm)
  have (S : LocallyDiscrete Scheme.{u}ᵒᵖ) : (m.app S).toFunctor.IsEquivalence :=
    Stack.twoFiberProduct.isEquivalence_mapRight_app γ φ (eqToIso hα.symm) S
  let r := Stack.twoFiberProduct.pullbackRightPullbackFst.{u + 1, u} y f γ
  have (S : LocallyDiscrete Scheme.{u}ᵒᵖ) : (r.app S).toFunctor.IsEquivalence :=
    Stack.twoFiberProduct.isEquivalence_pullbackRightPullbackFst_app y f γ S
  obtain ⟨ψ, hψ, ⟨eψ⟩⟩ := exists_isEquivalence_twoFiberProduct_of_iso e f
  refine ⟨l ≫ m ≫ r ≫ ψ, fun _ ↦ inferInstance,
    Pseudofunctor.StrongTrans.eq_of_iso_of_isDiscrete ?_⟩
  exact α_ _ _ _ ≪≫ whiskerLeftIso l (α_ _ _ _ ≪≫ whiskerLeftIso m (α_ _ _ _ ≪≫
    whiskerLeftIso r eψ ≪≫ Stack.twoFiberProduct.liftCompFst.{u + 1, u} _ _ _ _ _) ≪≫
      Stack.twoFiberProduct.mapRightCompFst.{u + 1, u} γ φ (eqToIso hα.symm)) ≪≫
        Stack.twoFiberProduct.liftCompFst.{u + 1, u} _ _ _ _ _

end StackInGroupoids

end TauCeti.AlgebraicGeometry
