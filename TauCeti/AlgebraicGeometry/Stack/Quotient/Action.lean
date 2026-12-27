/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Over
public import TauCeti.AlgebraicGeometry.Stack.ActionQuotient
public import TauCeti.AlgebraicGeometry.Stack.Quotient
public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Quotient.Action
public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Quotient.SigmaOver
public import TauCeti.CategoryTheory.Sites.GroupoidObject.SigmaOver
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.GrpObj
public import TauCeti.CategoryTheory.Sites.Over.Sigma.Representable
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import TauCeti.AlgebraicGeometry.Stack.Algebraic.OfSmoothAtlas
import TauCeti.AlgebraicGeometry.Stack.Representable.Equivalence
import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Quotient.Equivalence

/-!
# Quotient stacks of group scheme actions

Let `G` be a group scheme over `S` acting on a scheme `X` over `S`. This file defines the quotient
stack `[X/G]` as a stack in groupoids on the big fppf site of all schemes
(`TauCeti.AlgebraicGeometry.StackInGroupoids.actionQuotient`), and proves that it is an algebraic
stack if `G` is smooth and affine over `S`
(`TauCeti.AlgebraicGeometry.IsAlgebraicStack.actionQuotient`), with the smooth atlas `X ⟶ [X/G]`
(`TauCeti.AlgebraicGeometry.StackInGroupoids.actionQuotient.smoothAtlas_π`). For `X = S` this is the
quotient stack `[S/G]` of the trivial action. It is the quotient-stack model of the classifying
stack `BG`; its equivalence with `TauCeti.GroupScheme.classifyingStack`, the stack of `G`-torsors,
is not proved here.

The stack `[X/G]` is the quotient stack of the action groupoid `G ×_S X ⇉ X`. The points of this
groupoid scheme with values in schemes over `S` form the action groupoid of sheaves on the big fppf
site of `S`; its points with values in all schemes are obtained from it by
`TauCeti.CategoryTheory.GroupoidObject.sigmaOver`. An object of `[X/G]` over a scheme `T` is thus
fppf locally on `T` a morphism `T ⟶ X`, and the isomorphisms between two morphisms `x y : T ⟶ X`
over the same morphism `T ⟶ S` are the points `g : T ⟶ G` over `S` with `g • x = y`.

The construction applies to a sheaf of sets on the big site of `S` with an action of a sheaf of
groups (`TauCeti.AlgebraicGeometry.StackInGroupoids.sheafActionQuotient`). The quotient is algebraic
for a smooth affine group scheme acting on an algebraic space over `S`
(`TauCeti.AlgebraicGeometry.IsAlgebraicStack.sheafActionQuotient`).

The quotient stack `CategoryTheory.Over.actionQuotient G X`, the case of the big fppf site of `S` of
`CategoryTheory.ModObj.actionQuotient`, is a stack on schemes over `S`. The stack `[X/G]` of this
file is equivalent to its extension `CategoryTheory.Pseudofunctor.sigmaOver` to all schemes
(`TauCeti.AlgebraicGeometry.StackInGroupoids.actionQuotient.equivalenceSigmaOver`).

## Main declarations

In the namespace `TauCeti.AlgebraicGeometry.StackInGroupoids`:

* `sheafActionQuotient`: the quotient stack of an action of a sheaf of groups on a sheaf of sets on
  the big fppf site of `S`, as a stack over all schemes, with the projection
  `sheafActionQuotient.π`.
* `sheafActionQuotient.representableProperty_presheaf_π`, `sheafActionQuotient.smoothAtlas_comp_π`:
  the properties of this projection for an action of an affine group scheme, and the smooth atlases
  given by étale atlases if the group scheme is smooth and affine.
* `actionQuotient`: the quotient stack `[X/G]` of an action of a group scheme.
* `actionQuotient.equivalenceSigmaOver`: `[X/G]` is equivalent to the extension to all schemes of
  the quotient stack `CategoryTheory.Over.actionQuotient G X` on schemes over `S`, compatibly with
  the projections (`actionQuotient.πCompToSigmaOverIso`).
* `actionQuotient.π`: the projection `X ⟶ [X/G]`.
* `actionQuotient.representableProperty_presheaf_π`: if `G` is affine over `S` with a further
  property which satisfies fppf descent, so is `X ⟶ [X/G]`.
* `actionQuotient.smoothAtlas_π`: `X ⟶ [X/G]` is a smooth atlas if `G` is smooth and affine.
* `actionQuotient.isEquivalence_π_app`: `X ⟶ [X/G]` is an equivalence if `G` is trivial.

In the namespace `TauCeti.AlgebraicGeometry`:

* `presheaf_sigmaOver_actionGroupoid_s`: the source map of the action groupoid has the properties
  of `G ⟶ S`.
* `IsAlgebraicStack.sheafActionQuotient`, `IsAlgebraicStack.actionQuotient`: the quotient stacks by
  smooth affine group schemes are algebraic.

## References

* [Stacks Project, Definition 78.20.1](https://stacks.math.columbia.edu/tag/044Q)
* [Stacks Project, Theorem 94.17.3](https://stacks.math.columbia.edu/tag/04TK)
-/

public section

open CategoryTheory Bicategory Limits Opposite MonoidalCategory
open scoped Pseudofunctor.StrongTrans MonObj
open TauCeti.CategoryTheory (GroupoidObject)
open TauCeti.CategoryTheory.GroupoidObject (toPseudofunctor)

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

variable {S : Scheme.{u}}

namespace StackInGroupoids

section Sheaf

variable {𝒢 : Sheaf (Scheme.fppfTopology.over S) GrpCat.{u}} (𝒳 : Sheaf.MulActionSheaf 𝒢)

/-- The presheaf of objects of the action groupoid, on all schemes, is an fppf sheaf. -/
lemma isSheaf_sigmaOver_actionGroupoid_X :
    Presheaf.IsSheaf Scheme.fppfTopology 𝒳.actionGroupoid.sigmaOver.X :=
  (isSheaf_iff_isSheaf_of_type _ _).2 (GroupoidObject.isSheaf_sigmaOver_X
    (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)
      ((isSheaf_iff_isSheaf_of_type _ _).1 𝒳.sheaf.property))

/-- The presheaf of arrows of the action groupoid, on all schemes, is an fppf sheaf. -/
lemma isSheaf_sigmaOver_actionGroupoid_R :
    Presheaf.IsSheaf Scheme.fppfTopology 𝒳.actionGroupoid.sigmaOver.R :=
  (isSheaf_iff_isSheaf_of_type _ _).2 (GroupoidObject.isSheaf_sigmaOver_R
    (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)
      (Sheaf.MulActionSheaf.actionGroupoid.isSheaf_R 𝒳))

/-- The pseudofunctor of the action groupoid, on all schemes, is a prestack. -/
instance isPrestack_sigmaOver_actionGroupoid :
    (toPseudofunctor.{u + 1} 𝒳.actionGroupoid.sigmaOver).IsPrestack Scheme.fppfTopology :=
  GroupoidObject.isPrestack_toPseudofunctor
    ((isSheaf_iff_isSheaf_of_type _ _).1 (isSheaf_sigmaOver_actionGroupoid_R 𝒳))

/-- The quotient stack of an action of a sheaf of groups `𝒢` on a sheaf of sets `𝒳`, both on the big
fppf site of a scheme `S`, as a stack in groupoids on the big fppf site of all schemes: the quotient
stack of the action groupoid, extended to all schemes. -/
@[expose]
noncomputable def sheafActionQuotient : StackInGroupoids.{u} :=
  quotient 𝒳.actionGroupoid.sigmaOver

/-- The definition of `sheafActionQuotient`. -/
lemma sheafActionQuotient_def : sheafActionQuotient 𝒳 = quotient 𝒳.actionGroupoid.sigmaOver :=
  rfl

end Sheaf

section Scheme

variable (G : Grp (Over S)) (X : Over S) [ModObj G.X X]

/-- **The quotient stack** `[X/G]` of an action of a group scheme `G` over `S` on a scheme `X` over
`S`, as a stack in groupoids on the big fppf site of all schemes: the quotient stack of the action
groupoid `G ×_S X ⇉ X` (Stacks, Definition 78.20.1 (044Q)). -/
@[expose]
noncomputable def actionQuotient : StackInGroupoids.{u} :=
  sheafActionQuotient ((Scheme.fppfTopology.over S).uliftYonedaMulActionSheaf.{u} G X)

/-- The definition of `actionQuotient`. -/
lemma actionQuotient_def : actionQuotient G X =
    sheafActionQuotient ((Scheme.fppfTopology.over S).uliftYonedaMulActionSheaf.{u} G X) :=
  rfl

end Scheme

end StackInGroupoids

/-- If `G` is a group scheme over `S` whose structure morphism has a property `Q` which is stable
under base change, then the source map `(g, x) ↦ x` of the action groupoid of any sheaf with an
action of the points of `G` is representable by morphisms of schemes with `Q`. -/
theorem presheaf_sigmaOver_actionGroupoid_s {Q : MorphismProperty Scheme.{u}}
    [Q.IsStableUnderBaseChange] {G : Grp (Over S)} (hG : Q G.X.hom)
    (𝒳 : Sheaf.MulActionSheaf ((Scheme.fppfTopology.over S).uliftYonedaGrp.{u}.obj G)) :
    Q.presheaf 𝒳.actionGroupoid.sigmaOver.s := by
  -- The arrows are the product of the points of `G` and `𝒳`, so their total presheaf is the fibre
  -- product over `S`. The presheaf `T ↦ (T ⟶ S)` is terminal on schemes over `S`.
  let 𝒢 : (Over S)ᵒᵖ ⥤ Type u :=
    ((Scheme.fppfTopology.over S).uliftYonedaGrp.{u}.obj G).obj ⋙ forget GrpCat
  let e : 𝒢.RepresentableBy G.X := GrothendieckTopology.uliftYonedaGrpObjRepresentableBy G
  let t : IsTerminal (yoneda.obj (Over.mk (𝟙 S))) := Over.mkIdTerminal.isTerminalObj yoneda _
  let p : 𝒳.actionGroupoid.R ⟶ 𝒢 := { app T := ↾fun a ↦ a.1 }
  have hsq : IsPullback p 𝒳.actionGroupoid.s (t.from _) (t.from _) :=
    .of_forall_isPullback_app fun T ↦ (Types.isPullback_iff _ _ _ _).2
      ⟨NatTrans.congr_app (t.hom_ext (p ≫ t.from _) (𝒳.actionGroupoid.s ≫ t.from _)) T,
        fun _ _ h ↦ Prod.ext h.1 h.2, fun a b _ ↦ ⟨(a, b), rfl, rfl⟩⟩
  -- The structure morphism of `G` is the only morphism over `S` from `G` to `S`.
  have h (f : G.X ⟶ Over.mk (𝟙 S)) : Q f.left := by
    rwa [show f.left = G.X.hom from (Category.comp_id _).symm.trans (Over.w f)]
  have hG' : Q.presheaf (Over.sigmaPresheafMap (t.from 𝒢) ≫
      (Over.sigmaPresheafIsoYoneda (Functor.representableByEquiv.symm (.refl _))).hom) := by
    rw [Over.sigmaPresheafMap_comp_sigmaPresheafIsoYoneda_hom e]
    exact (Q.presheaf.cancel_left_of_respectsIso _ _).2 (MorphismProperty.relative_map (h _))
  exact (MorphismProperty.relative_isStableUnderBaseChange _).of_isPullback
    (Over.isPullback_sigmaPresheafMap hsq) ((Q.presheaf.cancel_right_of_respectsIso _ _).1 hG')

namespace StackInGroupoids.sheafActionQuotient

section Sheaf

variable {𝒢 : Sheaf (Scheme.fppfTopology.over S) GrpCat.{u}} (𝒳 : Sheaf.MulActionSheaf 𝒢)

/-- The projection `𝒳 ⟶ [𝒳/𝒢]` to the quotient stack of an action of a sheaf of groups, from the
total sheaf of `𝒳` on all schemes, whose sections over `T` are the pairs of a morphism `T ⟶ S` and
a section of `𝒳` over it. -/
noncomputable def π : Hom (ofSheaf ⟨_, isSheaf_sigmaOver_actionGroupoid_X 𝒳⟩)
    (sheafActionQuotient 𝒳) :=
  quotient.π _ (isSheaf_sigmaOver_actionGroupoid_X 𝒳)

/-- The projection `𝒳 ⟶ [𝒳/𝒢]` is that of the quotient of the action groupoid. -/
lemma π_def : π 𝒳 = quotient.π _ (isSheaf_sigmaOver_actionGroupoid_X 𝒳) :=
  (rfl)

/-- Every object of `[𝒳/𝒢]` over a scheme `T` comes fppf locally on `T` from a section of `𝒳`. -/
instance isLocallyEssSurj_π : (π 𝒳).IsLocallyEssSurj Scheme.fppfTopology :=
  quotient.isLocallyEssSurj_π _ (isSheaf_sigmaOver_actionGroupoid_X 𝒳)

end Sheaf

variable {G : Grp (Over S)}
  (𝒳 : Sheaf.MulActionSheaf ((Scheme.fppfTopology.over S).uliftYonedaGrp.{u}.obj G))

/-- **Properties of `𝒳 ⟶ [𝒳/G]`.** Let `Q` be a property of affine morphisms of schemes which is
stable under base change, local on the target and satisfies fppf descent. If `G ⟶ S` has `Q`, then
the projection `𝒳 ⟶ [𝒳/G]` is representable by morphisms of schemes with `Q`. -/
theorem representableProperty_presheaf_π {Q : MorphismProperty Scheme.{u}}
    [Q.IsStableUnderBaseChange] [IsZariskiLocalAtTarget Q]
    [Q.DescendsAlong (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)] (hQ : Q ≤ @IsAffineHom)
    (hG : Q G.X.hom) : RepresentableProperty Q.presheaf (π 𝒳) :=
  quotient.representableProperty_presheaf_π (isSheaf_sigmaOver_actionGroupoid_X 𝒳) hQ
    (isSheaf_sigmaOver_actionGroupoid_R 𝒳) (presheaf_sigmaOver_actionGroupoid_s hG 𝒳)

/-- **Smooth atlases of quotient stacks by group schemes.** If `G` is smooth and affine over `S`,
the composite of an étale atlas `U ⟶ 𝒳` with the projection `𝒳 ⟶ [𝒳/G]` is a smooth atlas. -/
theorem smoothAtlas_comp_π [Smooth G.X.hom] [IsAffineHom G.X.hom] {U : Scheme.{u}}
    {a : yoneda.obj U ⟶ 𝒳.actionGroupoid.sigmaOver.X} (ha : Spaces.EtaleAtlas a) :
    SmoothAtlas ((ofSheafMap (F := Scheme.fppfTopology.yoneda.obj U)
      (G := ⟨_, isSheaf_sigmaOver_actionGroupoid_X 𝒳⟩) ⟨a⟩ :
        (ofScheme U).toSchPseudofunctor ⟶ _) ≫ π 𝒳) := by
  have : (@Smooth ⊓ @IsAffineHom : MorphismProperty Scheme.{u}).IsStableUnderBaseChange := .inf
  exact quotient.smoothAtlas_comp_π (isSheaf_sigmaOver_actionGroupoid_X 𝒳)
    (isSheaf_sigmaOver_actionGroupoid_R 𝒳)
    (presheaf_sigmaOver_actionGroupoid_s ⟨inferInstance, inferInstance⟩ 𝒳) ha

end StackInGroupoids.sheafActionQuotient

/-- **Quotient stacks by smooth affine group schemes are algebraic.** Let `G` be a group scheme,
smooth and affine over `S`, whose sheaf of points acts on a sheaf `𝒳` on the big fppf site of `S`.
If `𝒳` is an algebraic space over `S`, then the quotient stack `[𝒳/G]` is an algebraic stack (the
case of a smooth affine group scheme of Stacks, Theorem 94.17.3 (04TK)). -/
theorem IsAlgebraicStack.sheafActionQuotient {G : Grp (Over S)} [Smooth G.X.hom]
    [IsAffineHom G.X.hom]
    (𝒳 : Sheaf.MulActionSheaf ((Scheme.fppfTopology.over S).uliftYonedaGrp.{u}.obj G))
    (h𝒳 : Spaces.IsAlgebraicSpaceOver S 𝒳.sheaf.obj) :
    IsAlgebraicStack (StackInGroupoids.sheafActionQuotient 𝒳) := by
  have hX : Spaces.IsAlgebraicSpace 𝒳.actionGroupoid.sigmaOver.X := by
    rw [GroupoidObject.sigmaOver_X]
    exact (Spaces.isAlgebraicSpaceOver_iff_isAlgebraicSpace_sigmaPresheaf _).1 h𝒳
  obtain ⟨U, a, ha⟩ := hX.exists_etaleAtlas
  exact .of_smoothAtlas (StackInGroupoids.sheafActionQuotient.smoothAtlas_comp_π 𝒳 ha)

variable (G : Grp (Over S)) (X : Over S) [ModObj G.X X]

namespace StackInGroupoids.actionQuotient

/-- The functor of points of `X` on all schemes is the presheaf of objects of the action groupoid
of the functors of points of `G` and `X`: a morphism `T ⟶ X` corresponds to the pair of its
composite `T ⟶ S` and the point of `X` over it. -/
noncomputable def yonedaIsoX : yoneda.obj X.left ≅
    ((Scheme.fppfTopology.over S).uliftYonedaMulActionSheaf.{u} G X).actionGroupoid.sigmaOver.X :=
  (Over.sigmaPresheafIsoYoneda
    (GrothendieckTopology.uliftYonedaMulActionSheafRepresentableBy G X)).symm

/-- The definition of `yonedaIsoX`. -/
lemma yonedaIsoX_def : yonedaIsoX G X = (Over.sigmaPresheafIsoYoneda
    (GrothendieckTopology.uliftYonedaMulActionSheafRepresentableBy G X)).symm := by
  rw [yonedaIsoX]

/-- The morphism of stacks in setoids induced by `yonedaIsoX`, from the stack represented by `X` to
that of the sheaf of objects of the action groupoid. -/
noncomputable def ofSchemeToObjects : (ofScheme X.left).toSchPseudofunctor ⟶
    (ofSheaf ⟨_, isSheaf_sigmaOver_actionGroupoid_X
      ((Scheme.fppfTopology.over S).uliftYonedaMulActionSheaf.{u} G X)⟩).toSchPseudofunctor :=
  ofSheafMap (F := Scheme.fppfTopology.yoneda.obj X.left) ⟨(yonedaIsoX G X).hom⟩

/-- The definition of `ofSchemeToObjects`. -/
lemma ofSchemeToObjects_def : ofSchemeToObjects G X =
    ofSheafMap (F := Scheme.fppfTopology.yoneda.obj X.left)
      (G := ⟨_, isSheaf_sigmaOver_actionGroupoid_X _⟩) ⟨(yonedaIsoX G X).hom⟩ := by
  rw [ofSchemeToObjects]

/-- The morphism `ofSchemeToObjects` is an equivalence on fibres. -/
instance isEquivalence_ofSchemeToObjects_app (T : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    ((ofSchemeToObjects G X).app T).toFunctor.IsEquivalence := by
  let i : Scheme.fppfTopology.yoneda.obj X.left ⟶
      ⟨_, isSheaf_sigmaOver_actionGroupoid_X _⟩ := ⟨(yonedaIsoX G X).hom⟩
  -- The functor `sheafToPresheaf` sends a morphism of sheaves to its field `hom`, by definition.
  have : IsIso ((sheafToPresheaf _ _).map i) := inferInstanceAs (IsIso (yonedaIsoX G X).hom)
  have : IsIso i := isIso_of_reflects_iso i (sheafToPresheaf _ _)
  rw [ofSchemeToObjects_def]
  exact isEquivalence_ofSheafMap_app i T

/-- The morphism `ofSchemeToObjects` sends a morphism `f : T ⟶ X` to the pair of the composite
`T ⟶ S` and the point of `X` over it given by `f`. -/
@[simp]
lemma ofSchemeToObjects_app_toFunctor_obj {T : Scheme.{u}} (f : T ⟶ X.left) :
    ((ofSchemeToObjects G X).app (.mk (op T))).toFunctor.obj
        ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj X.left) (op T)).symm f) =
      (Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := ((Scheme.fppfTopology.over S
        ).uliftYonedaMulActionSheaf.{u} G X).actionGroupoid.sigmaOver.X) (op T)).symm
          ⟨f ≫ X.hom, (GrothendieckTopology.uliftYonedaMulActionSheafSectionEquiv G X
            (op (Over.mk (f ≫ X.hom)))).symm (Over.homMk f)⟩ := by
  rw [ofSchemeToObjects_def, ofSheafMap_def, yonedaIsoX_def]
  refine (Pseudofunctor.ofPresheafMap_app_toFunctor_obj_objEquiv_symm.{u + 1} _ _).trans
    (congrArg _ ?_)
  refine (Over.sigmaPresheafIsoYoneda_inv_app_apply _ (op T) f).trans ?_
  exact Over.sigmaPresheaf_mk_inj.2
    (GrothendieckTopology.uliftYonedaMulActionSheafRepresentableBy_homEquiv G X _)

/-- The projection `X ⟶ [X/G]`. -/
noncomputable def π :
    (ofScheme X.left).toSchPseudofunctor ⟶ (actionQuotient G X).toSchPseudofunctor :=
  ofSchemeToObjects G X ≫
    sheafActionQuotient.π ((Scheme.fppfTopology.over S).uliftYonedaMulActionSheaf.{u} G X)

/-- The projection `X ⟶ [X/G]` is that of the quotient of the functor of points of `X`. -/
lemma π_def : π G X = ofSchemeToObjects G X ≫
    sheafActionQuotient.π ((Scheme.fppfTopology.over S).uliftYonedaMulActionSheaf.{u} G X) :=
  (rfl)

/-- Every object of `[X/G]` over a scheme `T` comes fppf locally on `T` from a morphism to `X`. -/
instance isLocallyEssSurj_π : (π G X).IsLocallyEssSurj Scheme.fppfTopology := by
  have : (ofSchemeToObjects G X).IsLocallyEssSurj Scheme.fppfTopology :=
    Pseudofunctor.StrongTrans.isLocallyEssSurj_of_essSurj _ fun _ ↦ inferInstance
  rw [π_def]
  exact Pseudofunctor.StrongTrans.isLocallyEssSurj_comp (J := Scheme.fppfTopology)
    (ofSchemeToObjects G X) (sheafActionQuotient.π _)

/-- **Properties of `X ⟶ [X/G]`.** Let `Q` be a property of affine morphisms of schemes which is
stable under base change, local on the target and satisfies fppf descent. If `G ⟶ S` has `Q`, then
the projection `X ⟶ [X/G]` is representable by morphisms of schemes with `Q`. -/
theorem representableProperty_presheaf_π {Q : MorphismProperty Scheme.{u}}
    [Q.IsStableUnderBaseChange] [IsZariskiLocalAtTarget Q]
    [Q.DescendsAlong (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)] (hQ : Q ≤ @IsAffineHom)
    (hG : Q G.X.hom) : RepresentableProperty Q.presheaf (π G X) := by
  refine (representableProperty_iff_of_sourceEquiv (ofSchemeToObjects G X)
    (eqToIso (π_def G X).symm)).2 ?_
  exact sheafActionQuotient.representableProperty_presheaf_π _ hQ hG

/-- **The smooth atlas of a quotient stack.** If `G` is smooth and affine over `S`, the projection
`X ⟶ [X/G]` is a smooth atlas. -/
theorem smoothAtlas_π [Smooth G.X.hom] [IsAffineHom G.X.hom] : SmoothAtlas (π G X) := by
  rw [π_def, ofSchemeToObjects_def]
  exact sheafActionQuotient.smoothAtlas_comp_π _ (.of_isIso (yonedaIsoX G X).hom)

/-- **The quotient by the trivial group.** If the structure morphism of the group scheme `G` is an
isomorphism, that is, if `G` is trivial, then the projection `X ⟶ [X/G]` is an equivalence on
fibres. -/
theorem isEquivalence_π_app [IsIso G.X.hom] (T : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    ((π G X).app T).toFunctor.IsEquivalence := by
  let 𝒳 := (Scheme.fppfTopology.over S).uliftYonedaMulActionSheaf.{u} G X
  have : ((sheafActionQuotient.π 𝒳).app T).toFunctor.IsEquivalence := by
    rw [sheafActionQuotient.π_def, quotient.π_def]
    refine Stack.quotient.isEquivalence_π_app Scheme.fppfTopology 𝒳.actionGroupoid.sigmaOver
      ((isSheaf_iff_isSheaf_of_type _ _).1 (isSheaf_sigmaOver_actionGroupoid_X 𝒳)) ?_ T.as.unop
    -- All sections of the trivial group are equal, so every arrow `(g, x)` is the identity of `x`.
    rintro U ⟨a, g, x⟩
    have hg : g = 1 := (GrothendieckTopology.uliftYonedaGrpObjEquiv G _).injective
      (Over.OverMorphism.ext ((cancel_mono G.X.hom).1 (by rw [Over.w, Over.w])))
    subst hg
    -- The sections of `sigmaOver` are pairs only by definition, so `rw` does not find these values.
    have hs : 𝒳.actionGroupoid.sigmaOver.s.app U ⟨a, (1, x)⟩ = ⟨a, x⟩ :=
      (Over.sigmaPresheafMap_app_apply _ U _).trans (Over.sigmaPresheaf_mk_inj.2
        (Sheaf.MulActionSheaf.actionGroupoid.s_app_apply _))
    have he : 𝒳.actionGroupoid.sigmaOver.e.app U ⟨a, x⟩ = ⟨a, (1, x)⟩ :=
      (Over.sigmaPresheafMap_app_apply _ U _).trans (Over.sigmaPresheaf_mk_inj.2
        (Sheaf.MulActionSheaf.actionGroupoid.e_app_apply x))
    exact ((congrArg _ hs).trans he).symm
  rw [π_def]
  exact Pseudofunctor.StrongTrans.isEquivalence_comp_app (ofSchemeToObjects G X)
    (sheafActionQuotient.π 𝒳) T

section SigmaOver

/-- The extension to all schemes of the quotient stack of an action on the big fppf site of `S` is
a stack. -/
instance isStack_sigmaOver_overActionQuotient :
    (Pseudofunctor.sigmaOver.{u, u + 1, u, u + 1}
      (CategoryTheory.Over.actionQuotient G.X X)).IsStack Scheme.fppfTopology :=
  Pseudofunctor.isStack_sigmaOver.{u, u + 1, u, u + 1} (J := Scheme.fppfTopology) _
    (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)

/-- The extension to all schemes of the quotient stack on schemes over `S` of the action groupoid of
the functors of points is a stack. -/
instance isStack_sigmaOver_quotient_yonedaActionGroupoid :
    (Pseudofunctor.sigmaOver.{u, u + 1, u, u + 1} (Stack.quotient (Scheme.fppfTopology.over S)
      (Stack.quotient.yonedaActionGroupoid (Scheme.fppfTopology.over S) G X))).IsStack
        Scheme.fppfTopology :=
  Pseudofunctor.isStack_sigmaOver.{u, u + 1, u, u + 1} (J := Scheme.fppfTopology) _
    (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)

/-- The comparison from `[X/G]` to the extension to all schemes of the quotient stack
`CategoryTheory.Over.actionQuotient G X` on schemes over `S`. -/
noncomputable def toSigmaOver : (actionQuotient G X).toSchPseudofunctor ⟶
    Pseudofunctor.sigmaOver.{u, u + 1, u, u + 1} (CategoryTheory.Over.actionQuotient G.X X) :=
  Stack.quotient.sigmaOverComparison Scheme.fppfTopology
      (Stack.quotient.yonedaActionGroupoid (Scheme.fppfTopology.over S) G X) ≫
    Pseudofunctor.sigmaOver.mapStrongTrans.{u, u + 1, u, u + 1}
      (Stack.quotient.toActionQuotient (Scheme.fppfTopology.over S) G X)

/-- The definition of `toSigmaOver`. -/
lemma toSigmaOver_def : toSigmaOver G X =
    Stack.quotient.sigmaOverComparison Scheme.fppfTopology
        (Stack.quotient.yonedaActionGroupoid (Scheme.fppfTopology.over S) G X) ≫
      Pseudofunctor.sigmaOver.mapStrongTrans.{u, u + 1, u, u + 1}
        (Stack.quotient.toActionQuotient (Scheme.fppfTopology.over S) G X) :=
  (rfl)

/-- The comparison `toSigmaOver` is an equivalence on fibres. -/
instance isEquivalence_toSigmaOver_app (T : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    ((toSigmaOver G X).app T).toFunctor.IsEquivalence := by
  have : (Stack.quotient Scheme.fppfTopology (Stack.quotient.yonedaActionGroupoid
      (Scheme.fppfTopology.over S) G X).sigmaOver).IsStack Scheme.fppfTopology :=
    (actionQuotient G X).isStack
  rw [toSigmaOver_def]
  -- The first component is typed with fibres of `Stack.quotient`, which are those of `[X/G]` by
  -- definition only, so instance search does not find it.
  exact @Pseudofunctor.StrongTrans.isEquivalence_comp_app _ _ _ _ _ _ _ T
    (Stack.quotient.isEquivalence_sigmaOverComparison_app Scheme.fppfTopology
      (Stack.quotient.yonedaActionGroupoid (Scheme.fppfTopology.over S) G X) T) inferInstance

/-- **Comparison of the two quotient stacks.** The quotient stack `[X/G]` over all schemes is
equivalent to the extension to all schemes of the quotient stack
`CategoryTheory.Over.actionQuotient G X` on schemes over `S`. -/
noncomputable def equivalenceSigmaOver :
    Bicategory.Equivalence (actionQuotient G X).toSchPseudofunctor
      (Pseudofunctor.sigmaOver.{u, u + 1, u, u + 1} (CategoryTheory.Over.actionQuotient G.X X)) :=
  (toSigmaOver G X).equivalenceOfIsEquivalence

/-- The forward morphism of `equivalenceSigmaOver` is `toSigmaOver`. -/
@[simp]
lemma equivalenceSigmaOver_hom : (equivalenceSigmaOver G X).hom = toSigmaOver G X :=
  (rfl)

variable {G X} in
/-- The comparison `toSigmaOver` is compatible with the projections: it sends the image in `[X/G]`
of a morphism `f : T ⟶ X` to the pair of the composite `T ⟶ S` and the image of `f`, viewed as a
morphism over `S`, in `CategoryTheory.Over.actionQuotient G X`. -/
noncomputable def toSigmaOverObjπIso {T : Scheme.{u}} (f : T ⟶ X.left) :
    ((toSigmaOver G X).app (.mk (op T))).toFunctor.obj
        (((π G X).app (.mk (op T))).toFunctor.obj
          ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj X.left) (op T)).symm f)) ≅
      (Pseudofunctor.sigmaOver.ι.{u, u + 1, u, u + 1} (CategoryTheory.Over.actionQuotient G.X X)
        (f ≫ X.hom)).obj
          (((ModObj.actionQuotient.π (Scheme.fppfTopology.over S) (G := G.X) (X := X)).app
            (.mk (op (Over.mk (f ≫ X.hom))))).toFunctor.obj
              ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj X) (op _)).symm
                (Over.homMk f))) :=
  let J := Scheme.fppfTopology.over S
  let x : (Stack.quotient.yonedaActionGroupoid J G X).X.obj (op (Over.mk (f ≫ X.hom))) :=
    (GrothendieckTopology.uliftYonedaMulActionSheafSectionEquiv G X _).symm (Over.homMk f)
  let 𝒢 := (Stack.quotient.yonedaActionGroupoid J G X).sigmaOver
  -- The projection `π G X` sends `f` to the image `z` of the pair `(f ≫ X.hom, x)`.
  let z := ((Stack.quotient.π Scheme.fppfTopology 𝒢).app (.mk (op T))).toFunctor.obj
    ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := 𝒢.X) (op T)).symm ⟨f ≫ X.hom, x⟩)
  have hf : ((π G X).app (.mk (op T))).toFunctor.obj
      ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj X.left) (op T)).symm f) = z := by
    rw [π_def, sheafActionQuotient.π_def, quotient.π_def]
    exact congrArg ((Stack.quotient.π Scheme.fppfTopology 𝒢).app (.mk (op T))).toFunctor.obj
      (ofSchemeToObjects_app_toFunctor_obj G X f)
  let T' : LocallyDiscrete (Over S)ᵒᵖ := .mk (op (Over.mk (f ≫ X.hom)))
  let x' := (Pseudofunctor.ofPresheaf.objEquiv.{u + 1} T'.as).symm x
  have hx : ((Pseudofunctor.ofPresheafMap.{u + 1} (Stack.quotient.uliftYonedaToYoneda J G X)).app
      T').toFunctor.obj x' =
        (Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj X) T'.as).symm
          (Over.homMk f) := by
    refine (Pseudofunctor.ofPresheafMap_app_toFunctor_obj_objEquiv_symm.{u + 1} _ _).trans
      (congrArg _ ?_)
    exact (Stack.quotient.uliftYonedaToYoneda_app_apply J G X T'.as x).trans
      (Equiv.apply_symm_apply _ _)
  have hz : ((toSigmaOver G X).app (.mk (op T))).toFunctor.obj z =
      ((Stack.quotient.sigmaOverComparison Scheme.fppfTopology
        (Stack.quotient.yonedaActionGroupoid J G X) ≫
          Pseudofunctor.sigmaOver.mapStrongTrans.{u, u + 1, u, u + 1}
            (Stack.quotient.toActionQuotient J G X)).app (.mk (op T))).toFunctor.obj z := by
    rw [toSigmaOver_def]
  -- By definition, the value of the composite in `hz` at an object is the iterated value, and that
  -- of `mapStrongTrans` at a pair is taken in the second component
  -- (`sigmaOver.mapFiber_obj_fiber`). These values occur in the types of the isomorphisms, so they
  -- cannot be rewritten.
  ((toSigmaOver G X).app (.mk (op T))).toFunctor.mapIso (eqToIso hf) ≪≫
    eqToIso hz ≪≫
    (((Pseudofunctor.sigmaOver.mapStrongTrans.{u, u + 1, u, u + 1}
      (Stack.quotient.toActionQuotient J G X)).app (.mk (op T))).toFunctor.mapIso
        (Stack.quotient.sigmaOverComparisonObjπIso Scheme.fppfTopology (f ≫ X.hom) x)) ≪≫
    (Pseudofunctor.sigmaOver.ι.{u, u + 1, u, u + 1} (CategoryTheory.Over.actionQuotient G.X X)
      (f ≫ X.hom)).mapIso
        (Stack.twoFiberProduct.liftIso.{u + 1, u} _ _ _ _
            (Stack.quotient.πCompToActionQuotientIso J G X) T' x' ≪≫
          ((ModObj.actionQuotient.π J).app T').toFunctor.mapIso (eqToIso hx))

/-- The restriction to the scheme `X` of the extension of the projection from the stack of points of
`X` over `S`, along the pair of the structure morphism and the identity of `X`, has as value at the
identity of `X` the target of `toSigmaOverObjπIso (𝟙 X.left)`. -/
lemma ι_obj_π_obj_homMk_id :
    (Pseudofunctor.sigmaOver.ι.{u, u + 1, u, u + 1} (CategoryTheory.Over.actionQuotient G.X X)
      (𝟙 X.left ≫ X.hom)).obj
        (((ModObj.actionQuotient.π (Scheme.fppfTopology.over S) (G := G.X) (X := X)).app
          (.mk (op (Over.mk (𝟙 X.left ≫ X.hom))))).toFunctor.obj
            ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj X) (op _)).symm
              (Over.homMk (𝟙 X.left)))) =
      (Pseudofunctor.yonedaEvaluation.{u + 1} _ X.left).obj
        (Pseudofunctor.yonedaPullbackObj.{u + 1}
          (Pseudofunctor.sigmaOver.{u, u + 1, u, u + 1}
            (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj X))) X.left
          ⟨X.hom,
            (Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj X) (op X)).symm (𝟙 X)⟩ ≫
          Pseudofunctor.sigmaOver.mapStrongTrans.{u, u + 1, u, u + 1}
            (ModObj.actionQuotient.π (Scheme.fppfTopology.over S) (G := G.X) (X := X))) := by
  let Y : Over S := Over.mk (𝟙 X.left ≫ X.hom)
  let i : Y ⟶ X := Over.homMk (𝟙 X.left)
  let ξ := (Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj X) (op X)).symm (𝟙 X)
  have h : (Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj X) (op Y)).symm i =
      ((Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj X)).map i.op.toLoc).toFunctor.obj ξ := by
    have h := Pseudofunctor.eq_map_obj_ofPresheaf_objEquiv_symm_id.{u + 1} X
      ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj X) (op Y)).symm i)
    rwa [Equiv.apply_symm_apply] at h
  let p := ModObj.actionQuotient.π (Scheme.fppfTopology.over S) (G := G.X) (X := X)
  let H := Pseudofunctor.sigmaOver.{u, u + 1, u, u + 1}
    (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj X))
  let z : H.obj (.mk (op X.left)) := ⟨X.hom, ξ⟩
  have hz : ((Pseudofunctor.yonedaPullbackObj.{u + 1} H X.left z).app (.mk (op X.left))
      ).toFunctor.obj ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj X.left)
        (op X.left)).symm (𝟙 X.left)) = (H.map (𝟙 X.left).op.toLoc).toFunctor.obj z :=
    (Pseudofunctor.yonedaPullbackApp_toFunctor_obj.{u + 1} H X.left z _ _).trans
      (congrArg (fun f : X.left ⟶ X.left ↦ (H.map f.op.toLoc).toFunctor.obj z)
        (Equiv.apply_symm_apply _ _))
  -- The value of the right-hand side is the image under `p` of the pullback of `z` along the
  -- identity (`hz`), which is by definition the pair of `𝟙 X.left ≫ X.hom` and the image of the
  -- pullback of `ξ` along `i` (`sigmaOver.map_obj_fiber`, `sigmaOver.mapFiber_obj_fiber`).
  exact (congrArg (fun x ↦ (Pseudofunctor.sigmaOver.ι.{u, u + 1, u, u + 1} _ Y.hom).obj
    ((p.app (.mk (op Y))).toFunctor.obj x)) h).trans
      (congrArg (Pseudofunctor.sigmaOver.mapFiber.{u, u + 1, u, u + 1} p X.left).obj hz).symm

/-- The composite of the projection `X ⟶ [X/G]` with `toSigmaOver` is the extension to all schemes
of the projection to `CategoryTheory.Over.actionQuotient G X`, restricted along the morphism from
the scheme `X` to the extension of its stack of points over `S` given by the structure morphism and
the identity of `X`. By the 2-Yoneda lemma, it is determined by its value at the identity of `X`,
which is `toSigmaOverObjπIso (𝟙 X.left)` (`πCompToSigmaOverIso_hom_as_app_id`). -/
noncomputable def πCompToSigmaOverIso : π G X ≫ toSigmaOver G X ≅
    Pseudofunctor.yonedaPullbackObj.{u + 1}
        (Pseudofunctor.sigmaOver.{u, u + 1, u, u + 1}
          (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj X))) X.left
        ⟨X.hom, (Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj X) (op X)).symm (𝟙 X)⟩ ≫
      Pseudofunctor.sigmaOver.mapStrongTrans.{u, u + 1, u, u + 1}
        (ModObj.actionQuotient.π (Scheme.fppfTopology.over S) (G := G.X) (X := X)) :=
  (Pseudofunctor.yonedaEquiv.{u + 1} _ X.left).fullyFaithfulFunctor.preimageIso
    (toSigmaOverObjπIso (G := G) (𝟙 X.left) ≪≫ eqToIso (ι_obj_π_obj_homMk_id G X))

/-- The value of `πCompToSigmaOverIso` at the identity of `X` is `toSigmaOverObjπIso (𝟙 X.left)`. -/
@[simp]
lemma πCompToSigmaOverIso_hom_as_app_id :
    ((πCompToSigmaOverIso G X).hom.as.app (.mk (op X.left))).toNatTrans.app
        ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj X.left) (op X.left)).symm
          (𝟙 X.left)) =
      (toSigmaOverObjπIso (G := G) (𝟙 X.left)).hom ≫ eqToHom (ι_obj_π_obj_homMk_id G X) :=
  (Pseudofunctor.yonedaEquiv.{u + 1} _ X.left).fullyFaithfulFunctor.map_preimage _

end SigmaOver

end StackInGroupoids.actionQuotient

/-- **The quotient stack** `[X/G]` **is algebraic** for an action of a smooth affine group scheme
`G` over `S` on a scheme `X` over `S`. -/
theorem IsAlgebraicStack.actionQuotient [Smooth G.X.hom] [IsAffineHom G.X.hom] :
    IsAlgebraicStack (StackInGroupoids.actionQuotient G X) :=
  .of_smoothAtlas (StackInGroupoids.actionQuotient.smoothAtlas_π G X)

end TauCeti.AlgebraicGeometry
