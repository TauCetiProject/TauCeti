/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Over
public import TauCeti.AlgebraicGeometry.Stack.Quotient.Algebraic
public import TauCeti.CategoryTheory.Sites.GroupoidObject.SigmaOver
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.GrpObj
public import TauCeti.CategoryTheory.Sites.Over.Sigma.Representable
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes
import TauCeti.AlgebraicGeometry.Stack.Algebraic.OfSmoothAtlas
import TauCeti.AlgebraicGeometry.Stack.Representable.Equivalence
import TauCeti.CategoryTheory.Sites.Over.Sigma.Basic

/-!
# Quotient stacks of group scheme actions

Let `G` be a group scheme over `S` acting on a scheme `X` over `S`. This file defines the quotient
stack `[X/G]` as a stack in groupoids on the big fppf site of all schemes, and proves that it is an
algebraic stack, with the smooth atlas `X ⟶ [X/G]`, if `G` is smooth and affine over `S`. For
`X = S` this is the quotient-stack model of the classifying stack `BG`; its equivalence with
`TauCeti.GroupScheme.classifyingStack`, the stack of `G`-torsors, is not proved here.

The stack `[X/G]` is the quotient stack of the action groupoid `G ×_S X ⇉ X`. The points of this
groupoid scheme with values in schemes over `S` form the action groupoid of sheaves on the big fppf
site of `S`; its points with values in all schemes are obtained from it by
`TauCeti.CategoryTheory.GroupoidObject.sigmaOver`. An object of `[X/G]` over a scheme `T` is thus
fppf locally on `T` a morphism `T ⟶ X`, and the isomorphisms between two morphisms `x y : T ⟶ X`
over the same morphism `T ⟶ S` are the points `g : T ⟶ G` over `S` with `g • x = y`.

The construction applies to a sheaf of sets on the big site of `S` with an action of a sheaf of
groups; the quotient of an algebraic space over `S` by a smooth affine group scheme is algebraic.

The quotient stack `CategoryTheory.Over.actionQuotient G X`, the case of the big fppf site of `S` of
`CategoryTheory.ModObj.actionQuotient`, is a stack on schemes over `S`, while algebraic stacks are
stacks on all schemes. So `[X/G]` is defined here as the quotient of a groupoid in fppf sheaves on
all schemes, to which `TauCeti.AlgebraicGeometry.IsAlgebraicStack.quotient` applies. It is
equivalent to the extension `CategoryTheory.Pseudofunctor.sigmaOver` of
`CategoryTheory.Over.actionQuotient` to all schemes
(`TauCeti.AlgebraicGeometry.StackInGroupoids.actionQuotient.equivalenceSigmaOver`, in
`TauCeti.AlgebraicGeometry.Stack.Quotient.SigmaOver`).

## Main declarations

In the namespace `TauCeti.AlgebraicGeometry.StackInGroupoids`:

* `sheafActionQuotient`: the quotient stack of an action of a sheaf of groups on a sheaf of sets,
  with the projection `sheafActionQuotient.π`.
* `sheafActionQuotient.representableProperty_presheaf_π`, `sheafActionQuotient.smoothAtlas_comp_π`:
  the properties of this projection for an action of an affine group scheme, and the smooth atlases
  given by étale atlases if the group scheme is smooth and affine.
* `actionQuotient`: the quotient stack `[X/G]` of an action of a group scheme.
* `actionQuotient.π`: the projection `X ⟶ [X/G]`.
* `actionQuotient.representableProperty_presheaf_π`: if `G` is affine over `S` with a further
  property which satisfies fppf descent, so is `X ⟶ [X/G]`.
* `actionQuotient.smoothAtlas_π`: `X ⟶ [X/G]` is a smooth atlas if `G` is smooth and affine.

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
@[expose] -- The statement of `sheafActionQuotient.π_def` needs the exposed body to typecheck.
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
@[expose] -- The statement of `actionQuotient.π_def` needs the exposed body to typecheck.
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
  -- By definition, `𝒳.actionGroupoid.R` is `FunctorToTypes.prod 𝒢 𝒳.sheaf.obj`: its sections are
  -- the pairs of a section of `𝒢` and one of `𝒳`. In the same way, `𝒳.actionGroupoid.s` is
  -- `FunctorToTypes.prod.snd`.
  have hsq : IsPullback (FunctorToTypes.prod.fst (F := 𝒢) (G := 𝒳.sheaf.obj)) 𝒳.actionGroupoid.s
      (t.from _) (t.from _) :=
    .of_is_product (FunctorToTypes.binaryProductLimit 𝒢 𝒳.sheaf.obj) t
  -- The structure morphism of `G` is the only morphism over `S` from `G` to `S`.
  have h (f : G.X ⟶ Over.mk (𝟙 S)) : Q f.left := by
    rwa [show f.left = G.X.hom from (Category.comp_id _).symm.trans (Over.w f)]
  have hG' : Q.presheaf (Over.sigmaPresheafMap (t.from 𝒢) ≫
      (Functor.representableByEquiv.symm (.refl _)).sigmaPresheafIsoYoneda.hom) := by
    rw [e.sigmaPresheafMap_comp_sigmaPresheafIsoYoneda_hom]
    exact (Q.presheaf.cancel_left_of_respectsIso _ _).2 (MorphismProperty.relative_map (h _))
  -- Taking total presheaves is an equivalence with the presheaves over `S`, so it preserves the
  -- fibre product. By definition, `Over.sigmaOverFunctor S` followed by `Over.forget` sends a
  -- morphism `p` to `Over.sigmaPresheafMap p`.
  have hsq' : IsPullback
      (Over.sigmaPresheafMap (FunctorToTypes.prod.fst (F := 𝒢) (G := 𝒳.sheaf.obj)))
      (Over.sigmaPresheafMap 𝒳.actionGroupoid.s) (Over.sigmaPresheafMap (t.from 𝒢))
      (Over.sigmaPresheafMap (t.from _)) :=
    (hsq.map (Over.sigmaOverFunctor S)).map (Over.forget _)
  exact (MorphismProperty.relative_isStableUnderBaseChange _).of_isPullback hsq'
    ((Q.presheaf.cancel_right_of_respectsIso _ _).1 hG')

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
    (presheaf_sigmaOver_actionGroupoid_s hG 𝒳)

/-- **Smooth atlases of quotient stacks by group schemes.** If `G` is smooth and affine over `S`,
the composite of an étale atlas `U ⟶ 𝒳` with the projection `𝒳 ⟶ [𝒳/G]` is a smooth atlas. -/
theorem smoothAtlas_comp_π [Smooth G.X.hom] [IsAffineHom G.X.hom] {U : Scheme.{u}}
    {a : yoneda.obj U ⟶ 𝒳.actionGroupoid.sigmaOver.X} (ha : Spaces.EtaleAtlas a) :
    SmoothAtlas ((ofSheafMap (F := Scheme.fppfTopology.yoneda.obj U)
      (G := ⟨_, isSheaf_sigmaOver_actionGroupoid_X 𝒳⟩) ⟨a⟩ :
        (ofScheme U).toSchPseudofunctor ⟶ _) ≫ π 𝒳) := by
  have : (@Smooth ⊓ @IsAffineHom : MorphismProperty Scheme.{u}).IsStableUnderBaseChange := .inf
  exact quotient.smoothAtlas_comp_π (isSheaf_sigmaOver_actionGroupoid_X 𝒳)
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
  (GrothendieckTopology.uliftYonedaMulActionSheafRepresentableBy G X).sigmaPresheafIsoYoneda.symm

/-- The definition of `yonedaIsoX`. -/
lemma yonedaIsoX_def : yonedaIsoX G X =
    (GrothendieckTopology.uliftYonedaMulActionSheafRepresentableBy
      G X).sigmaPresheafIsoYoneda.symm := by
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
  refine (Functor.RepresentableBy.sigmaPresheafIsoYoneda_inv_app_apply _ (op T) f).trans ?_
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

end StackInGroupoids.actionQuotient

/-- **The quotient stack** `[X/G]` **is algebraic** for an action of a smooth affine group scheme
`G` over `S` on a scheme `X` over `S`. -/
theorem IsAlgebraicStack.actionQuotient [Smooth G.X.hom] [IsAffineHom G.X.hom] :
    IsAlgebraicStack (StackInGroupoids.actionQuotient G X) :=
  .of_smoothAtlas (StackInGroupoids.actionQuotient.smoothAtlas_π G X)

end TauCeti.AlgebraicGeometry
