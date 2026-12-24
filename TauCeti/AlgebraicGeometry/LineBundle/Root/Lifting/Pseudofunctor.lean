/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Root.Lifting.Fiber
public import TauCeti.CategoryTheory.Sites.Descent.ULift
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.LiftingGerbe.Pseudofunctor

/-!
# The pseudofunctor of roots is the pseudofunctor of lifts of the frame torsor

Let `L` be an invertible sheaf on a scheme `X`, `n` a natural number, and `J` a topology on schemes
between the Zariski and the fpqc topology whose slices have sheafification. On the big `J`-site of
`X` there are two pseudofunctors with groupoids as fibres:

* `TauCeti.AlgebraicGeometry.LineBundle.Root.pseudofunctor L n`, whose fibre over `T` is the
  groupoid of `n`-th roots of the pullback of `L` to `T.left`;
* `CategoryTheory.Sheaf.Torsor.liftingPseudofunctor` for the `n`-th power of `𝔾_m` and the frame
  torsor of `L`, whose fibre over `T` is the groupoid of lifts of the restriction of the frame
  torsor to the slice at `T`.

This file proves that they are equivalent: `toLiftingPseudofunctor hJ hZ L n` is a strong
transformation from the first to the second whose components are equivalences of categories. Over
`T` it is the equivalence `toLiftingFiberOver` that sends a root `(M, φ)` to the frame torsor of `M`
(`equivalenceCompToLiftingPseudofunctorAppIso`). This is the comparison needed to identify the root
gerbe of `L` with the lifting gerbe of its `𝔾_m`-torsor along the `n`-th power, for `n` invertible
on `X`. This file does not prove that the two pseudofunctors are gerbes, nor compare their bands.

The first pseudofunctor has values in `Cat.{u, u + 1}` and the second in `Cat.{u + 1, u + 1}`. As a
strong transformation relates pseudofunctors with the same values, the transformation starts from
the pseudofunctor `CategoryTheory.Pseudofunctor.ulift` with lifted fibres.

The pseudofunctor of lifts is a 2-fibre product, so a transformation to it consists of a
transformation `toTorsorPseudofunctor` to the pseudofunctor of `𝔾_m`-torsors, which takes frame
torsors, and of an isomorphism `toTorsorPseudofunctorCompMapIso` between its extension along the
`n`-th power and the section given by the frame torsor of `L`. The coherence conditions are those of
`TauCeti.AlgebraicGeometry.LineBundle.FrameTorsor.Over`.

The hypotheses on sheafification hold on the big étale and fppf sites, by
`TauCeti.AlgebraicGeometry.Sites.Big.Sheafify` and `TauCeti.CategoryTheory.Sites.Over.Iterated`.

## Main declarations

* `TauCeti.AlgebraicGeometry.LineBundle.Root.toTorsorPseudofunctor`: the strong transformation from
  roots to `𝔾_m`-torsors that takes frame torsors.
* `TauCeti.AlgebraicGeometry.LineBundle.Root.toLiftingPseudofunctor`: the strong transformation from
  roots of `L` to lifts of the frame torsor of `L`.
* `TauCeti.AlgebraicGeometry.LineBundle.Root.isEquivalence_toLiftingPseudofunctor_app`: its
  components are equivalences.
* `TauCeti.AlgebraicGeometry.LineBundle.Root.equivalenceCompToLiftingPseudofunctorAppIso`: its
  components are the functors `toLiftingFiberOver`.

## References

* J. Giraud, *Cohomologie non abélienne*, Chapitre IV, §2.5.
* E. Andreini, Y. Jiang, H.-H. Tseng, *Gromov–Witten theory of root gerbes I*, arXiv:0907.2087,
  §2.2.
-/

public noncomputable section

open CategoryTheory Opposite Bicategory MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme
  AlgebraicGeometry.Scheme.Modules CategoryTheory.Sheaf
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry.LineBundle.Root

universe u

variable {X : Scheme.{u}} {J : GrothendieckTopology Scheme.{u}} (hJ : J ≤ fpqcTopology)
  (hZ : zariskiTopology ≤ J) (L : InvertibleSheaf X) (n : ℕ)

/-! ### The frame torsors of roots -/

/-- The component over `T` of `toTorsorPseudofunctor`: a root `(M, φ)` over `T` goes to the frame
torsor of `M` on the slice at `T`. -/
-- The body is exposed so that the torsor given by a root is `frameTorsorOver` by definition, which
-- the statements on the naturality isomorphisms use.
@[expose] def toTorsorPseudofunctorApp (T : LocallyDiscrete (Over X)ᵒᵖ) :
    ((pseudofunctor L n).ulift.{u + 1, u + 1}).obj T ⥤
      Torsor ((GmGrp X J hJ).over T.as.unop) :=
  (Pseudofunctor.ulift.equivalence.{u + 1, u + 1} (pseudofunctor L n) T).inverse ⋙
    projection _ n ⋙ frameTorsorOver hJ hZ T.as.unop

/-- `toTorsorPseudofunctorApp` sends a root to the frame torsor of its line bundle. -/
@[simp]
lemma toTorsorPseudofunctorApp_obj (T : LocallyDiscrete (Over X)ᵒᵖ)
    (R : ((pseudofunctor L n).ulift.{u + 1, u + 1}).obj T) :
    (toTorsorPseudofunctorApp hJ hZ L n T).obj R = (frameTorsorOver hJ hZ T.as.unop).obj
      ((Pseudofunctor.ulift.equivalence.{u + 1, u + 1} (pseudofunctor L n) T).inverse.obj R).left :=
  (rfl)

/-- `toTorsorPseudofunctorApp` sends an arrow of roots to the map of frame torsors induced by the
underlying isomorphism of line bundles. -/
@[simp]
lemma toTorsorPseudofunctorApp_map (T : LocallyDiscrete (Over X)ᵒᵖ)
    {R S : ((pseudofunctor L n).ulift.{u + 1, u + 1}).obj T} (g : R ⟶ S) :
    (toTorsorPseudofunctorApp hJ hZ L n T).map g = (frameTorsorOver hJ hZ T.as.unop).map
      ((Pseudofunctor.ulift.equivalence.{u + 1, u + 1} (pseudofunctor L n) T).inverse.map g).left :=
  (rfl)

/-- The naturality isomorphism of `toTorsorPseudofunctor` along `f`: the frame torsor of the
restriction of a root is the restriction of its frame torsor, by `frameTorsorOverRestrictIso`. -/
def toTorsorPseudofunctorAppRestrictIso {T T' : LocallyDiscrete (Over X)ᵒᵖ} (f : T ⟶ T') :
    (((pseudofunctor L n).ulift.{u + 1, u + 1}).map f).toFunctor ⋙
        toTorsorPseudofunctorApp hJ hZ L n T' ≅
      toTorsorPseudofunctorApp hJ hZ L n T ⋙ Torsor.overMapPullback f.as.unop :=
  NatIso.ofComponents
    (fun R ↦ frameTorsorOverRestrictIso hJ hZ f.as.unop
      ((Pseudofunctor.ulift.equivalence.{u + 1, u + 1} (pseudofunctor L n) T).inverse.obj R).left)
    (fun g ↦ frameTorsorOverRestrictIso_hom_naturality hJ hZ f.as.unop
      ((Pseudofunctor.ulift.equivalence.{u + 1, u + 1} (pseudofunctor L n) T).inverse.map g).left)

/-- The components of `toTorsorPseudofunctorAppRestrictIso` are the comparisons
`frameTorsorOverRestrictIso`. -/
@[simp]
lemma toTorsorPseudofunctorAppRestrictIso_hom_app {T T' : LocallyDiscrete (Over X)ᵒᵖ} (f : T ⟶ T')
    (R : ((pseudofunctor L n).ulift.{u + 1, u + 1}).obj T) :
    (toTorsorPseudofunctorAppRestrictIso hJ hZ L n f).hom.app R =
      (frameTorsorOverRestrictIso hJ hZ f.as.unop
        ((Pseudofunctor.ulift.equivalence.{u + 1, u + 1} (pseudofunctor L n)
          T).inverse.obj R).left).hom :=
  (rfl)

/-- The naturality isomorphisms of `toTorsorPseudofunctor` are compatible with identities. -/
lemma toTorsorPseudofunctorAppRestrictIso_hom_app_comp_overMapPullbackId
    (T : LocallyDiscrete (Over X)ᵒᵖ) (R : ((pseudofunctor L n).ulift.{u + 1, u + 1}).obj T) :
    (toTorsorPseudofunctorAppRestrictIso hJ hZ L n (𝟙 T)).hom.app R ≫
        (Torsor.overMapPullbackId (GmGrp X J hJ) T.as.unop).hom.app
          ((toTorsorPseudofunctorApp hJ hZ L n T).obj R) =
      (toTorsorPseudofunctorApp hJ hZ L n T).map
        (((pseudofunctor L n).ulift.{u + 1, u + 1}.mapId T).hom.toNatTrans.app R) := by
  rw [Pseudofunctor.ulift_mapId_hom_toNatTrans_app, toTorsorPseudofunctorAppRestrictIso_hom_app]
  -- The fibre over `T` of the pseudofunctor of roots is the category of roots only by definition.
  -- So `rw` does not find the lemmas on roots here, and they are applied with `Eq.trans`. Lifting
  -- the universe of an arrow of roots and going back gives, by definition, the same arrow.
  refine Eq.trans ?_ (toTorsorPseudofunctorApp_map hJ hZ L n T _).symm
  refine (frameTorsorOverRestrictIso_hom_comp_overMapPullbackId hJ hZ T.as.unop _).trans ?_
  refine congrArg (frameTorsorOver hJ hZ T.as.unop).map (CoreHom.ext ?_)
  exact (restrictionId_hom_app_left_iso T.as.unop.hom L n _).symm

/-- The naturality isomorphisms of `toTorsorPseudofunctor` are compatible with composites. -/
lemma toTorsorPseudofunctorAppRestrictIso_hom_app_comp_overMapPullbackCompSymm
    {T T' T'' : LocallyDiscrete (Over X)ᵒᵖ} (f : T ⟶ T') (g : T' ⟶ T'')
    (R : ((pseudofunctor L n).ulift.{u + 1, u + 1}).obj T) :
    (toTorsorPseudofunctorAppRestrictIso hJ hZ L n (f ≫ g)).hom.app R ≫
        (Torsor.overMapPullbackCompSymm (GmGrp X J hJ) f.as.unop g.as.unop
          (g.as.unop ≫ f.as.unop) rfl).hom.app ((toTorsorPseudofunctorApp hJ hZ L n T).obj R) =
      (toTorsorPseudofunctorApp hJ hZ L n T'').map
          (((pseudofunctor L n).ulift.{u + 1, u + 1}.mapComp f g).hom.toNatTrans.app R) ≫
        (toTorsorPseudofunctorAppRestrictIso hJ hZ L n g).hom.app
            ((((pseudofunctor L n).ulift.{u + 1, u + 1}).map f).toFunctor.obj R) ≫
          (Torsor.overMapPullback g.as.unop).map
            ((toTorsorPseudofunctorAppRestrictIso hJ hZ L n f).hom.app R) := by
  rw [← Pseudofunctor.mapComp'_eq_mapComp, Pseudofunctor.ulift_mapComp'_hom_toNatTrans_app,
    Pseudofunctor.mapComp'_eq_mapComp]
  simp only [toTorsorPseudofunctorAppRestrictIso_hom_app]
  -- As in `toTorsorPseudofunctorAppRestrictIso_hom_app_comp_overMapPullbackId`. Also, the root over
  -- `T'` in the comparison for `g` is, by definition, the restriction along `f` of that over `T`.
  refine Eq.trans ?_ (congrArg (· ≫ _) (toTorsorPseudofunctorApp_map hJ hZ L n T'' _)).symm
  refine (frameTorsorOverRestrictIso_hom_comp_overMapPullbackCompSymm hJ hZ f.as.unop g.as.unop
    _).trans ?_
  refine congrArg (fun k ↦ (frameTorsorOver hJ hZ T''.as.unop).map k ≫ _) (CoreHom.ext ?_)
  exact (restrictionComp_inv_app_left_iso (Over.w f.as.unop) (Over.w g.as.unop) L n _).symm

/-- **The frame torsors of roots.** The strong transformation from the pseudofunctor of `n`-th roots
of `L` to the pseudofunctor of `𝔾_m`-torsors that sends a root `(M, φ)` to the frame torsor of `M`.
-/
-- The body is exposed so that its components and naturality isomorphisms are, by definition, frame
-- torsors and their comparisons, which the statements about these isomorphisms use.
@[expose] def toTorsorPseudofunctor :
    Pseudofunctor.StrongTrans ((pseudofunctor L n).ulift.{u + 1, u + 1})
      (torsorPseudofunctor (GmGrp X J hJ)) where
  app T := (toTorsorPseudofunctorApp hJ hZ L n T).toCatHom
  naturality f := Cat.Hom.isoMk (toTorsorPseudofunctorAppRestrictIso hJ hZ L n f)
  naturality_naturality η := Pseudofunctor.naturality_naturality_of_locallyDiscrete
    ((pseudofunctor L n).ulift.{u + 1, u + 1}) (torsorPseudofunctor (GmGrp X J hJ))
    (fun T ↦ (toTorsorPseudofunctorApp hJ hZ L n T).toCatHom)
    (fun f ↦ Cat.Hom.isoMk (toTorsorPseudofunctorAppRestrictIso hJ hZ L n f)) η
  naturality_id T := Cat.comp_whiskerLeft_eq_whiskerRight_comp_leftUnitor_hom_comp_rightUnitor_inv
    _ _ _ fun R ↦
      toTorsorPseudofunctorAppRestrictIso_hom_app_comp_overMapPullbackId hJ hZ L n T R
  naturality_comp f g := Cat.comp_whiskerLeft_eq_whiskerRight_comp_associators _ _ _ _ _ fun R ↦
    toTorsorPseudofunctorAppRestrictIso_hom_app_comp_overMapPullbackCompSymm hJ hZ L n f g R

/-- The component over `T` of `toTorsorPseudofunctor` sends a root to the frame torsor of its line
bundle. -/
@[simp]
lemma toTorsorPseudofunctor_app_toFunctor (T : LocallyDiscrete (Over X)ᵒᵖ) :
    ((toTorsorPseudofunctor hJ hZ L n).app T).toFunctor = toTorsorPseudofunctorApp hJ hZ L n T :=
  (rfl)

/-- The naturality isomorphisms of `toTorsorPseudofunctor` are the comparisons
`frameTorsorOverRestrictIso`. -/
@[simp]
lemma toTorsorPseudofunctor_naturality_hom_toNatTrans_app {T T' : LocallyDiscrete (Over X)ᵒᵖ}
    (f : T ⟶ T') (R : ((pseudofunctor L n).ulift.{u + 1, u + 1}).obj T) :
    ((toTorsorPseudofunctor hJ hZ L n).naturality f).hom.toNatTrans.app R =
      (frameTorsorOverRestrictIso hJ hZ f.as.unop
        ((Pseudofunctor.ulift.equivalence.{u + 1, u + 1} (pseudofunctor L n)
          T).inverse.obj R).left).hom :=
  (rfl)

/-! ### The lifts given by roots -/

section Component

variable (T : LocallyDiscrete (Over X)ᵒᵖ) [HasWeakSheafify ((J.over X).over T.as.unop) (Type u)]
  [((J.over X).over T.as.unop).WEqualsLocallyBijective (Type u)]

/-- Over `T`, the extension along the `n`-th power of the frame torsor of a root `(M, φ)` is the
restriction of the frame torsor of `L`, by the structure isomorphism of the lift given by the root.
-/
def toTorsorPseudofunctorAppCompMapIso :
    toTorsorPseudofunctorApp hJ hZ L n T ⋙ Torsor.mapFunctor
        (((J.over X).overPullback GrpCat.{u} T.as.unop).map (gmGrpPowHom hJ n)) ≅
      (Functor.const _).obj ((frameTorsor L.obj hJ hZ).restrict ((J.over X).over T.as.unop)
        (Over.forget T.as.unop)) :=
  NatIso.ofComponents
    (fun R ↦ @asIso _ _ _ _ ((toLiftingFiberOver hJ hZ T.as.unop L n).obj
      ((Pseudofunctor.ulift.equivalence.{u + 1, u + 1} (pseudofunctor L n) T).inverse.obj R)).hom
        (IsGroupoid.all_isIso _))
    (fun g ↦ (CostructuredArrow.w ((toLiftingFiberOver hJ hZ T.as.unop L n).map
      ((Pseudofunctor.ulift.equivalence.{u + 1, u + 1} (pseudofunctor L n) T).inverse.map g))).trans
        (Category.comp_id _).symm)

/-- The components of `toTorsorPseudofunctorAppCompMapIso` are the structure isomorphisms of the
lifts `toLiftingFiberOver`. -/
@[simp]
lemma toTorsorPseudofunctorAppCompMapIso_hom_app
    (R : ((pseudofunctor L n).ulift.{u + 1, u + 1}).obj T) :
    (toTorsorPseudofunctorAppCompMapIso hJ hZ L n T).hom.app R =
      ((toLiftingFiberOver hJ hZ T.as.unop L n).obj
        ((Pseudofunctor.ulift.equivalence.{u + 1, u + 1} (pseudofunctor L n)
          T).inverse.obj R)).hom :=
  (rfl)

end Component

variable [∀ T : Over X, HasWeakSheafify ((J.over X).over T) (Type u)]
  [∀ T : Over X, ((J.over X).over T).WEqualsLocallyBijective (Type u)]

/-- The isomorphisms `toTorsorPseudofunctorAppCompMapIso` are compatible with restriction. -/
private lemma toTorsorPseudofunctorAppCompMapIso_naturality
    {T T' : LocallyDiscrete (Over X)ᵒᵖ} (f : T ⟶ T')
    (R : ((pseudofunctor L n).ulift.{u + 1, u + 1}).obj T) :
    (toTorsorPseudofunctorAppCompMapIso hJ hZ L n T').hom.app
        ((((pseudofunctor L n).ulift.{u + 1, u + 1}).map f).toFunctor.obj R) =
      ((torsorPseudofunctorMap (gmGrpPowHom hJ n)).app T').toFunctor.map
          ((toTorsorPseudofunctorAppRestrictIso hJ hZ L n f).hom.app R) ≫
        ((torsorPseudofunctorMap (gmGrpPowHom hJ n)).naturality f).hom.toNatTrans.app
            ((toTorsorPseudofunctorApp hJ hZ L n T).obj R) ≫
          (Torsor.overMapPullback f.as.unop).map
            ((toTorsorPseudofunctorAppCompMapIso hJ hZ L n T).hom.app R) := by
  rw [torsorPseudofunctorMap_naturality_hom_toNatTrans_app,
    toTorsorPseudofunctorAppRestrictIso_hom_app, toTorsorPseudofunctorAppCompMapIso_hom_app,
    toTorsorPseudofunctorAppCompMapIso_hom_app]
  -- The root over `T'` on the left is, by definition, the restriction along `f` of that over `T`,
  -- and `torsorPseudofunctorMap` acts on the fibres by `Torsor.mapFunctor`.
  exact toLiftingFiberOver_obj_restriction_obj_hom hJ hZ f.as.unop
    ((Pseudofunctor.ulift.equivalence.{u + 1, u + 1} (pseudofunctor L n) T).inverse.obj R)

/-- The extension along the `n`-th power of the frame torsors of roots is the section of the
pseudofunctor of `𝔾_m`-torsors given by the frame torsor of `L`: the components are the structure
isomorphisms of the lifts given by the roots. -/
def toTorsorPseudofunctorCompMapIso :
    toTorsorPseudofunctor hJ hZ L n ≫ torsorPseudofunctorMap (gmGrpPowHom hJ n) ≅
      TauCeti.Stack.terminal.lift.{u + 1, u + 1} _ ≫
        (frameTorsor L.obj hJ hZ).toTorsorPseudofunctor :=
  Pseudofunctor.StrongTrans.isoMk
    (fun T ↦ Cat.Hom.isoMk (toTorsorPseudofunctorAppCompMapIso hJ hZ L n T))
    (fun f ↦ by
      ext R
      rw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app]
      simp only [Pseudofunctor.StrongTrans.comp_naturality_hom_app, Cat.whiskerLeft_app,
        Cat.whiskerRight_app]
      refine Eq.trans ?_ ((toTorsorPseudofunctorAppCompMapIso_naturality hJ hZ L n f R).trans
        (Category.assoc _ _ _).symm)
      exact (frameTorsor L.obj hJ hZ).comp_toTorsorPseudofunctor_map_comp_naturality f _ _ _)

/-- The components of `toTorsorPseudofunctorCompMapIso` are the isomorphisms
`toTorsorPseudofunctorAppCompMapIso`. -/
@[simp]
lemma toTorsorPseudofunctorCompMapIso_hom_as_app_toNatTrans_app (T : LocallyDiscrete (Over X)ᵒᵖ)
    (R : ((pseudofunctor L n).ulift.{u + 1, u + 1}).obj T) :
    ((toTorsorPseudofunctorCompMapIso hJ hZ L n).hom.as.app T).toNatTrans.app R =
      (toTorsorPseudofunctorAppCompMapIso hJ hZ L n T).hom.app R :=
  (rfl)

/-- **The pseudofunctor of `n`-th roots of `L` is the pseudofunctor of lifts of the frame torsor of
`L` along the `n`-th power of `𝔾_m`.** The strong transformation sends a root `(M, φ)` over `T` to
the frame torsor of `M`, with the isomorphism from its extension to the restriction of the frame
torsor of `L` induced by `φ`. Its components are equivalences
(`isEquivalence_toLiftingPseudofunctor_app`). -/
-- The body is exposed so that the torsors of its values are, by definition, the frame torsors,
-- which the statements about its naturality isomorphisms use.
@[expose] def toLiftingPseudofunctor :
    Pseudofunctor.StrongTrans ((pseudofunctor L n).ulift.{u + 1, u + 1})
      (Torsor.liftingPseudofunctor (gmGrpPowHom hJ n) (frameTorsor L.obj hJ hZ)) :=
  TauCeti.Stack.twoFiberProduct.lift _ _ (toTorsorPseudofunctor hJ hZ L n)
    (TauCeti.Stack.terminal.lift.{u + 1, u + 1} _) (toTorsorPseudofunctorCompMapIso hJ hZ L n)

/-- The torsor of the lift given by a root is the frame torsor of its line bundle. -/
@[simp]
lemma toLiftingPseudofunctor_app_toFunctor_obj_fst (T : LocallyDiscrete (Over X)ᵒᵖ)
    (R : ((pseudofunctor L n).ulift.{u + 1, u + 1}).obj T) :
    (((toLiftingPseudofunctor hJ hZ L n).app T).toFunctor.obj R).fst =
      (toTorsorPseudofunctorApp hJ hZ L n T).obj R :=
  (rfl)

/-- The structure isomorphism of the lift given by a root is that of its image under
`toLiftingFiberOver`. -/
@[simp]
lemma toLiftingPseudofunctor_app_toFunctor_obj_iso_hom (T : LocallyDiscrete (Over X)ᵒᵖ)
    (R : ((pseudofunctor L n).ulift.{u + 1, u + 1}).obj T) :
    (((toLiftingPseudofunctor hJ hZ L n).app T).toFunctor.obj R).iso.hom =
      ((toLiftingFiberOver hJ hZ T.as.unop L n).obj
        ((Pseudofunctor.ulift.equivalence.{u + 1, u + 1} (pseudofunctor L n)
          T).inverse.obj R)).hom :=
  (rfl)

/-- On torsors, `toLiftingPseudofunctor` sends an arrow of roots to the map of frame torsors
induced by the underlying isomorphism of line bundles. -/
@[simp]
lemma toLiftingPseudofunctor_app_toFunctor_map_fst (T : LocallyDiscrete (Over X)ᵒᵖ)
    {R S : ((pseudofunctor L n).ulift.{u + 1, u + 1}).obj T} (g : R ⟶ S) :
    (((toLiftingPseudofunctor hJ hZ L n).app T).toFunctor.map g).fst =
      (toTorsorPseudofunctorApp hJ hZ L n T).map g :=
  (rfl)

/-- On torsors, the naturality isomorphisms of `toLiftingPseudofunctor` are those of
`toTorsorPseudofunctor`: they compare the frame torsor of the restriction of a root with the
restriction of its frame torsor. -/
@[simp]
lemma toLiftingPseudofunctor_naturality_hom_toNatTrans_app_fst
    {T T' : LocallyDiscrete (Over X)ᵒᵖ} (f : T ⟶ T')
    (R : ((pseudofunctor L n).ulift.{u + 1, u + 1}).obj T) :
    (((toLiftingPseudofunctor hJ hZ L n).naturality f).hom.toNatTrans.app R).fst =
      ((toTorsorPseudofunctor hJ hZ L n).naturality f).hom.toNatTrans.app R :=
  (rfl)

/-- The component over `T` of `toLiftingPseudofunctor` is the equivalence `toLiftingFiberOver` from
the roots over `T` to the lifts on the slice at `T`, up to the identification
`Torsor.liftingFiberEquiv` of these lifts with the fibre of the pseudofunctor of lifts and the
lifting of universes. -/
def equivalenceCompToLiftingPseudofunctorAppIso (T : Over X) :
    (Pseudofunctor.ulift.equivalence.{u + 1, u + 1} (pseudofunctor L n) (.mk (op T))).functor ⋙
        ((toLiftingPseudofunctor hJ hZ L n).app (.mk (op T))).toFunctor ≅
      toLiftingFiberOver hJ hZ T L n ⋙
        (Torsor.liftingFiberEquiv (gmGrpPowHom hJ n) (frameTorsor L.obj hJ hZ) T).functor :=
  NatIso.ofComponents (fun R ↦ Limits.CategoricalPullback.mkIso (Iso.refl _)
    (eqToIso (Subsingleton.elim _ _)) (by
      refine (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans
        ((Category.id_comp _).trans ?_)
      -- Both structure isomorphisms are that of the lift given by the root, by definition.
      exact (Category.comp_id _).symm)) (fun g ↦ Limits.CategoricalPullback.hom_ext
        ((Category.comp_id _).trans (Category.id_comp _).symm) (Subsingleton.elim _ _))

/-- The components of `equivalenceCompToLiftingPseudofunctorAppIso` are identities on the torsors.
-/
@[simp]
lemma equivalenceCompToLiftingPseudofunctorAppIso_hom_app_fst (T : Over X)
    (R : Root ((InvertibleSheaf.pullback T.hom).obj L) n) :
    ((equivalenceCompToLiftingPseudofunctorAppIso hJ hZ L n T).hom.app R).fst = 𝟙 _ :=
  (rfl)

/-- **The components of `toLiftingPseudofunctor` are equivalences of categories**: every lift of the
restriction of the frame torsor of `L` to the slice at `T` comes from a root over `T`, and morphisms
of lifts are arrows of roots. -/
instance isEquivalence_toLiftingPseudofunctor_app (T : LocallyDiscrete (Over X)ᵒᵖ) :
    ((toLiftingPseudofunctor hJ hZ L n).app T).toFunctor.IsEquivalence :=
  have : ((Pseudofunctor.ulift.equivalence.{u + 1, u + 1} (pseudofunctor L n) T).functor ⋙
        ((toLiftingPseudofunctor hJ hZ L n).app T).toFunctor).IsEquivalence :=
    (Functor.isEquivalence_iff_of_iso
      (equivalenceCompToLiftingPseudofunctorAppIso hJ hZ L n T.as.unop)).mpr
        (@Functor.isEquivalence_trans _ _ _ _ _ _ _ _
          (isEquivalence_toLiftingFiberOver hJ hZ T.as.unop L n)
          (Equivalence.isEquivalence_functor _))
  Functor.isEquivalence_of_comp_left
    (Pseudofunctor.ulift.equivalence.{u + 1, u + 1} (pseudofunctor L n) T).functor _

-- For `n = 1` the fibre of the pseudofunctor of roots over `T` is equivalent to a point: any two
-- objects are uniquely isomorphic.
example (T : LocallyDiscrete (Over X)ᵒᵖ) :
    ((TauCeti.Stack.terminal.lift (pseudofunctor L 1)).app T).toFunctor.IsEquivalence := by
  let t : (pseudofunctor L 1).obj T := one ((InvertibleSheaf.pullback T.as.unop.hom).obj L)
  have ht : Limits.IsTerminal t := isTerminalOne _
  refine TauCeti.Stack.terminal.isEquivalence_lift_app _ T ⟨t⟩ (fun x y ↦ ⟨fun f g ↦ ?_⟩)
    fun x y ↦ ⟨ht.from x ≫ inv (ht.from y)⟩
  exact (cancel_mono (ht.from y)).mp (ht.hom_ext _ _)

-- For `n = 1` the fibre of the pseudofunctor of lifts over `T` is also equivalent to a point, since
-- the first power of `𝔾_m` is the identity.
example (T : LocallyDiscrete (Over X)ᵒᵖ) :
    ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u + 1}
      (torsorPseudofunctorMap (gmGrpPowHom (S := X) hJ 1))
        (frameTorsor L.obj hJ hZ).toTorsorPseudofunctor).app T).toFunctor.IsEquivalence := by
  have : IsIso (gmGrpPowHom (S := X) hJ 1) := by
    have h : gmGrpPowHom (S := X) hJ 1 = 𝟙 _ := by
      ext T g
      exact (gmGrpPowHom_hom_app hJ 1 T g).trans (pow_one g)
    rw [h]
    infer_instance
  infer_instance

end TauCeti.AlgebraicGeometry.LineBundle.Root
