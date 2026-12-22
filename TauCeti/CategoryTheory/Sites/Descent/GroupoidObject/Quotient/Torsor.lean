/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.OfComponents
public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Quotient.Classifying
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.WithMap.Stack

/-!
# The objects of a quotient stack as torsors

Let `G` be a sheaf of groups on a site `(C, J)` with pullbacks, acting on a sheaf of sets `X`. The
quotient stack `[X/G]` of the action groupoid (`TauCeti.Stack.quotient J X.actionGroupoid`) is
equivalent to the stack whose fibre over `T` is the groupoid of `G`-torsors on the slice site at
`T` with an equivariant map to `X`
(`CategoryTheory.Sheaf.MulActionSheaf.torsorWithMapPseudofunctor`).
For the trivial action on the terminal sheaf, the classifying stack `BG = [pt/G]` is equivalent to
the stack of `G`-torsors `CategoryTheory.Sheaf.torsorPseudofunctor G`.

The comparison is first defined on the prestack of the action groupoid: a section `x` of `X` over
`T` goes to the trivial torsor with the orbit map `g ↦ g • x`, and an arrow `(g, x)` from `x` to
`g • x` to the right multiplication by `g⁻¹`. This functor is fully faithful on each fibre, because
both kinds of arrows from `x` to `y` are the sections `g` of `G` with `g • x = y`, and it is locally
essentially surjective, because a torsor has sections locally, and a torsor with a map that has a
section is the trivial torsor with the orbit map of the image of that section. As torsors with a
map form a stack (`CategoryTheory.Sheaf.MulActionSheaf.isStack_torsorWithMapPseudofunctor`), the
comparison extends to `[X/G]`, and there it is an equivalence on fibres by
`TauCeti.Stack.quotient.isEquivalence_desc_app`.

For a general groupoid object `(X, R)` in sheaves, the objects of `[X/R]` over `T` are, by the
definition of the stackification (`TauCeti.Stack.stackification`), the descent data `(u_i, r_ij)`
of sections of `X` and `R` along a covering family of `T`, and its arrows are the compatible
families of local sections of `R`; this file treats the action groupoid, whose objects are torsors.

The equivalences are stated under the hypothesis that `[X/G]` (or `BG`) is a stack for `J`, as for
the universal property `TauCeti.Stack.quotient.desc`; this holds on the big sites of schemes
(`TauCeti.Stack.isStack_stackification_over_toGrothendieck`).

## Main declarations

* `CategoryTheory.Sheaf.MulActionSheaf.toTorsorWithMap X`: the comparison on the prestack of the
  action groupoid, with `fullyFaithfulToTorsorWithMapFunctor` on fibres and
  `isLocallyEssSurj_toTorsorWithMap`.
* `TauCeti.Stack.quotient.toTorsorWithMap J X`: its extension to `[X/G]`, with
  `TauCeti.Stack.quotient.unitCompToTorsorWithMapIso`.
* `TauCeti.Stack.quotient.torsorWithMapEquivalence J X`: the equivalence of `[X/G]` with torsors
  with a map to `X`.
* `TauCeti.Stack.classifying.torsorEquivalence J G`: the equivalence of `BG` with `G`-torsors.

## References

* [Stacks Project, Lemma 78.24.1](https://stacks.math.columbia.edu/tag/044X)
-/

public noncomputable section

universe w v u

open CategoryTheory Limits Opposite Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans
open TauCeti.CategoryTheory TauCeti.CategoryTheory.GroupoidObject

namespace CategoryTheory.Sheaf.MulActionSheaf

open actionGroupoid TorsorWithMap

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {G : Sheaf J GrpCat.{max u v w}} (X : MulActionSheaf G)

/-- The functor from the groupoid of sections over `a` of the action groupoid of `X` to the torsors
with a map to `X`: a section `x` of `X` goes to the trivial torsor with the orbit map of `x`, and an
arrow `(g, x)` to the right multiplication by `g⁻¹`.

The body is exposed because the image of `x` is `trivial X x.as` by definition, and the statements
of `toTorsorWithMapFunctor_map` and `toTorsorWithMapNatIso_hom_app` type-check only through it. -/
@[expose] def toTorsorWithMapFunctor (a : LocallyDiscrete Cᵒᵖ) :
    (toPseudofunctor.{max (max u v w + 1) u v} X.actionGroupoid).obj a ⥤
      (torsorWithMapPseudofunctor X).obj a where
  obj x := trivial X x.as
  map {x y} φ := trivialHom (actionGroupoid.homEquiv (U := a.as) x y φ).val
    (actionGroupoid.homEquiv (U := a.as) x y φ).property
  map_id x := (trivialHom_congr _ _ (homEquiv_toPseudofunctor_id x)).trans (trivialHom_one _)
  map_comp φ ψ := (trivialHom_congr _ _ (homEquiv_toPseudofunctor_comp φ ψ)).trans
    (trivialHom_comp _ _ _ _).symm

/-- The image of a section under `toTorsorWithMapFunctor` is the trivial torsor with its orbit
map. -/
@[simp]
lemma toTorsorWithMapFunctor_obj {a : LocallyDiscrete Cᵒᵖ}
    (x : (toPseudofunctor.{max (max u v w + 1) u v} X.actionGroupoid).obj a) :
    (toTorsorWithMapFunctor X a).obj x = trivial X x.as :=
  (rfl)

/-- The image of an arrow under `toTorsorWithMapFunctor` is `trivialHom` of its section of `G`. -/
@[simp]
lemma toTorsorWithMapFunctor_map {a : LocallyDiscrete Cᵒᵖ}
    {x y : (toPseudofunctor.{max (max u v w + 1) u v} X.actionGroupoid).obj a} (φ : x ⟶ y) :
    (toTorsorWithMapFunctor X a).map φ =
      trivialHom (actionGroupoid.homEquiv (U := a.as) x y φ).val
        (actionGroupoid.homEquiv (U := a.as) x y φ).property :=
  (rfl)

/-- The naturality isomorphisms of `toTorsorWithMap`: the restriction of the trivial torsor with
the orbit map of `x` is the trivial torsor with the orbit map of the restriction of `x`. -/
def toTorsorWithMapNatIso {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) :
    ((toPseudofunctor.{max (max u v w + 1) u v} X.actionGroupoid).map f).toFunctor ⋙
        toTorsorWithMapFunctor X b ≅
      toTorsorWithMapFunctor X a ⋙ ((torsorWithMapPseudofunctor X).map f).toFunctor :=
  NatIso.ofComponents (fun x ↦ trivialOverMapPullbackIso f.as.unop x.as _
    (toPseudofunctor_map_obj_as f x).symm) (fun {x y} φ ↦ by
      have h := homEquiv_toPseudofunctor_map f φ
      exact (congrArg (· ≫ _) (trivialHom_congr _ (h ▸ (actionGroupoid.homEquiv (U := b.as) _ _
        (((toPseudofunctor.{max (max u v w + 1) u v} X.actionGroupoid).map f).toFunctor.map
          φ)).property) h)).trans
            (trivialHom_comp_trivialOverMapPullbackIso_hom f.as.unop _ _ _ _ _))

/-- The naturality isomorphisms of `toTorsorWithMap` are the isomorphisms
`trivialOverMapPullbackIso`. -/
@[simp]
lemma toTorsorWithMapNatIso_hom_app {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b)
    (x : (toPseudofunctor.{max (max u v w + 1) u v} X.actionGroupoid).obj a) :
    (toTorsorWithMapNatIso X f).hom.app x =
      (trivialOverMapPullbackIso f.as.unop x.as _ (toPseudofunctor_map_obj_as f x).symm).hom :=
  (rfl)

/-- The inverses of the naturality isomorphisms of `toTorsorWithMap` are the inverses of the
isomorphisms `trivialOverMapPullbackIso`. -/
@[simp]
lemma toTorsorWithMapNatIso_inv_app {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b)
    (x : (toPseudofunctor.{max (max u v w + 1) u v} X.actionGroupoid).obj a) :
    (toTorsorWithMapNatIso X f).inv.app x =
      (trivialOverMapPullbackIso f.as.unop x.as _ (toPseudofunctor_map_obj_as f x).symm).inv :=
  (rfl)

/-- An arrow of the action groupoid given by the unit of the group goes to `trivialHom 1`. -/
private lemma toTorsorWithMapFunctor_map_of_eq_one {a : LocallyDiscrete Cᵒᵖ}
    {x y : (toPseudofunctor.{max (max u v w + 1) u v} X.actionGroupoid).obj a} (φ : x ⟶ y)
    (h : (actionGroupoid.homEquiv (U := a.as) x y φ : G.obj.obj a.as) = 1)
    (h' : (1 : G.obj.obj a.as) • x.as = y.as) :
    (toTorsorWithMapFunctor X a).map φ = trivialHom 1 h' :=
  (toTorsorWithMapFunctor_map X φ).trans (trivialHom_congr _ _ h)

/-- The unit comparisons of the pseudofunctor of the action groupoid go to `trivialHom 1`. -/
private lemma toTorsorWithMapFunctor_map_mapId_hom_app (a : LocallyDiscrete Cᵒᵖ)
    (x : (toPseudofunctor.{max (max u v w + 1) u v} X.actionGroupoid).obj a) (h') :
    (toTorsorWithMapFunctor X a).map
      (((toPseudofunctor.{max (max u v w + 1) u v} X.actionGroupoid).mapId a).hom.toNatTrans.app
        x) = trivialHom 1 h' := by
  refine toTorsorWithMapFunctor_map_of_eq_one X _ ?_ _
  rw [homEquiv_toPseudofunctor_apply_coe, toPseudofunctor_mapId_hom_app_arr]
  rfl

/-- The composition comparisons of the pseudofunctor of the action groupoid go to
`trivialHom 1`. -/
private lemma toTorsorWithMapFunctor_map_mapComp_hom_app {a b c : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b)
    (g : b ⟶ c) (x : (toPseudofunctor.{max (max u v w + 1) u v} X.actionGroupoid).obj a) (h') :
    (toTorsorWithMapFunctor X c).map
      (((toPseudofunctor.{max (max u v w + 1) u v} X.actionGroupoid).mapComp f
        g).hom.toNatTrans.app x) = trivialHom 1 h' := by
  refine toTorsorWithMapFunctor_map_of_eq_one X _ ?_ _
  rw [homEquiv_toPseudofunctor_apply_coe, toPseudofunctor_mapComp_hom_app_arr]
  rfl

/-- **The comparison of the action groupoid with torsors**: the strong transformation from the
prestack of the action groupoid of `X` to the torsors with a map to `X` that sends a section `x` of
`X` to the trivial torsor with the orbit map of `x`, and an arrow `(g, x)` to the right
multiplication by `g⁻¹`.

The body is exposed because the components are `toTorsorWithMapFunctor X` by definition, and the
statement of `toTorsorWithMap_naturality_hom_toNatTrans_app` type-checks only through it. -/
@[expose] def toTorsorWithMap :
    toPseudofunctor.{max (max u v w + 1) u v} X.actionGroupoid ⟶ torsorWithMapPseudofunctor X :=
  StrongTrans.ofComponents (F := toPseudofunctor.{max (max u v w + 1) u v} X.actionGroupoid)
    (H := torsorWithMapPseudofunctor X) (toTorsorWithMapFunctor X)
    (by intro _ _ f; exact toTorsorWithMapNatIso X f)
    (by
      intro a x
      have h' : (1 : G.obj.obj a.as) •
          (((toPseudofunctor.{max (max u v w + 1) u v} X.actionGroupoid).map (𝟙 a)).toFunctor.obj
            x).as = x.as := by
        rw [one_smul, toPseudofunctor_map_obj_as]
        exact Functor.map_id_apply _ _ _
      rw [toTorsorWithMapFunctor_map_mapId_hom_app X a x h']
      exact trivialOverMapPullbackIso_hom_comp_overMapPullbackId_hom_app (X := X)
        (U := a.as.unop) x.as _ (toPseudofunctor_map_obj_as (𝟙 a) x).symm h')
    (by
      intro a b c f g x
      have h' : (1 : G.obj.obj c.as) •
          (((toPseudofunctor.{max (max u v w + 1) u v} X.actionGroupoid).map (f ≫ g)).toFunctor.obj
            x).as =
          (((toPseudofunctor.{max (max u v w + 1) u v} X.actionGroupoid).map g).toFunctor.obj
            (((toPseudofunctor.{max (max u v w + 1) u v} X.actionGroupoid).map f).toFunctor.obj
              x)).as := by
        rw [one_smul, toPseudofunctor_map_obj_as, toPseudofunctor_map_obj_as,
          toPseudofunctor_map_obj_as]
        exact Functor.map_comp_apply X.actionGroupoid.X f.as g.as x.as
      rw [toTorsorWithMapFunctor_map_mapComp_hom_app X f g x h']
      exact trivialOverMapPullbackIso_hom_comp_overMapPullbackCompSymm_hom_app (X := X)
        f.as.unop g.as.unop x.as _ _ _ (toPseudofunctor_map_obj_as f x).symm
        (toPseudofunctor_map_obj_as (f ≫ g) x).symm
        (toPseudofunctor_map_obj_as g
          (((toPseudofunctor.{max (max u v w + 1) u v} X.actionGroupoid).map f).toFunctor.obj
            x)).symm h')

/-- The components of `toTorsorWithMap` are the functors `toTorsorWithMapFunctor`. -/
@[simp]
lemma toTorsorWithMap_app_toFunctor (a : LocallyDiscrete Cᵒᵖ) :
    ((toTorsorWithMap X).app a).toFunctor = toTorsorWithMapFunctor X a :=
  (rfl)

/-- The naturality isomorphisms of `toTorsorWithMap` are the isomorphisms
`trivialOverMapPullbackIso`. -/
@[simp]
lemma toTorsorWithMap_naturality_hom_toNatTrans_app {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b)
    (x : (toPseudofunctor.{max (max u v w + 1) u v} X.actionGroupoid).obj a) :
    ((toTorsorWithMap X).naturality f).hom.toNatTrans.app x =
      (trivialOverMapPullbackIso f.as.unop x.as _ (toPseudofunctor_map_obj_as f x).symm).hom :=
  (rfl)

/-- The inverse naturality isomorphisms of `toTorsorWithMap` are the inverses of the isomorphisms
`trivialOverMapPullbackIso`. -/
@[simp]
lemma toTorsorWithMap_naturality_inv_toNatTrans_app {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b)
    (x : (toPseudofunctor.{max (max u v w + 1) u v} X.actionGroupoid).obj a) :
    ((toTorsorWithMap X).naturality f).inv.toNatTrans.app x =
      (trivialOverMapPullbackIso f.as.unop x.as _ (toPseudofunctor_map_obj_as f x).symm).inv :=
  (rfl)

/-- The functor `toTorsorWithMapFunctor X a` is fully faithful: the arrows from `x` to `y` in the
action groupoid and the morphisms between the trivial torsors with the orbit maps of `x` and `y`
are both the sections `g` of `G` with `g • x = y`. -/
def fullyFaithfulToTorsorWithMapFunctor (a : LocallyDiscrete Cᵒᵖ) :
    (toTorsorWithMapFunctor X a).FullyFaithful where
  preimage {x y} m :=
    (actionGroupoid.homEquiv (U := a.as) x y).symm (trivialHomEquiv X x.as y.as m)
  map_preimage {x y} m :=
    (trivialHom_congr (actionGroupoid.homEquiv (U := a.as) x y _).property
      (trivialHomEquiv X x.as y.as m).property
      (congrArg Subtype.val ((actionGroupoid.homEquiv (U := a.as) x y).apply_symm_apply _))).trans
      ((trivialHomEquiv_symm_apply x.as y.as _).symm.trans
        ((trivialHomEquiv X x.as y.as).symm_apply_apply m))
  preimage_map {x y} φ :=
    (congrArg (fun m ↦ (actionGroupoid.homEquiv (U := a.as) x y).symm
      (trivialHomEquiv X x.as y.as m))
      (trivialHomEquiv_symm_apply x.as y.as (actionGroupoid.homEquiv (U := a.as) x y φ)).symm
      |>.trans (congrArg (actionGroupoid.homEquiv (U := a.as) x y).symm
        ((trivialHomEquiv X x.as y.as).apply_symm_apply _))).trans
      ((actionGroupoid.homEquiv (U := a.as) x y).symm_apply_apply φ)

/-- **Torsors are locally trivial**: every torsor with a map to `X` is, over the arrows `V ⟶ U` over
which its torsor has a section, the trivial torsor with the orbit map of a section of `X`. -/
instance isLocallyEssSurj_toTorsorWithMap : (toTorsorWithMap X).IsLocallyEssSurj J where
  exists_covering_lift {U} A := by
    let A' : TorsorWithMap X U := A
    refine ⟨Sieve.overEquiv (Over.mk (𝟙 U)) (Sieve.ofObjects _ _),
      A'.torsor.coversTop (Over.mk (𝟙 U)), fun V a ha ↦ ?_⟩
    rw [Sieve.overEquiv_iff] at ha
    obtain ⟨⟨Z, ⟨p⟩⟩, ⟨b⟩⟩ := ha
    let c : (Over.map a).obj (Over.mk (𝟙 V)) ⟶ Over.mk (a ≫ (Over.mk (𝟙 U)).hom) :=
      Over.homMk (𝟙 V) (by simp)
    obtain ⟨e⟩ := nonempty_trivial_iso_of_section ((overMapPullback a).obj A')
      (A'.torsor.sheaf.obj.map (c ≫ b).op p)
    exact ⟨⟨_⟩, ⟨e⟩⟩

end CategoryTheory.Sheaf.MulActionSheaf

namespace TauCeti.Stack.quotient

open CategoryTheory.Sheaf CategoryTheory.Sheaf.MulActionSheaf

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) [HasPullbacks C]
  {G : Sheaf J GrpCat.{max u v w}} (X : MulActionSheaf G)

/-- The comparison of the quotient stack `[X/G]` of the action groupoid with the stack of torsors
with a map to `X`, induced by `MulActionSheaf.toTorsorWithMap`. -/
def toTorsorWithMap : quotient J X.actionGroupoid ⟶ torsorWithMapPseudofunctor X :=
  have := isStack_torsorWithMapPseudofunctor X
  desc J (MulActionSheaf.toTorsorWithMap X)

/-- The comparison of `[X/G]` with torsors restricts to `MulActionSheaf.toTorsorWithMap` on the
prestack of the action groupoid. -/
def unitCompToTorsorWithMapIso :
    unit J X.actionGroupoid ≫ toTorsorWithMap J X ≅ MulActionSheaf.toTorsorWithMap X :=
  have := isStack_torsorWithMapPseudofunctor X
  unitCompDescIso J (MulActionSheaf.toTorsorWithMap X)

variable [(quotient J X.actionGroupoid).IsStack J]

/-- The comparison of `[X/G]` with torsors is an equivalence on fibres. -/
instance isEquivalence_toTorsorWithMap_app (a : LocallyDiscrete Cᵒᵖ) :
    ((toTorsorWithMap J X).app a).toFunctor.IsEquivalence :=
  have := isStack_torsorWithMapPseudofunctor X
  isEquivalence_desc_app J (MulActionSheaf.toTorsorWithMap X)
    (fun U ↦ fullyFaithfulToTorsorWithMapFunctor X (.mk (op U))) a.as.unop

/-- **The objects of a quotient stack are torsors** (Stacks, Lemma 78.24.1 (044X)): for a sheaf of
groups `G` acting on a sheaf of sets `X`, the quotient stack `[X/G]` of the action groupoid is
equivalent to the stack whose fibre over `T` is the groupoid of `G`-torsors on the slice at `T`
with a `G`-equivariant map to `X`. -/
@[stacks 044X]
def torsorWithMapEquivalence :
    Bicategory.Equivalence (quotient J X.actionGroupoid) (torsorWithMapPseudofunctor X) :=
  (toTorsorWithMap J X).equivalenceOfIsEquivalence

end TauCeti.Stack.quotient

namespace TauCeti.Stack.classifying

open CategoryTheory.Sheaf CategoryTheory.Sheaf.MulActionSheaf

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) [HasPullbacks C]
  (G : Sheaf J GrpCat.{max u v w})

/-- The comparison of the classifying stack `BG = [pt/G]` with the stack of `G`-torsors: the
comparison of the quotient stack with torsors with a map to the point, followed by forgetting
the map. -/
def toTorsor : classifying J G ⟶ torsorPseudofunctor G :=
  quotient.toTorsorWithMap J (point G) ≫ torsorWithMapForget (point G)

variable [(classifying J G).IsStack J]

/-- The comparison of `BG` with torsors is an equivalence on fibres. -/
instance isEquivalence_toTorsor_app (a : LocallyDiscrete Cᵒᵖ) :
    ((toTorsor J G).app a).toFunctor.IsEquivalence :=
  have : ((torsorWithMapForget (point G)).app a).toFunctor.IsEquivalence :=
    inferInstanceAs (TorsorWithMap.toTorsor (point G) a.as.unop).IsEquivalence
  inferInstanceAs (((quotient.toTorsorWithMap J (point G)).app a).toFunctor ⋙
    ((torsorWithMapForget (point G)).app a).toFunctor).IsEquivalence

/-- **The classifying stack is the stack of torsors**: for a sheaf of groups `G`, the classifying
stack `BG = [pt/G]` is equivalent to the stack of `G`-torsors
`CategoryTheory.Sheaf.torsorPseudofunctor G`. -/
def torsorEquivalence : Bicategory.Equivalence (classifying J G) (torsorPseudofunctor G) :=
  (toTorsor J G).equivalenceOfIsEquivalence

end TauCeti.Stack.classifying
