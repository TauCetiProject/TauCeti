/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Over.Opens
public import TauCeti.AlgebraicGeometry.Stack.PrincipalBundle.Basic
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
public import TauCeti.CategoryTheory.Comma.Over.FiberProduct
import TauCeti.CategoryTheory.Comma.Over.Post
import TauCeti.CategoryTheory.Sites.Descent.Precomposition

/-!
# The stack of `𝒢`-bundles on a scheme over `X`

Let `𝒢` be a group scheme affine over a scheme `X`; in the code it is written `G`. Let `Y` be a
scheme over `S` with a morphism `y : Y ⟶ X`, which need not be compatible with any morphism from
`X` to `S`. The stack `torsorStackAlong G Y y` over `S` classifies `𝒢`-bundles on `Y`, that is fppf
torsors under the base change of `𝒢` along `y`: its fibre over a scheme `T` over `S` is the groupoid
of torsors under the base change of `𝒢` along `T ×_S Y ⟶ Y ⟶ X`. It is a stack in groupoids for the
fppf topology.

For a morphism `f : X ⟶ B`, the stack `principalBundleStack (Over.mk f) G` classifies `𝒢`-bundles on
`X` itself. Its restriction to a scheme `S` over `B` is the case `Y = S ×_B X` of the construction
here, which we call `bunGOver G f S` (`bunGOver.equivalence`). The point of allowing other `Y` is
that a `𝒢`-bundle on `S ×_B X` can be restricted to an open subscheme `U` of `S ×_B X`, which is not
a product: this is the morphism `torsorStackAlong.restrictOpens` to the stack for `Y = U`.
Restriction to an open and the Frobenius twist
(`TauCeti/AlgebraicGeometry/Stack/PrincipalBundle/Frobenius.lean`) are both given by a morphism
`T ×_S Y' ⟶ T ×_S Y` over `X` that is natural in `T`, and pullback along such a morphism is
`torsorStackAlong.pullback`.

## Main declarations

* `TauCeti.GroupScheme.torsorStackAlong`: the stack over `S` of `𝒢`-bundles on `Y`;
* `TauCeti.GroupScheme.torsorStackAlong.isStack`: it is a stack for the fppf topology;
* `TauCeti.GroupScheme.torsorStackAlong.trivial`,
  `TauCeti.GroupScheme.torsorStackAlong.autTrivialMulEquiv`: the trivial `𝒢`-bundle on `T ×_S Y`,
  whose automorphisms are the sections of `𝒢` over `T ×_S Y`;
* `TauCeti.GroupScheme.torsorStackAlong.mapTrivialIso`: the base change of the trivial `𝒢`-bundle is
  trivial. On sections of `𝒢`, base change is composition with `T' ×_S Y ⟶ T ×_S Y`
  (`TauCeti.GroupScheme.torsorStackAlong.autTrivialMulEquiv_autMulEquivOfIso_mapAut`);
* `TauCeti.GroupScheme.torsorStackAlong.pullback`,
  `TauCeti.GroupScheme.torsorStackAlong.restrictOpens`: pullback of `𝒢`-bundles along morphisms
  `T ×_S Y' ⟶ T ×_S Y`, and restriction to an open subscheme of `Y`;
* `TauCeti.GroupScheme.bunGOver`, `TauCeti.GroupScheme.bunGOver.equivalence`: the case
  `Y = S ×_B X`, which is the restriction to `S` of the stack of `𝒢`-bundles on `X`.
-/

public section

open CategoryTheory Limits Opposite Bicategory
open scoped Pseudofunctor.StrongTrans MonObj

universe u

namespace TauCeti.GroupScheme

open _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry

noncomputable section

variable {S X : Scheme.{u}} (G : Grp (Over X)) [IsAffineHom G.X.hom] (Y : Over S) (y : Y.left ⟶ X)

/-- **The stack of `𝒢`-bundles on `Y`**, for a scheme `Y` over `S`, a morphism `y : Y ⟶ X` and a
group scheme `𝒢` affine over `X`. Its fibre over a scheme `T` over `S` is the groupoid of fppf
torsors under the base change of `𝒢` along `T ×_S Y ⟶ Y ⟶ X`, and base change along `T' ⟶ T` is
pullback of torsors along `T' ×_S Y ⟶ T ×_S Y`. It is the restriction of the stack of torsors under
`𝒢` on the big fppf site of `X` along the functor `T ↦ T ×_S Y`. -/
-- The body is exposed so that the fibre over `T` is, by definition, a fibre of the stack of torsors
-- under `𝒢`, as `torsorStackAlong_obj` states.
@[expose]
def torsorStackAlong : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1} :=
  (Over.fiberProductOver Y y).op.toPseudofunctor.comp (torsorPseudofunctor G)

/-- The fibre of the stack of `𝒢`-bundles on `Y` over `T` is the groupoid of torsors under `𝒢` over
`T ×_S Y`, as a scheme over `X`. -/
@[simp]
lemma torsorStackAlong_obj (T : Over S) :
    (torsorStackAlong G Y y).obj (.mk (op T)) =
      (torsorPseudofunctor G).obj (.mk (op ((Over.fiberProductOver Y y).obj T))) :=
  (rfl)

/-- Base change along `g : T' ⟶ T` is pullback of torsors along `T' ×_S Y ⟶ T ×_S Y`. -/
@[simp]
lemma torsorStackAlong_map_toFunctor {T T' : Over S} (g : T' ⟶ T) :
    ((torsorStackAlong G Y y).map g.op.toLoc).toFunctor =
      ((torsorPseudofunctor G).map ((Over.fiberProductOver Y y).map g).op.toLoc).toFunctor :=
  (rfl)

namespace torsorStackAlong

/-! ### Compatibility with pullback, for arbitrary pseudofunctors

The compatibility of the identifications `mapTrivialIso` and `pullbackTrivialIso` below is proved
here for an arbitrary pseudofunctor in place of `torsorPseudofunctor G`, which the kernel would
otherwise unfold when it compares the two sides. -/

section Naturality

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {D : Type u₁} [Category.{v₁} D]

/-- For a morphism `θ : E ⟶ E'` of pseudofunctors, objects `x T` and `x' T` in their fibres and
isomorphisms `e g` and `e' g` from the pullbacks of these objects along `g : T' ⟶ T` to those over
`T'`: the condition that isomorphisms `c T` from the image of `x T` to `x' T` are compatible with
pullback. -/
private def IsMapCompatible {E E' : Pseudofunctor (LocallyDiscrete Dᵒᵖ) Cat.{v₃, u₃}} (θ : E ⟶ E')
    (x : ∀ T : D, E.obj (.mk (op T))) (x' : ∀ T : D, E'.obj (.mk (op T)))
    (e : ∀ ⦃T T' : D⦄ (g : T' ⟶ T), (E.map g.op.toLoc).toFunctor.obj (x T) ≅ x T')
    (e' : ∀ ⦃T T' : D⦄ (g : T' ⟶ T), (E'.map g.op.toLoc).toFunctor.obj (x' T) ≅ x' T')
    (c : ∀ T : D, (θ.app (.mk (op T))).toFunctor.obj (x T) ≅ x' T) : Prop :=
  ∀ ⦃T T' : D⦄ (g : T' ⟶ T),
    (θ.app (.mk (op T'))).toFunctor.map (e g).hom ≫ (c T').hom =
      (θ.naturality g.op.toLoc).hom.toNatTrans.app (x T) ≫
        (E'.map g.op.toLoc).toFunctor.map (c T).hom ≫ (e' g).hom

/-- `Pseudofunctor.map_app_map_comp_eq_mapNatTrans_naturality_comp` for isomorphisms, in terms of
`IsMapCompatible`. -/
private lemma isMapCompatible_mapNatTrans {C : Type u₂} [Category.{v₂} C]
    {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v₃, u₃}} {x : ∀ U : C, F.obj (.mk (op U))}
    {m : ∀ ⦃U V : C⦄ (a : V ⟶ U), (F.map a.op.toLoc).toFunctor.obj (x U) ≅ x V}
    (hm : ∀ ⦃U V W : C⦄ (a : V ⟶ U) (b : W ⟶ V) (ab : W ⟶ U) (h : b ≫ a = ab),
      (F.mapComp' a.op.toLoc b.op.toLoc ab.op.toLoc
          (Quiver.Hom.op_toLoc_comp_op_toLoc h)).hom.toNatTrans.app (x U) ≫
        (F.map b.op.toLoc).toFunctor.map (m a).hom ≫ (m b).hom = (m ab).hom)
    {K K' : D ⥤ C} (β : K' ⟶ K) :
    IsMapCompatible (F.mapNatTrans (NatTrans.op β)) (fun T ↦ x (K.obj T)) (fun T ↦ x (K'.obj T))
      (fun _ _ g ↦ m (K.map g)) (fun _ _ g ↦ m (K'.map g)) (fun T ↦ m (β.app T)) :=
  fun _ _ g ↦ Pseudofunctor.map_app_map_comp_eq_mapNatTrans_naturality_comp (F := F)
    (x := fun U ↦ x U.unop) (m := fun U V a ↦ (m (U := U.unop) (V := V.unop) a.unop).hom)
    (fun _ _ _ a b ab h ↦ hm a.unop b.unop ab.unop (congrArg Quiver.Hom.unop h))
    (f := K.op) (g := K'.op) (NatTrans.op β) g.op

end Naturality

/-- **`𝒢`-bundles on `Y` form an fppf stack over `S`.** The functor `T ↦ T ×_S Y` to schemes over
`X` preserves fppf covers and pullbacks. -/
instance isStack : (torsorStackAlong G Y y).IsStack (Scheme.fppfTopology.over S) :=
  Pseudofunctor.isStack_comp _ <|
    (Scheme.fppfTopology.coverPreserving_overPullback Y.hom).comp _ _
      (Scheme.fppfTopology.over_map_coverPreserving y)

/-- The fibres of the stack of `𝒢`-bundles on `Y` are groupoids. -/
instance isGroupoid_obj (T : LocallyDiscrete (Over S)ᵒᵖ) :
    IsGroupoid ((torsorStackAlong G Y y).obj T) :=
  inferInstanceAs (IsGroupoid ((torsorPseudofunctor G).obj _))

/-- **The trivial `𝒢`-bundle** on `T ×_S Y`. It abbreviates the trivial torsor
`torsorPseudofunctor.trivial` over `T ×_S Y`, so that the lemmas about the latter apply. -/
abbrev trivial (T : Over S) : (torsorStackAlong G Y y).obj (.mk (op T)) :=
  torsorPseudofunctor.trivial G ((Over.fiberProductOver Y y).obj T)

/-- **The automorphisms of the trivial `𝒢`-bundle** on `T ×_S Y` are the sections of `𝒢` over
`T ×_S Y`, that is, the morphisms `T ×_S Y ⟶ 𝒢` over `X`. -/
abbrev autTrivialMulEquiv (T : Over S) :
    Aut (trivial G Y y T) ≃* ((Over.fiberProductOver Y y).obj T ⟶ G.X) :=
  torsorPseudofunctor.autTrivialMulEquiv G ((Over.fiberProductOver Y y).obj T)

/-- **Base change of the trivial `𝒢`-bundle.** The pullback of the trivial `𝒢`-bundle on `T ×_S Y`
along `g : T' ⟶ T` is the trivial `𝒢`-bundle on `T' ×_S Y`. It abbreviates
`torsorPseudofunctor.mapTrivialIso`, so that the lemmas about the latter apply. -/
abbrev mapTrivialIso {T T' : Over S} (g : T' ⟶ T) :
    ((torsorStackAlong G Y y).map g.op.toLoc).toFunctor.obj (trivial G Y y T) ≅ trivial G Y y T' :=
  torsorPseudofunctor.mapTrivialIso G ((Over.fiberProductOver Y y).map g)

/-- **Base change of automorphisms of the trivial `𝒢`-bundle.** The section of `𝒢` given by the
pullback along `g : T' ⟶ T` of an automorphism `φ` of the trivial `𝒢`-bundle is the composite of
`T' ×_S Y ⟶ T ×_S Y` with the section given by `φ`. -/
theorem autTrivialMulEquiv_autMulEquivOfIso_mapAut {T T' : Over S} (g : T' ⟶ T)
    (φ : Aut (trivial G Y y T)) :
    autTrivialMulEquiv G Y y T'
        (Aut.autMulEquivOfIso (mapTrivialIso G Y y g) (Functor.mapAut _ _ φ)) =
      (Over.fiberProductOver Y y).map g ≫ autTrivialMulEquiv G Y y T φ :=
  -- Base change along `g` is pullback along `(Over.fiberProductOver Y y).map g`, by definition.
  torsorPseudofunctor.autTrivialMulEquiv_autMulEquivOfIso_mapAut G _ φ

variable {Y y} {Y' : Over S} {y' : Y'.left ⟶ X}

section Pullback

variable (β : Over.fiberProductOver Y' y' ⟶ Over.fiberProductOver Y y)

/-- **Pullback of `𝒢`-bundles** along morphisms `β_T : T ×_S Y' ⟶ T ×_S Y` over `X` that are natural
in the scheme `T` over `S`. They need not come from a morphism `Y' ⟶ Y`. -/
-- The body is exposed so that the images of trivial bundles in `pullbackTrivialIso` can be stated.
@[expose]
def pullback : torsorStackAlong G Y y ⟶ torsorStackAlong G Y' y' :=
  (torsorPseudofunctor G).mapNatTrans (NatTrans.op β)

/-- Over `T` the morphism `pullback G β` is pullback of torsors along `β_T`. -/
@[simp]
lemma pullback_app (T : LocallyDiscrete (Over S)ᵒᵖ) :
    (pullback G β).app T = (torsorPseudofunctor G).map (β.app T.as.unop).op.toLoc :=
  (rfl)

/-- The pullback of the trivial `𝒢`-bundle on `T ×_S Y` along `β_T` is the trivial `𝒢`-bundle on
`T ×_S Y'`. The pullback of the automorphism given by a section `s` of `𝒢` is the automorphism given
by `β_T ≫ s`, see `pullback_app_map_comp_pullbackTrivialIso_hom_eq_iff`. -/
abbrev pullbackTrivialIso (T : Over S) :
    ((pullback G β).app (.mk (op T))).toFunctor.obj (trivial G Y y T) ≅ trivial G Y' y' T :=
  torsorPseudofunctor.mapTrivialIso G (β.app T)

private lemma isMapCompatible_pullback :
    IsMapCompatible (pullback G β) (trivial G Y y) (trivial G Y' y') (@mapTrivialIso _ _ G _ Y y)
      (@mapTrivialIso _ _ G _ Y' y') (pullbackTrivialIso G β) :=
  -- By definition, `pullback G β` is `(torsorPseudofunctor G).mapNatTrans (NatTrans.op β)`, and the
  -- objects and isomorphisms are those of the general statement.
  isMapCompatible_mapNatTrans (F := torsorPseudofunctor G) (x := torsorPseudofunctor.trivial G)
    (m := @torsorPseudofunctor.mapTrivialIso X G _)
    (fun _ _ _ a b ab h ↦ torsorPseudofunctor.mapComp'_hom_app_trivial_comp G a b ab h) β

/-- The identifications `pullbackTrivialIso` are compatible with base change along `g : T' ⟶ T`. -/
theorem pullback_app_map_mapTrivialIso_hom_comp_pullbackTrivialIso_hom {T T' : Over S}
    (g : T' ⟶ T) :
    ((pullback G β).app (.mk (op T'))).toFunctor.map (mapTrivialIso G Y y g).hom ≫
        (pullbackTrivialIso G β T').hom =
      ((pullback G β).naturality g.op.toLoc).hom.toNatTrans.app (trivial G Y y T) ≫
        ((torsorStackAlong G Y' y').map g.op.toLoc).toFunctor.map (pullbackTrivialIso G β T).hom ≫
          (mapTrivialIso G Y' y' g).hom :=
  isMapCompatible_pullback G β g

variable {T : Over S}

/-- Under `pullbackTrivialIso`, the pullback along `β_T` of an automorphism `φ` of the trivial
`𝒢`-bundle corresponds to the automorphism `ψ` if and only if the section of `𝒢` given by `ψ` is
the composite of `β_T` with the section given by `φ`. -/
theorem pullback_app_map_comp_pullbackTrivialIso_hom_eq_iff (φ : Aut (trivial G Y y T))
    (ψ : Aut (trivial G Y' y' T)) :
    ((pullback G β).app (.mk (op T))).toFunctor.map φ.asIso.hom ≫ (pullbackTrivialIso G β T).hom =
        (pullbackTrivialIso G β T).hom ≫ ψ.asIso.hom ↔
      β.app T ≫ autTrivialMulEquiv G Y y T φ = autTrivialMulEquiv G Y' y' T ψ :=
  -- The component of `pullback G β` at `T` is that of `pullback_app`, by definition.
  torsorPseudofunctor.map_map_comp_mapTrivialIso_hom_eq_iff G (β.app T) φ ψ

/-- The pullbacks along `β_T` of two automorphisms of the trivial `𝒢`-bundle agree if and only if
the composites of `β_T` with the corresponding sections of `𝒢` agree. -/
theorem pullback_app_map_asIso_hom_eq_iff (φ ψ : Aut (trivial G Y y T)) :
    ((pullback G β).app (.mk (op T))).toFunctor.map φ.asIso.hom =
        ((pullback G β).app (.mk (op T))).toFunctor.map ψ.asIso.hom ↔
      β.app T ≫ autTrivialMulEquiv G Y y T φ = β.app T ≫ autTrivialMulEquiv G Y y T ψ :=
  -- The component of `pullback G β` at `T` is that of `pullback_app`, by definition.
  torsorPseudofunctor.map_map_asIso_hom_eq_iff G (β.app T) φ ψ

end Pullback

variable (y) in
/-- **Restriction of `𝒢`-bundles** on `Y` to an open subscheme `U` of `Y`. It is an abbreviation,
so that the lemmas about `torsorStackAlong.pullback` apply. -/
abbrev restrictOpens (U : Y.left.Opens) :
    torsorStackAlong G Y y ⟶
      torsorStackAlong G (Scheme.overOpens Y U) ((Scheme.overOpensι Y U).left ≫ y) :=
  pullback G (Over.fiberProductOverMap y (Scheme.overOpensι Y U))

end torsorStackAlong

variable {B : Scheme.{u}} (f : X ⟶ B) (S : Over B)

/-- **The stack `Bun_𝒢` over `S`**, for `f : X ⟶ B` and a scheme `S` over `B`: the stack over `S` of
`𝒢`-bundles on `S ×_B X`. Its fibre over `T ⟶ S` is the groupoid of `𝒢`-bundles on
`T ×_S (S ×_B X)`, which is `T ×_B X`. It is the restriction to `S` of the stack
`principalBundleStack (Over.mk f) G` over `B`, see `bunGOver.equivalence`. -/
abbrev bunGOver : LocallyDiscrete (Over S.left)ᵒᵖ ⥤ᵖ Cat.{u, u + 1} :=
  torsorStackAlong G (Over.mk (pullback.fst S.hom f)) (pullback.snd S.hom f)

namespace bunGOver

/-- **`Bun_𝒢` over `S` is the restriction to `S` of the stack of `𝒢`-bundles on `X`.** The
equivalence identifies `T ×_S (S ×_B X)` with `T ×_B X` for `T` over `S`. -/
def equivalence : Bicategory.Equivalence (bunGOver G f S)
    ((Over.map S.hom).op.toPseudofunctor.comp (principalBundleStack (Over.mk f) G)) :=
  ((torsorPseudofunctor G).mapNatIso (NatIso.op
      (IsPullback.of_hasPullback S.hom f).overPullbackCompMapIso.symm)).trans
    -- Restriction along the composite of functors `Over.map S.hom ⋙ Over.pullback f` is the
    -- iterated restriction, and the second one defines `principalBundleStack`.
    (Pseudofunctor.pullbackCompEquiv (Over.map S.hom).op (Over.pullback f).op
      (torsorPseudofunctor G))

/-- Over `T` the equivalence `bunGOver.equivalence` is pullback of torsors along the identification
of `T ×_B X` with `T ×_S (S ×_B X)`. -/
@[simp]
lemma equivalence_hom_app_toFunctor (T : Over S.left) :
    ((equivalence G f S).hom.app (.mk (op T))).toFunctor =
      ((torsorPseudofunctor G).map ((IsPullback.of_hasPullback S.hom
        f).overPullbackCompMapIso.inv.app T).op.toLoc).toFunctor :=
  -- The components of `Pseudofunctor.pullbackCompEquiv` are identities, by definition.
  congrArg (fun φ ↦ (φ.app (.mk (op T))).toFunctor) ((torsorPseudofunctor G).mapNatIso_hom
    (NatIso.op (IsPullback.of_hasPullback S.hom f).overPullbackCompMapIso.symm))

/-- Over `T` the inverse of `bunGOver.equivalence` is pullback of torsors along the identification
of `T ×_S (S ×_B X)` with `T ×_B X`. -/
@[simp]
lemma equivalence_inv_app_toFunctor (T : Over S.left) :
    ((equivalence G f S).inv.app (.mk (op T))).toFunctor =
      ((torsorPseudofunctor G).map ((IsPullback.of_hasPullback S.hom
        f).overPullbackCompMapIso.hom.app T).op.toLoc).toFunctor :=
  -- The components of `Pseudofunctor.pullbackCompEquiv` are identities, by definition.
  congrArg (fun φ ↦ (φ.app (.mk (op T))).toFunctor) ((torsorPseudofunctor G).mapNatIso_inv
    (NatIso.op (IsPullback.of_hasPullback S.hom f).overPullbackCompMapIso.symm))

end bunGOver

end

end TauCeti.GroupScheme
