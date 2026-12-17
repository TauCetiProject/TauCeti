/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Torsor
public import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange.Sheaf
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Equivalence
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Over

/-!
# The fibres of the stack of torsors under a group scheme

Let `G` be a group scheme over `S`, that is a group object of `Over S`, and let `h_G` be its sheaf
of points on the big fppf site `Over S`. The stack of torsors under `h_G`
(`CategoryTheory.Sheaf.torsorPseudofunctor`) has as fibre over a scheme `T` over `S` the groupoid
`Torsor (h_G.over T)` of torsors under the restriction of `h_G` to the slice site of `Over S` over
`T`. This file identifies this fibre with the groupoid of torsors under the base change
`G_T = G ×_S T`, a group scheme over `T`, for `G` affine over `S`: this is the fibre over `T` of
the classifying stack `BG` (Stacks, Lemma 78.24.1 (044X)).

The comparison has three steps.

* The slice of the big site `Over S` over `T` is equivalent to the big site `Over T.left` of `T`
  (Mathlib's `CategoryTheory.Over.iteratedSliceEquiv`), compatibly with the fppf topologies, so
  restriction along this equivalence is an equivalence of categories of torsors
  (`CategoryTheory.Sheaf.Torsor.isEquivalence_restrictFunctor_inverse`).
* Over `W : Over T.left`, the sections of the restriction of `h_G` are the morphisms
  `(Over.map T.hom).obj W ⟶ G` of schemes over `S`, which correspond to the morphisms
  `W ⟶ G_T` of schemes over `T` by the adjunction `Over.map T.hom ⊣ Over.pullback T.hom`,
  multiplicatively (`TauCeti.GroupScheme.baseChangePointMulEquiv`). So the restriction of `h_G`
  is the sheaf of points of `G_T` (`TauCeti.GroupScheme.uliftYonedaGrpOverIso`, in
  `TauCeti.AlgebraicGeometry.GroupScheme.BaseChange.Sheaf`).
* `G_T` is affine over `T`, so its torsors are the torsors under its sheaf of points
  (`TauCeti.GroupScheme.isEquivalence_toTorsorFunctor`).

The comparison is natural in `T`: for `g : T' ⟶ T` over `S`, the pullback functor of the stack of
torsors corresponds to the restriction of torsors along `Over.map g.left`, on which the sheaf of
points of `G_T` restricts to that of `G_{T'}` (`TauCeti.GroupScheme.uliftYonedaGrpOverMapIso`).

## Main declarations

* `TauCeti.GroupScheme.torsorOverPointsEquivalence`: the fibre over `T` of the stack of torsors is
  equivalent to the torsors under the sheaf of points of `G_T`, for any group scheme `G`.
* `TauCeti.GroupScheme.torsorOverEquivalence`: for `G` affine over `S`, the fibre over `T` of the
  stack of torsors is equivalent to the groupoid of `G_T`-torsors.
* `TauCeti.GroupScheme.torsorOverPointsEquivalenceFunctorIso` and
  `TauCeti.GroupScheme.torsorOverEquivalenceFunctorIso`: their naturality in `T`.

## References

* [Stacks Project, Lemma 78.24.1](https://stacks.math.columbia.edu/tag/044X)
-/

public section

open CategoryTheory Opposite AlgebraicGeometry
open scoped MonObj

universe w u

namespace TauCeti.GroupScheme

open GrothendieckTopology

variable {S : Scheme.{u}} (G : Grp (Over S)) (T : Over S)

/-- **The fibres of the stack of torsors, as torsors of points.** The torsors under the restriction
of the sheaf of points of `G` to the slice of the big fppf site of `S` over `T`, which form the
fibre over `T` of the stack of torsors `CategoryTheory.Sheaf.torsorPseudofunctor`, are equivalent
to the torsors under the sheaf of points of the base change `G_T = G ×_S T` on the big fppf site
of `T`. It restricts torsors along `Over.iteratedSliceEquiv` and identifies the group through
`uliftYonedaGrpOverIso`; it needs no hypothesis on `G`.

The body is exposed so that its functor is, by definition, this restriction followed by
`Sheaf.Torsor.ofIsoFunctor`, as `torsorOverPointsEquivalence_functor` states. -/
@[expose]
noncomputable def torsorOverPointsEquivalence :
    Sheaf.Torsor (((Scheme.fppfTopology.over S).uliftYonedaGrp.{w}.obj G).over T) ≌
      Sheaf.Torsor ((Scheme.fppfTopology.over T.left).uliftYonedaGrp.{w}.obj
        ((Over.pullback T.hom).mapGrp.obj G)) :=
  (Sheaf.Torsor.restrictFunctor (Scheme.fppfTopology.over T.left) T.iteratedSliceEquiv.inverse
    _).asEquivalence.trans (Sheaf.Torsor.congr (uliftYonedaGrpOverIso G T))

/-- The functor of `torsorOverPointsEquivalence` restricts a torsor to the big site of `T` and lets
the sheaf of points of `G_T` act through `uliftYonedaGrpOverIso`. -/
lemma torsorOverPointsEquivalence_functor :
    (torsorOverPointsEquivalence G T).functor =
      Sheaf.Torsor.restrictFunctor (Scheme.fppfTopology.over T.left)
        T.iteratedSliceEquiv.inverse _ ⋙ Sheaf.Torsor.ofIsoFunctor (uliftYonedaGrpOverIso G T) :=
  (rfl)

/-- The functor of `torsorOverPointsEquivalence` keeps the underlying morphisms of sheaves,
restricted to the big site of `T`. -/
@[simp]
lemma torsorOverPointsEquivalence_functor_map_hom {P Q : Sheaf.Torsor
      (((Scheme.fppfTopology.over S).uliftYonedaGrp.{w}.obj G).over T)} (φ : P ⟶ Q) :
    ((torsorOverPointsEquivalence G T).functor.map φ).hom =
      (T.iteratedSliceEquiv.inverse.sheafPushforwardContinuous (Type (max u w))
        (Scheme.fppfTopology.over T.left) ((Scheme.fppfTopology.over S).over T)).map φ.hom :=
  Sheaf.Torsor.restrictMap_hom _ _ φ

section Naturality

variable {T} {T' : Over S} (g : T' ⟶ T)

/-- **Naturality of `torsorOverPointsEquivalence` in `T`.** For `g : T' ⟶ T` over `S`, restricting a
torsor of the fibre over `T` to the fibre over `T'`, which is the pullback functor of the stack of
torsors (`CategoryTheory.Sheaf.torsorPseudofunctor_map_toFunctor`), and then passing to the torsors
of points of `G_{T'}` is isomorphic to passing to the torsors of points of `G_T` and then
restricting along `Over.map g.left`, with the group identified by `uliftYonedaGrpOverMapIso`. The
underlying isomorphisms of sheaves are the restrictions along
`Over.iteratedSliceBackwardNaturalityIso g`. -/
noncomputable def torsorOverPointsEquivalenceFunctorIso :
    Sheaf.Torsor.overMapPullback g ⋙ (torsorOverPointsEquivalence G T').functor ≅
      (torsorOverPointsEquivalence G T).functor ⋙
        Sheaf.Torsor.restrictFunctor (Scheme.fppfTopology.over T'.left) (Over.map g.left) _ ⋙
          Sheaf.Torsor.ofIsoFunctor (uliftYonedaGrpOverMapIso G g) :=
  letI := Functor.isContinuous_comp T'.iteratedSliceBackward (Over.map g)
    (Scheme.fppfTopology.over T'.left) ((Scheme.fppfTopology.over S).over T')
    ((Scheme.fppfTopology.over S).over T)
  letI := Functor.isContinuous_comp (Over.map g.left) T.iteratedSliceBackward
    (Scheme.fppfTopology.over T'.left) (Scheme.fppfTopology.over T.left)
    ((Scheme.fppfTopology.over S).over T)
  let e := Functor.sheafPushforwardContinuousIso (Over.iteratedSliceBackwardNaturalityIso g)
    (Type (max u w)) (Scheme.fppfTopology.over T'.left) ((Scheme.fppfTopology.over S).over T)
  NatIso.ofComponents
    (fun P ↦ Sheaf.Torsor.isoMk (e.app P.sheaf) fun W h p ↦
      -- The section `h` acts through the inverse of `uliftYonedaGrpOverIso` for `T'` before the
      -- restriction, and through `uliftYonedaGrpOverMapIso` and `uliftYonedaGrpOverIso` for `T`
      -- after it.
      (P.map_smul ((Over.iteratedSliceBackwardNaturalityIso g).inv.app W.unop).op _ p).trans
        (congrArg (· • _) (uliftYonedaGrpOverIso_inv_uliftYonedaGrpOverMapIso_inv G g W h).symm))
    -- All functors involved restrict the underlying morphisms of sheaves.
    (fun φ ↦ Sheaf.Torsor.isoMk_hom_naturality _ _ _ _ (by
      rw [Functor.comp_map, Functor.comp_map, Functor.comp_map, Sheaf.Torsor.ofIsoFunctor_map_hom,
        Sheaf.Torsor.restrictFunctor_map, Sheaf.Torsor.restrictMap_hom,
        torsorOverPointsEquivalence_functor_map_hom, torsorOverPointsEquivalence_functor_map_hom,
        Sheaf.Torsor.overMapPullback_map_hom]
      exact e.hom.naturality φ.hom))

/-- Over `W`, the isomorphism `torsorOverPointsEquivalenceFunctorIso G g` restricts sections of `P`
along the inverse of `Over.iteratedSliceBackwardNaturalityIso g`. -/
@[simp]
lemma torsorOverPointsEquivalenceFunctorIso_hom_app_hom_hom_app
    (P : Sheaf.Torsor (((Scheme.fppfTopology.over S).uliftYonedaGrp.{w}.obj G).over T))
    (W : (Over T'.left)ᵒᵖ) :
    ((torsorOverPointsEquivalenceFunctorIso G g).hom.app P).hom.hom.app W =
      P.sheaf.obj.map ((Over.iteratedSliceBackwardNaturalityIso g).inv.app W.unop).op := by
  rw [torsorOverPointsEquivalenceFunctorIso]
  -- The components are built by `Sheaf.Torsor.isoMk`, whose body is not exposed; its source and
  -- target agree with those of the goal only up to unfolding the functors, hence `erw`.
  erw [Sheaf.Torsor.isoMk_hom_hom]
  rfl

/-- Over `W`, the inverse of `torsorOverPointsEquivalenceFunctorIso G g` restricts sections of `P`
along `Over.iteratedSliceBackwardNaturalityIso g`. -/
@[simp]
lemma torsorOverPointsEquivalenceFunctorIso_inv_app_hom_hom_app
    (P : Sheaf.Torsor (((Scheme.fppfTopology.over S).uliftYonedaGrp.{w}.obj G).over T))
    (W : (Over T'.left)ᵒᵖ) :
    ((torsorOverPointsEquivalenceFunctorIso G g).inv.app P).hom.hom.app W =
      P.sheaf.obj.map ((Over.iteratedSliceBackwardNaturalityIso g).hom.app W.unop).op := by
  rw [torsorOverPointsEquivalenceFunctorIso]
  -- The components are built by `Sheaf.Torsor.isoMk`, whose body is not exposed; its source and
  -- target agree with those of the goal only up to unfolding the functors, hence `erw`.
  erw [Sheaf.Torsor.isoMk_inv_hom]
  rfl

end Naturality

variable [IsAffineHom G.X.hom]

/-- **The fibres of the stack of torsors under an affine group scheme.** For a group scheme `G`
affine over `S` and a scheme `T` over `S`, the torsors under the restriction of the sheaf of points
of `G` to the slice of the big fppf site of `S` over `T`, which form the fibre over `T` of the
stack of torsors `CategoryTheory.Sheaf.torsorPseudofunctor`, are equivalent to the torsors under the
base change `G_T = G ×_S T` for the fppf topology of `T`. It is `torsorOverPointsEquivalence`
followed by the inverse of the functor of points, an equivalence because `G_T` is affine over `T`
(`isEquivalence_toTorsorFunctor`). -/
noncomputable def torsorOverEquivalence :
    Sheaf.Torsor (((Scheme.fppfTopology.over S).uliftYonedaGrp.{w}.obj G).over T) ≌
      ((Scheme.fppfTopology.over T.left).torsorProperty
        ((Over.pullback T.hom).mapGrp.obj G)).FullSubcategory :=
  (torsorOverPointsEquivalence G T).trans ((Scheme.fppfTopology.over T.left).toTorsorFunctor.{w}
    ((Over.pullback T.hom).mapGrp.obj G)).asEquivalence.symm

/-- The torsor of points of the `G_T`-torsor attached by `torsorOverEquivalence` to a torsor `P`
under the restriction of the sheaf of points of `G` is the image of `P` by
`torsorOverPointsEquivalence`. -/
noncomputable def torsorOverEquivalenceFunctorCompIso :
    (torsorOverEquivalence G T).functor ⋙
        (Scheme.fppfTopology.over T.left).toTorsorFunctor.{w}
          ((Over.pullback T.hom).mapGrp.obj G) ≅
      (torsorOverPointsEquivalence G T).functor :=
  Functor.isoWhiskerLeft (torsorOverPointsEquivalence G T).functor
    ((Scheme.fppfTopology.over T.left).toTorsorFunctor.{w}
      ((Over.pullback T.hom).mapGrp.obj G)).asEquivalence.counitIso

/-- **Naturality of `torsorOverEquivalence` in `T`.** For `g : T' ⟶ T` over `S`, restricting a
torsor of the fibre over `T` to the fibre over `T'` and then passing to `G_{T'}`-torsors and their
torsors of points is isomorphic to passing to `G_T`-torsors and their torsors of points and then
restricting along `Over.map g.left`, with the group identified by `uliftYonedaGrpOverMapIso`. -/
noncomputable def torsorOverEquivalenceFunctorIso {T' : Over S} (g : T' ⟶ T) :
    Sheaf.Torsor.overMapPullback g ⋙ (torsorOverEquivalence G T').functor ⋙
        (Scheme.fppfTopology.over T'.left).toTorsorFunctor.{w}
          ((Over.pullback T'.hom).mapGrp.obj G) ≅
      (torsorOverEquivalence G T).functor ⋙
        (Scheme.fppfTopology.over T.left).toTorsorFunctor.{w}
          ((Over.pullback T.hom).mapGrp.obj G) ⋙
        Sheaf.Torsor.restrictFunctor (Scheme.fppfTopology.over T'.left) (Over.map g.left) _ ⋙
          Sheaf.Torsor.ofIsoFunctor (uliftYonedaGrpOverMapIso G g) :=
  Functor.isoWhiskerLeft _ (torsorOverEquivalenceFunctorCompIso G T') ≪≫
    torsorOverPointsEquivalenceFunctorIso G g ≪≫
    Functor.isoWhiskerRight (torsorOverEquivalenceFunctorCompIso G T).symm _ ≪≫
    Functor.associator _ _ _

/-- The components of `torsorOverEquivalenceFunctorIso G T g` are those of
`torsorOverPointsEquivalenceFunctorIso G g`, conjugated by the comparisons
`torsorOverEquivalenceFunctorCompIso` for `T'` and `T`. -/
lemma torsorOverEquivalenceFunctorIso_hom_app {T' : Over S} (g : T' ⟶ T)
    (P : Sheaf.Torsor (((Scheme.fppfTopology.over S).uliftYonedaGrp.{w}.obj G).over T)) :
    (torsorOverEquivalenceFunctorIso G T g).hom.app P =
      (torsorOverEquivalenceFunctorCompIso G T').hom.app
          ((Sheaf.Torsor.overMapPullback g).obj P) ≫
        (torsorOverPointsEquivalenceFunctorIso G g).hom.app P ≫
        (Sheaf.Torsor.restrictFunctor (Scheme.fppfTopology.over T'.left) (Over.map g.left) _ ⋙
          Sheaf.Torsor.ofIsoFunctor (uliftYonedaGrpOverMapIso G g)).map
            ((torsorOverEquivalenceFunctorCompIso G T).inv.app P) := by
  simp [torsorOverEquivalenceFunctorIso]

/-- The components of the inverse of `torsorOverEquivalenceFunctorIso G T g` are those of the
inverse of `torsorOverPointsEquivalenceFunctorIso G g`, conjugated by the comparisons
`torsorOverEquivalenceFunctorCompIso` for `T` and `T'`. -/
lemma torsorOverEquivalenceFunctorIso_inv_app {T' : Over S} (g : T' ⟶ T)
    (P : Sheaf.Torsor (((Scheme.fppfTopology.over S).uliftYonedaGrp.{w}.obj G).over T)) :
    (torsorOverEquivalenceFunctorIso G T g).inv.app P =
      (Sheaf.Torsor.restrictFunctor (Scheme.fppfTopology.over T'.left) (Over.map g.left) _ ⋙
          Sheaf.Torsor.ofIsoFunctor (uliftYonedaGrpOverMapIso G g)).map
            ((torsorOverEquivalenceFunctorCompIso G T).hom.app P) ≫
        (torsorOverPointsEquivalenceFunctorIso G g).inv.app P ≫
        (torsorOverEquivalenceFunctorCompIso G T').inv.app
          ((Sheaf.Torsor.overMapPullback g).obj P) := by
  simp [torsorOverEquivalenceFunctorIso]

end TauCeti.GroupScheme
