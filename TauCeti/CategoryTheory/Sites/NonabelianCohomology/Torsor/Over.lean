/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete.Transport
public import TauCeti.CategoryTheory.Bicategory.Functor.Pi
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import TauCeti.CategoryTheory.Sites.Descent.StrongTrans
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Restrict
public import TauCeti.CategoryTheory.Sites.Over.Basic
public import TauCeti.CategoryTheory.Sites.PseudofunctorSheafOver

import TauCeti.CategoryTheory.Bicategory.Functor.Cat
import TauCeti.CategoryTheory.Category.Basic

/-!
# Torsors on slice sites and the pseudofunctor of torsors

Let `G` be a sheaf of groups on a site `(C, J)`. For `U : C`, the restriction `G.over U` of `G`
(Mathlib's `CategoryTheory.Sheaf.over`) is a sheaf of groups on the slice site `J.over U`. This
file restricts torsors under `G.over U` along a morphism `a : V ⟶ U` to torsors under `G.over V`
(`CategoryTheory.Sheaf.Torsor.overMapPullback`). This is the restriction of torsors
`CategoryTheory.Sheaf.Torsor.restrict` along the continuous and cocontinuous functor `Over.map a`:
the sheaf is restricted by Mathlib's `GrothendieckTopology.overMapPullback`, and the restriction of
`G.over U` along `Over.map a` is `G.over V` by definition, since the sections of `G.over V` over
`X` and those of `G.over U` over `(Over.map a).obj X` are both the sections of `G` over `X.left`.

The restrictions along identities and composites are identified, up to the identifications of
`Over.mapId` and `Over.mapComp`, by the isomorphisms `Torsor.overMapPullbackId` and
`Torsor.overMapPullbackCompSymm`, whose underlying isomorphisms of sheaves are those of Mathlib's
pseudofunctor `J.pseudofunctorOver (Type w)` of sheaves on slices. They satisfy the coherence
conditions of a pseudofunctor (`Torsor.overMapPullbackCompSymm_assoc`,
`Torsor.overMapPullbackCompSymm_comp_id`, `Torsor.overMapPullbackCompSymm_id_comp`), which gives the
pseudofunctor of torsors `CategoryTheory.Sheaf.torsorPseudofunctor G` with fibre
`Torsor (G.over U)` over `U`. Its fibres are groupoids, and taking the underlying sheaves is a
strong transformation `Sheaf.torsorPseudofunctorForget` to `J.pseudofunctorOver (Type w)`, with
identity naturality isomorphisms. That `torsorPseudofunctor G` is a stack, indeed a gerbe, is
proved in `TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Stack`.

A `G`-torsor `P` on the whole site gives the strong transformation `Torsor.toTorsorPseudofunctor P`
from the terminal pseudofunctor `TauCeti.Stack.terminal` to `torsorPseudofunctor G`, whose component
over `U` picks the restriction of `P` to the slice site over `U`. Restricting it further along
`V ⟶ U` gives the restriction of `P` to the slice over `V` on the nose, and the unit and composition
isomorphisms are identities on these restrictions (`Torsor.overMapPullbackId_hom_app_restrict` and
`Torsor.overMapPullbackCompSymm_hom_app_restrict`), so its naturality isomorphisms are identities.

## Main declarations

* `CategoryTheory.Sheaf.Torsor.overMapPullback`: the restriction of torsors along `V ⟶ U`.
* `CategoryTheory.Sheaf.Torsor.overMapPullbackId` and
  `CategoryTheory.Sheaf.Torsor.overMapPullbackCompSymm`: its unit and composition isomorphisms, with
  their coherence conditions.
* `CategoryTheory.Sheaf.Torsor.trivialOverEndEquiv`: the endomorphisms of the trivial torsor under
  `G.over U` are the sections of `G` over `U`, as monoids. Restriction along `V ⟶ U` corresponds to
  restriction of sections (`Torsor.overMapPullback_map_trivialOverEndEquiv_symm`).
* `CategoryTheory.Sheaf.torsorPseudofunctor`: the pseudofunctor `U ↦ Torsor (G.over U)`.
* `CategoryTheory.Sheaf.torsorPseudofunctor_mapComp'_hom_app_trivial_comp`: the identifications
  `Torsor.restrictTrivialIso` of the pullbacks of the trivial torsor with the trivial torsor are
  compatible with composition, also after transport of the pseudofunctor along equivalences of its
  fibres (`CategoryTheory.Sheaf.isMapCompCompatible_torsorPseudofunctor_transport`).
* `CategoryTheory.Sheaf.torsorPseudofunctorForget`: the strong transformation to the pseudofunctor
  of sheaves on slices that forgets the action.
* `CategoryTheory.Sheaf.Torsor.toTorsorPseudofunctor`: the section of the pseudofunctor of torsors
  given by a torsor on the whole site.

The pseudofunctor of sheaves on slices `J.pseudofunctorOver` is Joël Riou's.
-/

public section

universe w v u

namespace CategoryTheory.Sheaf

open Opposite Bicategory

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

namespace Torsor

variable {G : Sheaf J GrpCat.{w}}

variable {U V W : C}

/-- The restriction of torsors along `a : V ⟶ U`, from torsors under `G.over U` to torsors under
`G.over V`: the restriction `Torsor.restrict` along the continuous and cocontinuous functor
`Over.map a`, on which the sections of `G.over V` over `X`, which are by definition those of
`G.over U` over `(Over.map a).obj X`, act. It lies over the restriction
`J.overMapPullback (Type w) a` of sheaves.

The body is exposed because the sheaf of the restriction is, by definition, the restriction of
the sheaf, and its sections are acted on as sections of `P`; statements about the restriction
apply the action of `P` to them. -/
@[expose] def overMapPullback (a : V ⟶ U) : Torsor (G.over U) ⥤ Torsor (G.over V) :=
  restrictFunctor (J.over V) (Over.map a) (G.over U)

/-- The sheaf of the restriction of a torsor is the restriction of its sheaf. -/
@[simp]
lemma overMapPullback_obj_sheaf (a : V ⟶ U) (P : Torsor (G.over U)) :
    ((overMapPullback a).obj P).sheaf = (J.overMapPullback (Type w) a).obj P.sheaf :=
  (rfl)

/-- The sections of `G` act on the sections of the restriction of a torsor as on the sections of
the torsor over the image under `Over.map a`: the right-hand side is the action of `P` on its
sections over `(Over.map a).obj X`. -/
@[simp]
lemma overMapPullback_obj_smul (a : V ⟶ U) (P : Torsor (G.over U)) {X : Over V}
    (g : (G.over V).obj.obj (op X)) (p : ((overMapPullback a).obj P).sheaf.obj.obj (op X)) :
    g • p = HSMul.hSMul (α := (G.over U).obj.obj (op ((Over.map a).obj X)))
      (β := P.sheaf.obj.obj (op ((Over.map a).obj X))) g p :=
  (rfl)

/-- The underlying morphism of sheaves of the restriction of a morphism of torsors is the
restriction of the underlying morphism of sheaves. -/
@[simp]
lemma overMapPullback_map_hom (a : V ⟶ U) {P Q : Torsor (G.over U)} (φ : P ⟶ Q) :
    ((overMapPullback a).map φ).hom = (J.overMapPullback (Type w) a).map φ.hom :=
  restrictMap_hom (J.over V) (Over.map a) φ

/-- On sections over `T`, the restriction along `a` of a morphism of torsors `φ` is `φ` over
`(Over.map a).obj T`. -/
lemma overMapPullback_map_hom_hom_app (a : V ⟶ U) {P Q : Torsor (G.over U)} (φ : P ⟶ Q)
    (T : (Over V)ᵒᵖ) (p : P.sheaf.obj.obj (op ((Over.map a).obj T.unop))) :
    ((overMapPullback a).map φ).hom.hom.app T p =
      φ.hom.hom.app (op ((Over.map a).obj T.unop)) p :=
  congrArg (fun k : (J.overMapPullback (Type w) a).obj P.sheaf ⟶
    (J.overMapPullback (Type w) a).obj Q.sheaf ↦ k.hom.app T p) (overMapPullback_map_hom a φ)

/-- When `G` is commutative, the restriction along `a : V ⟶ U` of the translation of a torsor by a
compatible family `s` of sections of `G.over U` is the translation of the restricted torsor by the
restriction of `s` along `Over.map a`. -/
@[simp]
lemma overMapPullback_map_translationHom [∀ U, IsMulCommutative (G.obj.obj U)] (a : V ⟶ U)
    (P : Torsor (G.over U)) (s : ((G.over U).obj ⋙ forget GrpCat).sections) :
    (overMapPullback a).map (P.translationHom s) =
      ((overMapPullback a).obj P).translationHom (GrpCat.sectionsPrecomp (Over.map a).op s) :=
  restrictMap_translationHom (J.over V) (Over.map a) P s

/-- Restricting torsors and then taking underlying sheaves is taking underlying sheaves and then
restricting them, through identities. -/
def overMapPullbackCompToSheaf (a : V ⟶ U) :
    overMapPullback a ⋙ toSheaf (G.over V) ≅ toSheaf (G.over U) ⋙ J.overMapPullback (Type w) a :=
  NatIso.ofComponents (fun P ↦ Iso.refl ((J.overMapPullback (Type w) a).obj P.sheaf)) (fun φ ↦
    (Category.comp_id _).trans ((overMapPullback_map_hom a φ).trans (Category.id_comp _).symm))

@[simp]
lemma overMapPullbackCompToSheaf_hom_app (a : V ⟶ U) (P : Torsor (G.over U)) :
    (overMapPullbackCompToSheaf a).hom.app P = 𝟙 ((J.overMapPullback (Type w) a).obj P.sheaf) :=
  (rfl)

@[simp]
lemma overMapPullbackCompToSheaf_inv_app (a : V ⟶ U) (P : Torsor (G.over U)) :
    (overMapPullbackCompToSheaf a).inv.app P = 𝟙 ((J.overMapPullback (Type w) a).obj P.sheaf) :=
  (rfl)

-- The components of the two isomorphisms below are built by `isoMk`. Their naturality, and the
-- lemmas on their underlying morphisms of sheaves, apply `isoMk_hom_naturality`, `isoMk_hom_hom`
-- and `isoMk_inv_hom` up to the definitional identification of the sheaf of a restricted torsor
-- with the restricted sheaf (`overMapPullback_obj_sheaf`).
variable (G) in
/-- The restriction of torsors along an identity is the identity, up to the identifications of
`Over.mapId`. -/
def overMapPullbackId (U : C) : overMapPullback (G := G) (𝟙 U) ≅ 𝟭 _ :=
  NatIso.ofComponents (fun P ↦ isoMk ((J.overMapPullbackId (Type w) U).app P.sheaf)
    (fun X g p ↦ by
      refine ((P.map_smul ((Over.mapId U).inv.app X.unop).op g p).trans (congrArg (· • _) ?_))
      -- The restriction is along a morphism whose underlying morphism of `C` is an identity.
      exact over_obj_map_apply_of_left_eq_id G ((Over.mapId U).inv.app X.unop) rfl g))
    (fun φ ↦ isoMk_hom_naturality _ _ _ _
      (by
        rw [overMapPullback_map_hom]
        exact (J.overMapPullbackId (Type w) U).hom.naturality φ.hom))

variable (G) in
/-- The restriction of torsors along a composite `b ≫ a = ab` is the restriction along `a` followed
by the restriction along `b`, up to the identifications of `Over.map`. The underlying isomorphism
of sheaves is the composition isomorphism `mapComp'` of the pseudofunctor of sheaves on
slices. -/
def overMapPullbackCompSymm (a : V ⟶ U) (b : W ⟶ V) (ab : W ⟶ U) (h : b ≫ a = ab) :
    overMapPullback (G := G) ab ≅ overMapPullback a ⋙ overMapPullback b :=
  let e := (J.pseudofunctorOver (Type w)).mapComp' a.op.toLoc b.op.toLoc ab.op.toLoc
    (Quiver.Hom.op_toLoc_comp_op_toLoc h)
  NatIso.ofComponents (fun P ↦ isoMk ((Cat.Hom.toNatIso e).app P.sheaf) (fun ⟨X⟩ g p ↦ by
      let c : (Over.map a).obj ((Over.map b).obj X) ⟶ (Over.map ab).obj X :=
        Over.homMk (𝟙 X.left) (by simp [← h])
      have key : ((Cat.Hom.toNatIso e).app P.sheaf).hom.hom.app (op X) = P.sheaf.obj.map c.op :=
        GrothendieckTopology.pseudofunctorOver_mapComp'_hom_app b a ab h P.sheaf X
      rw [key]
      exact (P.map_smul c.op g p).trans
        (congrArg (· • _) (over_obj_map_apply_of_left_eq_id (U := U) G _ rfl g))))
    (fun φ ↦ isoMk_hom_naturality _ _ _ _ (by
      rw [overMapPullback_map_hom, Functor.comp_map, overMapPullback_map_hom,
        overMapPullback_map_hom]
      exact e.hom.toNatTrans.naturality φ.hom))

/-- The underlying morphisms of sheaves of `overMapPullbackId` are those of Mathlib's
`GrothendieckTopology.overMapPullbackId`. -/
@[simp]
lemma overMapPullbackId_hom_app_hom (U : C) (P : Torsor (G.over U)) :
    ((overMapPullbackId G U).hom.app P).hom = (J.overMapPullbackId (Type w) U).hom.app P.sheaf :=
  isoMk_hom_hom _ _

/-- On sections, the identity pullback comparison is restriction along `Over.mapId`. -/
lemma overMapPullbackId_hom_app_hom_hom_app (U : C) (P : Torsor (G.over U)) (X : (Over U)ᵒᵖ)
    (p : P.sheaf.obj.obj ((Over.map (𝟙 U)).op.obj X)) :
    ((overMapPullbackId G U).hom.app P).hom.hom.app X p =
      P.sheaf.obj.map ((Over.mapId U).inv.app X.unop).op p := by
  calc
    _ = ((J.overMapPullbackId (Type w) U).hom.app P.sheaf).hom.app X p :=
      congrArg (fun k ↦ k.hom.app X p) (overMapPullbackId_hom_app_hom U P)
    _ = _ := congrArg (fun k ↦ k p)
      (GrothendieckTopology.overMapPullbackId_hom_app_hom_app J (Type w) U P.sheaf X)

/-- The underlying morphisms of sheaves of the inverse of `overMapPullbackId` are those of
Mathlib's `GrothendieckTopology.overMapPullbackId`. -/
@[simp]
lemma overMapPullbackId_inv_app_hom (U : C) (P : Torsor (G.over U)) :
    ((overMapPullbackId G U).inv.app P).hom = (J.overMapPullbackId (Type w) U).inv.app P.sheaf :=
  isoMk_inv_hom _ _

/-- The underlying morphisms of sheaves of `overMapPullbackCompSymm` are the components of the
composition isomorphisms `mapComp'` of the pseudofunctor of sheaves on slices. -/
@[simp]
lemma overMapPullbackCompSymm_hom_app_hom (a : V ⟶ U) (b : W ⟶ V) (ab : W ⟶ U) (h : b ≫ a = ab)
    (P : Torsor (G.over U)) :
    ((overMapPullbackCompSymm G a b ab h).hom.app P).hom =
      ((J.pseudofunctorOver (Type w)).mapComp' a.op.toLoc b.op.toLoc ab.op.toLoc
        (Quiver.Hom.op_toLoc_comp_op_toLoc h)).hom.toNatTrans.app P.sheaf :=
  isoMk_hom_hom _ _

/-- On sections, the composition pullback comparison is restriction along the identification
of the iterated and composite images of the slice object. -/
lemma overMapPullbackCompSymm_hom_app_hom_hom_app (a : V ⟶ U) (b : W ⟶ V) (ab : W ⟶ U)
    (h : b ≫ a = ab) (P : Torsor (G.over U)) (X : (Over W)ᵒᵖ)
    (p : P.sheaf.obj.obj ((Over.map ab).op.obj X)) :
    ((overMapPullbackCompSymm G a b ab h).hom.app P).hom.hom.app X p =
      P.sheaf.obj.map (Over.homMk (𝟙 X.unop.left) (by simp [← h]) :
        (Over.map a).obj ((Over.map b).obj X.unop) ⟶ (Over.map ab).obj X.unop).op p := by
  calc
    _ = (((J.pseudofunctorOver (Type w)).mapComp' a.op.toLoc b.op.toLoc ab.op.toLoc
        (Quiver.Hom.op_toLoc_comp_op_toLoc h)).hom.toNatTrans.app P.sheaf).hom.app X p :=
      congrArg (fun k ↦ k.hom.app X p) (overMapPullbackCompSymm_hom_app_hom a b ab h P)
    _ = _ := congrArg (fun k ↦ k p)
      (GrothendieckTopology.pseudofunctorOver_mapComp'_hom_app b a ab h P.sheaf X.unop)

/-- The underlying morphisms of sheaves of the inverse of `overMapPullbackCompSymm` are the
components of the inverses of the isomorphisms `mapComp'` of the pseudofunctor of sheaves on
slices. -/
@[simp]
lemma overMapPullbackCompSymm_inv_app_hom (a : V ⟶ U) (b : W ⟶ V) (ab : W ⟶ U) (h : b ≫ a = ab)
    (P : Torsor (G.over U)) :
    ((overMapPullbackCompSymm G a b ab h).inv.app P).hom =
      ((J.pseudofunctorOver (Type w)).mapComp' a.op.toLoc b.op.toLoc ab.op.toLoc
        (Quiver.Hom.op_toLoc_comp_op_toLoc h)).inv.toNatTrans.app P.sheaf :=
  isoMk_inv_hom _ _

/-- The composition isomorphisms of the restriction of torsors are associative. -/
lemma overMapPullbackCompSymm_assoc {U₀ U₁ U₂ U₃ : C} (a : U₁ ⟶ U₀) (b : U₂ ⟶ U₁) (c : U₃ ⟶ U₂)
    (ab : U₂ ⟶ U₀) (bc : U₃ ⟶ U₁) (abc : U₃ ⟶ U₀) (hab : b ≫ a = ab) (hbc : c ≫ b = bc)
    (habc : c ≫ ab = abc) (P : Torsor (G.over U₀)) :
    (overMapPullbackCompSymm G ab c abc habc).hom.app P ≫
        (overMapPullback c).map ((overMapPullbackCompSymm G a b ab hab).hom.app P) =
      (overMapPullbackCompSymm G a bc abc (by rw [← hbc, Category.assoc, hab, habc])).hom.app P ≫
        (overMapPullbackCompSymm G b c bc hbc).hom.app ((overMapPullback a).obj P) :=
  hom_ext (by
    simp only [comp_hom, overMapPullback_map_hom, overMapPullbackCompSymm_hom_app_hom]
    exact (J.pseudofunctorOver (Type w)).mapComp'_hom_app_comp_map_mapComp'_hom_app
      a.op.toLoc b.op.toLoc c.op.toLoc ab.op.toLoc bc.op.toLoc abc.op.toLoc
      (Quiver.Hom.op_toLoc_comp_op_toLoc hab)
      (Quiver.Hom.op_toLoc_comp_op_toLoc hbc)
      (Quiver.Hom.op_toLoc_comp_op_toLoc habc)
      P.sheaf)

/-- The unit law of the composition isomorphisms of the restriction of torsors for a composite
`a ≫ 𝟙 U`: the left unit law of the pseudofunctor of sheaves on slices. -/
lemma overMapPullbackCompSymm_comp_id (a : V ⟶ U) (P : Torsor (G.over U)) :
    (overMapPullbackCompSymm G (𝟙 U) a a (Category.comp_id a)).hom.app P ≫
      (overMapPullback a).map ((overMapPullbackId G U).hom.app P) = 𝟙 _ :=
  hom_ext (by
    simp only [comp_hom, overMapPullback_map_hom, overMapPullbackCompSymm_hom_app_hom,
      overMapPullbackId_hom_app_hom, id_hom]
    have := (J.pseudofunctorOver (Type w)).mapComp'_hom_app_comp_map_mapId'_hom_app
      (𝟙 (⟨op U⟩ : LocallyDiscrete Cᵒᵖ)) rfl a.op.toLoc P.sheaf
    rw [Pseudofunctor.mapId'_eq_mapId] at this
    exact this)

/-- The unit law of the composition isomorphisms of the restriction of torsors for a composite
`𝟙 V ≫ a`: the right unit law of the pseudofunctor of sheaves on slices. -/
lemma overMapPullbackCompSymm_id_comp (a : V ⟶ U) (P : Torsor (G.over U)) :
    (overMapPullbackCompSymm G a (𝟙 V) a (Category.id_comp a)).hom.app P ≫
      (overMapPullbackId G V).hom.app ((overMapPullback a).obj P) = 𝟙 _ :=
  hom_ext (by
    simp only [comp_hom, overMapPullbackCompSymm_hom_app_hom,
      overMapPullbackId_hom_app_hom, id_hom]
    have := (J.pseudofunctorOver (Type w)).mapComp'_hom_app_comp_mapId'_hom_app
      (𝟙 (⟨op V⟩ : LocallyDiscrete Cᵒᵖ)) rfl a.op.toLoc P.sheaf
    rw [Pseudofunctor.mapId'_eq_mapId] at this
    exact this)

/-- The restriction along `𝟙 U` of the restriction of `P` to the slice over `U` is the
restriction of `P` itself, and the unit isomorphism of the stack of torsors is the identity
on it. -/
@[simp]
lemma overMapPullbackId_hom_app_restrict (P : Torsor G) (U : C) :
    (overMapPullbackId G U).hom.app (P.restrict (J.over U) (Over.forget U)) = 𝟙 _ := by
  apply hom_ext
  rw [overMapPullbackId_hom_app_hom]
  ext X p
  simp only [restrict_sheaf, Functor.id_obj,
    GrothendieckTopology.overMapPullbackId_hom_app_hom_app,
    Functor.sheafPushforwardContinuous_obj_obj_map, Over.forget_obj, Over.map_obj_left,
    Quiver.Hom.unop_op, Over.forget_map, Over.mapId_inv_app_left, op_id, Functor.map_id, id_hom,
    ObjectProperty.FullSubcategory.id_hom, NatTrans.id_app]
  -- Both sides are the identity of the same set of sections, written with two definitionally
  -- equal descriptions of the slice object.
  rfl

/-- The composition isomorphisms of the stack of torsors are identities on the restrictions of
`P` to the slices. -/
@[simp]
lemma overMapPullbackCompSymm_hom_app_restrict (P : Torsor G) (a : V ⟶ U) (b : W ⟶ V) (ab : W ⟶ U)
    (h : b ≫ a = ab) :
    (overMapPullbackCompSymm G a b ab h).hom.app (P.restrict (J.over U) (Over.forget U)) = 𝟙 _ := by
  apply hom_ext
  rw [overMapPullbackCompSymm_hom_app_hom]
  ext X p
  rw [GrothendieckTopology.pseudofunctorOver_mapComp'_hom_app b a ab h]
  simp only [Cat.Hom.comp_toFunctor, restrict_sheaf,
    Functor.sheafPushforwardContinuous_obj_obj_map, Over.forget_obj, Over.map_obj_left,
    Quiver.Hom.unop_op, Over.forget_map, Over.homMk_left, op_id, Functor.map_id, Functor.comp_obj,
    id_hom, ObjectProperty.FullSubcategory.id_hom, NatTrans.id_app]
  -- As in `overMapPullbackId_hom_app_restrict`.
  rfl

/-- The unit isomorphism of the stack of torsors is the identity on the sections of the trivial
torsor. -/
lemma overMapPullbackId_hom_app_trivial_hom_hom_app (U : C) (T : (Over U)ᵒᵖ)
    (g : G.obj.obj (op T.unop.left)) :
    ((overMapPullbackId G U).hom.app (trivial (G.over U))).hom.hom.app T g = g :=
  -- The trivial torsor under `G.over U` is the restriction of that under `G` by definition.
  congrArg (fun k ↦ k.hom.hom.app T g) (overMapPullbackId_hom_app_restrict (trivial G) U)

/-- The composition isomorphisms of the stack of torsors are the identity on the sections of the
trivial torsor. -/
lemma overMapPullbackCompSymm_hom_app_trivial_hom_hom_app (a : V ⟶ U) (b : W ⟶ V) (ab : W ⟶ U)
    (h : b ≫ a = ab) (T : (Over W)ᵒᵖ) (g : G.obj.obj (op T.unop.left)) :
    ((overMapPullbackCompSymm G a b ab h).hom.app (trivial (G.over U))).hom.hom.app T g = g :=
  -- As in `overMapPullbackId_hom_app_trivial_hom_hom_app`.
  congrArg (fun k ↦ k.hom.hom.app T g) (overMapPullbackCompSymm_hom_app_restrict (trivial G) a b
    ab h)

variable (G U) in
/-- The endomorphisms of the trivial torsor under `G.over U`, with the multiplication
`φ * ψ = ψ ≫ φ`, are the sections `g` of `G` over `U`, acting by right multiplication with `g⁻¹`.
This is `Torsor.trivialEndEquiv` on the slice site. -/
noncomputable def trivialOverEndEquiv : End (trivial (G.over U)) ≃* G.obj.obj (op U) :=
  (trivialEndEquiv (G.over U)).trans (overSectionsMulEquiv G U)

/-- The section given by an endomorphism `φ` of the trivial torsor is the inverse of the image
under `φ` of the unit section over the terminal object `Over.mk (𝟙 U)`. -/
lemma trivialOverEndEquiv_apply (φ : End (trivial (G.over U))) :
    trivialOverEndEquiv G U φ =
      (show G.obj.obj (op U) from
        φ.asHom.hom.hom.app (op (Over.mk (𝟙 U))) (1 : G.obj.obj (op U)))⁻¹ :=
  (overSectionsMulEquiv_apply G U (trivialEndEquiv _ φ)).trans (trivialEndEquiv_apply_val φ _)

/-- The endomorphism of the trivial torsor given by a section `g` is the right multiplication by the
restrictions of `g⁻¹`. -/
@[simp]
lemma trivialOverEndEquiv_symm_apply_asHom_hom_hom_app (g : G.obj.obj (op U)) (T : (Over U)ᵒᵖ)
    (p : G.obj.obj (op T.unop.left)) :
    ((trivialOverEndEquiv G U).symm g).asHom.hom.hom.app T p =
      p * G.obj.map T.unop.hom.op g⁻¹ :=
  (trivialEndEquiv_symm_apply_asHom_hom_hom_app ((overSectionsMulEquiv G U).symm g) T p).trans
    (congrArg (p * ·) ((congrArg (·⁻¹) (overSectionsMulEquiv_symm_apply_val G U g T)).trans
      (map_inv (G.obj.map T.unop.hom.op).hom g).symm))

/-- The restriction along `a : V ⟶ U` of the endomorphism of the trivial torsor under `G.over U`
given by a section `g` of `G` over `U` is, once the restriction of the trivial torsor is identified
with the trivial torsor by `restrictTrivialIso`, the endomorphism given by the restriction of `g`
to `V`. -/
lemma overMapPullback_map_trivialOverEndEquiv_symm (a : V ⟶ U) (g : G.obj.obj (op U)) :
    (restrictTrivialIso (J.over V) (Over.map a) (G.over U)).inv ≫
        (overMapPullback a).map ((trivialOverEndEquiv G U).symm g).asHom ≫
        (restrictTrivialIso (J.over V) (Over.map a) (G.over U)).hom =
      ((trivialOverEndEquiv G V).symm (G.obj.map a.op g)).asHom := by
  ext T p
  -- The composite acts on sections by composing the actions of its factors.
  change (restrictTrivialIso (J.over V) (Over.map a) (G.over U)).hom.hom.hom.app T
      (((overMapPullback a).map ((trivialOverEndEquiv G U).symm g).asHom).hom.hom.app T
        ((restrictTrivialIso (J.over V) (Over.map a) (G.over U)).inv.hom.hom.app T p)) = _
  -- The restriction isomorphisms are the identity on sections, but their sections are those of the
  -- restriction of the trivial torsor, which agree with those of the trivial torsor under
  -- `G.over V` only up to unfolding the restriction, hence `erw`.
  erw [restrictTrivialIso_hom_hom_app, restrictTrivialIso_inv_hom_hom_app]
  refine (overMapPullback_map_hom_hom_app a ((trivialOverEndEquiv G U).symm g).asHom T p).trans
    (((trivialOverEndEquiv_symm_apply_asHom_hom_hom_app g (op ((Over.map a).obj T.unop)) p).trans
      ?_).trans (trivialOverEndEquiv_symm_apply_asHom_hom_hom_app (G.obj.map a.op g) T p).symm)
  -- The slice object `(Over.map a).obj T` has structure morphism `T.hom ≫ a`.
  change (show G.obj.obj (op T.unop.left) from p) * G.obj.map (T.unop.hom ≫ a).op g⁻¹ = _
  rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, map_inv]

end Torsor

variable (G : Sheaf J GrpCat.{w})

/-- **The pseudofunctor of torsors** of a sheaf of groups `G` on `(C, J)`: its fibre over `U` is
the groupoid of torsors under the restriction `G.over U` of `G` to the slice site `J.over U`, and
its pullback along `V ⟶ U` is the restriction of torsors `Torsor.overMapPullback`. It lies over
the pseudofunctor `J.pseudofunctorOver (Type w)` of sheaves on slices
(`Sheaf.torsorPseudofunctorForget`). -/
-- The body is exposed so that the fibre over `U` is definitionally `Torsor (G.over U.as.unop)`.
@[expose] def torsorPseudofunctor : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max u v w, max u v (w + 1)} :=
  LocallyDiscrete.mkCatPseudofunctor (obj := fun U ↦ Cat.of (Torsor (G.over U.unop)))
    (fun f ↦ Torsor.overMapPullback f.unop) (fun U ↦ Torsor.overMapPullbackId G U.unop)
    (fun f g fg h ↦ Torsor.overMapPullbackCompSymm G f.unop g.unop fg.unop (by simp [← h]))
    (fun f g h fg gh fgh hfg hgh hfgh P ↦ Torsor.overMapPullbackCompSymm_assoc f.unop g.unop
      h.unop fg.unop gh.unop fgh.unop (Quiver.Hom.op_inj hfg) (Quiver.Hom.op_inj hgh)
      (Quiver.Hom.op_inj hfgh) P)
    (fun f P ↦ Torsor.overMapPullbackCompSymm_comp_id f.unop P)
    (fun f P ↦ Torsor.overMapPullbackCompSymm_id_comp f.unop P)

/-- The fibre of the pseudofunctor of torsors over `U` is the category of torsors under
`G.over U`. -/
@[simp]
lemma torsorPseudofunctor_obj (U : LocallyDiscrete Cᵒᵖ) :
    (torsorPseudofunctor G).obj U = Cat.of (Torsor (G.over U.as.unop)) :=
  (rfl)

/-- The fibres of the pseudofunctor of torsors are groupoids: every morphism of torsors is an
isomorphism (`Torsor.isIso_hom`). -/
instance (U : LocallyDiscrete Cᵒᵖ) : IsGroupoid ((torsorPseudofunctor G).obj U) :=
  inferInstanceAs (IsGroupoid (Torsor (G.over U.as.unop)))

/-- The pullback functors of the pseudofunctor of torsors are the restrictions of torsors. -/
@[simp]
lemma torsorPseudofunctor_map_toFunctor {U V : LocallyDiscrete Cᵒᵖ} (f : U ⟶ V) :
    ((torsorPseudofunctor G).map f).toFunctor = Torsor.overMapPullback f.as.unop :=
  (rfl)

/-- The pullback of a morphism of torsors lies over the pullback of its underlying morphism of
sheaves. -/
lemma torsorPseudofunctor_map_toFunctor_map_hom {U V : LocallyDiscrete Cᵒᵖ} (f : U ⟶ V)
    {P Q : Torsor (G.over U.as.unop)} (φ : P ⟶ Q) :
    Torsor.Hom.hom (((torsorPseudofunctor G).map f).toFunctor.map φ) =
      ((J.pseudofunctorOver (Type w)).map f).toFunctor.map φ.hom :=
  Torsor.overMapPullback_map_hom f.as.unop φ

/-- The unit isomorphisms `mapId` of the pseudofunctor of torsors lie over those of the
pseudofunctor of sheaves on slices. -/
@[simp]
lemma torsorPseudofunctor_mapId_hom_app_hom (U : LocallyDiscrete Cᵒᵖ)
    (P : Torsor (G.over U.as.unop)) :
    (((torsorPseudofunctor G).mapId U).hom.toNatTrans.app P).hom =
      ((J.pseudofunctorOver (Type w)).mapId U).hom.toNatTrans.app P.sheaf :=
  Torsor.overMapPullbackId_hom_app_hom U.as.unop P

/-- The inverses of the unit isomorphisms `mapId` of the pseudofunctor of torsors lie over those
of the pseudofunctor of sheaves on slices. -/
@[simp]
lemma torsorPseudofunctor_mapId_inv_app_hom (U : LocallyDiscrete Cᵒᵖ)
    (P : Torsor (G.over U.as.unop)) :
    (((torsorPseudofunctor G).mapId U).inv.toNatTrans.app P).hom =
      ((J.pseudofunctorOver (Type w)).mapId U).inv.toNatTrans.app P.sheaf :=
  Torsor.overMapPullbackId_inv_app_hom U.as.unop P

/-- The composition isomorphisms `mapComp'` of the pseudofunctor of torsors lie over those of the
pseudofunctor of sheaves on slices. -/
@[simp]
lemma torsorPseudofunctor_mapComp'_hom_app_hom {U V W : LocallyDiscrete Cᵒᵖ} (f : U ⟶ V)
    (g : V ⟶ W) (fg : U ⟶ W) (h : f ≫ g = fg) (P : Torsor (G.over U.as.unop)) :
    (((torsorPseudofunctor G).mapComp' f g fg h).hom.toNatTrans.app P).hom =
      ((J.pseudofunctorOver (Type w)).mapComp' f g fg h).hom.toNatTrans.app P.sheaf := by
  subst h
  rw [Pseudofunctor.mapComp'_eq_mapComp]
  exact Torsor.overMapPullbackCompSymm_hom_app_hom f.as.unop g.as.unop (f ≫ g).as.unop rfl P

/-- The inverses of the composition isomorphisms `mapComp'` of the pseudofunctor of torsors lie
over those of the pseudofunctor of sheaves on slices. -/
@[simp]
lemma torsorPseudofunctor_mapComp'_inv_app_hom {U V W : LocallyDiscrete Cᵒᵖ} (f : U ⟶ V)
    (g : V ⟶ W) (fg : U ⟶ W) (h : f ≫ g = fg) (P : Torsor (G.over U.as.unop)) :
    (((torsorPseudofunctor G).mapComp' f g fg h).inv.toNatTrans.app P).hom =
      ((J.pseudofunctorOver (Type w)).mapComp' f g fg h).inv.toNatTrans.app P.sheaf := by
  subst h
  rw [Pseudofunctor.mapComp'_eq_mapComp]
  exact Torsor.overMapPullbackCompSymm_inv_app_hom f.as.unop g.as.unop (f ≫ g).as.unop rfl P

variable {G} in
/-- The identifications `Torsor.restrictTrivialIso` of the pullbacks of the trivial torsor with the
trivial torsor are compatible with the composition isomorphisms of the pseudofunctor of torsors. -/
lemma torsorPseudofunctor_mapComp'_hom_app_trivial_comp {U V W : C} (a : V ⟶ U) (b : W ⟶ V)
    (ab : W ⟶ U) (h : b ≫ a = ab) :
    ((torsorPseudofunctor G).mapComp' a.op.toLoc b.op.toLoc ab.op.toLoc
          (Quiver.Hom.op_toLoc_comp_op_toLoc h)).hom.toNatTrans.app (Torsor.trivial (G.over U)) ≫
        ((torsorPseudofunctor G).map b.op.toLoc).toFunctor.map
          (Torsor.restrictTrivialIso (J.over V) (Over.map a) (G.over U)).hom ≫
        (Torsor.restrictTrivialIso (J.over W) (Over.map b) (G.over V)).hom =
      (Torsor.restrictTrivialIso (J.over W) (Over.map ab) (G.over U)).hom := by
  have hc : ((torsorPseudofunctor G).mapComp' a.op.toLoc b.op.toLoc ab.op.toLoc
        (Quiver.Hom.op_toLoc_comp_op_toLoc h)).hom.toNatTrans.app (Torsor.trivial (G.over U)) =
      (Torsor.overMapPullbackCompSymm G a b ab h).hom.app (Torsor.trivial (G.over U)) :=
    Torsor.hom_ext ((torsorPseudofunctor_mapComp'_hom_app_hom G _ _ _ _ _).trans
      (Torsor.overMapPullbackCompSymm_hom_app_hom a b ab h _).symm)
  -- In `hc` and here, the pullback functors of `torsorPseudofunctor G` are written as the functors
  -- `Torsor.overMapPullback`, which they are by definition (`torsorPseudofunctor_map_toFunctor`).
  refine (congrArg (· ≫ _) hc).trans (Torsor.hom_ext ?_)
  ext T p
  -- All the morphisms are the identity on sections. The equations are composed as terms, because
  -- the sections of the restrictions of the trivial torsor agree with those of the trivial torsor
  -- only up to unfolding the restriction.
  refine (Torsor.restrictTrivialIso_hom_hom_app (J.over W) (Over.map b) T _).trans ?_
  refine (Torsor.overMapPullback_map_hom_hom_app b _ T _).trans ?_
  refine (Torsor.restrictTrivialIso_hom_hom_app (J.over V) (Over.map a) _ _).trans ?_
  exact (Torsor.overMapPullbackCompSymm_hom_app_trivial_hom_hom_app a b ab h T p).trans
    (Torsor.restrictTrivialIso_hom_hom_app (J.over W) (Over.map ab) T p).symm

variable {G} in
/-- Let `e U` be equivalences between the categories of torsors under `G.over U` and categories
`P U`. In the pseudofunctor `U ↦ P U`, the pullback of the image of the trivial torsor is identified
with the image of the trivial torsor by the unit of `e` and `Torsor.restrictTrivialIso`. These
identifications are compatible with composition. -/
lemma isMapCompCompatible_torsorPseudofunctor_transport {P : C → Type*} [∀ U, Category* (P U)]
    (e : ∀ U : C, Equivalence (Torsor (G.over U)) (P U)) :
    ((torsorPseudofunctor G).transport (P := fun U ↦ P U.unop)
        fun U ↦ e U.unop).IsMapCompCompatible
      (fun U ↦ (e U).functor.obj (Torsor.trivial (G.over U)))
      (fun {U V} a ↦ (e V).functor.mapIso
        ((Torsor.overMapPullback a).mapIso ((e U).unitIso.app _).symm ≪≫
          Torsor.restrictTrivialIso (J.over V) (Over.map a) (G.over U))) :=
  -- The objects and isomorphisms are those of the general lemma on `Pseudofunctor.transport`, by
  -- definition: its equivalences `Pseudofunctor.transport.equivalence` are the `e U`, the pullback
  -- functors of `torsorPseudofunctor G` are the functors `Torsor.overMapPullback a`
  -- (`torsorPseudofunctor_map_toFunctor`), and the morphism underlying the image of a composite of
  -- isomorphisms is the image of the composite morphism (`Functor.mapIso_hom`, `Iso.trans_hom`).
  ⟨fun _ _ _ a b ab h ↦ Pseudofunctor.transport_mapComp'_hom_toNatTrans_app_comp_map_comp
    _ _ _ _ _ _ _ (torsorPseudofunctor_mapComp'_hom_app_trivial_comp a b ab
      (Quiver.Hom.op_inj (congrArg Discrete.as h)))⟩

/-- The ordinary composition isomorphisms lie over those of sheaves on slices. -/
@[simp]
lemma torsorPseudofunctor_mapComp_hom_app_hom {U V W : LocallyDiscrete Cᵒᵖ} (f : U ⟶ V)
    (g : V ⟶ W) (P : Torsor (G.over U.as.unop)) :
    (((torsorPseudofunctor G).mapComp f g).hom.toNatTrans.app P).hom =
      ((J.pseudofunctorOver (Type w)).mapComp f g).hom.toNatTrans.app P.sheaf := by
  simpa only [Pseudofunctor.mapComp'_eq_mapComp] using
    torsorPseudofunctor_mapComp'_hom_app_hom G f g (f ≫ g) rfl P

/-- The inverse ordinary composition isomorphisms lie over those of sheaves on slices. -/
@[simp]
lemma torsorPseudofunctor_mapComp_inv_app_hom {U V W : LocallyDiscrete Cᵒᵖ} (f : U ⟶ V)
    (g : V ⟶ W) (P : Torsor (G.over U.as.unop)) :
    (((torsorPseudofunctor G).mapComp f g).inv.toNatTrans.app P).hom =
      ((J.pseudofunctorOver (Type w)).mapComp f g).inv.toNatTrans.app P.sheaf := by
  simpa only [Pseudofunctor.mapComp'_eq_mapComp] using
    torsorPseudofunctor_mapComp'_inv_app_hom G f g (f ≫ g) rfl P

/-- The forgetful strong transformation from the pseudofunctor of torsors to the pseudofunctor of
sheaves on slices: its components send a torsor to its underlying sheaf, and its naturality
isomorphisms are identities. -/
-- The body is exposed so that the components of the image of a torsor are its underlying sheaf
-- by definition, which the descent data of torsors use.
@[expose] def torsorPseudofunctorForget :
    Pseudofunctor.StrongTrans (torsorPseudofunctor G) (J.pseudofunctorOver (Type w)) :=
  Pseudofunctor.StrongTrans.ofComponents (F := torsorPseudofunctor G)
    (H := J.pseudofunctorOver (Type w))
    (fun U ↦ Torsor.toSheaf (G.over U.as.unop))
    (fun f ↦ Torsor.overMapPullbackCompToSheaf f.as.unop)
    -- The naturality isomorphisms are identities (`overMapPullbackCompToSheaf_hom_app`).
    (fun U P ↦ (congrArg (· ≫ _) (Torsor.overMapPullbackCompToSheaf_hom_app _ P)).trans
      ((Category.id_comp _).trans (torsorPseudofunctor_mapId_hom_app_hom G U P).symm))
    (fun f g P ↦ by
      refine Category.comp_eq_comp_comp_of_eq_id (Torsor.overMapPullbackCompToSheaf_hom_app _ P)
        (Torsor.overMapPullbackCompToSheaf_hom_app _ _) ?_
        (torsorPseudofunctor_mapComp_hom_app_hom G f g P)
      rw [Torsor.overMapPullbackCompToSheaf_hom_app _ P]
      exact Functor.map_id _ _)

/-- The components of the forgetful strong transformation send a torsor to its sheaf. -/
@[simp]
lemma torsorPseudofunctorForget_app_toFunctor (U : LocallyDiscrete Cᵒᵖ) :
    ((torsorPseudofunctorForget G).app U).toFunctor = Torsor.toSheaf (G.over U.as.unop) :=
  (rfl)

/-- The naturality isomorphisms of the forgetful strong transformation are identities. -/
@[simp]
lemma torsorPseudofunctorForget_naturality_hom_toNatTrans_app {U V : LocallyDiscrete Cᵒᵖ}
    (f : U ⟶ V) (P : Torsor (G.over U.as.unop)) :
    ((torsorPseudofunctorForget G).naturality f).hom.toNatTrans.app P =
      𝟙 ((J.overMapPullback (Type w) f.as.unop).obj P.sheaf) :=
  (rfl)

/-- The inverse naturality isomorphisms of the forgetful strong transformation are identities. -/
@[simp]
lemma torsorPseudofunctorForget_naturality_inv_toNatTrans_app {U V : LocallyDiscrete Cᵒᵖ}
    (f : U ⟶ V) (P : Torsor (G.over U.as.unop)) :
    ((torsorPseudofunctorForget G).naturality f).inv.toNatTrans.app P =
      𝟙 ((J.overMapPullback (Type w) f.as.unop).obj P.sheaf) :=
  (rfl)

/-- Forgetting the actions sends a morphism between restrictions of torsors to its underlying
morphism of sheaves, since the naturality isomorphisms of `torsorPseudofunctorForget` are
identities. -/
@[simp]
lemma torsorPseudofunctorForget_mapPullHom {X₁ X₂ Y : C}
    {P : (torsorPseudofunctor G).obj (.mk (op X₁))} {Q : (torsorPseudofunctor G).obj (.mk (op X₂))}
    {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂}
    (φ : ((torsorPseudofunctor G).map f₁.op.toLoc).toFunctor.obj P ⟶
      ((torsorPseudofunctor G).map f₂.op.toLoc).toFunctor.obj Q) :
    (torsorPseudofunctorForget G).mapPullHom φ = φ.hom := by
  rw [Pseudofunctor.StrongTrans.mapPullHom_def,
    torsorPseudofunctorForget_naturality_inv_toNatTrans_app G f₁.op.toLoc P,
    torsorPseudofunctorForget_naturality_hom_toNatTrans_app G f₂.op.toLoc Q]
  -- The forgetful transformation sends morphisms to their underlying morphisms of sheaves.
  exact (Category.id_comp _).trans (Category.comp_id _)

variable {G} (P : Torsor G)

/-- **The section of the stack of torsors given by a torsor.** A `G`-torsor `P` is the strong
transformation from the terminal pseudofunctor to `torsorPseudofunctor G` whose component over `U`
is the restriction of `P` to the slice site over `U`. The restriction of the restriction of `P` to
`U` along `V ⟶ U` is the restriction of `P` to `V`, so its naturality isomorphisms are
identities. -/
-- The body is exposed so that the component over `U` is, by definition, the restriction of `P`,
-- which the objects of the 2-fibre products of this transformation use.
@[expose] noncomputable def Torsor.toTorsorPseudofunctor :
    Pseudofunctor.StrongTrans (TauCeti.Stack.terminal.{max u v (w + 1), max u v w} (C := C))
      (torsorPseudofunctor G) :=
  TauCeti.Stack.terminal.point (K := torsorPseudofunctor G)
    (fun U ↦ P.restrict (J.over U.as.unop) (Over.forget U.as.unop))
    (fun {_ V} _ ↦ Iso.refl (P.restrict (J.over V.as.unop) (Over.forget V.as.unop)))
    (fun _ ↦ (Category.id_comp _).trans (Torsor.overMapPullbackId_hom_app_restrict P _))
    (fun {_ V _} f g ↦ by
      refine (Category.id_comp _).trans ((Torsor.overMapPullbackCompSymm_hom_app_restrict P
        f.as.unop g.as.unop (f ≫ g).as.unop rfl).trans ?_)
      -- The pullback functors of `torsorPseudofunctor G` are `Torsor.overMapPullback` only by
      -- definition.
      change 𝟙 _ = 𝟙 _ ≫ (Torsor.overMapPullback g.as.unop).map
        (𝟙 (P.restrict (J.over V.as.unop) (Over.forget V.as.unop)))
      rw [Functor.map_id, Category.id_comp])

/-- The component over `U` of the section given by `P` is the restriction of `P` to the slice site
over `U`. -/
@[simp]
lemma Torsor.toTorsorPseudofunctor_app_toFunctor_obj (U : LocallyDiscrete Cᵒᵖ)
    (x : TauCeti.Stack.terminal.{max u v (w + 1), max u v w}.obj U) :
    (P.toTorsorPseudofunctor.app U).toFunctor.obj x =
      P.restrict (J.over U.as.unop) (Over.forget U.as.unop) :=
  (rfl)

/-- The naturality isomorphisms of the section given by `P` are identities. -/
@[simp]
lemma Torsor.toTorsorPseudofunctor_naturality_hom_toNatTrans_app {U V : LocallyDiscrete Cᵒᵖ}
    (f : U ⟶ V) (x : TauCeti.Stack.terminal.{max u v (w + 1), max u v w}.obj U) :
    (P.toTorsorPseudofunctor.naturality f).hom.toNatTrans.app x =
      𝟙 (P.restrict (J.over V.as.unop) (Over.forget V.as.unop)) :=
  (rfl)

/-- The section given by `P` sends every morphism of the terminal pseudofunctor to an identity. -/
@[simp]
lemma Torsor.toTorsorPseudofunctor_app_toFunctor_map (U : LocallyDiscrete Cᵒᵖ)
    {x y : TauCeti.Stack.terminal.{max u v (w + 1), max u v w}.obj U} (g : x ⟶ y) :
    (P.toTorsorPseudofunctor.app U).toFunctor.map g =
      𝟙 (P.restrict (J.over U.as.unop) (Over.forget U.as.unop)) :=
  (rfl)

/-- The inverse naturality isomorphisms of the section given by `P` are identities. -/
@[simp]
lemma Torsor.toTorsorPseudofunctor_naturality_inv_toNatTrans_app {U V : LocallyDiscrete Cᵒᵖ}
    (f : U ⟶ V) (x : TauCeti.Stack.terminal.{max u v (w + 1), max u v w}.obj U) :
    (P.toTorsorPseudofunctor.naturality f).inv.toNatTrans.app x =
      𝟙 (P.restrict (J.over V.as.unop) (Over.forget V.as.unop)) :=
  (rfl)

end CategoryTheory.Sheaf
