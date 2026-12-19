/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ShrinkYoneda
public import TauCeti.CategoryTheory.Groupoid.Zigzag
public import TauCeti.CategoryTheory.Sites.Descent.Discrete

/-!
# Pseudofunctors fibred in setoids

A `Cat`-valued pseudofunctor `X` on `LocallyDiscrete Cᵒᵖ` has a presheaf of types
`Pseudofunctor.connectedComponents X`, whose value at `U` is the set of connected components of
the fibre of `X` over `U`: pulling back along `f` is a functor, which preserves zigzags, and the
isomorphisms of `X` for identities and composites identify the components. When these sets are
`w`-small, `X` maps to the discrete pseudofunctor of the shrunk presheaf of components, by the
strong transformation `Pseudofunctor.toConnectedComponents X` sending an object to its component.

Its components are essentially surjective. They are faithful when the fibres of `X` are thin, and
full when they are groupoids, since two objects of a groupoid in the same connected component are
isomorphic. So a pseudofunctor whose fibres are setoids, that is thin groupoids, is equivalent to
the discrete pseudofunctor of a presheaf of types (Stacks, Section 4.39 (04S9), in the language of
categories fibred in setoids). This is how a pseudofunctor on schemes which is representable by
algebraic spaces over an algebraic space is identified with the stack in setoids of a presheaf.

## Main declarations

* `CategoryTheory.Pseudofunctor.connectedComponents`: the presheaf of connected components of the
  fibres of a pseudofunctor.
* `CategoryTheory.Pseudofunctor.toConnectedComponents`: the strong transformation to the discrete
  pseudofunctor of the shrunk presheaf of connected components.
* `CategoryTheory.Pseudofunctor.isEquivalence_toConnectedComponents_app`: its components are
  equivalences when the fibres are thin groupoids.

## References

* [Stacks Project, Section 4.39](https://stacks.math.columbia.edu/tag/04S9)
-/

public section

universe w' w v' u' v u

namespace CategoryTheory.Pseudofunctor

open Opposite
open scoped StrongTrans

attribute [local instance] uliftCategory

variable {C : Type u} [Category.{v} C]

section

variable (X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'})

/-- The presheaf of connected components of the fibres of a pseudofunctor `X`: its value at `U` is
the set of connected components of the fibre of `X` over `U`, and its restriction along `f` is
induced by the pullback functor of `X` along `f`. -/
@[expose] def connectedComponents : Cᵒᵖ ⥤ Type u' where
  obj U := ConnectedComponents (X.obj (.mk U))
  map f := TypeCat.ofHom (X.map f.toLoc).toFunctor.mapConnectedComponents
  map_id U := by
    ext x
    obtain ⟨x, rfl⟩ := _root_.Quotient.exists_rep x
    exact _root_.Quotient.sound (Zigzag.of_hom ((X.mapId (.mk U)).hom.toNatTrans.app x))
  map_comp f g := by
    ext x
    obtain ⟨x, rfl⟩ := _root_.Quotient.exists_rep x
    exact _root_.Quotient.sound (Zigzag.of_hom ((X.mapComp f.toLoc g.toLoc).hom.toNatTrans.app x))

/-- The value of the presheaf of connected components at `U` is the set of connected components of
the fibre over `U`. -/
lemma connectedComponents_obj (U : Cᵒᵖ) :
    (connectedComponents X).obj U = ConnectedComponents (X.obj (.mk U)) :=
  rfl

/-- The restriction of the component of `x` along `f` is the component of the pullback of `x`. -/
@[simp]
lemma connectedComponents_map_mk {U V : Cᵒᵖ} (f : U ⟶ V) (x : X.obj (.mk U)) :
    (connectedComponents X).map f (ConnectedComponents.mk x) =
      ConnectedComponents.mk ((X.map f.toLoc).toFunctor.obj x) :=
  rfl

end

variable (X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, max w w'})
  [FunctorToTypes.Small.{w} (connectedComponents X)]

/-- The strong transformation from a pseudofunctor `X` to the discrete pseudofunctor of the
`w`-small presheaf of connected components of its fibres, sending an object to its connected
component. All its coherence conditions hold because the target fibres are discrete. -/
noncomputable def toConnectedComponents :
    X ⟶ ofPresheaf.{w'} (FunctorToTypes.shrink.{w} (connectedComponents X)) where
  app a := Functor.toCatHom
    { obj x := ⟨⟨equivShrink.{w} ((connectedComponents X).obj a.as) (ConnectedComponents.mk x)⟩⟩
      map φ := ofPresheaf.homMk (X := a.as)
        (congrArg (equivShrink.{w} ((connectedComponents X).obj a.as))
          (_root_.Quotient.sound (Zigzag.of_hom φ)))
      map_id _ := Subsingleton.elim _ _
      map_comp _ _ := Subsingleton.elim _ _ }
  naturality {a b} f := Cat.Hom.isoMk (NatIso.ofComponents
    -- Both sides are the shrunk component of the pullback of `x`.
    (fun x ↦ ofPresheaf.isoMk (X := b.as) (congrArg
      (fun c ↦ equivShrink.{w} ((connectedComponents X).obj b.as)
        ((connectedComponents X).map f.as c))
      ((equivShrink.{w} ((connectedComponents X).obj a.as)).symm_apply_apply
        (ConnectedComponents.mk x)).symm))
    (fun _ ↦ Subsingleton.elim _ _))
  naturality_naturality _ := by ext; exact Subsingleton.elim _ _
  naturality_id _ := by ext; exact Subsingleton.elim _ _
  naturality_comp _ _ := by ext; exact Subsingleton.elim _ _

/-- The transformation `toConnectedComponents X` sends an object to its connected component. -/
@[simp]
lemma objEquiv_toConnectedComponents_app_obj {U : Cᵒᵖ} (x : X.obj (.mk U)) :
    ofPresheaf.objEquiv U (((toConnectedComponents X).app (.mk U)).toFunctor.obj x) =
      equivShrink.{w} ((connectedComponents X).obj U) (ConnectedComponents.mk x) :=
  (rfl)

/-- The components of `toConnectedComponents X` are essentially surjective: every connected
component has an object. -/
instance essSurj_toConnectedComponents_app (a : LocallyDiscrete Cᵒᵖ) :
    ((toConnectedComponents X).app a).toFunctor.EssSurj := by
  refine ⟨fun c ↦ ?_⟩
  obtain ⟨x, hx⟩ := _root_.Quotient.exists_rep
    ((equivShrink.{w} ((connectedComponents X).obj a.as)).symm c.down.as)
  exact ⟨x, ⟨ofPresheaf.isoMk (X := a.as)
    ((Equiv.eq_symm_apply (equivShrink.{w} ((connectedComponents X).obj a.as))).1 hx)⟩⟩

/-- The components of `toConnectedComponents X` are faithful over a thin fibre. -/
instance faithful_toConnectedComponents_app (a : LocallyDiscrete Cᵒᵖ) [Quiver.IsThin (X.obj a)] :
    ((toConnectedComponents X).app a).toFunctor.Faithful :=
  ⟨fun _ ↦ Subsingleton.elim _ _⟩

/-- The components of `toConnectedComponents X` are full over a groupoid fibre: two objects of a
groupoid in the same connected component are isomorphic. -/
instance full_toConnectedComponents_app (a : LocallyDiscrete Cᵒᵖ) [IsGroupoid (X.obj a)] :
    ((toConnectedComponents X).app a).toFunctor.Full := by
  refine ⟨fun {x y} φ ↦ ?_⟩
  have h : ConnectedComponents.mk x = ConnectedComponents.mk y :=
    (equivShrink.{w} ((connectedComponents X).obj a.as)).injective
      (ofPresheaf.eq_of_hom (X := a.as) φ)
  obtain ⟨g⟩ := zigzag_iff_nonempty_hom.1 (_root_.Quotient.exact h)
  exact ⟨g, Subsingleton.elim _ _⟩

/-- **Pseudofunctors fibred in setoids are discrete.** When the fibres of `X` are thin groupoids,
the components of `toConnectedComponents X` are equivalences. -/
instance isEquivalence_toConnectedComponents_app (a : LocallyDiscrete Cᵒᵖ)
    [Quiver.IsThin (X.obj a)] [IsGroupoid (X.obj a)] :
    ((toConnectedComponents X).app a).toFunctor.IsEquivalence where

end CategoryTheory.Pseudofunctor
