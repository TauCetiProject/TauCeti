/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.MarkedDiagrams.Basic

/-!
# Functorial families of marked diagrams

Let `S` be a contravariant family of simplicial sets with marked edges, indexed by a
category `E`. The marked diagrams on its members with values in a fixed target form a
covariant functor `SSet.markedDiagrams.functor`. A dinatural family of maps
`S x ⊗ M x ⟶ Q` sending marked edges to equivalences is the same as a natural transformation
from `M` to this functor; we construct the latter as `SSet.markedDiagrams.classify`.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294, Section 1.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite

universe u v w

namespace SSet.markedDiagrams

variable {E : Type w} [Category.{v} E] {S S' : Eᵒᵖ ⥤ SSet.{u}}
  {W : ∀ x : E, Set ((S.obj (op x)) _⦋1⦌)} {W' : ∀ x : E, Set ((S'.obj (op x)) _⦋1⦌)}

/-- The marked diagrams on the members of a contravariant family form a covariant functor. -/
@[expose]
def functor (hW : ∀ ⦃x y : E⦄ (g : x ⟶ y), ∀ w ∈ W y, (S.map g.op).app _ w ∈ W x)
    (Q : SSet.{u}) : E ⥤ SSet.{u} where
  obj x := markedDiagrams (W x) Q
  map g := pre Q (S.map g.op) (hW g)
  map_id x := hom_ext (by
    rw [pre_ι, op_id, S.map_id, MonoidalClosed.pre_id, NatTrans.id_app, Category.comp_id,
      Category.id_comp])
  map_comp f g := hom_ext (by
    rw [pre_ι, op_comp, S.map_comp, MonoidalClosed.pre_map, NatTrans.comp_app, Category.assoc,
      pre_ι, pre_ι_assoc])

variable {hW : ∀ ⦃x y : E⦄ (g : x ⟶ y), ∀ w ∈ W y, (S.map g.op).app _ w ∈ W x}
  {hW' : ∀ ⦃x y : E⦄ (g : x ⟶ y), ∀ w ∈ W' y, (S'.map g.op).app _ w ∈ W' x}
  {M N : E ⥤ SSet.{u}} {Q Q' : SSet.{u}}

/-- Restriction along a map of families preserving marked edges. -/
@[expose]
def restrict (i : S' ⟶ S) (hi : ∀ x, ∀ w ∈ W' x, (i.app (op x)).app _ w ∈ W x) (Q : SSet.{u}) :
    functor hW Q ⟶ functor hW' Q where
  app x := pre Q (i.app (op x)) (hi x)
  naturality x y g := hom_ext (by
    change (pre Q (S.map g.op) (hW g) ≫ pre Q (i.app (op y)) (hi y)) ≫ _ =
      (pre Q (i.app (op x)) (hi x) ≫ pre Q (S'.map g.op) (hW' g)) ≫ _
    rw [Category.assoc, Category.assoc, pre_ι, pre_ι, pre_ι_assoc, pre_ι_assoc,
      ← NatTrans.comp_app, ← NatTrans.comp_app, ← MonoidalClosed.pre_map,
      ← MonoidalClosed.pre_map, i.naturality])

/-- Postcomposition with a map of targets. -/
@[expose]
def postcomp (q : Q ⟶ Q') : functor hW Q ⟶ functor hW Q' where
  app x := post (W x) q
  naturality x y g := hom_ext (by
    change (pre Q (S.map g.op) (hW g) ≫ post (W y) q) ≫ _ =
      (post (W x) q ≫ pre Q' (S.map g.op) (hW g)) ≫ _
    rw [Category.assoc, Category.assoc, post_ι, pre_ι, pre_ι_assoc, post_ι_assoc,
      NatTrans.naturality])

lemma restrict_postcomp (i : S' ⟶ S) (hi : ∀ x, ∀ w ∈ W' x, (i.app (op x)).app _ w ∈ W x)
    (q : Q ⟶ Q') :
    restrict (hW := hW) (hW' := hW') i hi Q ≫ postcomp q = postcomp q ≫ restrict i hi Q' := by
  refine NatTrans.ext (funext fun x ↦ hom_ext ?_)
  change (pre Q (i.app (op x)) (hi x) ≫ post (W' x) q) ≫ _ =
    (post (W x) q ≫ pre Q' (i.app (op x)) (hi x)) ≫ _
  rw [Category.assoc, Category.assoc, post_ι, pre_ι, pre_ι_assoc, post_ι_assoc,
    NatTrans.naturality]

/-- The natural transformation classifying a dinatural family of diagrams. -/
@[expose]
def classify (θ : ∀ x : E, S.obj (op x) ⊗ M.obj x ⟶ Q)
    (hθ : ∀ ⦃x y : E⦄ (g : x ⟶ y), S.map g.op ▷ M.obj x ≫ θ x = S.obj (op y) ◁ M.map g ≫ θ y)
    (h : ∀ x, ∀ w ∈ W x, ∀ r, (Edge.mk' ((θ x).app _ (w, r))).IsEquivalence) :
    M ⟶ functor hW Q where
  app x := lift (θ x) (h x)
  naturality x y g := hom_ext (by
    change (M.map g ≫ lift (θ y) (h y)) ≫ _ =
      (lift (θ x) (h x) ≫ pre Q (S.map g.op) (hW g)) ≫ _
    rw [Category.assoc, Category.assoc, pre_ι, lift_ι, lift_ι_assoc, curry_pre_app, hθ,
      curry_natural_left])

lemma classify_app (θ : ∀ x : E, S.obj (op x) ⊗ M.obj x ⟶ Q)
    (hθ : ∀ ⦃x y : E⦄ (g : x ⟶ y), S.map g.op ▷ M.obj x ≫ θ x = S.obj (op y) ◁ M.map g ≫ θ y)
    (h : ∀ x, ∀ w ∈ W x, ∀ r, (Edge.mk' ((θ x).app _ (w, r))).IsEquivalence) (x : E) :
    (classify (hW := hW) θ hθ h).app x = lift (θ x) (h x) := rfl

/-- Natural transformations into the marked diagrams are determined by their underlying
families of diagrams. -/
lemma natTrans_ext {a b : M ⟶ functor hW Q}
    (h : ∀ x, a.app x ≫ (markedDiagrams (W x) Q).ι = b.app x ≫ (markedDiagrams (W x) Q).ι) :
    a = b :=
  NatTrans.ext (funext fun x ↦ hom_ext (h x))

end SSet.markedDiagrams
