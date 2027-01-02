/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.PointwiseEquivalence
public import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Basic

/-!
# Diagrams sending marked edges to equivalences

For a set `W` of edges of a simplicial set `S`, we consider the subcomplex
`markedDiagrams W Q` of `Fun(S, Q)` classifying the families of diagrams `S ⊗ R ⟶ Q`
that send each pair of a marked edge of `S` and an arbitrary edge of `R` to an equivalence.
In the notation of Lurie this is the simplicial set `Map^♯((S, W), Q^♮)`, provided that `W`
contains the degenerate edges and `Q` is a quasicategory.

It is functorial in `S` and `Q`. If the image of a map `K ⟶ S` meets only marked degenerate
edges, restriction along it takes values in the core of `Fun(K, Q)`.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294, Section 1.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite

universe u

namespace SSet

variable {S S' S'' R R' K Q Q' : SSet.{u}}

/-- The families of diagrams on `S` sending every marked edge, paired with any edge of the
parameter, to an equivalence. -/
@[expose]
def markedDiagrams (W : Set (S _⦋1⦌)) (Q : SSet.{u}) : ((ihom S).obj Q).Subcomplex where
  obj k := {h | ∀ d : ⦋1⦌ ⟶ k.unop, ∀ w ∈ W,
    (Edge.mk' (((ihom.ev S).app Q).app _ (w, ((ihom S).obj Q).map d.op h))).IsEquivalence}
  map θ h hh d w hw := by
    have := hh (d ≫ θ.unop) w hw
    rwa [op_comp, Quiver.Hom.op_unop, Functor.map_comp_apply] at this

namespace markedDiagrams

variable {W : Set (S _⦋1⦌)} {W' : Set (S' _⦋1⦌)} {W'' : Set (S'' _⦋1⦌)}

/-- A family of diagrams takes values in the marked diagrams exactly when it sends pairs of
a marked edge and an edge of the parameter to equivalences. -/
lemma range_curry_le_iff (g : S ⊗ R ⟶ Q) :
    Subcomplex.range (curry g) ≤ markedDiagrams W Q ↔
      ∀ w ∈ W, ∀ r : R _⦋1⦌, (Edge.mk' (g.app _ (w, r))).IsEquivalence := by
  have e (w : S _⦋1⦌) (r : R _⦋1⦌) :
      ((ihom.ev S).app Q).app _ (w, (curry g).app _ r) = g.app _ (w, r) :=
    congrArg (fun f : S ⊗ R ⟶ Q ↦ f.app _ (w, r)) (by simp : S ◁ curry g ≫ (ihom.ev S).app Q = g)
  constructor
  · intro h w hw r
    have := h _ ⟨r, rfl⟩ (𝟙 _) w hw
    rwa [op_id, Functor.map_id_apply, e] at this
  · rintro h k _ ⟨r, rfl⟩ d w hw
    rw [← NatTrans.naturality_apply, e]
    exact h w hw _

/-- The map classifying a family of marked diagrams. -/
def lift (g : S ⊗ R ⟶ Q)
    (h : ∀ w ∈ W, ∀ r : R _⦋1⦌, (Edge.mk' (g.app _ (w, r))).IsEquivalence) :
    R ⟶ markedDiagrams W Q :=
  Subcomplex.lift (curry g) ((range_curry_le_iff g).mpr h)

@[reassoc (attr := simp)]
lemma lift_ι (g : S ⊗ R ⟶ Q)
    (h : ∀ w ∈ W, ∀ r : R _⦋1⦌, (Edge.mk' (g.app _ (w, r))).IsEquivalence) :
    lift g h ≫ (markedDiagrams W Q).ι = curry g :=
  Subcomplex.lift_ι _ _

/-- The family classified by a map to the marked diagrams sends marked edges to equivalences. -/
lemma isEquivalence_uncurry (f : R ⟶ markedDiagrams W Q) {w : S _⦋1⦌} (hw : w ∈ W)
    (r : R _⦋1⦌) :
    (Edge.mk' ((uncurry (f ≫ (markedDiagrams W Q).ι)).app _ (w, r))).IsEquivalence := by
  refine (range_curry_le_iff _).mp ?_ w hw r
  rw [curry_uncurry]
  exact (Subfunctor.range_comp_le _ _).trans (Subfunctor.range_ι _).le

private lemma isEquivalence_ι {w : S _⦋1⦌} (hw : w ∈ W)
    (r : (markedDiagrams W Q : SSet) _⦋1⦌) :
    (Edge.mk' ((uncurry (markedDiagrams W Q).ι).app _ (w, r))).IsEquivalence := by
  have := isEquivalence_uncurry (𝟙 (markedDiagrams W Q : SSet)) hw r
  rwa [Category.id_comp] at this

private lemma isEquivalence_pre (b : S' ⟶ S) (hb : ∀ w ∈ W', b.app _ w ∈ W)
    (w : S' _⦋1⦌) (hw : w ∈ W') (r : (markedDiagrams W Q : SSet) _⦋1⦌) :
    (Edge.mk' ((b ▷ _ ≫ uncurry (markedDiagrams W Q).ι).app _ (w, r))).IsEquivalence :=
  isEquivalence_ι (hb w hw) r

variable (Q) in
/-- Restrict marked diagrams along a map preserving the markings. -/
def pre (b : S' ⟶ S) (hb : ∀ w ∈ W', b.app _ w ∈ W) :
    (markedDiagrams W Q : SSet) ⟶ markedDiagrams W' Q :=
  lift (b ▷ _ ≫ uncurry (markedDiagrams W Q).ι) (isEquivalence_pre b hb)

@[reassoc (attr := simp)]
lemma pre_ι (b : S' ⟶ S) (hb : ∀ w ∈ W', b.app _ w ∈ W) :
    pre Q b hb ≫ (markedDiagrams W' Q).ι =
      (markedDiagrams W Q).ι ≫ (MonoidalClosed.pre b).app Q := by
  rw [pre, lift_ι, ← curry_pre_app, curry_uncurry]

private lemma isEquivalence_post (q : Q ⟶ Q') (w : S _⦋1⦌) (hw : w ∈ W)
    (r : (markedDiagrams W Q : SSet) _⦋1⦌) :
    (Edge.mk' ((uncurry (markedDiagrams W Q).ι ≫ q).app _ (w, r))).IsEquivalence :=
  (isEquivalence_ι hw r).mk'_app q

variable (W) in
/-- Postcompose marked diagrams with a map of targets. -/
def post (q : Q ⟶ Q') : (markedDiagrams W Q : SSet) ⟶ markedDiagrams W Q' :=
  lift (uncurry (markedDiagrams W Q).ι ≫ q) (isEquivalence_post q)

@[reassoc (attr := simp)]
lemma post_ι (q : Q ⟶ Q') :
    post W q ≫ (markedDiagrams W Q').ι = (markedDiagrams W Q).ι ≫ (ihom S).map q := by
  rw [post, lift_ι, curry_natural_right, curry_uncurry]

variable {A : SSet.{u}}

/-- Maps to the marked diagrams are determined by the underlying families. -/
lemma hom_ext {f g : A ⟶ markedDiagrams W Q}
    (h : f ≫ (markedDiagrams W Q).ι = g ≫ (markedDiagrams W Q).ι) : f = g :=
  (cancel_mono _).mp h

/-- Restriction along an isomorphism which preserves and reflects the markings is an
isomorphism. -/
lemma isIso_pre (b : S' ⟶ S) [IsIso b] (hb : ∀ w ∈ W', b.app _ w ∈ W)
    (hb' : ∀ w, b.app _ w ∈ W → w ∈ W') : IsIso (pre Q b hb) := by
  have h (w : S _⦋1⦌) (hw : w ∈ W) : (inv b).app _ w ∈ W' := by
    refine hb' _ ?_
    rwa [← NatTrans.comp_app_apply, IsIso.inv_hom_id]
  refine ⟨pre Q (inv b) h, hom_ext ?_, hom_ext ?_⟩
  · rw [Category.assoc, pre_ι, pre_ι_assoc, ← NatTrans.comp_app, ← MonoidalClosed.pre_map,
      IsIso.inv_hom_id, MonoidalClosed.pre_id, NatTrans.id_app, Category.comp_id, Category.id_comp]
  · rw [Category.assoc, pre_ι, pre_ι_assoc, ← NatTrans.comp_app, ← MonoidalClosed.pre_map,
      IsIso.hom_inv_id, MonoidalClosed.pre_id, NatTrans.id_app, Category.comp_id, Category.id_comp]

section Core

variable (Q) [Q.Quasicategory] (d : K ⟶ S)
  (hd : ∀ y : K _⦋0⦌, S.σ 0 (d.app _ y) ∈ W)

/-- When the constant edges in the image of `K` are marked, restriction of marked diagrams
to `K` takes values in the core of the functor quasicategory. -/
def toCore : (markedDiagrams W Q : SSet) ⟶ ((ihom K).obj Q).core :=
  Subcomplex.lift ((markedDiagrams W Q).ι ≫ (MonoidalClosed.pre d).app Q) (by
    rw [range_le_core_iff]
    intro r
    rw [Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt]
    intro y
    refine (Edge.isEquivalence_iff_of_edge_eq ?_).mp (isEquivalence_ι (hd y) r)
    rw [Edge.map_edge, Edge.mk'_edge, Edge.mk'_edge, ← NatTrans.comp_app_apply, Category.assoc,
      pre_app_comp_evalAt, ← curry_uncurry (markedDiagrams W Q).ι, curry_evalAt]
    refine congrArg ((uncurry (markedDiagrams W Q).ι).app _) (Prod.ext ?_ rfl)
    exact (Edge.id_edge _).symm.trans (const_app_one _ r).symm)

@[reassoc (attr := simp)]
lemma toCore_ι : toCore Q d hd ≫ ((ihom K).obj Q).core.ι =
    (markedDiagrams W Q).ι ≫ (MonoidalClosed.pre d).app Q :=
  Subcomplex.lift_ι _ _

end Core

end markedDiagrams

end SSet
