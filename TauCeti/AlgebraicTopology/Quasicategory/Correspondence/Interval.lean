/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.Order.Interval.Basic

/-!
# The interval diagrams indexing correspondences

The nerves of nonempty subintervals of finite ordinals ordered by reverse inclusion
form a cosimplicial object. In degree one, giving a map to a simplicial set amounts to
giving a pair of edges with common source. The two edges are the legs of a span.

## References

* C. Heyer, L. Mann, *6-Functor Formalisms and Smooth Representations*, §2.2.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace SSet

namespace corr

/-- The poset of nonempty subintervals of a finite ordinal, ordered by reverse inclusion. -/
abbrev Index (n : SimplexCategory) := ULift.{u} (NonemptyInterval (Fin (n.len + 1)))ᵒᵈ

/-- The interval posets form a cosimplicial simplicial set by taking nerves. -/
def shape : CosimplicialObject SSet.{u} where
  obj n := nerve (Index n)
  map f := nerveMap (Monotone.functor
    (show Monotone (fun i : Index _ ↦
      ULift.up.{u} (OrderDual.toDual ((OrderDual.ofDual i.down).map f.toOrderHom))) from
      fun _ _ h ↦ ⟨f.toOrderHom.monotone h.1, f.toOrderHom.monotone h.2⟩))
  map_id _ := rfl
  map_comp _ _ := rfl

variable {n m : SimplexCategory}

/-- The interval with the specified endpoints. -/
def interval (i j : Fin (n.len + 1)) (h : i ≤ j) : Index.{u} n :=
  ULift.up (OrderDual.toDual (NonemptyInterval.mk (i, j) h))

/-- The horizontal edge with fixed upper endpoint `j`. -/
def horizontal (a : ⦋1⦌ ⟶ n) (j : Fin (n.len + 1)) (h : a.toOrderHom 1 ≤ j) :
    Δ[1] ⟶ shape.{u}.obj n where
  app _ := ↾fun x ↦ (show Monotone (fun i ↦ interval (n := n)
    (a.toOrderHom (x.down.toOrderHom i)) j
    ((a.toOrderHom.monotone (Fin.le_last _)).trans h)) from
    fun _ _ e ↦ ⟨a.toOrderHom.monotone (x.down.toOrderHom.monotone e), le_rfl⟩).functor
  naturality _ _ _ := rfl

/-- The coordinate rectangle indexed by a pair of weakly increasing edges `a`, `b`
with `a 1 ≤ b 0`. Its initial vertex has endpoints `a 0` and `b 1`. -/
def rect (a b : ⦋1⦌ ⟶ n) (h : a.toOrderHom 1 ≤ b.toOrderHom 0) :
    Δ[1] ⊗ Δ[1] ⟶ shape.{u}.obj n where
  app _ := ↾fun x ↦ (show Monotone (fun i ↦ interval (n := n)
    (a.toOrderHom (x.1.down.toOrderHom i)) (b.toOrderHom (x.2.down.toOrderHom i).rev)
    ((a.toOrderHom.monotone (Fin.le_last _)).trans
      (h.trans (b.toOrderHom.monotone (Fin.zero_le _))))) from
    fun _ _ e ↦ ⟨a.toOrderHom.monotone (x.1.down.toOrderHom.monotone e),
      b.toOrderHom.monotone (Fin.rev_le_rev.mpr (x.2.down.toOrderHom.monotone e))⟩).functor
  naturality _ _ _ := rfl

variable {C : SSet.{u}}

/-- Projection to the lower endpoint. -/
def lower (n : SimplexCategory) : shape.{u}.obj n ⟶ stdSimplex.obj n where
  app _ := ↾fun s ↦ stdSimplex.objMk
    ⟨fun i ↦ (OrderDual.ofDual (s.obj i).down).fst, fun _ _ e ↦ (s.monotone e).1⟩
  naturality _ _ _ := rfl

/-- Projection to the upper endpoint, with reversed numbering. -/
def upper (n : SimplexCategory) : shape.{u}.obj n ⟶ stdSimplex.obj n where
  app _ := ↾fun s ↦ stdSimplex.objMk
    ⟨fun i ↦ (OrderDual.ofDual (s.obj i).down).snd.rev,
      fun _ _ e ↦ Fin.rev_le_rev.mpr (s.monotone e).2⟩
  naturality _ _ _ := rfl

/-- A chain of intervals is determined by the two chains of endpoints. -/
lemma ext_interval {d : SimplexCategoryᵒᵖ} {x y : (shape.{u}.obj n).obj d}
    (hl : (lower n).app d x = (lower n).app d y)
    (hu : (upper n).app d x = (upper n).app d y) : x = y := by
  refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  apply ULift.ext
  apply OrderDual.ofDual.injective
  apply NonemptyInterval.toProd_injective
  exact Prod.ext (congrArg (fun f ↦ f.down.toOrderHom i) hl)
    (Fin.rev_injective (congrArg (fun f ↦ f.down.toOrderHom i) hu))

/-- The left leg, from the full interval to the singleton at zero. -/
def left : Δ[1] ⟶ shape.{u}.obj ⦋1⦌ where
  app _ := ↾fun x ↦ (show Monotone (fun i ↦ interval (n := ⦋1⦌)
    0 (x.down.toOrderHom i).rev (Fin.zero_le _)) from fun _ _ e ↦
    ⟨le_rfl, Fin.rev_le_rev.mpr (x.down.toOrderHom.monotone e)⟩).functor
  naturality _ _ _ := rfl

/-- The right leg, from the full interval to the singleton at one. -/
def right : Δ[1] ⟶ shape.{u}.obj ⦋1⦌ := horizontal (𝟙 _) 1 le_rfl

lemma upper_left {d} (x : Δ[1].obj d) :
    (upper ⦋1⦌).app d (left.app d x) = x := by
  apply stdSimplex.objEquiv.injective
  ext i : 3
  exact Fin.rev_rev (x.down.toOrderHom i)

lemma lower_right {d} (x : Δ[1].obj d) :
    (lower ⦋1⦌).app d (right.app d x) = x := by
  apply stdSimplex.objEquiv.injective
  ext i : 3
  rfl

/-- Every chain of intervals in `[1]` factors through one leg of the span. -/
lemma joint_surjective {d : SimplexCategoryᵒᵖ} (x : (shape.{u}.obj ⦋1⦌).obj d) :
    (∃ t, left.app d t = x) ∨ (∃ t, right.app d t = x) := by
  let i := Fin.last d.unop.len
  let I := OrderDual.ofDual (x.obj i).down
  have h : I.fst = 0 ∨ I.snd = 1 :=
    (by decide : ∀ i j : Fin 2, i ≤ j → i = 0 ∨ j = 1) _ _ I.fst_le_snd
  rcases h with h | h
  · left
    refine ⟨(upper ⦋1⦌).app d x, ?_⟩
    refine CategoryTheory.Functor.ext (fun j ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    apply ULift.ext
    apply OrderDual.ofDual.injective
    apply NonemptyInterval.toProd_injective
    exact Prod.ext (le_antisymm (Fin.zero_le _) ((x.monotone (Fin.le_last j)).1.trans_eq h))
      (Fin.rev_rev _)
  · right
    refine ⟨(lower ⦋1⦌).app d x, ?_⟩
    refine CategoryTheory.Functor.ext (fun j ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    apply ULift.ext
    apply OrderDual.ofDual.injective
    apply NonemptyInterval.toProd_injective
    exact Prod.ext rfl (le_antisymm (le_trans (le_of_eq h.symm)
      (x.monotone (Fin.le_last j)).2) (Fin.le_last _))

/-- Two diagrams on the intervals of `[1]` agree if they agree on the legs. -/
lemma leg_ext {s t : shape.obj ⦋1⦌ ⟶ C} (hl : left ≫ s = left ≫ t)
    (hr : right ≫ s = right ≫ t) : s = t := by
  refine NatTrans.ext (funext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  rcases joint_surjective x with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · exact ConcreteCategory.congr_hom (congr_app hl d) y
  · exact ConcreteCategory.congr_hom (congr_app hr d) y

private lemma agree {l r : Δ[1] ⟶ C}
    (h : stdSimplex.δ 1 ≫ l = stdSimplex.δ 1 ≫ r)
    {d : SimplexCategoryᵒᵖ} {t u : Δ[1].obj d}
    (e : left.app d t = right.app d u) : l.app d t = r.app d u := by
  let z : Δ[0].obj d := stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)
  have ht : t = (stdSimplex.δ 1).app d z := by
    calc
      _ = (upper ⦋1⦌).app d (left.app d t) :=
        (upper_left t).symm
      _ = _ := by rw [e]; rfl
  have hu : u = (stdSimplex.δ 1).app d z := by
    calc
      _ = (lower ⦋1⦌).app d (right.app d u) :=
        (lower_right u).symm
      _ = _ := by rw [← e]; rfl
  rw [ht, hu]
  exact ConcreteCategory.congr_hom (congr_app h d) z

/-- Glue a pair of edges at their common source. -/
lemma exists_diagram {l r : Δ[1] ⟶ C} (h : stdSimplex.δ 1 ≫ l = stdSimplex.δ 1 ≫ r) :
    ∃ s : shape.obj ⦋1⦌ ⟶ C, left ≫ s = l ∧ right ≫ s = r := by
  classical
  let f (d : SimplexCategoryᵒᵖ) (x : (shape.obj ⦋1⦌).obj d) : C.obj d :=
    if e : ∃ t, left.app d t = x then l.app d e.choose else r.app d ((lower _).app d x)
  have hl (d) (t : Δ[1].obj d) : f d (left.app d t) = l.app d t := by
    have e : ∃ y, left.app d y = left.app d t := ⟨t, rfl⟩
    dsimp only [f]
    rw [dite_eq_left e]
    apply congrArg (l.app d)
    have H (y : Δ[1].obj d) : (upper ⦋1⦌).app d (left.app d y) = y :=
      upper_left y
    exact (H e.choose).symm.trans ((congrArg ((upper ⦋1⦌).app d) e.choose_spec).trans (H t))
  have hr (d) (u : Δ[1].obj d) : f d (right.app d u) = r.app d u := by
    dsimp only [f]
    split
    · next e => exact agree h e.choose_spec
    · exact congrArg (r.app d) (lower_right u)
  refine ⟨{ app d := ↾(f d), naturality := ?_ }, ?_, ?_⟩
  · intro d d' θ
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    change f d' ((shape.obj ⦋1⦌).map θ x) = C.map θ (f d x)
    rcases joint_surjective x with ⟨t, rfl⟩ | ⟨u, rfl⟩
    · rw [← left.naturality_apply, hl, hl, l.naturality_apply]
    · rw [← right.naturality_apply, hr, hr, r.naturality_apply]
  · exact NatTrans.ext (funext fun d ↦ ConcreteCategory.hom_ext _ _ (hl d))
  · exact NatTrans.ext (funext fun d ↦ ConcreteCategory.hom_ext _ _ (hr d))

end corr

end SSet
