/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.AlgebraicTopology.SimplexCategory.MorphismProperty

/-!
# Extending maps of simplicial objects one degree at a time

An extension through degree `n` can be continued to degree `n + 1` by prescribing one
more component compatible with the faces and degeneracies between these degrees.
Naturality for all operators in the truncation follows from generation by faces and
degeneracies. Iterating the construction gives an extension in every degree. A predicate
on the components tracks any additional constraints in each degree.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Proposition 2.14.
-/

open Opposite Simplicial

universe u v

namespace CategoryTheory.SimplicialObject

variable {C : Type u} [Category.{v} C] {X Y Z : SimplicialObject C}

variable {P : ∀ k : ℕ, (Y _⦋k⦌ ⟶ Z _⦋k⦌) → Prop}

/-- Components of an extension through degree `n`, with the generating relations. -/
private structure PartialExtension (P : ∀ k : ℕ, (Y _⦋k⦌ ⟶ Z _⦋k⦌) → Prop) (n : ℕ) where
  app (k : ℕ) (hk : k ≤ n) : Y _⦋k⦌ ⟶ Z _⦋k⦌
  property (k : ℕ) (hk : k ≤ n) : P k (app k hk)
  face (k : ℕ) (hk : k < n) (i : Fin (k + 2)) : Y.δ i ≫ app k hk.le = app (k + 1) hk ≫ Z.δ i
  degen (k : ℕ) (hk : k < n) (i : Fin (k + 1)) : Y.σ i ≫ app (k + 1) hk = app k hk.le ≫ Z.σ i

namespace PartialExtension

variable {n : ℕ} (a : PartialExtension P n)

private lemma naturality (j k : ℕ) (hj : j ≤ n) (hk : k ≤ n) (θ : ⦋j⦌ ⟶ ⦋k⦌) :
    Y.map θ.op ≫ a.app j hj = a.app k hk ≫ Z.map θ.op := by
  let b : ∀ m, ((truncation n).obj Y).obj m ⟶ ((truncation n).obj Z).obj m :=
    fun m ↦ a.app m.unop.obj.len m.unop.property
  have h : (MorphismProperty.naturalityProperty b).unop = ⊤ :=
    SimplexCategory.Truncated.morphismProperty_eq_top _ a.face a.degen
  exact MorphismProperty.of_eq_top h (SimplexCategory.Truncated.Hom.tr θ hj hk)

/-- Adjoining one component preserves all components in smaller degrees. -/
private lemma exists_succ (b : Y _⦋n + 1⦌ ⟶ Z _⦋n + 1⦌)
    (hb : P (n + 1) b)
    (hδ : ∀ i, Y.δ i ≫ a.app n le_rfl = b ≫ Z.δ i)
    (hσ : ∀ i, Y.σ i ≫ b = a.app n le_rfl ≫ Z.σ i) :
    ∃ c : PartialExtension P (n + 1), ∀ k (hk : k ≤ n), c.app k hk.step = a.app k hk := by
  let s (k : ℕ) (hk : k ≤ n + 1) : Y _⦋k⦌ ⟶ Z _⦋k⦌ :=
    if h : k ≤ n then a.app k h else by
      obtain rfl : k = n + 1 := by omega
      exact b
  have old (k : ℕ) (hk : k ≤ n) : s k hk.step = a.app k hk := dite_eq_left hk
  have top : s (n + 1) le_rfl = b := by simp [s]
  refine ⟨⟨s, ?_, ?_, ?_⟩, old⟩
  · intro k hk
    rcases hk.eq_or_lt with rfl | h
    · rwa [top]
    · erw [old k (Nat.le_of_lt_succ h)]
      exact a.property _ _
  · intro k hk i
    rcases (Nat.le_of_lt_succ hk).eq_or_lt with rfl | h
    · erw [top, old _ le_rfl, hδ]
    · erw [old _ h.le, old _ h, a.face]
  · intro k hk i
    rcases (Nat.le_of_lt_succ hk).eq_or_lt with rfl | h
    · erw [top, old _ le_rfl, hσ]
    · erw [old _ h.le, old _ h, a.degen]

end PartialExtension

/-- Construct a map satisfying a condition on each component by induction over
the degree. Each step may use all naturality relations established so far. -/
public theorem exists_natTrans_of_degreewise (P : ∀ k : ℕ, (Y _⦋k⦌ ⟶ Z _⦋k⦌) → Prop)
    (h₀ : ∃ a, P 0 a)
    (hs : ∀ (n : ℕ) (a : ∀ k : ℕ, k ≤ n → (Y _⦋k⦌ ⟶ Z _⦋k⦌)),
      (∀ k (hk : k ≤ n), P k (a k hk)) →
      (∀ j k (hj : j ≤ n) (hk : k ≤ n) (θ : ⦋j⦌ ⟶ ⦋k⦌),
        Y.map θ.op ≫ a j hj = a k hk ≫ Z.map θ.op) →
      ∃ b, P (n + 1) b ∧ (∀ i, Y.δ i ≫ a n le_rfl = b ≫ Z.δ i) ∧
        ∀ i, Y.σ i ≫ b = a n le_rfl ≫ Z.σ i) :
    ∃ h : Y ⟶ Z, ∀ k : ℕ, P k (h.app (op ⦋k⦌)) := by
  obtain ⟨b, hb⟩ := h₀
  let z : PartialExtension P 0 := {
    app k hk := by obtain rfl := Nat.le_zero.mp hk; exact b
    property k hk := by obtain rfl := Nat.le_zero.mp hk; exact hb
    face _ hk _ := by omega
    degen _ hk _ := by omega }
  have step (n : ℕ) (a : PartialExtension P n) :
      ∃ c : PartialExtension P (n + 1), ∀ k (hk : k ≤ n), c.app k hk.step = a.app k hk := by
    obtain ⟨b, hb, hδ, hσ⟩ := hs n a.app a.property a.naturality
    exact a.exists_succ b hb hδ hσ
  let t : ∀ n, PartialExtension P n := Nat.rec z (fun n a ↦ (step n a).choose)
  let u (k : ℕ) := (t k).app k le_rfl
  have agree {k n : ℕ} (hk : k ≤ n) : (t n).app k hk = u k := by
    induction n, hk using Nat.le_induction with
    | base => rfl
    | succ n hk ih => exact ((step n (t n)).choose_spec k hk).trans ih
  have nat (j k : ℕ) (θ : ⦋j⦌ ⟶ ⦋k⦌) : Y.map θ.op ≫ u j = u k ≫ Z.map θ.op := by
    rw [← agree (le_max_left j k), ← agree (le_max_right j k)]
    exact (t _).naturality _ _ _ _ θ
  refine ⟨{ app m := u m.unop.len, naturality _ _ θ := nat _ _ θ.unop }, ?_⟩
  exact fun k ↦ (t k).property k le_rfl

/-- Extend `g` along `f` by starting in degree zero and extending every compatible
partial choice one degree further. At the new degree only the adjacent face and
degeneracy equations need to be checked. -/
public theorem exists_extension_of_degreewise (f : X ⟶ Y) (g : X ⟶ Z)
    (h₀ : ∃ a : Y _⦋0⦌ ⟶ Z _⦋0⦌, f.app (op ⦋0⦌) ≫ a = g.app (op ⦋0⦌))
    (hs : ∀ (n : ℕ) (a : ∀ k : ℕ, k ≤ n → (Y _⦋k⦌ ⟶ Z _⦋k⦌)),
      (∀ k (hk : k ≤ n), f.app (op ⦋k⦌) ≫ a k hk = g.app (op ⦋k⦌)) →
      (∀ j k (hj : j ≤ n) (hk : k ≤ n) (θ : ⦋j⦌ ⟶ ⦋k⦌),
        Y.map θ.op ≫ a j hj = a k hk ≫ Z.map θ.op) →
      ∃ b : Y _⦋n + 1⦌ ⟶ Z _⦋n + 1⦌, f.app (op ⦋n + 1⦌) ≫ b = g.app (op ⦋n + 1⦌) ∧
        (∀ i, Y.δ i ≫ a n le_rfl = b ≫ Z.δ i) ∧ ∀ i, Y.σ i ≫ b = a n le_rfl ≫ Z.σ i) :
    ∃ h : Y ⟶ Z, f ≫ h = g := by
  obtain ⟨h, hh⟩ := exists_natTrans_of_degreewise (Y := Y) (Z := Z)
    (fun k a ↦ f.app (op ⦋k⦌) ≫ a = g.app (op ⦋k⦌)) h₀ hs
  exact ⟨h, hom_ext _ _ fun m ↦ hh m.unop.len⟩

end CategoryTheory.SimplicialObject
