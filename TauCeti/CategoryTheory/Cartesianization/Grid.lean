/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Cartesianization.Basic
public import TauCeti.CategoryTheory.Cartesianization.Projection

/-!
# Exactness of diagrams projected to a grid

The projection from the cartesianization shape preserves meets and joins for a product
of finite distributive lattices. For two finite chains, the resulting lattice squares
are precisely rectangles, their transposes, and squares with two identity sides.
Consequently a diagram on the grid is cartesian on every rectangle exactly when its
composite with the projection is exact.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Definition 5.21 and (5.23).
-/

@[expose] public section

open CategoryTheory Limits

universe u v w w'

namespace CategoryTheory.Cartesianization

open Shape

variable {P : Type u} {R : Type v} {C : Type w} [Category.{w'} C]

/-- The projection to the product category, with a morphism in each coordinate. -/
noncomputable def gridProjection (P : Type u) (R : Type v)
    [SemilatticeInf P] [OrderTop P] [Finite P] [SemilatticeInf R] [OrderTop R] [Finite R] :
    Shape (P × R) ⥤ P × R :=
  (OrderHom.fst.comp (π (P × R))).monotone.functor.prod'
    (OrderHom.snd.comp (π (P × R))).monotone.functor

section

variable [SemilatticeInf P] [OrderTop P] [Finite P] [SemilatticeInf R] [OrderTop R] [Finite R]

@[simp]
lemma gridProjection_obj (U : Shape (P × R)) : (gridProjection P R).obj U = π _ U := rfl

lemma gridProjection_map {U V : Shape (P × R)} (f : U ⟶ V) :
    (gridProjection P R).map f =
      (homOfLE ((π (P × R)).monotone (leOfHom f)).1,
        homOfLE ((π (P × R)).monotone (leOfHom f)).2) := rfl

end

section

variable [Preorder P] [Preorder R] (F : P × R ⥤ C)

-- Quantifying over the sides allows rewriting the corners of a square.
private def PullsBackAt (a b c d : P × R) : Prop :=
  ∀ (p : a ⟶ b) (q : a ⟶ c) (r : b ⟶ d) (s : c ⟶ d),
    IsPullback (F.map p) (F.map q) (F.map r) (F.map s)

private local instance {x y : P × R} : Subsingleton (x ⟶ y) :=
  inferInstanceAs (Subsingleton ((x.1 ⟶ y.1) × (x.2 ⟶ y.2)))

private lemma pullsBackAt_of_isPullback {a b c d : P × R}
    {p : a ⟶ b} {q : a ⟶ c} {r : b ⟶ d} {s : c ⟶ d}
    (h : IsPullback (F.map p) (F.map q) (F.map r) (F.map s)) : PullsBackAt F a b c d := by
  intro p' q' r' s'
  rw [Subsingleton.elim p' p, Subsingleton.elim q' q, Subsingleton.elim r' r,
    Subsingleton.elim s' s]
  exact h

private lemma pullsBackAt_self (a b : P × R) : PullsBackAt F a a b b := by
  intro p q r s
  rw [Subsingleton.elim p (𝟙 a), Subsingleton.elim s (𝟙 b), Subsingleton.elim r q,
    Functor.map_id, Functor.map_id]
  exact IsPullback.of_id_fst

end

/-- On a product of finite distributive lattices, exactness after projection amounts to
sending each meet-join square in the product to a pullback. -/
lemma isExact_gridProjection_iff_inf_sup
    [DistribLattice P] [OrderTop P] [Finite P] [DistribLattice R] [OrderTop R] [Finite R]
    (F : P × R ⥤ C) :
    IsExact (gridProjection P R ⋙ F) ↔
      ∀ (x y : P × R) (p : x ⊓ y ⟶ x) (q : x ⊓ y ⟶ y) (r : x ⟶ x ⊔ y) (s : y ⟶ x ⊔ y),
        IsPullback (F.map p) (F.map q) (F.map r) (F.map s) := by
  change _ ↔ ∀ x y, PullsBackAt F (x ⊓ y) x y (x ⊔ y)
  constructor
  · intro h x y
    have h' := h (principal _ x) (principal _ y)
    simp only [Functor.comp_map] at h'
    have e := pullsBackAt_of_isPullback F h'
    simpa only [gridProjection_obj, π_inf, π_sup, π_principal] using e
  · intro h U V
    have e : PullsBackAt F (π _ (U ⊓ V)) (π _ U) (π _ V) (π _ (U ⊔ V)) := by
      rw [π_inf, π_sup]
      exact h _ _
    exact e _ _ _ _

private lemma pullsBackAt_crossed [Lattice P] [Lattice R] (F : P × R ⥤ C)
    {i i' : P} {j j' : R} (hi : i ≤ i') (hj : j ≤ j') :
    PullsBackAt F ((i, j') ⊓ (i', j)) (i, j') (i', j) ((i, j') ⊔ (i', j)) ↔
      PullsBackAt F (i, j) (i, j') (i', j) (i', j') := by
  simp only [Prod.inf_def, Prod.sup_def, inf_eq_left.mpr hi, inf_eq_right.mpr hj,
    sup_eq_right.mpr hi, sup_eq_left.mpr hj]

/-- A grid on two finite chains satisfies the pullback condition on every rectangle
if and only if its composite with the projection is exact. -/
theorem isExact_gridProjection_iff
    [LinearOrder P] [OrderTop P] [Finite P] [LinearOrder R] [OrderTop R] [Finite R]
    (F : P × R ⥤ C) :
    IsExact (gridProjection P R ⋙ F) ↔
      ∀ (i i' : P) (j j' : R) (hi : i ≤ i') (hj : j ≤ j'),
        IsPullback (F.map ((𝟙 i, homOfLE hj) : ((i, j) : P × R) ⟶ (i, j')))
          (F.map ((homOfLE hi, 𝟙 j) : ((i, j) : P × R) ⟶ (i', j)))
          (F.map ((homOfLE hi, 𝟙 j') : ((i, j') : P × R) ⟶ (i', j')))
          (F.map ((𝟙 i', homOfLE hj) : ((i', j) : P × R) ⟶ (i', j'))) := by
  rw [isExact_gridProjection_iff_inf_sup]
  constructor
  · intro h i i' j j' hi hj
    exact (pullsBackAt_crossed F hi hj).mp (h _ _) _ _ _ _
  · intro h
    have step (x y : P × R) (hxy : x.1 ≤ y.1) : PullsBackAt F (x ⊓ y) x y (x ⊔ y) := by
      rcases le_total x.2 y.2 with h₂ | h₂
      · have e : x ≤ y := ⟨hxy, h₂⟩
        rw [inf_eq_left.mpr e, sup_eq_right.mpr e]
        exact pullsBackAt_self F _ _
      · exact (pullsBackAt_crossed F hxy h₂).mpr
          (pullsBackAt_of_isPullback F (h _ _ _ _ hxy h₂))
    intro x y
    rcases le_total x.1 y.1 with hxy | hyx
    · exact step x y hxy
    · rw [inf_comm, sup_comm]
      exact fun p q r s ↦ (step y x hyx q p s r).flip

end CategoryTheory.Cartesianization
