/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Representability
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Representability
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.LeviDecomposition.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order

/-!
# Levi decompositions and dynamic subgroups

Let `P = N ⋊ M` be a Levi decomposition of a closed subgroup of an affine group `G` of finite type
over a field, and let `λ` be a cocharacter of `G`. The dynamic subgroup `P(λ)` is also a semidirect
product, `P(λ) = U(λ) ⋊ Z(λ)`. This file compares the two: if `P(λ) ⊆ P`, `N ⊆ U(λ)` and
`M ⊆ Z(λ)`, then these are equalities. Indeed `P = N M ⊆ U(λ) Z(λ) = P(λ) ⊆ P`, and `U(λ)` and
`Z(λ)` meet trivially.

## Main results

* `TauCeti.HopfIdeal.IsLeviDecomposition.dynamic_eq_of_le`: the comparison.

## References

* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, 2nd ed. (2015), §2.1.
-/

public section

open CategoryTheory TauCeti.Cocharacter

namespace TauCeti.HopfIdeal

universe u

variable {k : Type u} [Field k] {G : FiniteTypeCommHopfAlgCat.{u, u} k} {P N M : HopfIdeal k G}

/-- **A Levi decomposition bounded by dynamic subgroups.** Let `P = N ⋊ M` be a Levi decomposition
and let `l` be a cocharacter with `P(l) ⊆ P`, `N ⊆ U(l)` and `M ⊆ Z(l)`. Then `P(l) = P`,
`Z(l) = M` and `U(l) = N`. The hypotheses are stated for Hopf ideals, which reverse the
inclusions. -/
theorem IsLeviDecomposition.dynamic_eq_of_le (h : P.IsLeviDecomposition N M)
    {l : G →ₐc[k] LaurentPolynomial k} (hP : P ≤ parabolicDefiningHopfIdeal l)
    (hN : l.unipotentDefiningHopfIdeal ≤ N) (hM : leviDefiningHopfIdeal l ≤ M) :
    parabolicDefiningHopfIdeal l = P ∧ leviDefiningHopfIdeal l = M ∧
      l.unipotentDefiningHopfIdeal = N := by
  have hNA (A : CommAlgCat.{u} k) := CommHopfAlgCat.quotientPointsSubgroup_le_of_le G.obj hN A
  have hMA (A : CommAlgCat.{u} k) := CommHopfAlgCat.quotientPointsSubgroup_le_of_le G.obj hM A
  have hle {I J : HopfIdeal k G} (hIJ : ∀ A : CommAlgCat.{u} k,
      CommHopfAlgCat.quotientPointsSubgroup G.obj J A ≤
        CommHopfAlgCat.quotientPointsSubgroup G.obj I A) : I ≤ J :=
    (le_iff_forall_quotientPointsSubgroup_le (H := G.obj) I J).mpr hIJ
  have hU (A : CommAlgCat.{u} k) :=
    BialgHom.quotientPointsSubgroup_unipotentDefiningHopfIdeal (A := A) l
  have hZ (A : CommAlgCat.{u} k) := quotientPointsSubgroup_leviDefiningHopfIdeal (A := A) l
  have hPl : parabolicDefiningHopfIdeal l = P := by
    refine le_antisymm (hle fun A p hp ↦ ?_) hP
    obtain ⟨⟨n, m⟩, ⟨hn, hm, rfl⟩, -⟩ := h.existsUnique_mul_eq A p hp
    exact mul_mem
      (CommHopfAlgCat.quotientPointsSubgroup_le_of_le G.obj
        l.parabolicDefiningHopfIdeal_le_unipotentDefiningHopfIdeal A (hNA A hn))
      (CommHopfAlgCat.quotientPointsSubgroup_le_of_le G.obj
        (parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal l) A (hMA A hm))
  have hdisj (A : CommAlgCat.{u} k) {g : HopfAlgebra.points (R := k) (H := G) A}
      (h1 : g ∈ CommHopfAlgCat.quotientPointsSubgroup G.obj l.unipotentDefiningHopfIdeal A)
      (h2 : g ∈ CommHopfAlgCat.quotientPointsSubgroup G.obj (leviDefiningHopfIdeal l) A) :
      g = 1 :=
    Subgroup.mem_bot.mp ((unipotent_inf_levi (A := A) (l := l)).le ⟨(hU A).le h1, (hZ A).le h2⟩)
  refine ⟨hPl, le_antisymm hM (hle fun A z hz ↦ ?_), le_antisymm hN (hle fun A u hu ↦ ?_)⟩
  · obtain ⟨⟨n, m⟩, ⟨hn, hm, rfl⟩, -⟩ := h.existsUnique_mul_eq A z
      (CommHopfAlgCat.quotientPointsSubgroup_le_of_le G.obj
        (hPl.ge.trans (parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal l)) A hz)
    have hn1 : n = 1 := hdisj A (hNA A hn) ((Subgroup.mul_mem_cancel_right _ (hMA A hm)).mp hz)
    simpa [hn1] using hm
  · obtain ⟨⟨n, m⟩, ⟨hn, hm, rfl⟩, -⟩ := h.existsUnique_mul_eq A u
      (CommHopfAlgCat.quotientPointsSubgroup_le_of_le G.obj
        (hPl.ge.trans l.parabolicDefiningHopfIdeal_le_unipotentDefiningHopfIdeal) A hu)
    have hm1 : m = 1 := hdisj A ((Subgroup.mul_mem_cancel_left _ (hNA A hn)).mp hu) (hMA A hm)
    simpa [hm1] using hn

end TauCeti.HopfIdeal
