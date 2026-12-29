/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.OrderComplex.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Pseudomanifold
public import TauCeti.AlgebraicTopology.SimplicialComplex.Pure
public import TauCeti.Order.Thin
import TauCeti.AlgebraicTopology.SimplicialComplex.OrderComplex.Pseudomanifold
import TauCeti.AlgebraicTopology.SimplicialComplex.OrderComplex.Pure
import TauCeti.Order.Chain.Maximal

/-!
# Order complexes of thin posets

Let `P` be a nonempty partial order whose order complex is pure of dimension `d`, and let
`WithBot (WithTop P)` be `P` with a new least and a new greatest element. Every ridge of the order
complex lies in exactly two facets if and only if `WithBot (WithTop P)` is thin
(`isThin_withBot_withTop_iff_isPseudomanifoldOfDim`).

So the ridge condition of a pseudomanifold, one of the hypotheses under which a shellable complex is
a sphere, can be read off from the intervals of rank two.

For `1 ≤ d`, thinness of `WithBot (WithTop P)` is also expressed inside `P`
(`isThin_withBot_withTop_iff_of_isPure`): `P` is thin, every element of rank one covers exactly two
minimal elements, and every element of corank one is covered by exactly two maximal elements. The
conditions at the two ends cannot be omitted: a two-element chain is thin, but its order complex is
an edge, whose ends lie in one facet each.

## Main results

* `TauCeti.isThin_withBot_withTop_iff_isPseudomanifoldOfDim`: thinness of `WithBot (WithTop P)` is
  the ridge condition of the order complex of `P`.
* `TauCeti.isThin_withBot_withTop_iff_of_isPure`: thinness of `WithBot (WithTop P)` in terms of `P`.

## References

* A. Björner, *Posets, regular CW complexes and Bruhat order*, European J. Combin. 5 (1984),
  7--16, Section 4.
* C. Dorn and C. L. Douglas, *Framed combinatorial topology*, arXiv:2112.14700, Section 3, for
  thinness without the two added elements.
-/

public section

open Finset PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex

namespace TauCeti

variable {P : Type*} [PartialOrder P] {d : ℕ}

/-- **Thinness is the ridge condition of the order complex.** Let `P` be a nonempty partial order
whose order complex is pure of dimension `d`. Then `P` with a least and a greatest element adjoined
is thin if and only if every ridge of the order complex lies in exactly two facets. -/
theorem isThin_withBot_withTop_iff_isPseudomanifoldOfDim [Nonempty P]
    (hP : IsPure (orderComplex P).toPreAbstractSimplicialComplex d) :
    IsThin (WithBot (WithTop P)) ↔
      IsPseudomanifoldOfDim (orderComplex P).toPreAbstractSimplicialComplex d := by
  rw [isPseudomanifoldOfDim_orderComplex_iff_forall_isMaxChain hP, isThin_withBot_withTop_iff,
    isThin_iff_ncard_Ioo]
  refine ⟨fun ⟨hthin, hbot, htop, hboth⟩ C hC y hy => ?_, fun h => ⟨fun x y z hxy hyz => ?_,
    fun x y hx hxy => ?_, fun x y hxy hy => ?_, fun x hx hx' => ?_⟩⟩
  · have hfin : C.Finite := Set.finite_of_ncard_ne_zero
      ((isPure_orderComplex_iff_forall_isMaxChain.mp hP C hC).trans_ne d.succ_ne_zero)
    rcases hC.isMin_or_exists_covBy hfin hy with hmin | ⟨x, hx, hxy⟩ <;>
      rcases hC.isMax_or_exists_covBy hfin hy with hmax | ⟨z, hz, hyz⟩
    · simpa only [hmin.not_lt, hmax.not_lt, false_imp_iff, implies_true, and_true,
        Set.ofPred_true, Set.ncard_univ] using hboth hmin hmax
    · simpa only [hmin.not_lt, hC.isChain.forall_gt_imp_gt_iff_of_covBy hz hyz, false_imp_iff,
        implies_true, true_and, Set.Iio_def] using hbot hmin hyz
    · simpa only [hC.isChain.forall_lt_imp_lt_iff_of_covBy hx hxy, hmax.not_lt, false_imp_iff,
        implies_true, and_true, Set.Ioi_def] using htop hxy hmax
    · simpa only [hC.isChain.forall_lt_imp_lt_iff_of_covBy hx hxy,
        hC.isChain.forall_gt_imp_gt_iff_of_covBy hz hyz, Set.Ioo_def] using hthin hxy hyz
  · have hchain : IsChain (· ≤ ·) ({x, y, z} : Set P) :=
      (IsChain.pair hyz.le).insert fun b hb _ => .inl <| by
        rcases hb with rfl | rfl
        exacts [hxy.le, hxy.le.trans hyz.le]
    obtain ⟨C, hC, hsub⟩ := hchain.exists_maxChain
    simpa only [hC.isChain.forall_lt_imp_lt_iff_of_covBy (hsub (by simp)) hxy,
      hC.isChain.forall_gt_imp_gt_iff_of_covBy (hsub (by simp)) hyz, Set.Ioo_def]
      using h C hC y (hsub (by simp))
  · obtain ⟨C, hC, hsub⟩ := (IsChain.pair hxy.le).exists_maxChain
    simpa only [hx.not_lt, hC.isChain.forall_gt_imp_gt_iff_of_covBy (hsub (by simp)) hxy,
      false_imp_iff, implies_true, true_and, Set.Iio_def] using h C hC x (hsub (by simp))
  · obtain ⟨C, hC, hsub⟩ := (IsChain.pair hxy.le).exists_maxChain
    simpa only [hC.isChain.forall_lt_imp_lt_iff_of_covBy (hsub (by simp)) hxy, hy.not_lt,
      false_imp_iff, implies_true, and_true, Set.Ioi_def] using h C hC y (hsub (by simp))
  · obtain ⟨C, hC, hsub⟩ := (IsChain.singleton (r := (· ≤ ·)) (a := x)).exists_maxChain
    simpa only [hx.not_lt, hx'.not_lt, false_imp_iff, implies_true, and_true,
      Set.ofPred_true, Set.ncard_univ] using h C hC x (hsub (by simp))

/-- **Thinness in terms of `P` itself.** Let the order complex of `P` be pure of dimension `d` with
`1 ≤ d`. Then `P` with a least and a greatest element adjoined is thin if and only if `P` is thin,
every element of rank one covers exactly two minimal elements, and every element of corank one is
covered by exactly two maximal elements. Here `y` has rank one when it is not minimal and every
element below it is minimal, and `Set.Iio y` is then the set of elements covered by `y`. -/
theorem isThin_withBot_withTop_iff_of_isPure
    (hP : IsPure (orderComplex P).toPreAbstractSimplicialComplex d) (hd : 1 ≤ d) :
    IsThin (WithBot (WithTop P)) ↔ IsThin P ∧
      (∀ y : P, ¬ IsMin y → (∀ x < y, IsMin x) → (Set.Iio y).ncard = 2) ∧
      ∀ x : P, ¬ IsMax x → (∀ z, x < z → IsMax z) → (Set.Ioi x).ncard = 2 := by
  rw [isThin_withBot_withTop_iff]
  refine and_congr_right fun _ =>
    ⟨fun ⟨hbot, htop, _⟩ => ⟨fun y hy hmin => ?_, fun x hx hmax => ?_⟩,
    fun ⟨hbot, htop⟩ => ⟨fun x y hx hxy => ?_, fun x y hxy hy => ?_, fun x hx hx' => ?_⟩⟩
  · obtain ⟨x, hxy⟩ := not_isMin_iff.mp hy
    exact hbot (hmin x hxy) ⟨hxy, fun w hxw hwy => (hmin w hwy).not_lt hxw⟩
  · obtain ⟨z, hxz⟩ := not_isMax_iff.mp hx
    exact htop ⟨hxz, fun w hxw hwz => (hmax w hxw).not_lt hwz⟩ (hmax z hxz)
  · exact hbot y hxy.lt.not_isMin fun w hwy => hP.isMin_of_lt_of_covBy hx hxy hwy
  · exact htop x hxy.lt.not_isMax fun w hxw => hP.isMax_of_lt_of_covBy hy hxy hxw
  · -- An element both minimal and maximal is a maximal chain, which is too short for `1 ≤ d`.
    have : Nonempty P := ⟨x⟩
    obtain ⟨C, hC, hsub, hcard⟩ := hP.exists_isMaxChain_superset (IsChain.singleton (a := x))
    have hxC : x ∈ C := hsub rfl
    obtain ⟨c, hcC, hne⟩ := exists_mem_ne (by omega : 1 < C.card) x
    exact (hne ((hC.isChain.total hcC hxC).elim (fun h => h.antisymm (hx h))
      fun h => (hx' h).antisymm h)).elim

end TauCeti
