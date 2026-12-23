/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.AlgebraicTopology.SimplicialSet.NerveNondegenerate
public import Mathlib.Order.KrullDimension
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Finiteness and dimension of nerves of partial orders

The nerve of a finite partial order is a finite simplicial set: nondegenerate
simplices are strictly increasing chains, so their dimensions are bounded by
the number of elements. A strictly increasing rank with values in `Fin d`
gives the sharper dimension bound `< d`, and in general the dimension is
bounded by the Krull dimension of the order. These bounds apply in particular to
the face orders defining subdivision of standard simplices.

The proofs use Mathlib's characterization of nondegenerate nerve simplices in
`PartialOrder.mem_nerve_nonDegenerate_iff_injective` and its strict monotonicity
version.
-/

public section

universe u

open CategoryTheory SSet
open scoped Simplicial

namespace PartialOrder

variable (P : Type u) [PartialOrder P]

/-- A rank in `Fin d` which strictly increases along the order bounds the
dimension of the nerve by `< d`. -/
lemma hasDimensionLT_nerve_of_strictMono {d : ℕ} (r : P → Fin d) (hr : StrictMono r) :
    (nerve P).HasDimensionLT d where
  degenerate_eq_top n hn := by
    apply Set.eq_univ_of_forall
    intro s
    by_contra hs
    have h := (mem_nerve_nonDegenerate_iff_strictMono s).mp
      (by simpa only [SSet.nonDegenerate, Set.mem_compl_iff] using hs)
    have hcard := Fintype.card_le_of_injective _ (hr.comp h).injective
    simp only [Fintype.card_fin] at hcard
    omega

variable {P} in
/-- The dimension of the nerve of a partial order is at most its Krull dimension. -/
lemma hasDimensionLT_nerve_of_krullDim_lt {d : ℕ} (h : Order.krullDim P < d) :
    (nerve P).HasDimensionLT d where
  degenerate_eq_top n hn := by
    refine Set.eq_univ_of_forall fun s ↦ of_not_not fun hs ↦ ?_
    exact hn.not_gt <| Order.krullDim_lt_coe_iff.1 h
      ⟨n, s.obj, fun i ↦ (mem_nerve_nonDegenerate_iff_strictMono s).1 hs i.castSucc_lt_succ⟩

/-- The dimension of the nerve of a finite partial order is smaller than
the number of elements of the order. -/
instance [Finite P] : (nerve P).HasDimensionLT (Nat.card P) where
  degenerate_eq_top n hn := by
    apply Set.eq_univ_of_forall
    intro s
    by_contra hs
    have h := (mem_nerve_nonDegenerate_iff_injective s).mp
      (by simpa only [SSet.nonDegenerate, Set.mem_compl_iff] using hs)
    have hcard := Nat.card_le_card_of_injective s.obj h
    simp only [Nat.card_fin] at hcard
    omega

/-- The nerve of a finite partial order has finitely many nondegenerate simplices. -/
instance [Finite P] : (nerve P).Finite := by
  have (n : SimplexCategoryᵒᵖ) : Finite ((nerve P).obj n) :=
    Finite.of_injective (fun s ↦ s.obj) (fun _ _ h ↦ nerve.ext_of_isThin h)
  exact SSet.finite_of_hasDimensionLT (nerve P) (Nat.card P) (fun _ _ ↦ inferInstance)

end PartialOrder
