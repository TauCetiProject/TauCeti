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
equal to the Krull dimension of the order. These bounds apply in particular to
the face orders defining subdivision of standard simplices.

The bounds all follow from the one by the Krull dimension, which uses Mathlib's
characterization of nondegenerate nerve simplices as strictly increasing chains,
`PartialOrder.mem_nerve_nonDegenerate_iff_strictMono`.
-/

public section

universe u

open CategoryTheory SSet
open scoped Simplicial

namespace PartialOrder

variable (P : Type u) [PartialOrder P]

variable {P} in
/-- The dimension of the nerve of a partial order is at most its Krull dimension. -/
lemma hasDimensionLT_nerve_of_krullDim_lt {d : ℕ} (h : Order.krullDim P < d) :
    (nerve P).HasDimensionLT d where
  degenerate_eq_top n hn := by
    refine Set.eq_univ_of_forall fun s ↦ of_not_not fun hs ↦ ?_
    exact hn.not_gt <| Order.krullDim_lt_coe_iff.1 h
      ⟨n, s.obj, fun i ↦ (mem_nerve_nonDegenerate_iff_strictMono s).1 hs i.castSucc_lt_succ⟩

variable {P} in
/-- The nerve has a nondegenerate `n`-simplex exactly when the order has Krull dimension
at least `n`. -/
lemma nonempty_nonDegenerate_nerve_iff {n : ℕ} :
    Nonempty ((nerve P).nonDegenerate n) ↔ n ≤ Order.krullDim P := by
  rw [Order.le_krullDim_iff]
  constructor
  · rintro ⟨⟨s, hs⟩⟩
    have h := (mem_nerve_nonDegenerate_iff_strictMono s).mp hs
    exact ⟨LTSeries.mk n _ h, LTSeries.mk_length _ _ _⟩
  · rintro ⟨l, rfl⟩
    let s : (nerve P) _⦋l.length⦌ := l.monotone.functor
    exact ⟨⟨s, (mem_nerve_nonDegenerate_iff_strictMono s).mpr l.strictMono⟩⟩

variable {P} in
/-- A partial order and its nerve have the same strict dimension bounds. -/
lemma hasDimensionLT_nerve_iff {d : ℕ} :
    (nerve P).HasDimensionLT d ↔ Order.krullDim P < d := by
  refine ⟨fun h ↦ ?_, hasDimensionLT_nerve_of_krullDim_lt⟩
  by_contra! hdim
  obtain ⟨x⟩ := nonempty_nonDegenerate_nerve_iff.mpr hdim
  exact (lt_irrefl d) (SSet.dim_lt_of_nonDegenerate _ x d)

/-- A rank in `Fin d` which strictly increases along the order bounds the
dimension of the nerve by `< d`. -/
lemma hasDimensionLT_nerve_of_strictMono {d : ℕ} (r : P → Fin d) (hr : StrictMono r) :
    (nerve P).HasDimensionLT d :=
  hasDimensionLT_nerve_of_krullDim_lt <| Order.krullDim_lt_coe_iff.2 fun l ↦ by
    simpa using (l.map r hr).length_lt_card

/-- The dimension of the nerve of a finite partial order is smaller than
the number of elements of the order. -/
instance [Finite P] : (nerve P).HasDimensionLT (Nat.card P) := by
  have := Fintype.ofFinite P
  rw [Nat.card_eq_fintype_card]
  exact hasDimensionLT_nerve_of_krullDim_lt <| Order.krullDim_lt_coe_iff.2 (·.length_lt_card)

/-- The nerve of a finite partial order has finitely many nondegenerate simplices. -/
instance [Finite P] : (nerve P).Finite := by
  have (n : SimplexCategoryᵒᵖ) : Finite ((nerve P).obj n) :=
    Finite.of_injective (fun s ↦ s.obj) (fun _ _ h ↦ nerve.ext_of_isThin h)
  exact SSet.finite_of_hasDimensionLT (nerve P) (Nat.card P) (fun _ _ ↦ inferInstance)

end PartialOrder
