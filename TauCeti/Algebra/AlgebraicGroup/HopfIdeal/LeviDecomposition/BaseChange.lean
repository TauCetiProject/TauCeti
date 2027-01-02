/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.LeviDecomposition.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.BaseChange

/-!
# Base change of Levi decompositions

Let `P = N ⋊ M` be a Levi decomposition of a closed subgroup of an affine group of finite type over
a field `k`, and let `K` be an extension field of `k`. This file proves that `P_K = N_K ⋊ M_K` is a
Levi decomposition over `K`. Smooth unipotent groups and connected reductive groups are preserved by
extension of the base field, and the points of `P_K` over a `K`-algebra are the points of `P` over
the underlying `k`-algebra.

## Main results

* `TauCeti.HopfIdeal.IsLeviDecomposition.baseChange`: the decomposition over `K`.

## References

* G. J. McNinch, *Levi decompositions of a linear algebraic group*, Transform. Groups 15 (2010),
  §3.1.
-/

public section

open CategoryTheory

namespace TauCeti.HopfIdeal

universe u

variable {k : Type u} [Field k] {G : FiniteTypeCommHopfAlgCat.{u, u} k} {P N M : HopfIdeal k G}

/-- **A Levi decomposition remains one over an extension field**: if `P = N ⋊ M` over `k`, then
`P_K = N_K ⋊ M_K` over every extension field `K` of `k`. -/
theorem IsLeviDecomposition.baseChange (K : Type u) [Field K] [Algebra k K]
    (h : P.IsLeviDecomposition N M) :
    IsLeviDecomposition (G := FiniteTypeCommHopfAlgCat.baseChange (K := K) G)
      (CommHopfAlgCat.baseChangeHopfIdeal (K := K) P)
      (CommHopfAlgCat.baseChangeHopfIdeal (K := K) N)
      (CommHopfAlgCat.baseChangeHopfIdeal (K := K) M) where
  le_left := CommHopfAlgCat.baseChangeHopfIdeal_mono h.le_left
  le_right := CommHopfAlgCat.baseChangeHopfIdeal_mono h.le_right
  smoothUnipotent :=
    smoothUnipotentCommHopfAlgProperty.quotient_baseChangeHopfIdeal h.smoothUnipotent
  reductive := (reductiveCommHopfAlgProperty K).prop_of_iso
    (ObjectProperty.isoMk _ (CommHopfAlgCat.quotientBaseChangeIso (K := K) M)).symm
    (h.reductive.baseChange (K := K))
  normal A := by
    have hmem (I : HopfIdeal k G) :=
      CommHopfAlgCat.mem_quotientPointsSubgroup_baseChangeHopfIdeal_iff (K := K) A I
    have hle := CommHopfAlgCat.quotientPointsSubgroup_le_of_le _
      (CommHopfAlgCat.baseChangeHopfIdeal_mono (K := K) h.le_left) A
    have hn := (Subgroup.normal_subgroupOf_iff
      (CommHopfAlgCat.quotientPointsSubgroup_le_of_le G.obj h.le_left _)).mp
        (h.normal (CommAlgCat.restrictScalarsObj (algebraMap k K) A))
    refine (Subgroup.normal_subgroupOf_iff hle).mpr fun n p hn' hp ↦ (hmem N _).mpr ?_
    rw [map_mul, map_mul, map_inv]
    exact hn _ _ ((hmem N n).mp hn') ((hmem P p).mp hp)
  existsUnique_mul_eq A p hp := by
    have hmem (I : HopfIdeal k G) :=
      CommHopfAlgCat.mem_quotientPointsSubgroup_baseChangeHopfIdeal_iff (K := K) A I
    let e := CommHopfAlgCat.baseChangePointsMulEquiv (K := K) A G.obj
    refine ((e.toEquiv.prodCongr e.toEquiv).existsUnique_congr fun {x} ↦ ?_).mpr
      (h.existsUnique_mul_eq _ (e p) ((hmem P p).mp hp))
    exact and_congr (hmem N _) (and_congr (hmem M _) ((e.injective.eq_iff).symm.trans
      (by simp only [map_mul, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd,
        MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv])))

end TauCeti.HopfIdeal
