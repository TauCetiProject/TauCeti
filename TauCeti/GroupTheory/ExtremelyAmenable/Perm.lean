/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.ExtremelyAmenable.Basic
public import TauCeti.Topology.Algebra.Group.Perm
import TauCeti.ModelTheory.RelationalConfiguration.BinRel

/-!
# Full permutation groups are not extremely amenable

For a discrete space `α` with at least two points, the group `Equiv.Perm α`, with the topology of
pointwise convergence, is not extremely amenable. It acts on the compact space of linear orders of
`α`, and the transposition of two points changes every linear order. In particular the infinite
symmetric group `Equiv.Perm ℕ` is not extremely amenable.

## Main results

* `Equiv.Perm.extremelyAmenable_iff_subsingleton`: `Equiv.Perm α` is extremely amenable exactly when
  `α` has at most one point.

## References

* A. S. Kechris, V. G. Pestov, S. Todorcevic, *Fraïssé limits, Ramsey theory, and topological
  dynamics of automorphism groups*, Geom. Funct. Anal. 15 (2005), 106–189.
-/

public section

open TauCeti

universe u

namespace Equiv.Perm

/-- **The permutation group of a discrete space is extremely amenable exactly when the space has at
most one point.** -/
@[simp]
theorem extremelyAmenable_iff_subsingleton {α : Type u} [TopologicalSpace α] [DiscreteTopology α] :
    ExtremelyAmenable.{u, u} (Equiv.Perm α) ↔ Subsingleton α := by
  classical
  refine ⟨fun h => ⟨fun x y => by_contra fun hxy => ?_⟩, fun _ => .of_subsingleton⟩
  -- the compact space of linear orders of `α` is nonempty, so it contains a fixed point `r`
  obtain ⟨_, -⟩ := exists_wellFoundedLT α
  have : Nonempty (BinRel.linearOrders α) := ⟨⟨_, BinRel.ofLT_mem_linearOrders⟩⟩
  obtain ⟨r, hr⟩ := h.exists_forall_smul_eq (BinRel.linearOrders α)
  obtain ⟨hirr, htrans, htot⟩ := BinRel.mem_linearOrders_iff_forall.1 r.property
  -- the transposition of `x` and `y` exchanges `r x y` and `r y x`, one of which holds
  have hfix : swap x y • (r : BinRel α) = r := congrArg Subtype.val (hr (swap x y))
  have hswap : (r : BinRel α) y x = (r : BinRel α) x y := by
    simpa [BinRel.smul_apply] using congrFun (congrFun hfix x) y
  have hxy' : (r : BinRel α) x y = true := (htot x y hxy).elim id fun h' => hswap ▸ h'
  simpa [hirr x] using htrans x y x hxy' (hswap.trans hxy')

end Equiv.Perm
