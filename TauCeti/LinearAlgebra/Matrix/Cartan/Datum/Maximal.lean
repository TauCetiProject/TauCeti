/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Finite.Basic
public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Basic
import Mathlib.Algebra.Order.Group.Cone
import Mathlib.Order.Preorder.Finite

/-!
# Maximal weights of a finite set

Let `D` be a Cartan datum with weight lattice `X`. The sums of simple roots form a pointed cone, so
they define a partial order on `X`. A finite nonempty set of weights has a maximal element for this
order. No weight above it by a positive multiple of a simple root is in the set.

## Main results

* `TauCeti.CartanDatum.exists_mem_forall_add_succ_nsmul_root_notMem`: a finite nonempty set of
  weights contains a `μ` such that no `μ + rαᵢ` with `r > 0` is in the set.
-/

public section

namespace TauCeti.CartanDatum

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CartanDatum ι X Y)

/-- A finite nonempty set of weights contains a weight `μ` such that no `μ + rαᵢ` with `r > 0` is
in the set. -/
theorem exists_mem_forall_add_succ_nsmul_root_notMem {S : Set X} (hfin : S.Finite)
    (hne : S.Nonempty) : ∃ μ ∈ S, ∀ (i : ι) (r : ℕ), μ + (r + 1) • D.root i ∉ S := by
  let _ : PartialOrder X :=
    .ofAddSubmonoid (M := AddSubmonoid.closure (Set.range D.root)) fun _ hx hnx =>
      D.eq_zero_of_mem_closure_of_neg_mem hx hnx
  obtain ⟨μ, hμ⟩ := hfin.exists_maximal hne
  refine ⟨μ, hμ.1, fun i r h => ?_⟩
  have h1 := PartialOrder.ofAddSubmonoid_le_iff.mp (hμ.2 h
    (PartialOrder.ofAddSubmonoid_le_iff.mpr (by
      rw [add_sub_cancel_left]; exact D.nsmul_root_mem_closure i _)))
  exact D.add_succ_nsmul_root_ne_zero h1 i r (by abel)

end TauCeti.CartanDatum
