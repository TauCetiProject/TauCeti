/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Stirling
public import TauCeti.Combinatorics.Matroid.Linear.CompleteGraph
import TauCeti.Combinatorics.Enumerative.Stirling.Bell
import TauCeti.Combinatorics.Enumerative.Stirling.Setoid

/-!
# Regression examples: the complete graphic matroid on three and four points

These examples evaluate the comparison `Matroid.IsLinearMatroid.completeGraphOrderIso` between
equivalence relations and flats of the linear matroid of the vectors `e_i - e_j`, over an arbitrary
division ring `K`, on three and on four points.

* On three points there are five flats. The edges `01` and `12` do not form a flat: their closure
  contains `02`, because `e_0 - e_2 = (e_0 - e_1) + (e_1 - e_2)`.
* On four points there are fifteen flats, of which `1`, `6`, `7`, `1` have rank `0`, `1`, `2`, `3`.
  The flat of the partition `01|23` is `{01, 23}`, of rank `2`.
-/

public section

open Matroid Set

namespace TauCeti.Examples.CompleteGraphicMatroid

variable {K : Type*} [DivisionRing K]

/-! ### Three points -/

section Three

variable {M : Matroid {p : Fin 3 × Fin 3 // p.1 < p.2}}

-- There are as many flats as partitions of three points, over every division ring.
example (h : M.IsLinearMatroid K (completeGraphVector K (Fin 3))) : Nat.card M.Flat = 5 := by
  rw [← Nat.card_congr h.completeGraphOrderIso.toEquiv, Nat.card_setoid, Nat.card_fin,
    Nat.bell_eq_sum_stirlingSecond]
  decide

-- The edges `01` and `12` have `02` in their closure.
example (h : M.IsLinearMatroid K (completeGraphVector K (Fin 3))) :
    ⟨(0, 2), by decide⟩ ∈ M.closure {⟨(0, 1), by decide⟩, ⟨(1, 2), by decide⟩} := by
  have h01 : (SimpleGraph.fromEdgeSet {s((0 : Fin 3), 1), s(1, 2)}).Adj 0 1 := by simp
  have h12 : (SimpleGraph.fromEdgeSet {s((0 : Fin 3), 1), s(1, 2)}).Adj 1 2 := by simp
  rw [h.mem_closure_completeGraphVector_iff, image_pair]
  simpa only [completeGraphEdge_def] using h01.reachable.trans h12.reachable

-- So these two edges do not form a flat: a relation with `0 ~ 1` and `1 ~ 2` has `0 ~ 2`.
example (h : M.IsLinearMatroid K (completeGraphVector K (Fin 3))) :
    ¬ M.IsFlat {⟨(0, 1), by decide⟩, ⟨(1, 2), by decide⟩} := by
  rw [h.isFlat_completeGraphVector_iff]
  rintro ⟨r, hr⟩
  have h01 : r 0 1 := (Set.ext_iff.1 hr ⟨(0, 1), by decide⟩).1 (by simp)
  have h12 : r 1 2 := (Set.ext_iff.1 hr ⟨(1, 2), by decide⟩).1 (by simp)
  simpa using (Set.ext_iff.1 hr ⟨(0, 2), by decide⟩).2 (r.trans h01 h12)

end Three

/-! ### Four points -/

section Four

variable {M : Matroid {p : Fin 4 × Fin 4 // p.1 < p.2}}

example (h : M.IsLinearMatroid K (completeGraphVector K (Fin 4))) : Nat.card M.Flat = 15 := by
  rw [← Nat.card_congr h.completeGraphOrderIso.toEquiv, Nat.card_setoid, Nat.card_fin,
    Nat.bell_eq_sum_stirlingSecond]
  decide

/-- The flats of rank `k` correspond to the partitions of the four points into `j = 4 - k`
blocks. -/
theorem card_flat_eRk_eq (h : M.IsLinearMatroid K (completeGraphVector K (Fin 4)))
    {j k : ℕ} (hjk : k + j = 4) :
    Nat.card {F : M.Flat // M.eRk F = k} = Nat.stirlingSecond 4 j := by
  have hcard := Setoid.card_subtype_card_quotient_eq_stirlingSecond (Fin 4) j
  rw [Nat.card_fin] at hcard
  rw [← hcard]
  refine (Nat.card_congr (h.completeGraphOrderIso.toEquiv.subtypeEquiv fun r ↦ ?_)).symm
  have hr := h.eRk_completeGraphOrderIso_add_card_quotient r
  rw [Nat.card_fin] at hr
  have hne : M.eRk (h.completeGraphOrderIso r) ≠ ⊤ := fun htop ↦ by simp [htop] at hr
  rw [RelIso.coe_fn_toEquiv]
  lift M.eRk (h.completeGraphOrderIso r) to ℕ using hne with m
  norm_cast at hr ⊢
  omega

example (h : M.IsLinearMatroid K (completeGraphVector K (Fin 4))) :
    Nat.card {F : M.Flat // M.eRk F = (0 : ℕ)} = 1 ∧
    Nat.card {F : M.Flat // M.eRk F = (1 : ℕ)} = 6 ∧
    Nat.card {F : M.Flat // M.eRk F = (2 : ℕ)} = 7 ∧
    Nat.card {F : M.Flat // M.eRk F = (3 : ℕ)} = 1 := by
  rw [card_flat_eRk_eq h (j := 4) rfl, card_flat_eRk_eq h (j := 3) rfl,
    card_flat_eRk_eq h (j := 2) rfl, card_flat_eRk_eq h (j := 1) rfl]
  decide

/-- The partition `01|23` of the four points `0, 1, 2, 3`, by the map to its two blocks. -/
def twoPairs : Fin 4 → Fin 2 := ![0, 0, 1, 1]

-- The flat of `01|23` consists of the edges `01` and `23`.
example (h : M.IsLinearMatroid K (completeGraphVector K (Fin 4))) :
    (h.completeGraphOrderIso (Setoid.ker twoPairs) : Set {p : Fin 4 × Fin 4 // p.1 < p.2}) =
      {⟨(0, 1), by decide⟩, ⟨(2, 3), by decide⟩} := by
  ext p
  rw [SetLike.mem_coe, h.mem_completeGraphOrderIso_apply, Setoid.ker_def]
  revert p
  decide

-- The rank of the flat of `01|23` is `4 - 2`.
example (h : M.IsLinearMatroid K (completeGraphVector K (Fin 4))) :
    M.eRk (h.completeGraphOrderIso (Setoid.ker twoPairs)) = 2 := by
  have hr := h.eRk_completeGraphOrderIso_add_card_quotient (Setoid.ker twoPairs)
  rw [Nat.card_congr (Setoid.quotientKerEquivOfSurjective twoPairs (by decide)), Nat.card_fin,
    Nat.card_fin] at hr
  exact ENat.add_left_injective_of_ne_top (ENat.natCast_ne_top 2) (hr.trans (by norm_num))

end Four

end TauCeti.Examples.CompleteGraphicMatroid
