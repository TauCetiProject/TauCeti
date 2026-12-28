/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Discrepancy.Linear
public import TauCeti.Combinatorics.Discrepancy.Restriction

/-!
# Discrepancies of small families of sets

A single set has discrepancy `0` or `1`, according to the parity of its size. For the family whose
only set is a pair of points the discrepancy is `0`, while the hereditary and the linear discrepancy
of its incidence matrix are `1`: restricting to one of the points leaves a set of size `1`.

The Beck–Fiala bound `2t - 1` is attained by disjoint singletons, for which `t = 1`, and it fails
for `t = 0`. Repeated sets count in the degree of a point but do not change the discrepancy.
-/

open Finset

public section

namespace TauCeti.SetSystemDiscChecks

variable {V : Type*}

example : setSystemDisc (fun _ : Unit ↦ ({0, 1} : Finset (Fin 2))) = 0 := by
  simp

example : setSystemDisc (fun _ : Unit ↦ ({0} : Finset (Fin 2))) = 1 := by
  simp

example : setSystemDisc (fun _ : Unit ↦ (∅ : Finset V)) = 0 := by
  simp

-- Restricting the pair `{0, 1}` to the point `0` raises the discrepancy from `0` to `1`.
example : (incidenceMatrix fun _ : Unit ↦ ({0, 1} : Finset (Fin 2))).hereditaryDiscrepancy = 1 := by
  apply le_antisymm
  · have h := hereditaryDiscrepancy_incidenceMatrix_le_two_mul_sub_one
      (fun _ : Unit ↦ ({0, 1} : Finset (Fin 2))) 1 le_rfl fun v ↦ Finite.card_subtype_le _
        |>.trans_eq Nat.card_unique
    norm_num at h ⊢
    exact h
  · refine le_trans ?_ (setSystemDisc_inter_le_hereditaryDiscrepancy_incidenceMatrix _ {0})
    simp

-- The weights `(1, 0)` have sum `1`, at distance `1` from the sums `-2, 0, 2` of two signs.
example : (incidenceMatrix fun _ : Unit ↦ ({0, 1} : Finset (Fin 2))).linearDiscrepancy = 1 := by
  apply le_antisymm
  · refine Matrix.linearDiscrepancy_le_of_forall _ zero_le_one fun w ↦ ?_
    have h0 := (w 0).property
    have h1 := (w 1).property
    rw [Set.mem_Icc] at h0 h1
    rcases lt_or_ge 1 ((w 0 : ℝ) + w 1) with h | h
    · refine ⟨![1, 1], fun _ ↦ ?_⟩
      rw [abs_le]
      constructor <;> simp <;> linarith
    rcases lt_or_ge ((w 0 : ℝ) + w 1) (-1) with h' | h'
    · refine ⟨![-1, -1], fun _ ↦ ?_⟩
      rw [abs_le]
      constructor <;> simp <;> linarith
    · refine ⟨![1, -1], fun _ ↦ ?_⟩
      rw [abs_le]
      constructor <;> simp <;> linarith
  · obtain ⟨x, hx⟩ := (incidenceMatrix fun _ : Unit ↦
      ({0, 1} : Finset (Fin 2))).exists_forall_abs_sum_mul_sub_le_linearDiscrepancy
        ![⟨1, by norm_num⟩, ⟨0, by norm_num⟩]
    refine le_trans ?_ (hx ())
    rcases Int.units_eq_one_or (x 0) with h0 | h0 <;>
      rcases Int.units_eq_one_or (x 1) with h1 | h1 <;> norm_num [h0, h1]

-- Disjoint singletons have degree `1`, and attain the Beck–Fiala bound `2 * 1 - 1`.
example [Finite V] [Nonempty V] : setSystemDisc (fun v : V ↦ {v}) = 2 * (1 : ℕ) - 1 := by
  apply le_antisymm
  · exact setSystemDisc_le_two_mul_sub_one _ 1 le_rfl fun v ↦ by simp
  · norm_num [le_setSystemDisc_iff, abs_unit_intCast]

-- The identity matrix is the incidence matrix of the singletons; its hereditary discrepancy is `1`.
example [Finite V] [Nonempty V] [DecidableEq V] :
    (1 : Matrix V V ℝ).hereditaryDiscrepancy = 1 := by
  have h1 : (1 : Matrix V V ℝ) = incidenceMatrix fun v ↦ {v} := by
    ext i j
    simp [Matrix.one_apply, eq_comm]
  have := Fintype.ofFinite V
  apply le_antisymm
  · have h := hereditaryDiscrepancy_incidenceMatrix_le_two_mul_sub_one (fun v : V ↦ {v}) 1 le_rfl
      fun v ↦ by simp
    norm_num at h
    rwa [h1]
  · refine le_trans ?_ (Matrix.discrepancy_le_hereditaryDiscrepancy _)
    simp [Matrix.le_discrepancy_iff, Matrix.one_apply, abs_unit_intCast]

-- The hypothesis `1 ≤ t` cannot be dropped: an empty set has every degree `0`.
example : ¬ setSystemDisc (fun _ : Unit ↦ (∅ : Finset V)) ≤ 2 * (0 : ℕ) - 1 := by
  norm_num

-- The set `{0}`, taken twice, has degree `2` at `0` and discrepancy `1`.
example : Nat.card {i : Fin 2 // (0 : Fin 1) ∈ (fun _ ↦ {0} : Fin 2 → Finset (Fin 1)) i} = 2 ∧
    setSystemDisc (fun _ : Fin 2 ↦ ({0} : Finset (Fin 1))) = 1 := by
  simp

end TauCeti.SetSystemDiscChecks

end
