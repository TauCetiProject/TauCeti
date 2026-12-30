/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Basic.Real.Basic
public import TauCeti.Combinatorics.SimpleGraph.PathGraph.Basic

/-!
# Distances in Cartesian powers of graphs

The one-skeleton of a cubical grid is a Cartesian power of a path. Splitting off one
coordinate reduces the distance formula to the binary box product, even for disconnected
factors if distances are taken in the extended naturals.
-/

public section

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- Cartesian power of a graph. An edge moves along one factor and fixes all others. -/
def boxPower (m : ℕ) : SimpleGraph (Fin m → V) where
  Adj x y := ∃ i, G.Adj (x i) (y i) ∧ ∀ j, j ≠ i → x j = y j
  symm := ⟨fun _ _ ⟨i, h, e⟩ ↦ ⟨i, h.symm, fun j hj ↦ (e j hj).symm⟩⟩
  loopless := ⟨fun _ ⟨_, h, _⟩ ↦ h.ne rfl⟩

/-- Split the first coordinate off a Cartesian power. -/
def boxPowerSuccIso (m : ℕ) : G.boxPower (m + 1) ≃g G □ G.boxPower m where
  toEquiv := (Fin.consEquiv fun _ ↦ V).symm
  map_rel_iff' {x y} := by
    change G.Adj (x 0) (y 0) ∧ Fin.tail x = Fin.tail y ∨
      (G.boxPower m).Adj (Fin.tail x) (Fin.tail y) ∧ x 0 = y 0 ↔ _
    have h (i : Fin m) : (0 : Fin (m + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
    simp [boxPower, Fin.exists_fin_succ, Fin.forall_fin_succ, funext_iff, Fin.tail,
      h]
    grind

/-- Extended graph distance in a Cartesian power is the sum of the factor distances. -/
theorem edist_boxPower {m : ℕ} (x y : Fin m → V) :
    (G.boxPower m).edist x y = ∑ i, G.edist (x i) (y i) := by
  induction m with
  | zero => simp [Subsingleton.elim x y]
  | succ m ih =>
    rw [← (G.boxPowerSuccIso m).edist_eq x y, edist_boxProd, Fin.sum_univ_succ]
    exact congrArg (G.edist (x 0) (y 0) + ·) (ih (Fin.tail x) (Fin.tail y))

/-- Graph distance in a cubical grid counts unit steps along each axis. -/
theorem dist_boxPower_pathGraph {m n : ℕ} (x y : Fin m → Fin n) :
    ((pathGraph n).boxPower m).dist x y = ∑ i, Nat.dist (x i) (y i) := by
  rw [dist, edist_boxPower]
  simp_rw [← (preconnected_pathGraph n _ _).coe_dist_eq_edist, dist_pathGraph]
  rw [← Nat.cast_sum, ENat.toNat_natCast]

/-- In the triadic grid of the unit cube, combinatorial distance is the sum of the
absolute differences of the physical coordinates multiplied by the subdivision factor. -/
theorem dist_triadicGrid {m k : ℕ} (x y : Fin m → Fin (3 ^ k + 1)) :
    (((pathGraph (3 ^ k + 1)).boxPower m).dist x y : ℝ) =
      3 ^ k * ∑ i, |((x i).val : ℝ) / 3 ^ k - ((y i).val : ℝ) / 3 ^ k| := by
  rw [dist_boxPower_pathGraph, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpow : (0 : ℝ) < 3 ^ k := pow_pos (by norm_num) _
  rw [← sub_div, abs_div, abs_of_pos hpow, mul_div_cancel₀ _ hpow.ne']
  rcases le_total (x i).val (y i).val with h | h
  · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h, abs_sub_comm, abs_of_nonneg]
    exact sub_nonneg.mpr (Nat.cast_le.mpr h)
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le h, Nat.cast_sub h, abs_of_nonneg]
    exact sub_nonneg.mpr (Nat.cast_le.mpr h)

end SimpleGraph
