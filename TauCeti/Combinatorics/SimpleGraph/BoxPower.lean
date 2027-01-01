/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import TauCeti.Combinatorics.SimpleGraph.PathGraph.Basic

/-!
# Distances in Cartesian powers of graphs

The one-skeleton of a cubical grid is a Cartesian power of a path. Splitting off one
coordinate reduces the distance formula to the binary box product, even for disconnected
factors if distances are taken in the extended naturals. This generalizes the
complete-factor construction in
`SimpleGraph.hammingGraphSuccIso` and `SimpleGraph.hammingGraph_edist`.
-/

public section

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- Cartesian power of a graph. An edge moves along one factor and fixes all others. -/
def boxPower (m : ℕ) : SimpleGraph (Fin m → V) where
  Adj x y := ∃ i, G.Adj (x i) (y i) ∧ ∀ j, j ≠ i → x j = y j
  symm := ⟨fun _ _ ⟨i, h, e⟩ ↦ ⟨i, h.symm, fun j hj ↦ (e j hj).symm⟩⟩
  loopless := ⟨fun _ ⟨_, h, _⟩ ↦ h.ne rfl⟩

/-- Adjacent tuples move along an edge in one coordinate and agree elsewhere. -/
@[simp] theorem boxPower_adj {m : ℕ} {x y : Fin m → V} :
    (G.boxPower m).Adj x y ↔ ∃ i, G.Adj (x i) (y i) ∧ ∀ j, j ≠ i → x j = y j :=
  Iff.rfl

/-- Split the first coordinate off a Cartesian power. -/
def boxPowerSuccIso (m : ℕ) : G.boxPower (m + 1) ≃g G □ G.boxPower m where
  toEquiv := (Fin.consEquiv fun _ ↦ V).symm
  map_rel_iff' {x y} := by
    simp only [boxProd_adj, Fin.consEquiv_symm_apply, boxPower_adj]
    have h (i : Fin m) : (0 : Fin (m + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
    simp [Fin.exists_fin_succ, Fin.forall_fin_succ, funext_iff, Fin.tail,
      h]
    grind

/-- Splitting a tuple returns its head and tail. -/
@[simp] theorem boxPowerSuccIso_apply {m : ℕ} (x : Fin (m + 1) → V) :
    G.boxPowerSuccIso m x = (x 0, Fin.tail x) :=
  (rfl)

/-- The inverse inserts the head before the remaining coordinates. -/
@[simp] theorem boxPowerSuccIso_symm_apply {m : ℕ} (p : V × (Fin m → V)) :
    (G.boxPowerSuccIso m).symm p = Fin.cons p.1 p.2 :=
  (rfl)

/-- Extended graph distance in a Cartesian power is the sum of the factor distances. -/
@[simp] theorem edist_boxPower {m : ℕ} (x y : Fin m → V) :
    (G.boxPower m).edist x y = ∑ i, G.edist (x i) (y i) := by
  induction m with
  | zero => simp [Subsingleton.elim x y]
  | succ m ih =>
    rw [← (G.boxPowerSuccIso m).edist_eq x y, boxPowerSuccIso_apply, boxPowerSuccIso_apply,
      edist_boxProd, Fin.sum_univ_succ]
    exact congrArg (G.edist (x 0) (y 0) + ·) (ih (Fin.tail x) (Fin.tail y))

/-- Graph distance in a cubical grid counts unit steps along each axis. -/
@[simp] theorem dist_boxPower_pathGraph {m n : ℕ} (x y : Fin m → Fin n) :
    ((pathGraph n).boxPower m).dist x y = ∑ i, Nat.dist (x i) (y i) := by
  rw [dist, edist_boxPower]
  simp_rw [← (preconnected_pathGraph n _ _).coe_dist_eq_edist, dist_pathGraph]
  rw [← Nat.cast_sum, ENat.toNat_natCast]

end SimpleGraph
