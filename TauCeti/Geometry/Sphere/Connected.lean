/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Ball.Action
public import Mathlib.Analysis.Normed.Module.Connected

import Mathlib.Topology.Separation.Connected

/-!
# Nonemptiness and connectedness of spheres

Unit spheres in nontrivial real normed spaces, and more generally in real seminormed spaces
with a nontrivial topology, are nonempty (`TauCeti.instNonemptySphere`), and spheres in real
normed spaces of dimension at least two are connected. In particular, the unit sphere in
`EuclideanSpace ℝ ι` is connected when `ι` has at least two elements.
`TauCeti.connectedSpace_sphere` and `TauCeti.connectedSpace_euclideanSphere` supply the
connected-space instances used by covering-space, separation and orientation arguments on spheres,
independently of their manifold structure, and the instance
`TauCeti.pathConnectedSpace_euclideanSphere` makes the unit spheres of
`EuclideanSpace ℝ (Fin (n + 2))` path-connected spaces; more generally, the spheres of a real
normed space of dimension at least two are path-connected
(`TauCeti.pathConnectedSpace_sphere_of_finrank_eq`). Every sphere of nonzero radius in a real
normed space of rank greater than one also contains a point distinct from any given antipodal pair
(`TauCeti.exists_sphere_ne_and_ne_neg_of_one_lt_rank`, `TauCeti.exists_sphere_ne_and_ne_neg`).
-/

public section

namespace TauCeti

open Metric Module
open scoped EuclideanSpace

/-- In a real seminormed space with a nontrivial topology (for instance a nontrivial real normed
space), the unit sphere about any point is nonempty. -/
instance instNonemptySphere {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [NontrivialTopology E] (x : E) : Nonempty (sphere x 1) :=
  (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype

/-- Every sphere of nonzero radius in a real normed space of rank greater than one contains a point
distinct from both `p` and `-p`. -/
theorem exists_sphere_ne_and_ne_neg_of_one_lt_rank {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {r : ℝ} (h : 1 < Module.rank ℝ E) (hr : r ≠ 0) (p : sphere (0 : E) r) :
    ∃ q : sphere (0 : E) r, q ≠ p ∧ q ≠ -p := by
  classical
  have : PreconnectedSpace (sphere (0 : E) r) :=
    Subtype.preconnectedSpace (isPreconnected_sphere h 0 r)
  have : Nontrivial (sphere (0 : E) r) := ⟨p, -p, ne_neg_of_mem_sphere ℝ hr p⟩
  have : Infinite (sphere (0 : E) r) := PreconnectedSpace.infinite
  obtain ⟨q, hq⟩ := Infinite.exists_notMem_finset ({p, -p} : Finset (sphere (0 : E) r))
  exact ⟨q, by simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hq⟩

/-- The sphere of nonnegative radius about any point of a real normed space of dimension `n + 2`,
at least two, is path-connected. -/
theorem pathConnectedSpace_sphere_of_finrank_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} (hE : finrank ℝ E = n + 2) (x : E) {r : ℝ} (hr : 0 ≤ r) :
    PathConnectedSpace (sphere x r) :=
  have := Module.finite_of_finrank_eq_succ hE
  isPathConnected_iff_pathConnectedSpace.1 <|
    isPathConnected_sphere (by rw [← finrank_eq_rank, hE]; norm_cast; omega) x hr

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]

/-- For `n ≥ 1`, the unit sphere in an `(n + 1)`-dimensional real normed space is connected. -/
theorem isConnected_sphere_of_one_le (hn : 1 ≤ n) : IsConnected (sphere (0 : E) 1) := by
  refine isConnected_sphere ?_ 0 zero_le_one
  simpa using lt_rank_of_lt_finrank (R := ℝ) (M := E) (n := 1)
    (by rw [Fact.out (p := finrank ℝ E = n + 1)]; omega)

variable (n) in
/-- For `n ≥ 1`, the unit sphere in an `(n + 1)`-dimensional real normed space is a connected
space. -/
theorem connectedSpace_sphere [NeZero n] : ConnectedSpace (sphere (0 : E) 1) :=
  Subtype.connectedSpace (isConnected_sphere_of_one_le (NeZero.one_le (n := n)))

variable (n) in
/-- For `n ≥ 1`, every unit sphere in an `(n + 1)`-dimensional real normed space contains a point
distinct from both `p` and `-p`. -/
theorem exists_sphere_ne_and_ne_neg [NeZero n] (p : sphere (0 : E) 1) :
    ∃ q : sphere (0 : E) 1, q ≠ p ∧ q ≠ -p := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  have hrank : 1 < Module.rank ℝ E := by
    rw [← finrank_eq_rank, Fact.out (p := finrank ℝ E = n + 1)]
    have := NeZero.one_le (n := n)
    exact_mod_cast (by omega : 1 < n + 1)
  exact exists_sphere_ne_and_ne_neg_of_one_lt_rank hrank one_ne_zero p

/-- The unit sphere of `EuclideanSpace ℝ ι` is connected when `ι` has at least two elements. -/
theorem connectedSpace_euclideanSphere {ι : Type*} [Fintype ι] (hι : 1 < Fintype.card ι) :
    ConnectedSpace (sphere (0 : EuclideanSpace ℝ ι) 1) :=
  isConnected_iff_connectedSpace.1 <| isConnected_sphere (by
    rw [← finrank_eq_rank, finrank_euclideanSpace]
    exact_mod_cast hι) 0 zero_le_one

/-- The unit sphere about any point of `EuclideanSpace ℝ (Fin (n + 2))`, of dimension at least two,
is path-connected. In particular the unit circle of `ℝ²` is path-connected. -/
instance pathConnectedSpace_euclideanSphere (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 2))) :
    PathConnectedSpace (sphere x 1) :=
  isPathConnected_iff_pathConnectedSpace.1 <| isPathConnected_sphere (by
    rw [← finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 1 < n + 2)) x zero_le_one

end TauCeti
