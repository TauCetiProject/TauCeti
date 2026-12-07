/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Ihara.Zeta

/-!
# Forest criteria for Ihara zeta and the Hashimoto matrix

For graphs with finitely many darts, the Ihara zeta function equals one exactly for forests.
For finite graphs, the reversed Hashimoto characteristic polynomial over ℚ and the nilpotence
of the Hashimoto matrix over a characteristic-zero semiring also detect acyclicity.
A forest's Hashimoto matrix has zero power at the number of darts over any semiring.
-/

public section

open Matrix PowerSeries

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- For a graph with finitely many darts, the Ihara zeta function is one precisely when the graph
is a forest. -/
theorem iharaZeta_eq_one_iff_isAcyclic [Finite G.Dart] : G.iharaZeta = 1 ↔ G.IsAcyclic :=
  G.iharaZeta_eq_one_iff_closedNonBacktrackingCount_eq_zero.trans
    G.isAcyclic_iff_closedNonBacktrackingCount_eq_zero.symm

section Hashimoto

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- The reversed Hashimoto characteristic polynomial over `ℚ` is one precisely for a forest. -/
theorem charpolyRev_hashimotoMatrix_eq_one_iff_isAcyclic :
    (G.hashimotoMatrix ℚ).charpolyRev = 1 ↔ G.IsAcyclic := by
  rw [← iharaZeta_eq_one_iff_isAcyclic]
  constructor
  · intro h
    simpa [h] using G.iharaZeta_mul_charpolyRev
  · intro h
    apply Polynomial.coe_injective
    simpa [h] using G.iharaZeta_mul_charpolyRev

/-- For a forest the dart-cardinality power of its Hashimoto matrix is zero over every semiring. -/
theorem IsAcyclic.hashimotoMatrix_pow_card_eq_zero {R : Type*} [Semiring R]
    (hG : G.IsAcyclic) :
    G.hashimotoMatrix R ^ Fintype.card G.Dart = 0 := by
  have hz : G.hashimotoMatrix ℤ ^ Fintype.card G.Dart = 0 :=
    Matrix.pow_card_eq_zero_of_trace_pow_eq_zero fun j hj _ ↦ by
      rw [trace_hashimotoMatrix_pow hj.ne', hG.closedNonBacktrackingCount_eq_zero hj, Nat.cast_zero]
  have hN : G.hashimotoMatrix ℕ ^ Fintype.card G.Dart = 0 := by
    apply (map_eq_zero_iff (Nat.castRingHom ℤ).mapMatrix
      (Matrix.map_injective (Nat.cast_injective (R := ℤ)))).mp
    simpa only [RingHom.mapMatrix_apply, hashimotoMatrix_pow_map] using hz
  rw [← G.hashimotoMatrix_pow_map (Nat.castRingHom R), hN, Matrix.map_zero _ (map_zero _)]

/-- Over a characteristic-zero semiring, Hashimoto nilpotence characterizes forests. -/
theorem isNilpotent_hashimotoMatrix_iff_isAcyclic {R : Type*} [Semiring R] [CharZero R] :
    IsNilpotent (G.hashimotoMatrix R) ↔ G.IsAcyclic := by
  refine ⟨?_, fun hG ↦ ⟨Fintype.card G.Dart,
    hG.hashimotoMatrix_pow_card_eq_zero⟩⟩
  intro h
  have hN : IsNilpotent (G.hashimotoMatrix ℕ) := by
    apply (IsNilpotent.map_iff (f := (Nat.castRingHom R).mapMatrix)
      (Matrix.map_injective (Nat.cast_injective (R := R)))).mp
    simpa only [RingHom.mapMatrix_apply, hashimotoMatrix_map _ (map_zero _) (map_one _)] using h
  have hZ : IsNilpotent (G.hashimotoMatrix ℤ) := by
    simpa only [RingHom.mapMatrix_apply, hashimotoMatrix_map _ (map_zero _) (map_one _)] using
      hN.map (Nat.castRingHom ℤ).mapMatrix
  refine G.isAcyclic_iff_closedNonBacktrackingCount_eq_zero.mpr fun k hk ↦ ?_
  apply Nat.cast_injective (R := ℤ)
  rw [← trace_hashimotoMatrix_pow hk.ne', Nat.cast_zero]
  have htrace := Matrix.isNilpotent_trace_of_isNilpotent (hZ.pow_of_pos hk.ne')
  exact htrace.eq_zero

end Hashimoto

end SimpleGraph
