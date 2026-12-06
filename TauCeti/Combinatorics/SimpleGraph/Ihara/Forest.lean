/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Ihara.Zeta

import TauCeti.LinearAlgebra.Matrix.Charpoly.Newton
import TauCeti.RingTheory.PowerSeries.Log.Basic
import TauCeti.RingTheory.PowerSeries.Substitution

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

private theorem coeff_logOf_iharaZeta_mul (G : SimpleGraph V) {m : ℕ} (hm : 0 < m) :
    coeff m (logOf G.iharaZeta) * (m : ℚ) = G.closedNonBacktrackingCount m := by
  rw [logOf_iharaZeta, coeff_mk, div_mul_cancel₀ _ (by exact_mod_cast hm.ne')]

private theorem iharaZeta_eq_one_iff_count_eq_zero :
    G.iharaZeta = 1 ↔ ∀ m : ℕ, 0 < m → G.closedNonBacktrackingCount m = 0 := by
  constructor
  · intro h m hm
    apply Nat.cast_injective (R := ℚ)
    rw [← coeff_logOf_iharaZeta_mul G hm, h, logOf_one, map_zero, zero_mul, Nat.cast_zero]
  · intro h
    have hexp : (PowerSeries.mk fun m ↦ (G.closedNonBacktrackingCount m : ℚ) / m) = 0 := by
      ext m
      by_cases hm : m = 0
      · simp [hm]
      · simp [h m (Nat.pos_of_ne_zero hm)]
    simp [iharaZeta_def, hexp, subst_zero_eq_C_constantCoeff]

/-- The Ihara zeta function is one precisely for a forest. -/
theorem iharaZeta_eq_one_iff_isAcyclic [Finite G.Dart] : G.iharaZeta = 1 ↔ G.IsAcyclic :=
  iharaZeta_eq_one_iff_count_eq_zero.trans G.isAcyclic_iff_closedNonBacktrackingCount_eq_zero.symm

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

private theorem hashimotoMatrix_pow_map {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (m : ℕ) :
    (G.hashimotoMatrix R ^ m).map f = G.hashimotoMatrix S ^ m := by
  rw [Matrix.map_pow, hashimotoMatrix_map f (map_zero f) (map_one f)]

/-- For a forest the dart-cardinality power of its Hashimoto matrix is zero over every semiring. -/
theorem IsAcyclic.hashimotoMatrix_pow_card_eq_zero {R : Type*} [Semiring R]
    (hG : G.IsAcyclic) :
    G.hashimotoMatrix R ^ Fintype.card G.Dart = 0 := by
  have hz : G.hashimotoMatrix ℤ ^ Fintype.card G.Dart = 0 :=
    Matrix.pow_card_eq_zero_of_trace_pow_eq_zero fun j hj _ ↦ by
      rw [trace_hashimotoMatrix_pow hj.ne', hG.closedNonBacktrackingCount_eq_zero hj, Nat.cast_zero]
  have hN : G.hashimotoMatrix ℕ ^ Fintype.card G.Dart = 0 := by
    apply Matrix.map_injective (f := Nat.castRingHom ℤ) (Nat.cast_injective (R := ℤ))
    simpa only [hashimotoMatrix_pow_map, Matrix.map_zero _ (map_zero _)] using hz
  simpa only [hashimotoMatrix_pow_map, Matrix.map_zero _ (map_zero _)] using
    congrArg (fun M : Matrix G.Dart G.Dart ℕ ↦ M.map (Nat.castRingHom R)) hN

/-- Over a characteristic-zero semiring, Hashimoto nilpotence characterizes forests. -/
theorem isNilpotent_hashimotoMatrix_iff_isAcyclic {R : Type*} [Semiring R] [CharZero R] :
    IsNilpotent (G.hashimotoMatrix R) ↔ G.IsAcyclic := by
  refine ⟨?_, fun hG ↦ ⟨Fintype.card G.Dart,
    hG.hashimotoMatrix_pow_card_eq_zero⟩⟩
  rintro ⟨m, hm⟩
  have hN : G.hashimotoMatrix ℕ ^ m = 0 := by
    apply Matrix.map_injective (f := Nat.castRingHom R) (Nat.cast_injective (R := R))
    simpa only [hashimotoMatrix_pow_map, Matrix.map_zero _ (map_zero _)] using hm
  have hZ : IsNilpotent (G.hashimotoMatrix ℤ) := by
    refine ⟨m, ?_⟩
    simpa only [hashimotoMatrix_pow_map, Matrix.map_zero _ (map_zero _)] using
      congrArg (fun M : Matrix G.Dart G.Dart ℕ ↦ M.map (Nat.castRingHom ℤ)) hN
  refine G.isAcyclic_iff_closedNonBacktrackingCount_eq_zero.mpr fun k hk ↦ ?_
  apply Nat.cast_injective (R := ℤ)
  rw [← trace_hashimotoMatrix_pow hk.ne', Nat.cast_zero]
  have htrace := Matrix.isNilpotent_trace_of_isNilpotent (hZ.pow_of_pos hk.ne')
  exact htrace.eq_zero

end Hashimoto

end SimpleGraph
