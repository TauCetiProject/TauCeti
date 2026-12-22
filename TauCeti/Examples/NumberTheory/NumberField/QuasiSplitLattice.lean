/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.QuasiSplitLattice

/-!
# The quasi-split self-dual lattice: checks

These examples test the rational alternating form `TauCeti.quasiSplitPairing`, the lattice
`TauCeti.quasiSplitLattice` and `TauCeti.UnitarySimilitudeDatum`:

* the form vanishes on a zero argument, takes the pair `(e₀, e₁)` for `n = 1` to `[F : ℚ]`, and
  changes sign when the two vectors are exchanged;
* the standard vector `e₀` lies in the lattice for `n = 1`;
* `d = 1` for an imaginary quadratic field and `n = 1`, and `d = 18` for real degree two and
  `n = 3`;
* for `n = 0` the form is zero; a unitary similitude datum asks for `n ≥ 1`.
-/

public section

open NumberField Module

namespace TauCeti

variable {F : Type*} [Field F] [NumberField F] [IsCMField F]

omit [IsCMField F] in
/-- The trace of `1` from `F` to `ℚ` is the degree `[F : ℚ]`. -/
theorem quasiSplitLattice_example_trace_one : Algebra.trace ℚ F 1 = finrank ℚ F := by
  simpa using Algebra.trace_algebraMap (R := ℚ) (S := F) 1

example (n : ℕ) (y : Fin (n + n) → F) : quasiSplitPairing F n 0 y = 0 := by
  simp

/-- The form pairs `e₀` with `e₁` to `tr_{F/ℚ} 1 = [F : ℚ]`. -/
example : quasiSplitPairing F 1 (Pi.single 0 1) (Pi.single 1 1) = finrank ℚ F := by
  simpa [quasiSplitLattice_example_trace_one] using
    quasiSplitPairing_single_addNat (F := F) (Pi.single 0 1) (0 : Fin 1) 1

/-- Exchanging `e₀` and `e₁` changes the sign. -/
example : quasiSplitPairing F 1 (Pi.single 1 1) (Pi.single 0 1) = -finrank ℚ F := by
  simpa [quasiSplitLattice_example_trace_one] using
    quasiSplitPairing_single_castAdd (F := F) (Pi.single 1 1) (0 : Fin 1) 1

example : (Pi.single 0 1 : Fin (1 + 1) → F) ∈ (quasiSplitLattice F 1).toSubmodule := by
  rw [mem_quasiSplitLattice]
  simp [Fin.forall_fin_one, FractionalIdeal.zero_mem]

/-- An imaginary quadratic field with `n = 1` has `d = 1`. -/
example (h : finrank ℚ F = 2) : UnitarySimilitudeDatum.dimension F 1 = 1 := by
  rw [UnitarySimilitudeDatum.dimension_def,
    IsCMField.finrank_maximalRealSubfield_eq_one_of_finrank_eq_two h]
  norm_num

/-- Real degree two with `n = 3` has `d = 18`. -/
example (h : finrank ℚ (maximalRealSubfield F) = 2) :
    UnitarySimilitudeDatum.dimension F 3 = 18 := by
  rw [UnitarySimilitudeDatum.dimension_def, h]
  norm_num

/-- For `n = 0` the ambient space is zero, so the form is zero. -/
example : quasiSplitPairing F 0 = 0 := by
  ext x
  exact x.elim0

end TauCeti
