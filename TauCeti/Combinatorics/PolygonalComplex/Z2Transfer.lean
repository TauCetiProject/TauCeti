/-
Copyright (c) 2026 Eduardo Nava-Hernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The transfer matrix of a single `ℤ/2` link and the string tension

The transfer matrix of a single `ℤ/2` link at inverse temperature `β` is the symmetric matrix
`T_β = !![e^β, e^-β; e^-β, e^β]` on `ℓ²(ℤ/2)`. Its eigenvectors are `|+⟩ = (1, 1)` and
`|−⟩ = (1, -1)`, with eigenvalues `2 cosh β` and `2 sinh β`. For `β > 0` the log-ratio of the
two eigenvalues is the string tension `σ_β = -log (tanh β)` of the `ℤ/2` lattice gauge field,
which is positive.

## Main results

* `TauCeti.z2Transfer`: the transfer matrix `T_β`.
* `TauCeti.z2Transfer_diag`, `TauCeti.z2Transfer_off_diag`: the entries of `T_β`, on and
  off the diagonal.
* `TauCeti.z2Transfer_isHermitian`: `T_β` is symmetric.
* `TauCeti.z2Transfer_mulVec_plus`, `TauCeti.z2Transfer_mulVec_minus`: the two eigenpairs.
* `TauCeti.stringTension`: the string tension `-log (tanh β)`.
* `TauCeti.stringTension_def`: `σ_β = -log (tanh β)`.
* `TauCeti.stringTension_pos`: `0 < stringTension β` for `0 < β`.
* `TauCeti.exp_neg_stringTension`: `exp (-σ_β) = tanh β` for `0 < β`.
* `TauCeti.log_cosh_div_sinh_eq_stringTension`: the log-ratio of the eigenvalues is the
  string tension.

## References

* F. J. Wegner, *Duality in generalized Ising models and phase transitions without local order
  parameters*, J. Math. Phys. 12 (1971), 2259–2272.
* J. B. Kogut, *An introduction to lattice gauge theory and spin systems*, Rev. Mod. Phys. 51
  (1979), 659–713, §III.
-/

public section

namespace TauCeti

open Real Matrix

/-- The transfer matrix `T_β` of a single `ℤ/2` link on `ℓ²(ℤ/2)`. -/
noncomputable def z2Transfer (β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![exp β, exp (-β); exp (-β), exp β]

/-- The string tension `σ_β = -log (tanh β)`. -/
noncomputable def stringTension (β : ℝ) : ℝ := -log (tanh β)

/-- `σ_β = -log (tanh β)`. -/
theorem stringTension_def (β : ℝ) : stringTension β = -log (tanh β) :=
  (rfl)

/-- `tanh` is positive on positive reals. -/
private theorem tanh_pos_of_pos {β : ℝ} (hβ : 0 < β) : 0 < tanh β := by
  rw [tanh_eq_sinh_div_cosh]
  exact div_pos (sinh_pos_iff.mpr hβ) (cosh_pos β)

/-- Diagonal entries of `T_β`. -/
theorem z2Transfer_diag (β : ℝ) (i : Fin 2) : z2Transfer β i i = exp β := by
  fin_cases i <;> simp [z2Transfer]

/-- Off-diagonal entries of `T_β`. -/
theorem z2Transfer_off_diag {β : ℝ} {i j : Fin 2} (h : i ≠ j) :
    z2Transfer β i j = exp (-β) := by
  fin_cases i <;> fin_cases j <;> simp_all [z2Transfer]

/-- `T_β` is symmetric. -/
theorem z2Transfer_isHermitian (β : ℝ) : (z2Transfer β).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [z2Transfer]

/-- `T_β |+⟩ = 2 cosh β |+⟩`. -/
theorem z2Transfer_mulVec_plus (β : ℝ) :
    z2Transfer β *ᵥ ![1, 1] = (2 * cosh β) • ![(1 : ℝ), 1] := by
  ext i
  fin_cases i <;> simp [z2Transfer, cosh_eq] <;> ring

/-- `T_β |−⟩ = 2 sinh β |−⟩`. -/
theorem z2Transfer_mulVec_minus (β : ℝ) :
    z2Transfer β *ᵥ ![1, -1] = (2 * sinh β) • ![(1 : ℝ), -1] := by
  ext i
  fin_cases i <;> simp [z2Transfer, sinh_eq] <;> ring

/-- The string tension is positive for `0 < β`, since `0 < tanh β < 1`. -/
theorem stringTension_pos {β : ℝ} (hβ : 0 < β) : 0 < stringTension β := by
  rw [stringTension_def, neg_pos]
  exact log_neg (tanh_pos_of_pos hβ) (tanh_lt_one β)

/-- The exponential of the negated string tension recovers `tanh β`; this is the bridge
used by the area law to write `tanh β ^ |S|` as `exp (-stringTension β * |S|)`. -/
theorem exp_neg_stringTension {β : ℝ} (hβ : 0 < β) :
    exp (-stringTension β) = tanh β := by
  rw [stringTension_def, neg_neg]
  exact exp_log (tanh_pos_of_pos hβ)

/-- The log-ratio of the two eigenvalues of `T_β` is the string tension. -/
theorem log_cosh_div_sinh_eq_stringTension (β : ℝ) :
    log ((2 * cosh β) / (2 * sinh β)) = stringTension β := by
  rw [mul_div_mul_left _ _ two_ne_zero, stringTension_def, ← log_inv, tanh_eq_sinh_div_cosh,
    inv_div]

end TauCeti
