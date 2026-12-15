/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Conj
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Diagonal.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection.FinTwo

/-!
# The standard translation of `SL₂(ℤ/n)`

The standard translation `!![1, 1; 0, 1]` of `SL₂(ℤ/n)` is the transvection with parameter `1`, so
its `m`-th power is `!![1, m; 0, 1]`. For a unit `u` modulo `n`, conjugation by `diag(u, u⁻¹)`
multiplies the parameter of an upper transvection by `u²`. So the translation is conjugate to its
`u²`-th power, and in every representation of `SL₂(ℤ/n)` the two act with the same eigenvalues and
multiplicities.

## Main definitions

* `Matrix.SpecialLinearGroup.translation n`: the translation `!![1, 1; 0, 1]` of `SL₂(ℤ/n)`.

## Main results

* `Matrix.SpecialLinearGroup.translation_def`: the translation as a bundled matrix literal.
* `Matrix.SpecialLinearGroup.coe_translation_pow`: its powers are `!![1, m; 0, 1]`.
* `Matrix.SpecialLinearGroup.isConj_translation_pow_val_sq`: the translation is conjugate to its
  `u²`-th power for every unit `u` modulo `n`.
-/

public section

namespace Matrix.SpecialLinearGroup

variable {n : ℕ}

/-- The standard translation `!![1, 1; 0, 1]` of `SL₂(ℤ/n)`. -/
def translation (n : ℕ) : SpecialLinearGroup (Fin 2) (ZMod n) :=
  transvection (zero_ne_one' (Fin 2)) 1

/-- The translation is the transvection with parameter `1`. -/
theorem translation_eq_transvection (n : ℕ) :
    translation n = transvection (zero_ne_one' (Fin 2)) 1 := (rfl)

/-- The underlying matrix of the translation is `!![1, 1; 0, 1]`. -/
@[simp]
theorem coe_translation (n : ℕ) :
    (translation n : Matrix (Fin 2) (Fin 2) (ZMod n)) = !![1, 1; 0, 1] := by
  rw [translation_eq_transvection, coe_transvection_zero_one]

/-- The translation as a bundled matrix literal. -/
theorem translation_def (n : ℕ) :
    translation n = ⟨!![1, 1; 0, 1], by simp [det_fin_two]⟩ :=
  Subtype.ext (coe_translation n)

/-- The `m`-th power of the translation is the transvection with parameter `m`. -/
theorem translation_pow (m : ℕ) :
    translation n ^ m = transvection (zero_ne_one' (Fin 2)) (m : ZMod n) := by
  rw [translation_eq_transvection, transvection_pow, nsmul_one]

/-- The powers of the translation: `!![1, 1; 0, 1] ^ m = !![1, m; 0, 1]`. -/
theorem coe_translation_pow (m : ℕ) :
    ((translation n ^ m : SpecialLinearGroup (Fin 2) (ZMod n)) : Matrix (Fin 2) (Fin 2) (ZMod n)) =
      !![1, (m : ZMod n); 0, 1] := by
  rw [translation_pow, coe_transvection_zero_one]

/-- **The translation is conjugate to its `u²`-th power** for every unit `u` modulo `n`, by the
diagonal matrix `diag(u, u⁻¹)`. -/
theorem isConj_translation_pow_val_sq (u : (ZMod n)ˣ) :
    IsConj (translation n) (translation n ^ ((u ^ 2 : (ZMod n)ˣ) : ZMod n).val) := by
  rcases eq_or_ne n 0 with rfl | hn
  · -- Over `ZMod 0 = ℤ` every unit has square `1`.
    have hu : u ^ 2 = 1 := Int.units_sq u
    have h1 : (1 : ZMod 0).val = 1 := ZMod.val_one'' zero_ne_one
    rw [hu, Units.val_one, h1, pow_one]
  have : NeZero n := ⟨hn⟩
  have h01 := zero_ne_one' (Fin 2)
  have hdiag : (diag2nUnit h01 u : Matrix (Fin 2) (Fin 2) (ZMod n)).IsDiag := by
    rw [diag2nUnit_coe]
    exact isDiag_diagonal _
  have h := diagonal_mul_transvection h01 hdiag 1
  rw [diag2nUnit_inv, diag2nUnit_coe, diag2nUnit_coe] at h
  rw [translation_pow, ZMod.natCast_zmod_val, translation_eq_transvection]
  refine isConj_iff.2 ⟨diag2nUnit h01 u, mul_inv_eq_iff_eq_mul.2 (h.trans ?_)⟩
  simp [sq]

end Matrix.SpecialLinearGroup
