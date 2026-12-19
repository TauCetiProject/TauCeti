/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.Cerf.BirthDeathPoint
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.ZPow
import TauCeti.Analysis.Calculus.Morse.OneDimensional
import TauCeti.Analysis.Calculus.Morse.Prod
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Examples of birth–death points

Checks of the definition `TauCeti.IsBirthDeathPoint`, on the model functions of Cerf's theory.

* **`x³ / 3` on `ℝ`.** The origin is a birth–death point of index `0`: the Hessian vanishes, so
  its kernel is the whole line, and the third derivative is `2`
  (`TauCeti.isBirthDeathPoint_birthDeathPotential_zero`).
* **`x³ / 3 - y²` on `ℝ²`.** The origin is a birth–death point of index `1`: the Hessian is
  `diag(0, -2)`, its kernel is spanned by `e₁`, along which the third derivative is `2`.
* **`x⁴` on `ℝ`.** The kernel of the Hessian at `0` is a line, but the third derivative vanishes
  there: the origin is not a birth–death point.
* **`x³ / 3 + y³ / 3` on `ℝ²`.** The Hessian vanishes at the origin, so its kernel has dimension
  two: the origin is not a birth–death point.
* **Transversality.** The family `x³ / 3 - s x` passes transversally through the birth–death point
  `0` of `x³ / 3` at `s = 0` (`TauCeti.isTransverseBirthDeath_birthDeathPotential`), whereas the
  constant family `x³ / 3` does not
  (`TauCeti.not_isTransverseBirthDeath_birthDeathPotential_zero`).
-/

public section

namespace TauCeti

/-- `y ↦ -y²` has a nondegenerate critical point at `0`, a local maximum. -/
theorem isNondegenerateCriticalPoint_neg_sq_zero :
    IsNondegenerateCriticalPoint (fun y : ℝ ↦ -y ^ 2) 0 := by
  rw [isNondegenerateCriticalPoint_real_iff (by fun_prop)]
  exact ⟨by simp, by simp⟩

/-! ### `x³ / 3` and `x³ / 3 - y²` -/

example : IsBirthDeathPoint (birthDeathPotential 0) 0 :=
  isBirthDeathPoint_birthDeathPotential_zero

/-- The birth–death point of `x³ / 3` has index `0`. -/
example : morseIndex (birthDeathPotential 0) 0 = 0 := by
  have h : hessianQuadraticForm (birthDeathPotential 0) 0 = 0 := by
    ext v
    rw [hessianQuadraticForm_real_apply, iteratedDeriv_two_birthDeathPotential]
    simp
  rw [morseIndex_def, h, QuadraticForm.sigNeg_zero]

/-- `x³ / 3 - y²` has a birth–death point at the origin. -/
example : IsBirthDeathPoint
    (birthDeathPotential 0 ∘ Prod.fst + (fun y : ℝ ↦ -y ^ 2) ∘ Prod.snd) (0, 0) :=
  isBirthDeathPoint_birthDeathPotential_zero.comp_fst_add_comp_snd
    isNondegenerateCriticalPoint_neg_sq_zero (by fun_prop)

/-- The birth–death point of `x³ / 3 - y²` has index `0 + 1 = 1`. -/
example : morseIndex (birthDeathPotential 0 ∘ Prod.fst + (fun y : ℝ ↦ -y ^ 2) ∘ Prod.snd)
    (0, 0) = 1 := by
  have h₀ : morseIndex (birthDeathPotential 0) 0 = 0 := by
    have h : hessianQuadraticForm (birthDeathPotential 0) 0 = 0 := by
      ext v
      rw [hessianQuadraticForm_real_apply, iteratedDeriv_two_birthDeathPotential]
      simp
    rw [morseIndex_def, h, QuadraticForm.sigNeg_zero]
  have h₁ : morseIndex (fun y : ℝ ↦ -y ^ 2) 0 = 1 :=
    morseIndex_real_of_neg (by simp)
  rw [morseIndex_comp_fst_add_comp_snd ((contDiff_birthDeathPotential 0).contDiffAt)
    (by fun_prop), h₀, h₁, zero_add]

/-! ### Non-examples -/

/-- `x⁴` does not have a birth–death point at `0`: its third derivative vanishes along the kernel
of the Hessian. -/
example : ¬ IsBirthDeathPoint (fun x : ℝ ↦ x ^ 4) 0 := fun h ↦ by
  have hD (k : ℕ) (hk : k ≤ 3) : iteratedDeriv k (fun x : ℝ ↦ x ^ 4) 0 = 0 := by
    rw [iteratedDeriv_eq_iterate, iter_deriv_pow]
    simp [Nat.sub_ne_zero_of_lt (by omega : k < 4)]
  have h₂ : fderiv ℝ (fderiv ℝ fun x : ℝ ↦ x ^ 4) 0 1 = 0 := by
    ext
    rw [fderiv_fderiv_apply_eq_smul_iteratedDeriv, hD 2 (by norm_num), smul_zero]
    rfl
  have h₃ : fderiv ℝ (fderiv ℝ (fderiv ℝ fun x : ℝ ↦ x ^ 4)) 0 1 1 1 = 0 := by
    rw [fderiv_fderiv_fderiv_apply_eq_smul_iteratedDeriv, hD 3 le_rfl, smul_zero]
  exact one_ne_zero (h.eq_zero_of_fderiv_fderiv_fderiv_apply_eq_zero 1 h₂ h₃)

/-- `x³ / 3 + y³ / 3` does not have a birth–death point at the origin: its Hessian vanishes, so
the kernel of the Hessian is the whole plane, not a line. -/
example : ¬ IsBirthDeathPoint
    (birthDeathPotential 0 ∘ Prod.fst + birthDeathPotential 0 ∘ Prod.snd) (0, 0) := fun h ↦ by
  have hC : ContDiffAt ℝ 2 (birthDeathPotential 0) 0 := (contDiff_birthDeathPotential 0).contDiffAt
  have hH : fderiv ℝ (fderiv ℝ (birthDeathPotential 0 ∘ Prod.fst +
      birthDeathPotential 0 ∘ Prod.snd)) (0, 0) = 0 := by
    rw [fderiv_fderiv_comp_fst_add_comp_snd hC hC, fderiv_fderiv_birthDeathPotential_zero_zero]
    ext <;> simp
  obtain ⟨c, hc⟩ := h.exists_eq_smul (v := ((1 : ℝ), (0 : ℝ))) (by simp [hH]) (by simp)
    (u := (0, 1)) (by simp [hH])
  simpa using congrArg Prod.snd hc

/-! ### Transverse passage -/

example : IsTransverseBirthDeath birthDeathPotential 0 0 :=
  isTransverseBirthDeath_birthDeathPotential

example : ¬ IsTransverseBirthDeath (fun _ ↦ birthDeathPotential 0) 0 0 :=
  not_isTransverseBirthDeath_birthDeathPotential_zero

end TauCeti
