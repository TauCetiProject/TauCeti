/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.RingTheory.Radical.NatInt
public import TauCeti.NumberTheory.DirichletCharacter.IntervalSum

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cosecant
import TauCeti.Data.ZMod.FinEquiv
import TauCeti.NumberTheory.CircleMethod.AdditiveCharacter
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.DirichletCharacter.GaussSum
import TauCeti.NumberTheory.DirichletCharacter.InducedSum

/-!
# The classical explicit Pólya–Vinogradov inequality

This file proves the classical explicit Pólya–Vinogradov inequality for primitive, nonprincipal,
and prime-level complex Dirichlet characters.

For a primitive character `χ : DirichletCharacter ℂ q` (`q ≥ 2`) and integers `M : ℤ`, `N : ℕ`,
discrete Fourier inversion `DirichletCharacter.norm_sum_range_add_le_fourier` together with
`DirichletCharacter.intervalSum_eq_sum_range` gives

  `‖S_χ(M, N)‖ ≤ (√q)⁻¹ * ∑_{1 ≤ b < q} ‖∑_{j=0}^{N-1} e(b * (M + 1 + j) / q)‖`,

where each inner geometric sum has modulus at most `min N (sin (π * b / q))⁻¹`
(`ZMod.norm_sum_range_stdAddChar_mul_add_le_min`). Dropping the length cap (`min_le_right`) and
applying Pomerance's cosecant-sum inequality `Real.sum_inv_sin_pi_mul_div_lt` yields

  `‖S_χ(M, N)‖ < (2 / π) * √q * log (4 * q / π)`,

both pointwise (`DirichletCharacter.polya_vinogradov_classical`) and for the maximal
interval sum `χ.maxIntervalSum` (`DirichletCharacter.maxIntervalSum_lt_of_isPrimitive`). Combining
this with the primitive reduction
`DirichletCharacter.maxIntervalSum_le_pow_mul_maxIntervalSum_primitiveCharacter` extends the bound
to every nonprincipal character modulo `q ≥ 1`. When `q ≥ 3` and `χ` is primitive (in particular
for any nonprincipal character modulo a prime `p`), `(2 / π) * log (4 * q / π) ≤ log q` gives
`‖S_χ(M, N)‖ < √q * log q`.

## Main statements

* `DirichletCharacter.norm_intervalSum_le_inv_sqrt_mul_sum_min`:
  `‖S_χ(M, N)‖ ≤ (√q)⁻¹ * ∑_{1 ≤ b < q} min N (sin (π * b / q))⁻¹`.
* `DirichletCharacter.polya_vinogradov_classical`,
  `DirichletCharacter.maxIntervalSum_lt_of_isPrimitive`: classical explicit Pólya–Vinogradov
  inequality for primitive `χ` modulo `q ≥ 2`.
* `DirichletCharacter.maxIntervalSum_lt_of_ne_one`,
  `DirichletCharacter.norm_intervalSum_lt_of_ne_one`: extension to arbitrary nonprincipal `χ`
  via the conductor `χ.conductor` and `2 ^ ω (radical q / gcd (radical q) χ.conductor)`.
* `DirichletCharacter.norm_intervalSum_lt_sqrt_mul_log_of_isPrimitive`,
  `DirichletCharacter.maxIntervalSum_lt_sqrt_mul_log_of_isPrimitive`,
  `DirichletCharacter.norm_intervalSum_lt_sqrt_mul_log`,
  `DirichletCharacter.maxIntervalSum_lt_sqrt_mul_log`: bound `√q * log q` for primitive
  characters of level `q ≥ 3` and nonprincipal characters of prime level `p`.

## References

* C. Pomerance, *Remarks on the Pólya–Vinogradov inequality*, Integers 11 (2011), Lemma 4 and
  displays (4)–(10).
* H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I: Classical Theory*,
  Cambridge Studies in Advanced Mathematics 97, 2007, §9.4.
-/

public section

open Finset UniqueFactorizationMonoid
open scoped ArithmeticFunction.omega Real

namespace DirichletCharacter

/-! ### Pointwise bound from discrete Fourier inversion -/

/-- Bounding every character interval sum of a primitive character modulo `q ≥ 2` by the
normalized sum of `min N (sin (π * b / q))⁻¹`. -/
theorem norm_intervalSum_le_inv_sqrt_mul_sum_min {q : ℕ} {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (hq : 2 ≤ q) (M : ℤ) (N : ℕ) :
    ‖χ.intervalSum M N‖ ≤
      (Real.sqrt q)⁻¹ * ∑ b ∈ Ico 1 q, min (N : ℝ) (Real.sin (π * b / q))⁻¹ := by
  have : NeZero q := ⟨by omega⟩
  have hχ₀ : χ ≠ 1 := fun h ↦ by
    have := hχ.eq_one_iff.mp h
    omega
  have hsum_eq : ∑ k ∈ univ.erase (0 : ZMod q), min (N : ℝ) (Real.sin (π * k.val / q))⁻¹ =
      ∑ b ∈ Ico 1 q, min (N : ℝ) (Real.sin (π * b / q))⁻¹ :=
    ZMod.sum_val_erase_zero_eq_sum_Ico_one (n := q)
      (fun b ↦ min (N : ℝ) (Real.sin (π * b / q))⁻¹)
  calc
    ‖χ.intervalSum M N‖
      = ‖∑ j ∈ range N, χ ((M : ZMod q) + 1 + (j : ZMod q))‖ := by
        rw [intervalSum_eq_sum_range]
    _ ≤ (Real.sqrt q / q) * ∑ k ∈ univ.erase (0 : ZMod q),
          ‖∑ j ∈ range N, ZMod.stdAddChar (k * ((M : ZMod q) + 1 + (j : ZMod q)))‖ :=
        norm_sum_range_add_le_fourier χ hχ hχ₀ ((M : ZMod q) + 1) N
    _ ≤ (Real.sqrt q / q) *
          ∑ k ∈ univ.erase (0 : ZMod q), min (N : ℝ) (Real.sin (π * k.val / q))⁻¹ :=
        mul_le_mul_of_nonneg_left
          (sum_le_sum fun k hk ↦
            ZMod.norm_sum_range_stdAddChar_mul_add_le_min _ k N (mem_erase.mp hk).1)
          (by positivity)
    _ = (Real.sqrt q)⁻¹ * ∑ b ∈ Ico 1 q, min (N : ℝ) (Real.sin (π * b / q))⁻¹ := by
        rw [Real.sqrt_div_self, hsum_eq]

/-! ### The classical explicit Pólya–Vinogradov inequality -/

/-- **Classical explicit Pólya–Vinogradov inequality.** For a primitive complex Dirichlet
character `χ` modulo `q ≥ 2` and all `M : ℤ`, `N : ℕ`,
`‖S_χ(M, N)‖ < (2 / π) * √q * log (4 * q / π)`. -/
theorem polya_vinogradov_classical {q : ℕ} (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : 2 ≤ q) (M : ℤ) (N : ℕ) :
    ‖χ.intervalSum M N‖ < 2 / π * Real.sqrt q * Real.log (4 * q / π) := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hsqrt_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hqpos
  have hmin : ∑ b ∈ Ico 1 q, min (N : ℝ) (Real.sin (π * b / q))⁻¹ ≤
      ∑ b ∈ Ico 1 q, (Real.sin (π * b / q))⁻¹ :=
    sum_le_sum fun _ _ ↦ min_le_right _ _
  have hcsc := Real.sum_inv_sin_pi_mul_div_lt (by omega : 0 < q)
  have hq_div : (Real.sqrt q)⁻¹ * (2 * (q : ℝ) / π) = 2 / π * Real.sqrt q := by
    calc
      (Real.sqrt q)⁻¹ * (2 * (q : ℝ) / π)
        = 2 / π * ((q : ℝ) / Real.sqrt q) := by ring
      _ = 2 / π * Real.sqrt q := by rw [Real.div_sqrt]
  calc
    ‖χ.intervalSum M N‖
      ≤ (Real.sqrt q)⁻¹ * ∑ b ∈ Ico 1 q, min (N : ℝ) (Real.sin (π * b / q))⁻¹ :=
        norm_intervalSum_le_inv_sqrt_mul_sum_min hχ hq M N
    _ ≤ (Real.sqrt q)⁻¹ * ∑ b ∈ Ico 1 q, (Real.sin (π * b / q))⁻¹ :=
        mul_le_mul_of_nonneg_left hmin (by positivity)
    _ < (Real.sqrt q)⁻¹ * ((2 * q / π) * Real.log (4 * q / π)) :=
        mul_lt_mul_of_pos_left hcsc (inv_pos.mpr hsqrt_pos)
    _ = 2 / π * Real.sqrt q * Real.log (4 * q / π) := by
        rw [← mul_assoc, hq_div]

/-- **Classical explicit Pólya–Vinogradov inequality** for the maximal interval sum `M_χ` of a
primitive character modulo `q ≥ 2`. -/
theorem maxIntervalSum_lt_of_isPrimitive {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : 2 ≤ q) :
    χ.maxIntervalSum < 2 / π * Real.sqrt q * Real.log (4 * q / π) := by
  obtain ⟨M, -, N, -, hMN⟩ := χ.exists_norm_intervalSum_eq_maxIntervalSum
  rw [← hMN]
  exact χ.polya_vinogradov_classical hχ hq M N

/-- **Classical explicit Pólya–Vinogradov inequality for arbitrary nonprincipal characters:** for
`χ ≠ 1` modulo `q ≥ 1` with conductor `q*` and `r = radical q / gcd (radical q) q*`,
`M_χ < 2 ^ ω r * (2 / π * √q* * log (4 * q* / π))`. -/
theorem maxIntervalSum_lt_of_ne_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) :
    χ.maxIntervalSum <
      2 ^ ω (radical q / (radical q).gcd χ.conductor) *
        (2 / π * Real.sqrt χ.conductor * Real.log (4 * χ.conductor / π)) := by
  have hc₂ := Nat.le_of_succ_le (three_le_conductor_of_ne_one hχ)
  have hωpos : (0 : ℝ) < 2 ^ ω (radical q / (radical q).gcd χ.conductor) := by positivity
  calc
    χ.maxIntervalSum
      ≤ 2 ^ ω (radical q / (radical q).gcd χ.conductor) *
          χ.primitiveCharacter.maxIntervalSum :=
        χ.maxIntervalSum_le_pow_mul_maxIntervalSum_primitiveCharacter hχ
    _ < 2 ^ ω (radical q / (radical q).gcd χ.conductor) *
          (2 / π * Real.sqrt χ.conductor * Real.log (4 * χ.conductor / π)) :=
        mul_lt_mul_of_pos_left
          (χ.primitiveCharacter.maxIntervalSum_lt_of_isPrimitive
            χ.primitiveCharacter_isPrimitive hc₂)
          hωpos

/-- Pointwise classical explicit Pólya–Vinogradov inequality for an arbitrary nonprincipal complex
Dirichlet character modulo `q ≥ 1`. -/
theorem norm_intervalSum_lt_of_ne_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (M : ℤ) (N : ℕ) :
    ‖χ.intervalSum M N‖ <
      2 ^ ω (radical q / (radical q).gcd χ.conductor) *
        (2 / π * Real.sqrt χ.conductor * Real.log (4 * χ.conductor / π)) :=
  (norm_intervalSum_le_maxIntervalSum hχ M N).trans_lt (χ.maxIntervalSum_lt_of_ne_one hχ)

private lemma two_div_pi_mul_log_four_mul_div_pi_le_log {x : ℝ} (hx : 3 ≤ x) :
    2 / π * Real.log (4 * x / π) ≤ Real.log x := by
  have hxpos : 0 < x := by linarith
  have hlog_eq : Real.log (4 * x / π) = Real.log x + Real.log (4 / π) := by
    rw [show (4 * x / π : ℝ) = x * (4 / π) by ring, Real.log_mul hxpos.ne' (by positivity)]
  have hlogx : 1.09 ≤ Real.log x :=
    ((by norm_num : (1.09 : ℝ) < 1.0986122885).trans Real.log_three_gt_d9).le.trans
      (Real.log_le_log (by norm_num) hx)
  have hlog_pi : Real.log (4 / π) ≤ 4 / π - 1 :=
    Real.log_le_sub_one_of_pos (div_pos (by norm_num) Real.pi_pos)
  have hpi_gt : 3.1415 < π := Real.pi_gt_d4
  have h4pi : 4 / π ≤ 4 / 3.1415 := by gcongr
  have h1 : 2 * Real.log (4 / π) ≤ (π - 2) * Real.log x := by
    have h1b : (π - 2) * 1.09 ≤ (π - 2) * Real.log x :=
      mul_le_mul_of_nonneg_left hlogx (by linarith)
    linarith
  rw [hlog_eq, div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos]
  linarith

/-- Every interval sum of a primitive character modulo `q ≥ 2` has norm strictly less than
`√q * log q` (note that no primitive character exists modulo `2`, so `q ≥ 3`). -/
theorem norm_intervalSum_lt_sqrt_mul_log_of_isPrimitive {q : ℕ} (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : 2 ≤ q) (M : ℤ) (N : ℕ) :
    ‖χ.intervalSum M N‖ < Real.sqrt q * Real.log q := by
  have : NeZero q := ⟨by omega⟩
  have hq3 : 3 ≤ q := χ.three_le_level_of_ne_one fun h ↦ by
    have h1 : q = 1 := hχ.eq_one_iff.mp h
    omega
  calc
    ‖χ.intervalSum M N‖
      < 2 / π * Real.sqrt q * Real.log (4 * q / π) :=
        χ.polya_vinogradov_classical hχ hq M N
    _ = Real.sqrt q * (2 / π * Real.log (4 * q / π)) := by ring
    _ ≤ Real.sqrt q * Real.log q :=
        mul_le_mul_of_nonneg_left
          (two_div_pi_mul_log_four_mul_div_pi_le_log (by exact_mod_cast hq3))
          (Real.sqrt_nonneg _)

/-- The maximal interval sum of a primitive character modulo `q ≥ 2` is strictly less than
`√q * log q`. -/
theorem maxIntervalSum_lt_sqrt_mul_log_of_isPrimitive {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : 2 ≤ q) :
    χ.maxIntervalSum < Real.sqrt q * Real.log q := by
  obtain ⟨M, -, N, -, hMN⟩ := χ.exists_norm_intervalSum_eq_maxIntervalSum
  rw [← hMN]
  exact χ.norm_intervalSum_lt_sqrt_mul_log_of_isPrimitive hχ hq M N

/-- Every interval sum of a nonprincipal character modulo a prime `p` has norm strictly less than
`√p * log p`. -/
theorem norm_intervalSum_lt_sqrt_mul_log {p : ℕ} (hp : p.Prime) (χ : DirichletCharacter ℂ p)
    (hχ : χ ≠ 1) (M : ℤ) (N : ℕ) :
    ‖χ.intervalSum M N‖ < Real.sqrt p * Real.log p :=
  χ.norm_intervalSum_lt_sqrt_mul_log_of_isPrimitive
    (isPrimitive_of_ne_one_of_prime hp hχ) hp.two_le M N

/-- The maximal interval sum of a nonprincipal character modulo a prime `p` is strictly less than
`√p * log p`. -/
theorem maxIntervalSum_lt_sqrt_mul_log {p : ℕ} [NeZero p] (hp : p.Prime)
    (χ : DirichletCharacter ℂ p) (hχ : χ ≠ 1) :
    χ.maxIntervalSum < Real.sqrt p * Real.log p :=
  χ.maxIntervalSum_lt_sqrt_mul_log_of_isPrimitive
    (isPrimitive_of_ne_one_of_prime hp hχ) hp.two_le

/-! ### Checks -/

example (χ : DirichletCharacter ℂ 5) (hχ : χ ≠ 1) (M : ℤ) (N : ℕ) :
    ‖χ.intervalSum M N‖ < Real.sqrt 5 * Real.log 5 :=
  χ.norm_intervalSum_lt_sqrt_mul_log (by decide) hχ M N

end DirichletCharacter
