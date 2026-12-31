/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Coulomb.RegularSolution
public import TauCeti.RingTheory.Polynomial.Laguerre.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Polynomial

/-!
# The hydrogenic radial functions

At the energies `ε = -1/n²` with `n > ℓ`, the regular Coulomb function `f(ε, ℓ; r)` of the
equation `w'' + (ε + 2/r - ℓ(ℓ + 1)/r²) w = 0` is a Laguerre polynomial times
`(2r)^{ℓ+1} e^{-r/n}`: the first parameter `ℓ + 1 - n` of its Kummer form is a nonpositive
integer, so the Kummer function terminates (DLMF 13.6.19). The normalised functions

`φ_{n,ℓ}(r) = (-1)^{ℓ+1+n} n^{-ℓ-2} ((n - ℓ - 1)!/(n + ℓ)!)^{1/2} (2r)^{ℓ+1} e^{-r/n}`
`· L^{(2ℓ+1)}_{n-ℓ-1}(2r/n)`

are the radial factors of the bound states of the hydrogen atom, in units where the energy of
the `n`-th level is `-1/n²`. They are the functions `s(ε, ℓ; r) = (A(ε, ℓ)/2)^{1/2} f(ε, ℓ; r)` of
DLMF 33.14.9 at `ε = -1/n²`, rescaled by `(-1)^{ℓ+1+n} (2/n³)^{1/2}` (DLMF 33.14.14).

## Main declarations

* `TauCeti.coulombEnergyA_neg_inv_sq`: `A(-1/n², ℓ) = (n + ℓ)!/((n - ℓ - 1)! n^{2ℓ+1})` for
  `ℓ < n`.
* `TauCeti.coulombEnergyF_neg_inv_sq_eq_laguerre`: the Laguerre form of `f(-1/n², ℓ; r)`.
* `TauCeti.hydrogenRadial`: the hydrogenic radial function `φ_{n,ℓ}`.
* `TauCeti.hydrogenRadial_eq`: `φ_{n,ℓ} = (-1)^{ℓ+1+n} (2/n³)^{1/2} (A/2)^{1/2} f(-1/n², ℓ; ·)`
  (DLMF 33.14.14).
* `TauCeti.hydrogenRadial_equation`: the radial equation
  `φ_{n,ℓ}'' = -(-1/n² + 2/r - ℓ(ℓ + 1)/r²) φ_{n,ℓ}` for `ℓ < n` and `r ≠ 0`.
* `TauCeti.hydrogenRadial_one_zero`, `TauCeti.hydrogenRadial_two_zero`,
  `TauCeti.hydrogenRadial_two_one`: the states `φ_{1,0}`, `φ_{2,0}` and `φ_{2,1}` in closed form.

## References

* *NIST Digital Library of Mathematical Functions*, [§33.14](https://dlmf.nist.gov/33.14) and
  [13.6.19](https://dlmf.nist.gov/13.6#E19).
* H. Buchholz, *The Confluent Hypergeometric Function*, Springer, 1969, Appendix I, B, no. 1.
* B. C. Hall, *Quantum Theory for Mathematicians*, Springer, 2013, §18.3, Theorem 18.3.
-/

public section

noncomputable section

open Complex Polynomial
open scoped Nat

namespace TauCeti

/-- At the bound-state energy `ε = -1/n²` with `ℓ < n`, the product of DLMF 33.14.11 is
`A(-1/n², ℓ) = ∏_{k=1}^{ℓ} (1 - k²/n²) = (n + ℓ)!/((n - ℓ - 1)! n^{2ℓ+1})`. -/
theorem coulombEnergyA_neg_inv_sq {n ℓ : ℕ} (hℓ : ℓ < n) :
    coulombEnergyA (-1 / (n : ℝ) ^ 2) ℓ =
      ((n + ℓ)! : ℝ) / ((n - ℓ - 1)! * (n : ℝ) ^ (2 * ℓ + 1)) := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt hℓ).ne'
  have hε : -1 / (n : ℝ) ^ 2 ≠ 0 := by positivity
  have hκ : coulombKappa (-1 / (n : ℝ) ^ 2) 1 = n := by
    rw [coulombKappa_of_neg_of_pos (by rw [neg_div]; exact neg_neg_of_pos (by positivity))
      one_pos, neg_div, neg_neg, Real.sqrt_div' _ (by positivity), Real.sqrt_one,
      Real.sqrt_sq (Nat.cast_nonneg n)]
    simp
  apply ofReal_injective
  -- `A = Γ(1 + ℓ + n)/Γ(n - ℓ) · n^{-2ℓ-1}`, with `Γ(1 + ℓ + n) = (n + ℓ)!` and
  -- `Γ(n - ℓ) = (n - ℓ - 1)!`
  rw [coulombEnergyA_eq_gamma hε, hκ,
    show 1 + (ℓ : ℂ) + n = ((n + ℓ : ℕ) : ℂ) + 1 by push_cast; ring,
    show (n : ℂ) - ℓ = ((n - ℓ - 1 : ℕ) : ℂ) + 1 by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring,
    Gamma_nat_eq_factorial, Gamma_nat_eq_factorial, zpow_neg,
    show 2 * (ℓ : ℤ) + 1 = ((2 * ℓ + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  push_cast
  field_simp

/-- **The Laguerre form of `f` at the bound-state energies** (DLMF 33.14.4 with 13.6.19): for
`ℓ < n`,
`f(-1/n², ℓ; r) = (n - ℓ - 1)!/(n + ℓ)! · (2r)^{ℓ+1} e^{-r/n} L^{(2ℓ+1)}_{n-ℓ-1}(2r/n)`. -/
theorem coulombEnergyF_neg_inv_sq_eq_laguerre {n ℓ : ℕ} (hℓ : ℓ < n) (r : ℝ) :
    coulombEnergyF (-1 / (n : ℝ) ^ 2) ℓ r =
      ((n - ℓ - 1)! : ℝ) / (n + ℓ)! * (2 * r) ^ (ℓ + 1) * Real.exp (-r / n) *
        (laguerre (2 * (ℓ : ℝ) + 1) (n - ℓ - 1)).eval (2 * r / n) := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + ℓ + 1 := ⟨n - ℓ - 1, by omega⟩
  rw [show N + ℓ + 1 - ℓ - 1 = N by omega, show N + ℓ + 1 + ℓ = N + 2 * ℓ + 1 by ring]
  have hn : (N : ℂ) + ℓ + 1 ≠ 0 := by exact_mod_cast (N + ℓ).succ_ne_zero
  have hεκ : ((-1 / ((N + ℓ + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * ((N + ℓ + 1 : ℕ) : ℂ) ^ 2 = -1 := by
    push_cast
    field_simp
  -- The Laguerre comparison at `α = 2ℓ + 1`, where `(2ℓ + 2)_N Γ(2ℓ + 2) = (N + 2ℓ + 1)!`.
  have hα : ∀ m : ℕ, 2 * (ℓ : ℂ) + 1 + 1 ≠ -m := ne_neg_natCast_of_re_pos (by
    simp only [add_re, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im, mul_zero, sub_zero,
      one_re]
    positivity)
  have hΓ : (ascPochhammer ℂ N).eval (2 * (ℓ : ℂ) + 1 + 1) * Gamma (2 * (ℓ : ℂ) + 1 + 1) =
      ((N + 2 * ℓ + 1)! : ℂ) := by
    rw [← Gamma_add_natCast_eq_ascPochhammer_eval_mul hα,
      show 2 * (ℓ : ℂ) + 1 + 1 + N = ((N + 2 * ℓ + 1 : ℕ) : ℂ) + 1 by push_cast; ring,
      Gamma_nat_eq_factorial]
  have hL : (((laguerre (2 * (ℓ : ℝ) + 1) N).eval (2 * r / ((N + ℓ + 1 : ℕ) : ℝ)) : ℝ) : ℂ) =
      (laguerre (2 * (ℓ : ℂ) + 1) N).eval (2 * (r : ℂ) / ((N + ℓ + 1 : ℕ) : ℂ)) := by
    simpa using (ofRealHom.eval_laguerre_map (2 * (ℓ : ℝ) + 1)
      (2 * r / ((N + ℓ + 1 : ℕ) : ℝ)) N).symm
  -- The Kummer form at `κ = n`, whose first parameter is `ℓ + 1 - n = -N`.
  apply ofReal_injective
  rw [ofReal_coulombEnergyF, coulombEnergyFReduced_eq_kummer hεκ,
    show (ℓ : ℂ) + 1 - ((N + ℓ + 1 : ℕ) : ℂ) = -(N : ℂ) by push_cast; ring,
    show 2 * (ℓ : ℂ) + 2 = 2 * (ℓ : ℂ) + 1 + 1 by ring]
  push_cast at hL ⊢
  rw [hL, eval_laguerre_eq_regularizedHGFun hα, ← hΓ]
  have := Nat.factorial_ne_zero N
  have hP := left_ne_zero_of_mul (hΓ ▸ Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
  have hG := Gamma_ne_zero hα
  generalize (ascPochhammer ℂ N).eval (2 * (ℓ : ℂ) + 1 + 1) = P at hP ⊢
  generalize Gamma (2 * (ℓ : ℂ) + 1 + 1) = G at hG ⊢
  rw [mul_pow]
  field_simp

/-- The hydrogenic radial function (DLMF 33.14.14)
`φ_{n,ℓ}(r) = (-1)^{ℓ+1+n} n^{-ℓ-2} ((n - ℓ - 1)!/(n + ℓ)!)^{1/2} (2r)^{ℓ+1} e^{-r/n}`
`· L^{(2ℓ+1)}_{n-ℓ-1}(2r/n)`, with the generalized Laguerre polynomial `Polynomial.laguerre`.
For `ℓ < n` it is the radial factor of the hydrogen bound state of energy `-1/n²` and angular
momentum `ℓ`, and it is the multiple `(-1)^{ℓ+1+n} (2/n³)^{1/2} (A(-1/n², ℓ)/2)^{1/2}` of the
regular Coulomb function `f(-1/n², ℓ; ·)` (`TauCeti.hydrogenRadial_eq`); the values for `n ≤ ℓ`
are junk values. -/
def hydrogenRadial (n ℓ : ℕ) (r : ℝ) : ℝ :=
  (-1) ^ (ℓ + 1 + n) / (n : ℝ) ^ (ℓ + 2) *
      Real.sqrt (((n - ℓ - 1)! : ℝ) / ((n + ℓ)! : ℝ)) * (2 * r) ^ (ℓ + 1) * Real.exp (-r / n) *
    (laguerre (2 * (ℓ : ℝ) + 1) (n - ℓ - 1)).eval (2 * r / n)

/-- The defining formula of `TauCeti.hydrogenRadial`. -/
theorem hydrogenRadial_def (n ℓ : ℕ) (r : ℝ) :
    hydrogenRadial n ℓ r =
      (-1) ^ (ℓ + 1 + n) / (n : ℝ) ^ (ℓ + 2) *
          Real.sqrt (((n - ℓ - 1)! : ℝ) / ((n + ℓ)! : ℝ)) * (2 * r) ^ (ℓ + 1) *
          Real.exp (-r / n) *
        (laguerre (2 * (ℓ : ℝ) + 1) (n - ℓ - 1)).eval (2 * r / n) := (rfl)

/-- The hydrogenic radial functions vanish at the origin: `φ_{n,ℓ}(0) = 0`, from the factor
`(2r)^{ℓ+1}`. -/
@[simp]
theorem hydrogenRadial_zero (n ℓ : ℕ) : hydrogenRadial n ℓ 0 = 0 := by
  simp [hydrogenRadial_def]

/-- **The hydrogenic radial functions as Coulomb functions** (DLMF 33.14.14): for `ℓ < n`,
`φ_{n,ℓ} = (-1)^{ℓ+1+n} (2/n³)^{1/2} s(-1/n², ℓ; ·)` with
`s(ε, ℓ; r) = (A(ε, ℓ)/2)^{1/2} f(ε, ℓ; r)` of DLMF 33.14.9. -/
theorem hydrogenRadial_eq {n ℓ : ℕ} (hℓ : ℓ < n) (r : ℝ) :
    hydrogenRadial n ℓ r =
      (-1) ^ (ℓ + 1 + n) * Real.sqrt (2 / (n : ℝ) ^ 3) *
        Real.sqrt (coulombEnergyA (-1 / (n : ℝ) ^ 2) ℓ / 2) *
          coulombEnergyF (-1 / (n : ℝ) ^ 2) ℓ r := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt hℓ
  set x := Real.sqrt (((n - ℓ - 1)! : ℝ) / ((n + ℓ)! : ℝ))
  have hx : 0 < x := Real.sqrt_pos.2 (by positivity)
  have hx2 : x ^ 2 = ((n - ℓ - 1)! : ℝ) / (n + ℓ)! := Real.sq_sqrt (by positivity)
  -- `(2/n³)^{1/2} (A/2)^{1/2} = (x n^{ℓ+2})⁻¹`, and the factor `(n - ℓ - 1)!/(n + ℓ)!` of the
  -- Laguerre form of `f` is `x²`.
  have hs : Real.sqrt (2 / (n : ℝ) ^ 3) * Real.sqrt (coulombEnergyA (-1 / (n : ℝ) ^ 2) ℓ / 2) =
      (x * (n : ℝ) ^ (ℓ + 2))⁻¹ := by
    rw [← Real.sqrt_mul (by positivity),
      ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (x * (n : ℝ) ^ (ℓ + 2))⁻¹)]
    congr 1
    rw [coulombEnergyA_neg_inv_sq hℓ, inv_pow, mul_pow, hx2]
    field_simp
    ring
  rw [mul_assoc ((-1 : ℝ) ^ (ℓ + 1 + n)), hs, coulombEnergyF_neg_inv_sq_eq_laguerre hℓ,
    hydrogenRadial_def, ← hx2]
  field_simp
  rw [Real.sqrt_sq hx.le]

/-- **The radial equation of the hydrogenic functions**: for `ℓ < n` and `r ≠ 0`,
`φ_{n,ℓ}''(r) = -(-1/n² + 2/r - ℓ(ℓ + 1)/r²) φ_{n,ℓ}(r)`, the Coulomb equation of
`TauCeti.coulombEnergyF_equation` at the energy `-1/n²`. -/
theorem hydrogenRadial_equation {n ℓ : ℕ} (hℓ : ℓ < n) {r : ℝ} (hr : r ≠ 0) :
    deriv (deriv (hydrogenRadial n ℓ)) r =
      -(-1 / (n : ℝ) ^ 2 + 2 / r - (ℓ : ℝ) * (ℓ + 1) / r ^ 2) * hydrogenRadial n ℓ r := by
  have hφ : hydrogenRadial n ℓ = fun r => (-1) ^ (ℓ + 1 + n) * Real.sqrt (2 / (n : ℝ) ^ 3) *
      Real.sqrt (coulombEnergyA (-1 / (n : ℝ) ^ 2) ℓ / 2) *
        coulombEnergyF (-1 / (n : ℝ) ^ 2) ℓ r :=
    funext (hydrogenRadial_eq hℓ)
  rw [hφ, deriv_const_mul_field', deriv_const_mul_field']
  linear_combination (-1) ^ (ℓ + 1 + n) * Real.sqrt (2 / (n : ℝ) ^ 3) *
    Real.sqrt (coulombEnergyA (-1 / (n : ℝ) ^ 2) ℓ / 2) *
      coulombEnergyF_equation (-1 / (n : ℝ) ^ 2) ℓ hr

/-- The regular Coulomb function at the ground-state energy: `f(-1, 0; r) = 2r e^{-r}`. -/
theorem coulombEnergyF_neg_one_zero (r : ℝ) : coulombEnergyF (-1) 0 r = 2 * r * Real.exp (-r) := by
  simpa using coulombEnergyF_neg_inv_sq_eq_laguerre (n := 1) (ℓ := 0) one_pos r

/-- The ground state: `φ_{1,0}(r) = 2r e^{-r}`. -/
theorem hydrogenRadial_one_zero (r : ℝ) : hydrogenRadial 1 0 r = 2 * r * Real.exp (-r) := by
  simp [hydrogenRadial_def]

/-- The `2s` state: `φ_{2,0}(r) = -r e^{-r/2} (1 - r/2)/√2`. -/
theorem hydrogenRadial_two_zero (r : ℝ) :
    hydrogenRadial 2 0 r = -(r * Real.exp (-r / 2) * (1 - r / 2)) / Real.sqrt 2 := by
  simp only [hydrogenRadial_def, Nat.cast_ofNat, Nat.cast_zero, mul_zero, zero_add,
    Nat.reduceAdd, Nat.reduceSub, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, laguerre_one,
    map_add, map_one, eval_sub, eval_add, eval_one, eval_X, one_div, Real.sqrt_inv]
  field_simp
  ring

/-- The `2p` state: `φ_{2,1}(r) = r² e^{-r/2}/(2√6)`. -/
theorem hydrogenRadial_two_one (r : ℝ) :
    hydrogenRadial 2 1 r = r ^ 2 * Real.exp (-r / 2) / (2 * Real.sqrt 6) := by
  simp only [hydrogenRadial_def, Nat.cast_ofNat, Nat.cast_one, Nat.reduceAdd, Nat.reduceSub,
    Nat.factorial_zero, show (3 : ℕ)! = 6 from rfl, laguerre_zero, eval_one, one_div,
    Real.sqrt_inv]
  field_simp

end TauCeti
