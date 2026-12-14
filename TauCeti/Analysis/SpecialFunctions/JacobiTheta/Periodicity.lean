/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic
import TauCeti.NumberTheory.ModularForms.JacobiTheta.OneVariable
import TauCeti.NumberTheory.ModularForms.JacobiTheta.TwoVariable

/-!
# Quasi-periodicity of Jacobi's theta functions

This file proves the behaviour of Jacobi's four theta functions `θ₁(z|τ), …, θ₄(z|τ)` under the
translations of `z` by the lattice `πℤ + πτℤ` and by the half periods `π/2`, `πτ/2` and
`π/2 + πτ/2`, and under `τ ↦ τ + 1`. With the nome `q = e^{iπτ}` and the multiplier
`M(z|τ) = e^{iz + iπτ/4}` (`TauCeti.thetaMultiplier`):

* lattice translations (DLMF 20.2.6–20.2.9), for all integers `m`, `n`:
  `θ₁(z + (m + nτ)π|τ) = (-1)^{m+n} q^{-n²} e^{-2inz} θ₁(z|τ)`, and likewise for `θ₂`, `θ₃`, `θ₄`
  with the signs `(-1)^m`, `1`, `(-1)^n`;
* half periods (DLMF 20.2.11–20.2.14): each `θⱼ` at `z + π/2`, `z + πτ/2` and `z + π/2 + πτ/2`
  is a multiple of another theta function at `z`, the multiple being `±1` for `π/2` and
  `±1` or `±i` times `M(z|τ)⁻¹` for the other two;
* `τ ↦ τ + 1` (DLMF 20.7.26–20.7.29): `θ₁(z|τ + 1) = e^{iπ/4} θ₁(z|τ)`,
  `θ₂(z|τ + 1) = e^{iπ/4} θ₂(z|τ)`, `θ₃(z|τ + 1) = θ₄(z|τ)` and `θ₄(z|τ + 1) = θ₃(z|τ)`.

All identities hold for every `τ`. For `τ.im ≤ 0` both sides of the identities for `θ₁`
through `θ₄` are the junk value `0` (and `(τ + 1).im = τ.im`); the multiplier `M(z|τ)` is never
zero (`TauCeti.thetaMultiplier_ne_zero`), and its translation identities hold as stated. Here
`q^{-n²}` is `e^{-iπτn²}`, never a principal power of `q`.

## Main results

* `TauCeti.jacobiThetaOne_add_lattice`, …, `TauCeti.jacobiThetaFour_add_lattice`: the lattice
  translations.
* `TauCeti.jacobiThetaOne_add_pi`, …: translation by `π`.
* `TauCeti.jacobiThetaOne_add_pi_div_two`, …: translation by `π/2`, with the values
  `θ₁(π/2|τ) = θ₂(0|τ)`, `θ₂(π/2|τ) = 0`, `θ₃(π/2|τ) = θ₄(0|τ)` and `θ₄(π/2|τ) = θ₃(0|τ)`
  (`TauCeti.jacobiThetaOne_pi_div_two`, …) and the reflections `θ₂(π/2 − w|τ) = θ₁(w|τ)`
  (`TauCeti.jacobiThetaTwo_pi_div_two_sub`) and `θ₃(π/2 − w|τ) = θ₄(w|τ)`
  (`TauCeti.jacobiThetaThree_pi_div_two_sub`);
  `TauCeti.jacobiThetaOne_add_pi_mul_div_two`, …: translation by `πτ/2`;
  `TauCeti.jacobiThetaOne_add_pi_div_two_add_pi_mul_div_two`, …: translation by `π/2 + πτ/2`.
* `TauCeti.jacobiThetaOne_add_one`, …, `TauCeti.jacobiThetaFour_add_one`: the effect of
  `τ ↦ τ + 1`.

## References

* E. T. Whittaker, G. N. Watson, *A Course of Modern Analysis*, 4th ed., §21.11, Ex. 2–3,
  pp. 464–465.
* D. F. Lawden, *Elliptic Functions and Applications*, Springer, 1989, (1.3.2)–(1.3.9), p. 6.
* D. Mumford, *Tata Lectures on Theta I*, Birkhauser, 1983, Ch. I, §1 and Table 0, p. 19, and
  §9, Table V, p. 36.
* NIST *Digital Library of Mathematical Functions*, §20.2(ii)–(iii) and 20.7.26–20.7.29.

The statements follow lean-DLMF (`DLMF/Theta/Basic/Periodicity.lean`, the theorems
`jacobiThetaOneTau_add_lattice`, …, `jacobiThetaOneTau_half_periods`, …, and
`DLMF/Theta/Identities/Transformations.lean`); the proofs are adapted to the definitions of the
four functions through Mathlib's `jacobiTheta₂`.
-/

public section

open Complex
open scoped Real

namespace TauCeti

/-! ### The multiplier -/

/-- `M(z + π/2|τ) = i M(z|τ)`. -/
theorem thetaMultiplier_add_pi_div_two (z τ : ℂ) :
    thetaMultiplier (z + π / 2) τ = I * thetaMultiplier z τ := by
  -- split off the exponent `π/2 * i` so that `exp_pi_div_two_mul_I` applies
  rw [thetaMultiplier_def, thetaMultiplier_def,
    show I * (z + π / 2) + π * I * τ / 4 = I * z + π * I * τ / 4 + π / 2 * I by ring, exp_add,
    exp_pi_div_two_mul_I, mul_comm]

/-- `M(z|τ + 1) = e^{iπ/4} M(z|τ)`. -/
theorem thetaMultiplier_add_one (z τ : ℂ) :
    thetaMultiplier z (τ + 1) = cexp (π * I / 4) * thetaMultiplier z τ := by
  rw [thetaMultiplier_def, thetaMultiplier_def, ← exp_add]
  ring_nf

/-! ### Shared normalizations -/

/-- Division by `π` of a translate by `π/2`. -/
private theorem add_pi_div_two_div_pi (z : ℂ) : (z + π / 2) / π = z / π + 1 / 2 := by
  field_simp

/-- Division by `π` of a translate by `πτ/2`. -/
private theorem add_pi_mul_div_two_div_pi (z τ : ℂ) : (z + π * τ / 2) / π = z / π + τ / 2 := by
  field_simp

/-- The lattice translation of `jacobiTheta₂` in the normalization of the four theta functions:
the argument `(z + (m + nτ)π) / π + c` is `(z / π + c) + nτ + m`, and the translations by `m`
and `nτ` act by `1` and `e^{-iπn(nτ + 2(z/π + c))}`. -/
private theorem jacobiTheta₂_div_pi_add_lattice (z τ c : ℂ) (m n : ℤ) :
    jacobiTheta₂ ((z + (m + n * τ) * π) / π + c) τ =
      cexp (-π * I * n * (n * τ + 2 * (z / π + c))) * jacobiTheta₂ (z / π + c) τ := by
  rw [show (z + (m + n * τ) * π) / π + c = z / π + c + n * τ + m by field_simp; ring,
    jacobiTheta₂_add_intCast, jacobiTheta₂_add_intCast_mul]

/-! ### Lattice translations -/

/-- Quasi-periodicity of `θ₃` on the lattice `πℤ + πτℤ`:
`θ₃(z + (m + nτ)π|τ) = q^{-n²} e^{-2inz} θ₃(z|τ)` with `q^{-n²} = e^{-iπτn²}` (DLMF 20.2.8). -/
theorem jacobiThetaThree_add_lattice (z τ : ℂ) (m n : ℤ) :
    jacobiThetaThree (z + (m + n * τ) * π) τ =
      cexp (-(π * I * τ * n ^ 2)) * cexp (-(2 * I * n * z)) * jacobiThetaThree z τ := by
  have h := jacobiTheta₂_div_pi_add_lattice z τ 0 m n
  simp only [add_zero] at h
  rw [jacobiThetaThree_def, jacobiThetaThree_def, h, ← exp_add]
  congr 2
  field_simp
  ring

/-- Quasi-periodicity of `θ₄` on the lattice `πℤ + πτℤ`:
`θ₄(z + (m + nτ)π|τ) = (-1)ⁿ q^{-n²} e^{-2inz} θ₄(z|τ)` with `q^{-n²} = e^{-iπτn²}`
(DLMF 20.2.9). -/
theorem jacobiThetaFour_add_lattice (z τ : ℂ) (m n : ℤ) :
    jacobiThetaFour (z + (m + n * τ) * π) τ =
      (-1) ^ n * cexp (-(π * I * τ * n ^ 2)) * cexp (-(2 * I * n * z)) *
        jacobiThetaFour z τ := by
  have he : cexp (-π * I * n * (n * τ + 2 * (z / π + 1 / 2))) =
      (-1) ^ n * cexp (-(π * I * τ * n ^ 2)) * cexp (-(2 * I * n * z)) := by
    simp only [neg_one_zpow_eq_exp_intCast_mul_pi_mul_I, ← exp_add]
    rw [exp_eq_exp_iff_exists_int]
    exact ⟨-n, by field_simp; push_cast; ring⟩
  rw [jacobiThetaFour_def, jacobiThetaFour_def, jacobiTheta₂_div_pi_add_lattice, he]

/-- Quasi-periodicity of `θ₂` on the lattice `πℤ + πτℤ`:
`θ₂(z + (m + nτ)π|τ) = (-1)^m q^{-n²} e^{-2inz} θ₂(z|τ)` with `q^{-n²} = e^{-iπτn²}`
(DLMF 20.2.7). -/
theorem jacobiThetaTwo_add_lattice (z τ : ℂ) (m n : ℤ) :
    jacobiThetaTwo (z + (m + n * τ) * π) τ =
      (-1) ^ m * cexp (-(π * I * τ * n ^ 2)) * cexp (-(2 * I * n * z)) *
        jacobiThetaTwo z τ := by
  have he : thetaMultiplier (z + (m + n * τ) * π) τ *
      cexp (-π * I * n * (n * τ + 2 * (z / π + τ / 2))) =
        (-1) ^ m * cexp (-(π * I * τ * n ^ 2)) * cexp (-(2 * I * n * z)) *
          thetaMultiplier z τ := by
    simp only [thetaMultiplier_def, neg_one_zpow_eq_exp_intCast_mul_pi_mul_I, ← exp_add]
    rw [exp_eq_exp_iff_exists_int]
    exact ⟨0, by field_simp; push_cast; ring⟩
  rw [jacobiThetaTwo_def, jacobiThetaTwo_def, jacobiTheta₂_div_pi_add_lattice]
  linear_combination jacobiTheta₂ (z / π + τ / 2) τ * he

/-- Quasi-periodicity of `θ₁` on the lattice `πℤ + πτℤ`:
`θ₁(z + (m + nτ)π|τ) = (-1)^{m+n} q^{-n²} e^{-2inz} θ₁(z|τ)` with `q^{-n²} = e^{-iπτn²}`
(DLMF 20.2.6). -/
theorem jacobiThetaOne_add_lattice (z τ : ℂ) (m n : ℤ) :
    jacobiThetaOne (z + (m + n * τ) * π) τ =
      (-1) ^ (m + n) * cexp (-(π * I * τ * n ^ 2)) * cexp (-(2 * I * n * z)) *
        jacobiThetaOne z τ := by
  have he : thetaMultiplier (z + (m + n * τ) * π) τ *
      cexp (-π * I * n * (n * τ + 2 * (z / π + (1 / 2 + τ / 2)))) =
        (-1) ^ (m + n) * cexp (-(π * I * τ * n ^ 2)) * cexp (-(2 * I * n * z)) *
          thetaMultiplier z τ := by
    simp only [thetaMultiplier_def, neg_one_zpow_eq_exp_intCast_mul_pi_mul_I, ← exp_add]
    rw [exp_eq_exp_iff_exists_int]
    exact ⟨-n, by field_simp; push_cast; ring⟩
  rw [jacobiThetaOne_def, jacobiThetaOne_def, add_assoc _ (1 / 2 : ℂ), add_assoc _ (1 / 2 : ℂ),
    jacobiTheta₂_div_pi_add_lattice]
  linear_combination (-I * jacobiTheta₂ (z / π + (1 / 2 + τ / 2)) τ) * he

/-! ### Real periods -/

/-- `θ₁(z + π|τ) = -θ₁(z|τ)` (DLMF 20.2.6). -/
theorem jacobiThetaOne_add_pi (z τ : ℂ) :
    jacobiThetaOne (z + π) τ = -jacobiThetaOne z τ := by
  simpa using jacobiThetaOne_add_lattice z τ 1 0

/-- `θ₂(z + π|τ) = -θ₂(z|τ)` (DLMF 20.2.7). -/
theorem jacobiThetaTwo_add_pi (z τ : ℂ) :
    jacobiThetaTwo (z + π) τ = -jacobiThetaTwo z τ := by
  simpa using jacobiThetaTwo_add_lattice z τ 1 0

/-- `θ₃(z + π|τ) = θ₃(z|τ)` (DLMF 20.2.8). -/
theorem jacobiThetaThree_add_pi (z τ : ℂ) :
    jacobiThetaThree (z + π) τ = jacobiThetaThree z τ := by
  simpa using jacobiThetaThree_add_lattice z τ 1 0

/-- `θ₄(z + π|τ) = θ₄(z|τ)` (DLMF 20.2.9). -/
theorem jacobiThetaFour_add_pi (z τ : ℂ) :
    jacobiThetaFour (z + π) τ = jacobiThetaFour z τ := by
  simpa using jacobiThetaFour_add_lattice z τ 1 0

/-! ### Half periods -/

/-- `θ₁(z + π/2|τ) = θ₂(z|τ)` (DLMF 20.2.12). -/
theorem jacobiThetaOne_add_pi_div_two (z τ : ℂ) :
    jacobiThetaOne (z + π / 2) τ = jacobiThetaTwo z τ := by
  -- the two halves add up to the period `1` of `jacobiTheta₂_add_left`
  rw [jacobiThetaOne_def, jacobiThetaTwo_def, thetaMultiplier_add_pi_div_two,
    add_pi_div_two_div_pi, show z / π + 1 / 2 + 1 / 2 + τ / 2 = z / π + τ / 2 + 1 by ring,
    jacobiTheta₂_add_left]
  linear_combination (-(thetaMultiplier z τ * jacobiTheta₂ (z / π + τ / 2) τ)) * I_sq

/-- `θ₂(z + π/2|τ) = -θ₁(z|τ)` (DLMF 20.2.11). -/
theorem jacobiThetaTwo_add_pi_div_two (z τ : ℂ) :
    jacobiThetaTwo (z + π / 2) τ = -jacobiThetaOne z τ := by
  rw [jacobiThetaTwo_def, jacobiThetaOne_def, thetaMultiplier_add_pi_div_two,
    add_pi_div_two_div_pi]
  ring

/-- `θ₃(z + π/2|τ) = θ₄(z|τ)` (DLMF 20.2.14). -/
theorem jacobiThetaThree_add_pi_div_two (z τ : ℂ) :
    jacobiThetaThree (z + π / 2) τ = jacobiThetaFour z τ := by
  rw [jacobiThetaThree_def, jacobiThetaFour_def, add_pi_div_two_div_pi]

/-- `θ₄(z + π/2|τ) = θ₃(z|τ)` (DLMF 20.2.13). -/
theorem jacobiThetaFour_add_pi_div_two (z τ : ℂ) :
    jacobiThetaFour (z + π / 2) τ = jacobiThetaThree z τ := by
  rw [jacobiThetaFour_def, jacobiThetaThree_def, add_pi_div_two_div_pi, add_assoc, add_halves,
    jacobiTheta₂_add_left]

/-- `θ₁(π/2|τ) = θ₂(0|τ)`. -/
@[simp]
theorem jacobiThetaOne_pi_div_two (τ : ℂ) : jacobiThetaOne (π / 2) τ = jacobiThetaTwo 0 τ := by
  simpa using jacobiThetaOne_add_pi_div_two 0 τ

/-- `θ₂` vanishes at `z = π/2`. -/
@[simp]
theorem jacobiThetaTwo_pi_div_two (τ : ℂ) : jacobiThetaTwo (π / 2) τ = 0 := by
  simpa using jacobiThetaTwo_add_pi_div_two 0 τ

/-- `θ₃(π/2|τ) = θ₄(0|τ)`. -/
@[simp]
theorem jacobiThetaThree_pi_div_two (τ : ℂ) : jacobiThetaThree (π / 2) τ = jacobiThetaFour 0 τ := by
  simpa using jacobiThetaThree_add_pi_div_two 0 τ

/-- `θ₄(π/2|τ) = θ₃(0|τ)`. -/
@[simp]
theorem jacobiThetaFour_pi_div_two (τ : ℂ) : jacobiThetaFour (π / 2) τ = jacobiThetaThree 0 τ := by
  simpa using jacobiThetaFour_add_pi_div_two 0 τ

/-- `θ₂(π/2 − w|τ) = θ₁(w|τ)`. -/
theorem jacobiThetaTwo_pi_div_two_sub (w τ : ℂ) :
    jacobiThetaTwo (π / 2 - w) τ = jacobiThetaOne w τ := by
  rw [← jacobiThetaTwo_neg, ← jacobiThetaOne_add_pi_div_two]
  congr 1
  ring

/-- `θ₃(π/2 − w|τ) = θ₄(w|τ)`. -/
theorem jacobiThetaThree_pi_div_two_sub (w τ : ℂ) :
    jacobiThetaThree (π / 2 - w) τ = jacobiThetaFour w τ := by
  rw [← jacobiThetaFour_neg, ← jacobiThetaThree_add_pi_div_two]
  congr 1
  ring

/-- `θ₁(z + πτ/2|τ) = i M(z|τ)⁻¹ θ₄(z|τ)` (DLMF 20.2.14). -/
theorem jacobiThetaOne_add_pi_mul_div_two (z τ : ℂ) :
    jacobiThetaOne (z + π * τ / 2) τ = I * (thetaMultiplier z τ)⁻¹ * jacobiThetaFour z τ := by
  have he : thetaMultiplier (z + π * τ / 2) τ * cexp (-π * I * (τ + 2 * (z / π + 1 / 2))) =
      cexp (π * I) * cexp (-(I * z + π * I * τ / 4)) := by
    rw [thetaMultiplier_def, ← exp_add, ← exp_add, exp_eq_exp_iff_exists_int]
    exact ⟨-1, by field_simp; push_cast; ring⟩
  rw [exp_pi_mul_I, exp_neg, ← thetaMultiplier_def, neg_one_mul] at he
  -- the two halves `τ / 2` add up to the quasi-period `τ` of `jacobiTheta₂_add_left'`
  rw [jacobiThetaOne_def, jacobiThetaFour_def, add_pi_mul_div_two_div_pi,
    show z / π + τ / 2 + 1 / 2 + τ / 2 = z / π + 1 / 2 + τ by ring, jacobiTheta₂_add_left']
  linear_combination (-I * jacobiTheta₂ (z / π + 1 / 2) τ) * he

/-- `θ₂(z + πτ/2|τ) = M(z|τ)⁻¹ θ₃(z|τ)` (DLMF 20.2.13). -/
theorem jacobiThetaTwo_add_pi_mul_div_two (z τ : ℂ) :
    jacobiThetaTwo (z + π * τ / 2) τ = (thetaMultiplier z τ)⁻¹ * jacobiThetaThree z τ := by
  rw [jacobiThetaTwo_def, jacobiThetaThree_def, add_pi_mul_div_two_div_pi, add_assoc, add_halves,
    jacobiTheta₂_add_left', ← mul_assoc, thetaMultiplier_def, thetaMultiplier_def, ← exp_neg,
    ← exp_add]
  congr 2
  field_simp
  ring

/-- `θ₃(z + πτ/2|τ) = M(z|τ)⁻¹ θ₂(z|τ)` (DLMF 20.2.12). -/
theorem jacobiThetaThree_add_pi_mul_div_two (z τ : ℂ) :
    jacobiThetaThree (z + π * τ / 2) τ = (thetaMultiplier z τ)⁻¹ * jacobiThetaTwo z τ := by
  rw [jacobiThetaThree_def, jacobiThetaTwo_def, add_pi_mul_div_two_div_pi, ← mul_assoc,
    inv_mul_cancel₀ (thetaMultiplier_ne_zero z τ), one_mul]

/-- `θ₄(z + πτ/2|τ) = i M(z|τ)⁻¹ θ₁(z|τ)` (DLMF 20.2.11). -/
theorem jacobiThetaFour_add_pi_mul_div_two (z τ : ℂ) :
    jacobiThetaFour (z + π * τ / 2) τ = I * (thetaMultiplier z τ)⁻¹ * jacobiThetaOne z τ := by
  rw [jacobiThetaFour_def, jacobiThetaOne_def, add_pi_mul_div_two_div_pi, add_right_comm]
  linear_combination (I ^ 2 * jacobiTheta₂ (z / π + 1 / 2 + τ / 2) τ) *
      inv_mul_cancel₀ (thetaMultiplier_ne_zero z τ) +
    jacobiTheta₂ (z / π + 1 / 2 + τ / 2) τ * I_sq

/-- `θ₁(z + π/2 + πτ/2|τ) = M(z|τ)⁻¹ θ₃(z|τ)` (DLMF 20.2.13). -/
theorem jacobiThetaOne_add_pi_div_two_add_pi_mul_div_two (z τ : ℂ) :
    jacobiThetaOne (z + π / 2 + π * τ / 2) τ = (thetaMultiplier z τ)⁻¹ * jacobiThetaThree z τ := by
  rw [jacobiThetaOne_add_pi_mul_div_two, jacobiThetaFour_add_pi_div_two,
    thetaMultiplier_add_pi_div_two, mul_inv, inv_I]
  linear_combination (-((thetaMultiplier z τ)⁻¹ * jacobiThetaThree z τ)) * I_sq

/-- `θ₂(z + π/2 + πτ/2|τ) = -i M(z|τ)⁻¹ θ₄(z|τ)` (DLMF 20.2.14). -/
theorem jacobiThetaTwo_add_pi_div_two_add_pi_mul_div_two (z τ : ℂ) :
    jacobiThetaTwo (z + π / 2 + π * τ / 2) τ =
      -I * (thetaMultiplier z τ)⁻¹ * jacobiThetaFour z τ := by
  rw [jacobiThetaTwo_add_pi_mul_div_two, jacobiThetaThree_add_pi_div_two,
    thetaMultiplier_add_pi_div_two, mul_inv, inv_I]

/-- `θ₃(z + π/2 + πτ/2|τ) = i M(z|τ)⁻¹ θ₁(z|τ)` (DLMF 20.2.11). -/
theorem jacobiThetaThree_add_pi_div_two_add_pi_mul_div_two (z τ : ℂ) :
    jacobiThetaThree (z + π / 2 + π * τ / 2) τ =
      I * (thetaMultiplier z τ)⁻¹ * jacobiThetaOne z τ := by
  rw [jacobiThetaThree_add_pi_mul_div_two, jacobiThetaTwo_add_pi_div_two,
    thetaMultiplier_add_pi_div_two, mul_inv, inv_I]
  ring

/-- `θ₄(z + π/2 + πτ/2|τ) = M(z|τ)⁻¹ θ₂(z|τ)` (DLMF 20.2.12). -/
theorem jacobiThetaFour_add_pi_div_two_add_pi_mul_div_two (z τ : ℂ) :
    jacobiThetaFour (z + π / 2 + π * τ / 2) τ = (thetaMultiplier z τ)⁻¹ * jacobiThetaTwo z τ := by
  rw [jacobiThetaFour_add_pi_mul_div_two, jacobiThetaOne_add_pi_div_two,
    thetaMultiplier_add_pi_div_two, mul_inv, inv_I]
  linear_combination (-((thetaMultiplier z τ)⁻¹ * jacobiThetaTwo z τ)) * I_sq

/-! ### The transformation `τ ↦ τ + 1` -/

/-- `θ₃(z|τ + 1) = θ₄(z|τ)` (DLMF 20.7.28). -/
theorem jacobiThetaThree_add_one (z τ : ℂ) : jacobiThetaThree z (τ + 1) = jacobiThetaFour z τ := by
  rw [jacobiThetaThree_def, jacobiThetaFour_def, jacobiTheta₂_add_one_right]

/-- `θ₄(z|τ + 1) = θ₃(z|τ)` (DLMF 20.7.29): the case `z + π/2` of `θ₃(z|τ + 1) = θ₄(z|τ)`. -/
theorem jacobiThetaFour_add_one (z τ : ℂ) : jacobiThetaFour z (τ + 1) = jacobiThetaThree z τ := by
  simpa only [jacobiThetaThree_add_pi_div_two, jacobiThetaFour_add_pi_div_two] using
    jacobiThetaThree_add_one (z + π / 2) τ

/-- `θ₂(z|τ + 1) = e^{iπ/4} θ₂(z|τ)` (DLMF 20.7.27). -/
theorem jacobiThetaTwo_add_one (z τ : ℂ) :
    jacobiThetaTwo z (τ + 1) = cexp (π * I / 4) * jacobiThetaTwo z τ := by
  -- after `jacobiTheta₂_add_one_right` the two halves add up to the period `1`
  rw [jacobiThetaTwo_def, jacobiThetaTwo_def, thetaMultiplier_add_one,
    jacobiTheta₂_add_one_right, show z / π + (τ + 1) / 2 + 1 / 2 = z / π + τ / 2 + 1 by ring,
    jacobiTheta₂_add_left, mul_assoc]

/-- `θ₁(z|τ + 1) = e^{iπ/4} θ₁(z|τ)` (DLMF 20.7.26): the case `z + π/2` of
`θ₂(z|τ + 1) = e^{iπ/4} θ₂(z|τ)`. -/
theorem jacobiThetaOne_add_one (z τ : ℂ) :
    jacobiThetaOne z (τ + 1) = cexp (π * I / 4) * jacobiThetaOne z τ := by
  simpa only [jacobiThetaTwo_add_pi_div_two, mul_neg, neg_inj] using
    jacobiThetaTwo_add_one (z + π / 2) τ

open Filter Topology

/-- `θ₃(0|τ) → 1` as `im τ → ∞`. -/
theorem tendsto_jacobiThetaThree_zero_comap_im_atTop :
    Tendsto (fun τ ↦ jacobiThetaThree 0 τ) (comap im atTop) (𝓝 1) :=
  tendsto_jacobiTheta_comap_im_atTop.congr fun τ ↦ (jacobiThetaThree_zero τ).symm

/-- `θ₄(0|τ) → 1` as `im τ → ∞`. -/
theorem tendsto_jacobiThetaFour_zero_comap_im_atTop :
    Tendsto (fun τ ↦ jacobiThetaFour 0 τ) (comap im atTop) (𝓝 1) := by
  have h : Tendsto (· + 1 : ℂ → ℂ) (comap im atTop) (comap im atTop) :=
    tendsto_comap_iff.2 (by simpa [Function.comp_def] using tendsto_comap)
  simpa [Function.comp_def, jacobiThetaThree_add_one] using
    tendsto_jacobiThetaThree_zero_comap_im_atTop.comp h

end TauCeti
