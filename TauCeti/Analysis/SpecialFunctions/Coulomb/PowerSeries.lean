/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Coulomb.Wave
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
import TauCeti.Analysis.ODE.Complex.RegularSingularPoint
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Contiguous.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Transformation

/-!
# The power series of the regular Coulomb wave

The regular Coulomb wave is `F_ℓ(η, z) = C_ℓ(η) z^{ℓ+1} φ(z)` with the entire function
`φ(z) = (2ℓ + 1)! e^{iz} 𝐌(ℓ + 1 + iη, 2ℓ + 2, −2iz)`, where `𝐌` is the regularized Kummer
function. Kummer's equation at `−2iz` turns into the reduced Coulomb wave equation

`z φ'' + (2ℓ + 2) φ' + (z − 2η) φ = 0`,

which is the Coulomb wave equation `w'' + (1 − 2η/z − ℓ(ℓ + 1)/z²) w = 0` for `w = z^{ℓ+1} φ`.
Differentiating the reduced equation `n + 1` times at `0` gives a three-term recurrence for the
Taylor coefficients of any entire solution, and with `φ(0) = 1` these are the coefficients
`A^ℓ_{ℓ+1+j}(η)` of DLMF 33.6.2–33.6.3:

`A^ℓ_{ℓ+1} = 1`, `A^ℓ_{ℓ+2} = η/(ℓ + 1)`, `(k + ℓ)(k − ℓ − 1) A^ℓ_k = 2η A^ℓ_{k−1} − A^ℓ_{k−2}`.

This gives the power series `F_ℓ(η, ρ) = C_ℓ(η) ∑_{k ≥ ℓ+1} A^ℓ_k(η) ρ^k` of DLMF 33.6.1 for every
real `ρ` and every real `η`, including `η = 0`, and the leading behaviour `F_ℓ ∼ C_ℓ ρ^{ℓ+1}` and
`F'_ℓ ∼ (ℓ + 1) C_ℓ ρ^ℓ` at the origin (DLMF 33.5.1).

By Kummer's transformation `φ(z) = (2ℓ + 1)! e^{−iz} 𝐌(ℓ + 1 − iη, 2ℓ + 2, 2iz)`, and the Taylor
coefficients of `e^z 𝐌(a, b, −xz)` are terminating Gauss sums
(`Complex.hasSum_ordinaryHypergeometric_neg_natCast_mul_pow`). This gives each coefficient as a
terminating Gauss sum (DLMF 33.6.4),
`A^ℓ_k = (−i)^{k−ℓ−1}/(k − ℓ − 1)! · F(ℓ + 1 − k, ℓ + 1 − iη; 2ℓ + 2; 2)`.

## Main definitions

* `TauCeti.coulombSeriesCoeff`: the coefficients, shifted so that
  `coulombSeriesCoeff ℓ η j = A^ℓ_{ℓ+1+j}(η)`.
* `TauCeti.coulombFReduced`: the entire function `φ`.

## Main results

* `TauCeti.abs_coulombSeriesCoeff_le`: a bound for the coefficients that is uniform in `ℓ`.
* `TauCeti.coulombFReduced_ode`: the reduced Coulomb wave equation for `φ`.
* `TauCeti.hasSum_coulombSeriesCoeff_of_ode`: an entire solution of the reduced equation with
  value `1` at `0` is `∑ A^ℓ_{ℓ+1+j} z^j`.
* `TauCeti.hasSum_coulombFComplex`, `TauCeti.hasSum_coulombF`: the power series of the regular
  wave (DLMF 33.6.1), at complex and at real radius.
* `TauCeti.coulombSeriesCoeff_eq_ordinaryHypergeometric`: terminating Gauss sums (DLMF 33.6.4).
* `TauCeti.isEquivalent_coulombF_nhds_zero`, `TauCeti.isEquivalent_deriv_coulombF_nhds_zero`:
  the behaviour of `F_ℓ` and `F'_ℓ` at the origin (DLMF 33.5.1).

## References

* NIST Digital Library of Mathematical Functions, [33.5.1](https://dlmf.nist.gov/33.5.E1) and
  [§33.6](https://dlmf.nist.gov/33.6), equations 33.6.1–33.6.4.

The statement of DLMF 33.6.4 follows B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), file `DLMF/Coulomb/RhoEtaSeries/PowerSeries.lean`,
`powerSeriesCoeff_eq_matrixHypergeometric2F1`; the proof here is different.
-/

public section

noncomputable section

open Asymptotics Complex Filter Set
open scoped Nat Topology

namespace TauCeti

/-! ### The coefficients -/

/-- The coefficients of the power series of `F_ℓ` (DLMF 33.6.2–33.6.3), shifted:
`coulombSeriesCoeff ℓ η j = A^ℓ_{ℓ+1+j}(η)`, with `A^ℓ_{ℓ+1} = 1`, `A^ℓ_{ℓ+2} = η/(ℓ + 1)` and
`(k + ℓ)(k − ℓ − 1) A^ℓ_k = 2η A^ℓ_{k−1} − A^ℓ_{k−2}`. -/
def coulombSeriesCoeff (ℓ : ℕ) (η : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => η / ((ℓ : ℝ) + 1)
  | j + 2 =>
      (2 * η * coulombSeriesCoeff ℓ η (j + 1) - coulombSeriesCoeff ℓ η j) /
        (((j + 2) * (j + 2 * ℓ + 3) : ℕ) : ℝ)

/-- `A^ℓ_{ℓ+1} = 1`. -/
@[simp]
theorem coulombSeriesCoeff_zero (ℓ : ℕ) (η : ℝ) : coulombSeriesCoeff ℓ η 0 = 1 := by
  rw [coulombSeriesCoeff]

/-- `A^ℓ_{ℓ+2} = η/(ℓ + 1)`. -/
@[simp]
theorem coulombSeriesCoeff_one (ℓ : ℕ) (η : ℝ) :
    coulombSeriesCoeff ℓ η 1 = η / ((ℓ : ℝ) + 1) := by
  rw [coulombSeriesCoeff]

/-- `A^ℓ_{ℓ+3+j} = (2η A^ℓ_{ℓ+2+j} − A^ℓ_{ℓ+1+j})/((j + 2)(j + 2ℓ + 3))`. -/
theorem coulombSeriesCoeff_add_two (ℓ : ℕ) (η : ℝ) (j : ℕ) :
    coulombSeriesCoeff ℓ η (j + 2) =
      (2 * η * coulombSeriesCoeff ℓ η (j + 1) - coulombSeriesCoeff ℓ η j) /
        (((j : ℝ) + 2) * ((j : ℝ) + 2 * ℓ + 3)) := by
  rw [coulombSeriesCoeff]
  push_cast
  ring

/-- The recurrence of the coefficients (DLMF 33.6.3 at `k = ℓ + 3 + j`), in the form
`(j + 2)(j + 2ℓ + 3) A^ℓ_{ℓ+3+j} = 2η A^ℓ_{ℓ+2+j} − A^ℓ_{ℓ+1+j}`. -/
theorem coulombSeriesCoeff_recurrence (ℓ : ℕ) (η : ℝ) (j : ℕ) :
    ((j : ℝ) + 2) * ((j : ℝ) + 2 * ℓ + 3) * coulombSeriesCoeff ℓ η (j + 2) =
      2 * η * coulombSeriesCoeff ℓ η (j + 1) - coulombSeriesCoeff ℓ η j := by
  rw [coulombSeriesCoeff_add_two]
  field_simp

/-- `(ℓ + 1) A^ℓ_{ℓ+2} = η A^ℓ_{ℓ+1}`, the initial values of DLMF 33.6.2; it is the recurrence
33.6.3 at `k = ℓ + 2` under the convention `A^ℓ_ℓ = 0`. -/
theorem coulombSeriesCoeff_one_mul (ℓ : ℕ) (η : ℝ) :
    ((ℓ : ℝ) + 1) * coulombSeriesCoeff ℓ η 1 = η * coulombSeriesCoeff ℓ η 0 := by
  rw [coulombSeriesCoeff_one, coulombSeriesCoeff_zero]
  field_simp

/-- The coefficients satisfy `|A^ℓ_{ℓ+1+j}(η)| ≤ (1 + |η|)^j / j!`, uniformly in `ℓ`. -/
theorem abs_coulombSeriesCoeff_le (ℓ : ℕ) (η : ℝ) (j : ℕ) :
    |coulombSeriesCoeff ℓ η j| ≤ (1 + |η|) ^ j / j ! := by
  have hη := abs_nonneg η
  induction j using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have hℓ : (0 : ℝ) < (ℓ : ℝ) + 1 := by positivity
    rw [coulombSeriesCoeff_one, abs_div, abs_of_pos hℓ, div_le_iff₀ hℓ, Nat.factorial_one,
      Nat.cast_one, div_one, pow_one]
    nlinarith [mul_nonneg hη (Nat.cast_nonneg (α := ℝ) ℓ), Nat.cast_nonneg (α := ℝ) ℓ]
  | more j h₀ h₁ =>
    set c := 1 + |η|
    have hden : (0 : ℝ) < ((j : ℝ) + 2) * (j + 2 * ℓ + 3) := by positivity
    have hc : 2 * |η| * c + (j + 1) ≤ c ^ 2 * (j + 2 * ℓ + 3) := by
      have h1 : 1 ≤ c ^ 2 := one_le_pow₀ (by simp [c])
      have h2 : |η| * c ≤ c ^ 2 := by rw [pow_two]; gcongr; simp [c]
      calc 2 * |η| * c + (j + 1) ≤ c ^ 2 * 2 + c ^ 2 * (j + 1) :=
            add_le_add (by linarith [h2]) (le_mul_of_one_le_left (by positivity) h1)
        _ = c ^ 2 * (j + 3) := by ring
        _ ≤ c ^ 2 * (j + 2 * ℓ + 3) := by
            gcongr
            exact le_add_of_nonneg_right (by positivity)
    rw [coulombSeriesCoeff_add_two, abs_div, abs_of_pos hden, div_le_iff₀ hden]
    calc |2 * η * coulombSeriesCoeff ℓ η (j + 1) - coulombSeriesCoeff ℓ η j|
        ≤ 2 * |η| * |coulombSeriesCoeff ℓ η (j + 1)| + |coulombSeriesCoeff ℓ η j| := by
          simpa only [abs_mul, abs_two] using
            abs_sub (2 * η * coulombSeriesCoeff ℓ η (j + 1)) (coulombSeriesCoeff ℓ η j)
      _ ≤ 2 * |η| * (c ^ (j + 1) / (j + 1)!) + c ^ j / j ! := by gcongr
      _ = c ^ j / (j + 1)! * (2 * |η| * c + (j + 1)) := by
          rw [Nat.factorial_succ]
          push_cast
          field_simp
          ring
      _ ≤ c ^ j / (j + 1)! * (c ^ 2 * (j + 2 * ℓ + 3)) := by gcongr
      _ = c ^ (j + 2) / (j + 2)! * (((j : ℝ) + 2) * (j + 2 * ℓ + 3)) := by
          rw [Nat.factorial_succ (j + 1)]
          push_cast
          field_simp
          ring

/-! ### Entire solutions of the reduced equation -/

/-- An entire solution `u` of the reduced Coulomb wave equation
`z u'' + (2ℓ + 2) u' + (z − 2η) u = 0` with `u(0) = 1` is `∑ A^ℓ_{ℓ+1+j}(η) z^j`. -/
theorem hasSum_coulombSeriesCoeff_of_ode {ℓ : ℕ} {η : ℝ} {u : ℂ → ℂ} (hu : Differentiable ℂ u)
    (h0 : u 0 = 1)
    (hode : ∀ z, z * deriv (deriv u) z + (2 * ℓ + 2) * deriv u z + (z - 2 * η) * u z = 0)
    (z : ℂ) : HasSum (fun j ↦ (coulombSeriesCoeff ℓ η j : ℂ) * z ^ j) (u z) := by
  refine hasSum_mul_pow_of_ode (b := 2 * ℓ + 2) (c := -2 * η) (d := 1) hu
    (fun z ↦ by linear_combination hode z) (fun n ↦ ?_) (by simpa using h0) ?_ (fun n ↦ ?_) z
  · exact_mod_cast (by omega : n + (2 * ℓ + 2) ≠ 0)
  · have hA := congrArg (fun x : ℝ ↦ (x : ℂ)) (coulombSeriesCoeff_one_mul ℓ η)
    push_cast at hA
    linear_combination 2 * hA
  · have hA := congrArg (fun x : ℝ ↦ (x : ℂ)) (coulombSeriesCoeff_recurrence ℓ η n)
    push_cast at hA
    linear_combination hA

/-! ### The reduced regular wave -/

/-- The entire function `φ(z) = (2ℓ + 1)! e^{iz} 𝐌(ℓ + 1 + iη, 2ℓ + 2, −2iz)`, so that
`F_ℓ(η, z) = C_ℓ(η) z^{ℓ+1} φ(z)` (`TauCeti.coulombFComplex_eq_mul_coulombFReduced`). -/
def coulombFReduced (ℓ : ℕ) (η : ℝ) (z : ℂ) : ℂ :=
  cexp (z * I) *
    (((2 * ℓ + 1)! : ℂ) *
      regularizedHGFun {(ℓ : ℂ) + 1 + (η : ℂ) * I} {2 * (ℓ : ℂ) + 2} (-2 * z * I))

/-- The defining formula of `TauCeti.coulombFReduced`. -/
theorem coulombFReduced_def (ℓ : ℕ) (η : ℝ) (z : ℂ) :
    coulombFReduced ℓ η z = cexp (z * I) *
      (((2 * ℓ + 1)! : ℂ) *
        regularizedHGFun {(ℓ : ℂ) + 1 + (η : ℂ) * I} {2 * (ℓ : ℂ) + 2} (-2 * z * I)) := (rfl)

/-- The regular wave is `F_ℓ(η, z) = C_ℓ(η) z^{ℓ+1} φ(z)`. -/
theorem coulombFComplex_eq_mul_coulombFReduced (ℓ : ℕ) (η : ℝ) (z : ℂ) :
    coulombFComplex ℓ η z = coulombC ℓ η * z ^ (ℓ + 1) * coulombFReduced ℓ η z := by
  rw [coulombFComplex_def, coulombFReduced_def, mul_assoc]

/-- The reduced wave is entire. -/
theorem differentiable_coulombFReduced (ℓ : ℕ) (η : ℝ) :
    Differentiable ℂ (coulombFReduced ℓ η) := by
  have hM : Differentiable ℂ
      (regularizedHGFun {(ℓ : ℂ) + 1 + (η : ℂ) * I} {2 * (ℓ : ℂ) + 2}) :=
    differentiable_regularizedHGFun_of_card_le (by simp)
  rw [funext (coulombFReduced_def ℓ η)]
  fun_prop

/-- `φ(0) = 1`. -/
@[simp]
theorem coulombFReduced_zero (ℓ : ℕ) (η : ℝ) : coulombFReduced ℓ η 0 = 1 := by
  have hf : ((2 * ℓ + 1)! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  simp [coulombFReduced_def, regularizedHGFun_zero, Gamma_two_mul_natCast_add_two, hf]

/-- **The reduced Coulomb wave equation**: `z φ'' + (2ℓ + 2) φ' + (z − 2η) φ = 0` for
`φ(z) = (2ℓ + 1)! e^{iz} 𝐌(ℓ + 1 + iη, 2ℓ + 2, −2iz)`, at every complex `z`. It is `−2i e^{iz}`
times Kummer's equation at `−2iz`
(`Complex.exp_neg_mul_regularizedHGFun_singleton_ode` at `c = −i`). -/
theorem coulombFReduced_ode (ℓ : ℕ) (η : ℝ) (z : ℂ) :
    z * deriv (deriv (coulombFReduced ℓ η)) z + (2 * ℓ + 2) * deriv (coulombFReduced ℓ η) z +
      (z - 2 * η) * coulombFReduced ℓ η z = 0 := by
  set K : ℂ := ((2 * ℓ + 1)! : ℂ)
  set u := fun w : ℂ ↦
    cexp (-(-I) * w) * regularizedHGFun {(ℓ : ℂ) + 1 + (η : ℂ) * I} {2 * (ℓ : ℂ) + 2} (2 * -I * w)
  have hφ : coulombFReduced ℓ η = fun w ↦ K * u w := funext fun w ↦ by
    rw [coulombFReduced_def, show w * I = -(-I) * w by ring, show -2 * w * I = 2 * -I * w by ring,
      mul_left_comm]
  -- `e^{iz} 𝐌(a, b, −2iz)` solves Kummer's equation with an exponential factor at `c = −i`
  have h := exp_neg_mul_regularizedHGFun_singleton_ode ((ℓ : ℂ) + 1 + (η : ℂ) * I)
    (2 * (ℓ : ℂ) + 2) (-I) z
  rw [hφ, deriv_const_mul_field', deriv_const_mul_field']
  linear_combination K * h + K * u z * (z - 2 * η) * I_sq

/-- `φ(z) = ∑ A^ℓ_{ℓ+1+j}(η) z^j` for every complex `z`. -/
theorem hasSum_coulombFReduced (ℓ : ℕ) (η : ℝ) (z : ℂ) :
    HasSum (fun j ↦ (coulombSeriesCoeff ℓ η j : ℂ) * z ^ j) (coulombFReduced ℓ η z) :=
  hasSum_coulombSeriesCoeff_of_ode (differentiable_coulombFReduced ℓ η)
    (coulombFReduced_zero ℓ η) (coulombFReduced_ode ℓ η) z

/-! ### The coefficients as terminating Gauss sums -/

/-- **The coefficients as terminating Gauss sums** (DLMF 33.6.4):
`A^ℓ_{ℓ+1+j}(η) = (−i)^j/j! · F(−j, ℓ + 1 − iη; 2ℓ + 2; 2)`. -/
theorem coulombSeriesCoeff_eq_ordinaryHypergeometric (ℓ : ℕ) (η : ℝ) (j : ℕ) :
    (coulombSeriesCoeff ℓ η j : ℂ) = (-I) ^ j / j ! *
      ₂F₁ (-(j : ℂ)) (ℓ + 1 - η * I) (2 * ℓ + 2) (2 : ℂ) := by
  have hb : ∀ m : ℕ, 2 * (ℓ : ℂ) + 2 ≠ -m := ne_neg_natCast_of_re_pos (by
    simp only [add_re, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im, mul_zero, sub_zero]
    positivity)
  have hf : ((2 * ℓ + 1)! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  -- By Kummer's transformation `φ(z) = (2ℓ + 1)! e^{−iz} 𝐌(ℓ + 1 − iη, 2ℓ + 2, 2iz)`, whose Taylor
  -- coefficients are terminating Gauss sums.
  have h (z : ℂ) : HasSum (fun n ↦ (-I) ^ n / n ! *
      ₂F₁ (-(n : ℂ)) (ℓ + 1 - η * I) (2 * ℓ + 2) (2 : ℂ) * z ^ n) (coulombFReduced ℓ η z) := by
    have h := (hasSum_ordinaryHypergeometric_neg_natCast_mul_pow ((ℓ : ℂ) + 1 - η * I) hb 2
      (-I * z)).mul_left ((2 * ℓ + 1)! : ℂ)
    rw [Gamma_two_mul_natCast_add_two] at h
    rw [coulombFReduced_def, regularizedHGFun_singleton_eq_exp_mul,
      show 2 * (ℓ : ℂ) + 2 - (ℓ + 1 + η * I) = ℓ + 1 - η * I by ring,
      show -(-2 * z * I) = -2 * (-I * z) by ring, mul_left_comm, ← mul_assoc (cexp _),
      ← Complex.exp_add, show z * I + -2 * z * I = -I * z by ring]
    refine h.congr_fun fun n ↦ ?_
    rw [mul_pow]
    field_simp
  exact (congrFun (eq_of_forall_hasSum_mul_pow h (hasSum_coulombFReduced ℓ η)) j).symm

/-! ### The power series of the regular wave -/

/-- **The power series of the entire regular wave** (DLMF 33.6.1): for every complex `z`,
`F_ℓ(η, z) = C_ℓ(η) ∑_j A^ℓ_{ℓ+1+j}(η) z^{ℓ+1+j}`. -/
theorem hasSum_coulombFComplex (ℓ : ℕ) (η : ℝ) (z : ℂ) :
    HasSum (fun j ↦ (coulombC ℓ η * coulombSeriesCoeff ℓ η j : ℂ) * z ^ (ℓ + 1 + j))
      (coulombFComplex ℓ η z) := by
  rw [coulombFComplex_eq_mul_coulombFReduced]
  convert (hasSum_coulombFReduced ℓ η z).mul_left (coulombC ℓ η * z ^ (ℓ + 1)) using 1
  funext j
  ring

/-- **The power series of the regular wave** (DLMF 33.6.1): for every real `η` and `ρ`,
`F_ℓ(η, ρ) = C_ℓ(η) ∑_{k ≥ ℓ+1} A^ℓ_k(η) ρ^k`, written with `k = ℓ + 1 + j`. -/
theorem hasSum_coulombF (ℓ : ℕ) (η ρ : ℝ) :
    HasSum (fun j : ℕ ↦ ((coulombC ℓ η * coulombSeriesCoeff ℓ η j * ρ ^ (ℓ + 1 + j) : ℝ) : ℂ))
      (coulombF ℓ η ρ) := by
  rw [← coulombFComplex_ofReal]
  convert hasSum_coulombFComplex ℓ η ρ using 1
  funext j
  push_cast
  ring

/-! ### The behaviour at the origin -/

/-- The reduced wave on the real line tends to `1` at the origin. -/
private theorem isEquivalent_coulombFReduced_nhds_zero (ℓ : ℕ) (η : ℝ) :
    (fun ρ : ℝ ↦ coulombFReduced ℓ η ρ) ~[𝓝 0] fun _ ↦ (1 : ℂ) := by
  refine (isEquivalent_const_iff_tendsto one_ne_zero).2 ?_
  simpa [Function.comp_def] using
    ((differentiable_coulombFReduced ℓ η).continuous.comp continuous_ofReal).tendsto 0

/-- **The behaviour at the origin** (DLMF 33.5.1): `F_ℓ(η, ρ) ∼ C_ℓ(η) ρ^{ℓ+1}` as `ρ → 0`. -/
theorem isEquivalent_coulombF_nhds_zero (ℓ : ℕ) (η : ℝ) :
    coulombF ℓ η ~[𝓝 0] fun ρ ↦ ((coulombC ℓ η * ρ ^ (ℓ + 1) : ℝ) : ℂ) := by
  have h := (IsEquivalent.refl (l := 𝓝 (0 : ℝ))
    (u := fun ρ : ℝ ↦ ((coulombC ℓ η * ρ ^ (ℓ + 1) : ℝ) : ℂ))).mul
    (isEquivalent_coulombFReduced_nhds_zero ℓ η)
  convert h using 1 <;> funext ρ
  · rw [← coulombFComplex_ofReal, coulombFComplex_eq_mul_coulombFReduced, Pi.mul_apply]
    push_cast
    ring
  · simp

/-- **The derivative at the origin** (DLMF 33.5.1): `F'_ℓ(η, ρ) ∼ (ℓ + 1) C_ℓ(η) ρ^ℓ` as
`ρ → 0`. -/
theorem isEquivalent_deriv_coulombF_nhds_zero (ℓ : ℕ) (η : ℝ) :
    deriv (coulombF ℓ η) ~[𝓝 0] fun ρ ↦ (((ℓ + 1) * coulombC ℓ η * ρ ^ ℓ : ℝ) : ℂ) := by
  set u := coulombFReduced ℓ η
  have hu := differentiable_coulombFReduced ℓ η
  -- `F'(ρ) = C ((ℓ + 1) ρ^ℓ u(ρ) + ρ^{ℓ+1} u'(ρ)) = (ℓ + 1) C ρ^ℓ g(ρ)`
  -- with `g(ρ) = u(ρ) + ρ u'(ρ)/(ℓ + 1) → u(0) = 1`
  set g : ℝ → ℂ := fun ρ ↦ u ρ + ρ * deriv u ρ / ((ℓ : ℂ) + 1)
  have hl : (ℓ : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero ℓ
  have hF : ∀ ρ : ℝ, deriv (coulombF ℓ η) ρ =
      (((ℓ + 1) * coulombC ℓ η * ρ ^ ℓ : ℝ) : ℂ) * g ρ := fun ρ ↦ by
    have hc : HasDerivAt (fun x : ℝ ↦ (coulombC ℓ η : ℂ) * (x : ℂ) ^ (ℓ + 1) * u x)
        ((coulombC ℓ η : ℂ) * (((ℓ + 1 : ℕ) : ℂ) * (ρ : ℂ) ^ ℓ * 1) * u ρ +
          (coulombC ℓ η : ℂ) * (ρ : ℂ) ^ (ℓ + 1) * deriv u ρ) ρ :=
      ((((hasDerivAt_id (ρ : ℂ)).pow (ℓ + 1)).comp_ofReal.const_mul _).mul
        (hu (ρ : ℂ)).hasDerivAt.comp_ofReal).congr_deriv (by simp [u])
    have he : coulombF ℓ η = fun x : ℝ ↦ (coulombC ℓ η : ℂ) * (x : ℂ) ^ (ℓ + 1) * u x :=
      funext fun x ↦ by rw [← coulombFComplex_ofReal, coulombFComplex_eq_mul_coulombFReduced]
    rw [he, hc.deriv]
    simp only [g]
    push_cast
    field_simp
    ring
  have hg : g ~[𝓝 0] fun _ ↦ (1 : ℂ) := by
    refine (isEquivalent_const_iff_tendsto one_ne_zero).2 ?_
    have hcont : Continuous g := by
      have h0 := hu.continuous
      have h1 := hu.deriv.continuous
      fun_prop
    simpa [g, u] using hcont.tendsto 0
  convert (IsEquivalent.refl (l := 𝓝 (0 : ℝ))
    (u := fun ρ : ℝ ↦ (((ℓ + 1) * coulombC ℓ η * ρ ^ ℓ : ℝ) : ℂ))).mul hg using 1 <;> funext ρ
  · exact hF ρ
  · simp

end TauCeti
