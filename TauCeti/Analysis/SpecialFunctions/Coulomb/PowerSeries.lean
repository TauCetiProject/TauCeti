/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Coulomb.Wave
import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.Analysis.ODE.Complex.RegularSingularPoint
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Contiguous.Basic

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

## Main definitions

* `TauCeti.coulombSeriesCoeff`: the coefficients, shifted so that
  `coulombSeriesCoeff ℓ η j = A^ℓ_{ℓ+1+j}(η)`.
* `TauCeti.coulombFReduced`: the entire function `φ`.

## Main results

* `TauCeti.coulombFReduced_ode`: the reduced Coulomb wave equation for `φ`.
* `TauCeti.hasSum_coulombSeriesCoeff_of_ode`: an entire solution of the reduced equation with
  value `1` at `0` is `∑ A^ℓ_{ℓ+1+j} z^j`.
* `TauCeti.hasSum_coulombFComplex`, `TauCeti.hasSum_coulombF`: the power series of the regular
  wave (DLMF 33.6.1), at complex and at real radius.
* `TauCeti.isEquivalent_coulombF_nhds_zero`, `TauCeti.isEquivalent_deriv_coulombF_nhds_zero`:
  the behaviour of `F_ℓ` and `F'_ℓ` at the origin (DLMF 33.5.1).

## References

* NIST Digital Library of Mathematical Functions, [33.5.1](https://dlmf.nist.gov/33.5.E1) and
  [§33.6](https://dlmf.nist.gov/33.6), equations 33.6.1–33.6.3.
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
  rfl

/-- The recurrence of the coefficients (DLMF 33.6.3 at `k = ℓ + 3 + j`), in the form
`(j + 2)(j + 2ℓ + 3) A^ℓ_{ℓ+3+j} = 2η A^ℓ_{ℓ+2+j} − A^ℓ_{ℓ+1+j}`. -/
theorem coulombSeriesCoeff_recurrence (ℓ : ℕ) (η : ℝ) (j : ℕ) :
    ((j : ℝ) + 2) * ((j : ℝ) + 2 * ℓ + 3) * coulombSeriesCoeff ℓ η (j + 2) =
      2 * η * coulombSeriesCoeff ℓ η (j + 1) - coulombSeriesCoeff ℓ η j := by
  rw [coulombSeriesCoeff_add_two]
  field_simp

/-- `(ℓ + 1) A^ℓ_{ℓ+2} = η A^ℓ_{ℓ+1}`, the recurrence of DLMF 33.6.3 at `k = ℓ + 2`. -/
theorem coulombSeriesCoeff_one_mul (ℓ : ℕ) (η : ℝ) :
    ((ℓ : ℝ) + 1) * coulombSeriesCoeff ℓ η 1 = η * coulombSeriesCoeff ℓ η 0 := by
  rw [coulombSeriesCoeff_one, coulombSeriesCoeff_zero]
  field_simp

/-! ### Entire solutions of the reduced equation -/

/-- An entire solution `u` of the reduced Coulomb wave equation
`z u'' + (2ℓ + 2) u' + (z − 2η) u = 0` with `u(0) = 1` is `∑ A^ℓ_{ℓ+1+j}(η) z^j`. -/
theorem hasSum_coulombSeriesCoeff_of_ode {ℓ : ℕ} {η : ℝ} {u : ℂ → ℂ} (hu : Differentiable ℂ u)
    (h0 : u 0 = 1)
    (hode : ∀ z, z * deriv (deriv u) z + (2 * ℓ + 2) * deriv u z + (z - 2 * η) * u z = 0)
    (z : ℂ) : HasSum (fun j ↦ (coulombSeriesCoeff ℓ η j : ℂ) * z ^ j) (u z) := by
  obtain ⟨h1, hrec⟩ := iteratedDeriv_zero_recurrence_of_ode (b := 2 * ℓ + 2) (c := -2 * η)
    (d := 1) hu fun z ↦ by linear_combination hode z
  -- `u⁽ⁿ⁾(0) = n! A^ℓ_{ℓ+1+n}`, by two-step induction
  have hmain : ∀ n, iteratedDeriv n u 0 = n ! * coulombSeriesCoeff ℓ η n ∧
      iteratedDeriv (n + 1) u 0 = (n + 1)! * coulombSeriesCoeff ℓ η (n + 1) := by
    intro n
    induction n with
    | zero =>
      have hA := congrArg (fun x : ℝ ↦ (x : ℂ)) (coulombSeriesCoeff_one_mul ℓ η)
      push_cast at hA
      have hl : (ℓ : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero ℓ
      refine ⟨by simpa using h0, mul_left_cancel₀ hl ?_⟩
      rw [iteratedDeriv_zero, h0] at h1
      simp only [coulombSeriesCoeff_zero, ofReal_one] at hA
      linear_combination h1 / 2 - hA
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have h := hrec n
      have hA := congrArg (fun x : ℝ ↦ (x : ℂ)) (coulombSeriesCoeff_recurrence ℓ η n)
      push_cast at hA
      rw [ih.1, ih.2] at h
      have hne : (n : ℂ) + 2 * ℓ + 3 ≠ 0 := by exact_mod_cast (by omega : n + 2 * ℓ + 3 ≠ 0)
      apply mul_left_cancel₀ hne
      simp only [Nat.factorial_succ, Nat.cast_mul] at h ⊢
      push_cast at h ⊢
      linear_combination h - ((n : ℂ) + 1) * n ! * hA
  convert Complex.hasSum_taylorSeries_of_entire hu 0 z using 1
  funext k
  rw [sub_zero, smul_eq_mul, smul_eq_mul, (hmain k).1]
  have : (k ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  field_simp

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
  have hG : Gamma (2 * (ℓ : ℂ) + 2) = ((2 * ℓ + 1 : ℕ) ! : ℂ) := by
    rw [show 2 * (ℓ : ℂ) + 2 = ((2 * ℓ + 1 : ℕ) : ℂ) + 1 by push_cast; ring,
      Gamma_nat_eq_factorial]
  have hf : ((2 * ℓ + 1 : ℕ) ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  simp [coulombFReduced_def, regularizedHGFun_zero, hG, hf]

/-- **The reduced Coulomb wave equation**: `z φ'' + (2ℓ + 2) φ' + (z − 2η) φ = 0` for
`φ(z) = (2ℓ + 1)! e^{iz} 𝐌(ℓ + 1 + iη, 2ℓ + 2, −2iz)`, at every complex `z`. It is `−2i e^{iz}`
times Kummer's equation at `−2iz`. -/
theorem coulombFReduced_ode (ℓ : ℕ) (η : ℝ) (z : ℂ) :
    z * deriv (deriv (coulombFReduced ℓ η)) z + (2 * ℓ + 2) * deriv (coulombFReduced ℓ η) z +
      (z - 2 * η) * coulombFReduced ℓ η z = 0 := by
  set a : ℂ := (ℓ : ℂ) + 1 + (η : ℂ) * I
  set b : ℂ := 2 * (ℓ : ℂ) + 2
  set F := regularizedHGFun {a} {b}
  set F₁ := regularizedHGFun {a + 1} {b + 1}
  set F₂ := regularizedHGFun {a + 1 + 1} {b + 1 + 1}
  set K : ℂ := ((2 * ℓ + 1)! : ℂ)
  have hx : ∀ w : ℂ, HasDerivAt (fun w : ℂ ↦ -2 * w * I) (-2 * I) w := fun w ↦ by
    simpa using ((hasDerivAt_id w).const_mul (-2)).mul_const I
  have he : ∀ w : ℂ, HasDerivAt (fun w : ℂ ↦ cexp (w * I)) (cexp (w * I) * I) w :=
    fun w ↦ by simpa using ((hasDerivAt_id w).mul_const I).cexp
  have hF : ∀ w : ℂ, HasDerivAt (fun w ↦ F (-2 * w * I)) (a * F₁ (-2 * w * I) * (-2 * I)) w :=
    fun w ↦ (hasDerivAt_regularizedHGFun_singleton a b _).comp w (hx w)
  have hF₁ : ∀ w : ℂ, HasDerivAt (fun w ↦ F₁ (-2 * w * I))
      ((a + 1) * F₂ (-2 * w * I) * (-2 * I)) w :=
    fun w ↦ (hasDerivAt_regularizedHGFun_singleton (a + 1) (b + 1) _).comp w (hx w)
  have hφ : coulombFReduced ℓ η = fun w ↦ cexp (w * I) * (K * F (-2 * w * I)) :=
    funext (coulombFReduced_def ℓ η)
  have hφ' : deriv (coulombFReduced ℓ η) = fun w ↦ cexp (w * I) * I * (K * F (-2 * w * I)) +
      cexp (w * I) * (K * (a * F₁ (-2 * w * I) * (-2 * I))) :=
    funext fun w ↦ hφ ▸ ((he w).mul ((hF w).const_mul K)).deriv
  have hφ'' : deriv (deriv (coulombFReduced ℓ η)) z =
      cexp (z * I) * I * I * (K * F (-2 * z * I)) +
        cexp (z * I) * I * (K * (a * F₁ (-2 * z * I) * (-2 * I))) +
      (cexp (z * I) * I * (K * (a * F₁ (-2 * z * I) * (-2 * I))) +
        cexp (z * I) * (K * (a * ((a + 1) * F₂ (-2 * z * I) * (-2 * I)) * (-2 * I)))) := by
    rw [hφ']
    exact ((((he z).mul_const I).mul ((hF z).const_mul K)).add
      ((he z).mul ((((hF₁ z).const_mul a).mul_const (-2 * I)).const_mul K))).deriv
  -- Kummer's equation at `−2iz`
  have hK := regularizedHGFun_singleton_ode a b (-2 * z * I)
  rw [Function.iterate_succ_apply', Function.iterate_one, deriv_regularizedHGFun_singleton,
    ((hasDerivAt_regularizedHGFun_singleton (a + 1) (b + 1) _).const_mul a).deriv] at hK
  rw [hφ'', hφ', hφ]
  simp only [a, b] at hK ⊢
  linear_combination (-2 * I * K * cexp (z * I)) * hK +
    (cexp (z * I) * K * F (-2 * z * I) * (z - 2 * η)) * I_sq

/-- `φ(z) = ∑ A^ℓ_{ℓ+1+j}(η) z^j` for every complex `z`. -/
theorem hasSum_coulombFReduced (ℓ : ℕ) (η : ℝ) (z : ℂ) :
    HasSum (fun j ↦ (coulombSeriesCoeff ℓ η j : ℂ) * z ^ j) (coulombFReduced ℓ η z) :=
  hasSum_coulombSeriesCoeff_of_ode (differentiable_coulombFReduced ℓ η)
    (coulombFReduced_zero ℓ η) (coulombFReduced_ode ℓ η) z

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
