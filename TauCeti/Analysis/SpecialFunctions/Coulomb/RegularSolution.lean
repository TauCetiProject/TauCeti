/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
public import TauCeti.Analysis.SpecialFunctions.Whittaker.M
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.ODE.Complex.RegularSingularPoint
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Contiguous.Basic
import TauCeti.RingTheory.Polynomial.Pochhammer
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The regular Coulomb function `f(ε, ℓ; r)`

For real `ε` and `ℓ : ℕ`, the regular Coulomb function of the variables `(ε, r)` is the power
series (DLMF 33.19.1)

`f(ε, ℓ; r) = r^{ℓ+1} ∑_k α_k r^k`, with `α₀ = 2^{ℓ+1}/(2ℓ + 1)!`, `α₁ = -α₀/(ℓ + 1)` and
`k (k + 2ℓ + 1) α_k + 2 α_{k-1} + ε α_{k-2} = 0` (DLMF 33.19.2).

The series converges for every real and complex `r`, so `f` has no junk values. It solves the
Coulomb equation in the variables `(ε, r)` (DLMF 33.14.1)

`f'' + (ε + 2/r - ℓ(ℓ + 1)/r²) f = 0` for `r ≠ 0`,

and for `ε ≠ 0` it has the Kummer form (DLMF 33.14.5)

`f(ε, ℓ; r) = (2r)^{ℓ+1} e^{-r/κ} M(ℓ + 1 - κ, 2ℓ + 2, 2r/κ) / (2ℓ + 1)!`,

where `κ² = -1/ε` (DLMF 33.14.6) and `M(a, b, z) = Γ(b) 𝐌(a, b, z)` is Kummer's function;
equivalently `f(ε, ℓ; r) = κ^{ℓ+1} M_{κ,ℓ+1/2}(2r/κ)/(2ℓ + 1)!` with the Whittaker function
`M_{κ,μ}` (DLMF 33.14.4). The
normalising product `A(ε, ℓ) = ∏_{k=0}^{ℓ} (1 + ε k²)` (DLMF 33.14.11) is, for `ε ≠ 0` and
`κ` of DLMF 33.14.6 at `r > 0`, `A(ε, ℓ) = Γ(1 + ℓ + κ)/Γ(κ - ℓ) · κ^{-2ℓ-1}` (DLMF 33.14.12); at
the poles of `Γ(κ - ℓ)` both sides vanish, since Mathlib's `Complex.Gamma` is `0` there.

The series is the Frobenius solution at the exponent `0` of the reduced equation
`z ψ'' + (2ℓ + 2) ψ' + (2 + ε z) ψ = 0` for `ψ(z) = ∑ α_k z^k`, which has a regular singular
point at `0` (`TauCeti.regularSingular_solution`). Conversely, an entire solution of the reduced
equation is determined by its value at `0`: its Taylor coefficients satisfy the recursion of the
`α_k` (`TauCeti.hasSum_coulombEnergyCoeff_of_ode`). The Kummer form of the reduced function
solves the reduced equation by Kummer's equation, which gives the Kummer form of `f`; since the
reduced equation depends on `κ` only through `κ² = -1/ε`, either sign of `κ` may be used.

## Main declarations

* `TauCeti.coulombEnergyCoeff`: the coefficients `α_k` (DLMF 33.19.2).
* `TauCeti.coulombEnergyF`: the regular Coulomb function `f(ε, ℓ; r)` (DLMF 33.19.1), real
  analytic in `r` (`TauCeti.analyticOnNhd_coulombEnergyF`, `TauCeti.contDiff_coulombEnergyF`) and
  jointly in `(ε, r)` (`TauCeti.analyticOnNhd_coulombEnergyF_joint`), with
  `f(ε, ℓ; r) ∼ (2r)^{ℓ+1}/(2ℓ + 1)!` as `r → 0` (`TauCeti.isEquivalent_coulombEnergyF_nhds_zero`)
  and its derivative on `ℝ` (`TauCeti.deriv_coulombEnergyF`).
* `TauCeti.coulombEnergyA`: the product `A(ε, ℓ)` (DLMF 33.14.11), which vanishes exactly at
  `ε = -1/n²` with `1 ≤ n ≤ ℓ` (`TauCeti.coulombEnergyA_eq_zero_iff`).
* `TauCeti.coulombKappa`: the parameter `κ` of DLMF 33.14.6, with its three cases
  (`TauCeti.coulombKappa_of_neg_of_pos`, `TauCeti.coulombKappa_of_neg_of_nonpos`,
  `TauCeti.coulombKappa_of_nonneg`).
* `TauCeti.coulombEnergyFReduced`: the entire function `ψ(z) = ∑ α_k z^k`.
* `TauCeti.coulombEnergyFReduced_ode`: the reduced equation for `ψ`.
* `TauCeti.hasSum_coulombEnergyCoeff_of_ode`: uniqueness of entire solutions of the reduced
  equation.
* `TauCeti.coulombEnergyF_equation`: the Coulomb equation (DLMF 33.14.1).
* `TauCeti.coulombEnergyF_eq_kummer`: the Kummer form (DLMF 33.14.5).
* `TauCeti.coulombEnergyF_eq_whittakerM`, `TauCeti.pow_mul_coulombEnergyFReduced_eq_whittakerM`:
  the Whittaker form (DLMF 33.14.4) of `f` and of its entire extension, for a fixed `κ` with
  `ε κ² = -1`.
* `TauCeti.coulombEnergyA_eq_gamma`: the Gamma form of `A(ε, ℓ)` (DLMF 33.14.12).

## References

* *NIST Digital Library of Mathematical Functions*, [§33.14](https://dlmf.nist.gov/33.14) and
  [§33.19](https://dlmf.nist.gov/33.19).

The statements follow the Lean development of DLMF chapter 33 in the lean-DLMF project
(`DLMF/Coulomb/Energy/Basic.lean` and `DLMF/Coulomb/Energy/RegularSolution.lean`), which defines
`f` by its Kummer form; here `f` is defined by its series and the proofs are new.
-/

public section

noncomputable section

open Complex Filter Finset Set
open scoped Nat Topology ContDiff

namespace TauCeti

/-! ### The coefficients and the definitions -/

/-- The coefficients `α_k` of the regular Coulomb function `f(ε, ℓ; r) = r^{ℓ+1} ∑ α_k r^k`
(DLMF 33.19.2): `α₀ = 2^{ℓ+1}/(2ℓ + 1)!`, `α₁ = -α₀/(ℓ + 1)` and
`k (k + 2ℓ + 1) α_k + 2 α_{k-1} + ε α_{k-2} = 0`. -/
def coulombEnergyCoeff (ε : ℝ) (ℓ : ℕ) : ℕ → ℝ
  | 0 => 2 ^ (ℓ + 1) / ((2 * ℓ + 1)! : ℝ)
  | 1 => -(2 ^ (ℓ + 1) / ((2 * ℓ + 1)! : ℝ)) / ((ℓ : ℝ) + 1)
  | k + 2 =>
      -(2 * coulombEnergyCoeff ε ℓ (k + 1) + ε * coulombEnergyCoeff ε ℓ k) /
        (((k + 2) * (k + 2 * ℓ + 3) : ℕ) : ℝ)

/-- `α₀ = 2^{ℓ+1}/(2ℓ + 1)!`. -/
@[simp]
theorem coulombEnergyCoeff_zero (ε : ℝ) (ℓ : ℕ) :
    coulombEnergyCoeff ε ℓ 0 = 2 ^ (ℓ + 1) / ((2 * ℓ + 1)! : ℝ) := by
  rw [coulombEnergyCoeff]

/-- `α₁ = -α₀/(ℓ + 1)`. -/
@[simp]
theorem coulombEnergyCoeff_one (ε : ℝ) (ℓ : ℕ) :
    coulombEnergyCoeff ε ℓ 1 = -(2 ^ (ℓ + 1) / ((2 * ℓ + 1)! : ℝ)) / ((ℓ : ℝ) + 1) := by
  rw [coulombEnergyCoeff]

/-- `α_{k+2} = -(2 α_{k+1} + ε α_k)/((k + 2)(k + 2ℓ + 3))`. -/
theorem coulombEnergyCoeff_add_two (ε : ℝ) (ℓ k : ℕ) :
    coulombEnergyCoeff ε ℓ (k + 2) =
      -(2 * coulombEnergyCoeff ε ℓ (k + 1) + ε * coulombEnergyCoeff ε ℓ k) /
        (((k : ℝ) + 2) * ((k : ℝ) + 2 * ℓ + 3)) := by
  rw [coulombEnergyCoeff]
  push_cast
  rfl

/-- The recurrence of the coefficients `α_k` (DLMF 33.19.2), in the form
`(k + 2)(k + 2ℓ + 3) α_{k+2} + 2 α_{k+1} + ε α_k = 0`. -/
theorem coulombEnergyCoeff_recurrence (ε : ℝ) (ℓ k : ℕ) :
    ((k : ℝ) + 2) * ((k : ℝ) + 2 * ℓ + 3) * coulombEnergyCoeff ε ℓ (k + 2) +
      2 * coulombEnergyCoeff ε ℓ (k + 1) + ε * coulombEnergyCoeff ε ℓ k = 0 := by
  rw [coulombEnergyCoeff_add_two]
  field_simp
  ring

/-- `(ℓ + 1) α₁ = -α₀`. -/
theorem coulombEnergyCoeff_one_mul (ε : ℝ) (ℓ : ℕ) :
    ((ℓ : ℝ) + 1) * coulombEnergyCoeff ε ℓ 1 = -coulombEnergyCoeff ε ℓ 0 := by
  rw [coulombEnergyCoeff_one, coulombEnergyCoeff_zero]
  field_simp

/-- The regular Coulomb function `f(ε, ℓ; r) = r^{ℓ+1} ∑_k α_k r^k` of the variables `(ε, r)`
(DLMF 33.19.1, 33.14.4–33.14.5). The series converges for every `r`
(`TauCeti.summable_coulombEnergyCoeff_mul_pow`). -/
def coulombEnergyF (ε : ℝ) (ℓ : ℕ) (r : ℝ) : ℝ :=
  r ^ (ℓ + 1) * ∑' k : ℕ, coulombEnergyCoeff ε ℓ k * r ^ k

/-- The defining formula of `TauCeti.coulombEnergyF`. -/
theorem coulombEnergyF_def (ε : ℝ) (ℓ : ℕ) (r : ℝ) :
    coulombEnergyF ε ℓ r = r ^ (ℓ + 1) * ∑' k : ℕ, coulombEnergyCoeff ε ℓ k * r ^ k := (rfl)

/-- The regular Coulomb function vanishes at the origin: `f(ε, ℓ; 0) = 0`. -/
@[simp]
theorem coulombEnergyF_zero (ε : ℝ) (ℓ : ℕ) : coulombEnergyF ε ℓ 0 = 0 := by
  simp [coulombEnergyF]

/-- The normalising product `A(ε, ℓ) = ∏_{k=0}^{ℓ} (1 + ε k²)` (DLMF 33.14.11). -/
def coulombEnergyA (ε : ℝ) (ℓ : ℕ) : ℝ :=
  ∏ k ∈ range (ℓ + 1), (1 + ε * (k : ℝ) ^ 2)

/-- The defining formula of `TauCeti.coulombEnergyA`. -/
theorem coulombEnergyA_def (ε : ℝ) (ℓ : ℕ) :
    coulombEnergyA ε ℓ = ∏ k ∈ range (ℓ + 1), (1 + ε * (k : ℝ) ^ 2) := (rfl)

/-- `A(ε, 0) = 1`. -/
@[simp]
theorem coulombEnergyA_zero_right (ε : ℝ) : coulombEnergyA ε 0 = 1 := by
  simp [coulombEnergyA]

/-- `A(0, ℓ) = 1`. -/
@[simp]
theorem coulombEnergyA_zero_left (ℓ : ℕ) : coulombEnergyA 0 ℓ = 1 := by
  simp [coulombEnergyA]

/-- `A(ε, ℓ + 1) = A(ε, ℓ) (1 + ε (ℓ + 1)²)`. -/
theorem coulombEnergyA_succ (ε : ℝ) (ℓ : ℕ) :
    coulombEnergyA ε (ℓ + 1) = coulombEnergyA ε ℓ * (1 + ε * ((ℓ : ℝ) + 1) ^ 2) := by
  rw [coulombEnergyA, prod_range_succ, ← coulombEnergyA]
  push_cast
  rfl

/-- `A(ε, ℓ)` vanishes exactly at the exceptional energies `ε = -1/n²` with `1 ≤ n ≤ ℓ`. -/
theorem coulombEnergyA_eq_zero_iff (ε : ℝ) (ℓ : ℕ) :
    coulombEnergyA ε ℓ = 0 ↔ ∃ n : ℕ, 1 ≤ n ∧ n ≤ ℓ ∧ ε = -((n : ℝ) ^ 2)⁻¹ := by
  rw [coulombEnergyA, prod_eq_zero_iff]
  constructor
  · rintro ⟨n, hn, h⟩
    -- The factor at `n = 0` is `1`, so `n ≥ 1` and `ε n² = -1`.
    have hn0 : n ≠ 0 := by
      rintro rfl
      simp at h
    have : (n : ℝ) ^ 2 ≠ 0 := by positivity
    refine ⟨n, Nat.one_le_iff_ne_zero.2 hn0, Nat.lt_succ_iff.1 (mem_range.1 hn), ?_⟩
    field_simp
    linarith
  · rintro ⟨n, hn, hnℓ, rfl⟩
    have : (n : ℝ) ^ 2 ≠ 0 := by
      have : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hn)
      positivity
    refine ⟨n, mem_range.2 (Nat.lt_succ_of_le hnℓ), ?_⟩
    field_simp
    ring

/-- The parameter `κ` of DLMF 33.14.6: `κ = (-ε)^{-1/2}` for `ε < 0` and `r > 0`,
`κ = -(-ε)^{-1/2}` for `ε < 0` and `r ≤ 0`, and `κ = i ε^{-1/2}` for `ε ≥ 0`, so that
`κ² = -1/ε` for `ε ≠ 0` (`TauCeti.coulombKappa_sq`). The value at `ε = 0` is a junk value. -/
def coulombKappa (ε r : ℝ) : ℂ :=
  if ε < 0 then (if 0 < r then ((Real.sqrt (-ε))⁻¹ : ℂ) else -((Real.sqrt (-ε))⁻¹ : ℂ))
  else I * ((Real.sqrt ε)⁻¹ : ℂ)

/-- The defining formula of `TauCeti.coulombKappa`. -/
theorem coulombKappa_def (ε r : ℝ) :
    coulombKappa ε r =
      if ε < 0 then (if 0 < r then ((Real.sqrt (-ε))⁻¹ : ℂ) else -((Real.sqrt (-ε))⁻¹ : ℂ))
      else I * ((Real.sqrt ε)⁻¹ : ℂ) := (rfl)

/-- `κ = (-ε)^{-1/2}` for `ε < 0` and `r > 0`. -/
theorem coulombKappa_of_neg_of_pos {ε r : ℝ} (hε : ε < 0) (hr : 0 < r) :
    coulombKappa ε r = ((Real.sqrt (-ε))⁻¹ : ℂ) := by
  rw [coulombKappa, ite_eq_left hε, ite_eq_left hr]

/-- `κ = -(-ε)^{-1/2}` for `ε < 0` and `r ≤ 0`. -/
theorem coulombKappa_of_neg_of_nonpos {ε r : ℝ} (hε : ε < 0) (hr : r ≤ 0) :
    coulombKappa ε r = -((Real.sqrt (-ε))⁻¹ : ℂ) := by
  rw [coulombKappa, ite_eq_left hε, ite_eq_right (not_lt.2 hr)]

/-- `κ = i ε^{-1/2}` for `ε ≥ 0`, whatever `r`. -/
theorem coulombKappa_of_nonneg {ε : ℝ} (hε : 0 ≤ ε) (r : ℝ) :
    coulombKappa ε r = I * ((Real.sqrt ε)⁻¹ : ℂ) := by
  rw [coulombKappa, ite_eq_right (not_lt.2 hε)]

/-- At the junk value `ε = 0` the parameter `κ` is `0`. -/
@[simp]
theorem coulombKappa_zero_left (r : ℝ) : coulombKappa 0 r = 0 := by
  simp [coulombKappa_of_nonneg le_rfl]

/-- `κ² = -1/ε` (DLMF 33.14.6); both sides vanish at the junk value `ε = 0`. -/
@[simp]
theorem coulombKappa_sq (ε r : ℝ) : coulombKappa ε r ^ 2 = -(ε : ℂ)⁻¹ := by
  rw [coulombKappa]
  split_ifs with h hr
  · rw [inv_pow, ← ofReal_pow, Real.sq_sqrt (by linarith)]
    push_cast
    ring
  · rw [neg_sq, inv_pow, ← ofReal_pow, Real.sq_sqrt (by linarith)]
    push_cast
    ring
  · rw [mul_pow, I_sq, inv_pow, ← ofReal_pow, Real.sq_sqrt (by linarith)]
    ring

/-- `ε κ² = -1` for `ε ≠ 0`. -/
theorem ofReal_mul_coulombKappa_sq {ε : ℝ} (hε : ε ≠ 0) (r : ℝ) :
    (ε : ℂ) * coulombKappa ε r ^ 2 = -1 := by
  rw [coulombKappa_sq, mul_neg, mul_inv_cancel₀ (ofReal_ne_zero.mpr hε)]

/-- `κ ≠ 0` for `ε ≠ 0`. -/
theorem coulombKappa_ne_zero {ε : ℝ} (hε : ε ≠ 0) (r : ℝ) : coulombKappa ε r ≠ 0 := by
  intro h
  simpa [h] using ofReal_mul_coulombKappa_sq hε r

/-- At `r > 0` the parameter `κ` lies in the closed right half-plane. -/
theorem re_coulombKappa_nonneg (ε : ℝ) {r : ℝ} (hr : 0 < r) : 0 ≤ (coulombKappa ε r).re := by
  rw [coulombKappa]
  split_ifs with h
  · rw [← ofReal_inv, ofReal_re]
    positivity
  · simp

/-- `κ(ε, r)` depends on `r` only through the sign condition `0 < r`. -/
theorem coulombKappa_eq_of_pos_iff (ε : ℝ) {r s : ℝ} (h : 0 < r ↔ 0 < s) :
    coulombKappa ε r = coulombKappa ε s := by
  simp only [coulombKappa_def, h]

/-! ### The reduced function `ψ(z) = ∑ α_k z^k` -/

/-- The entire function `ψ(z) = ∑_k α_k z^k`, so that `f(ε, ℓ; r) = r^{ℓ+1} ψ(r)`
(`TauCeti.ofReal_coulombEnergyF`). -/
def coulombEnergyFReduced (ε : ℝ) (ℓ : ℕ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, (coulombEnergyCoeff ε ℓ k : ℂ) * z ^ k

/-- The defining formula of `TauCeti.coulombEnergyFReduced`. -/
theorem coulombEnergyFReduced_def (ε : ℝ) (ℓ : ℕ) (z : ℂ) :
    coulombEnergyFReduced ε ℓ z = ∑' k : ℕ, (coulombEnergyCoeff ε ℓ k : ℂ) * z ^ k := (rfl)

/-- The recursion of the Frobenius coefficients of the reduced equation at the exponent `0`, in
the form of `TauCeti.regularSingular_solution`, is the recursion of the `α_k`. -/
private theorem coulombEnergyCoeff_frobenius (ε : ℝ) (ℓ : ℕ) (s : ℕ) :
    ((0 + s) * (0 + s - 1) + (if (0 : ℕ) = 0 then 2 * (ℓ : ℂ) + 2 else 0) * (0 + s) +
      (if (0 : ℕ) = 1 then 2 else if (0 : ℕ) = 2 then (ε : ℂ) else 0)) *
        (coulombEnergyCoeff ε ℓ s : ℂ) =
      -∑ k ∈ range s, ((0 + k) * (if s - k = 0 then 2 * (ℓ : ℂ) + 2 else 0) +
        (if s - k = 1 then 2 else if s - k = 2 then (ε : ℂ) else 0)) *
          (coulombEnergyCoeff ε ℓ k : ℂ) := by
  rcases s with _ | _ | k
  · simp
  · have h := congrArg (fun x : ℝ ↦ (x : ℂ)) (coulombEnergyCoeff_one_mul ε ℓ)
    push_cast at h
    simp [-coulombEnergyCoeff_one, -coulombEnergyCoeff_zero]
    linear_combination 2 * h
  · rw [sum_range_succ, sum_range_succ, sum_eq_zero]
    · have h := congrArg (fun x : ℝ ↦ (x : ℂ)) (coulombEnergyCoeff_recurrence ε ℓ k)
      push_cast at h
      simp only [show k + 2 - (k + 1) = 1 by omega, show k + 2 - k = 2 by omega]
      simp [-coulombEnergyCoeff_one, -coulombEnergyCoeff_zero]
      linear_combination h
    · intro j hj
      have := Finset.mem_range.mp hj
      simp [show k + 2 - j ≠ 0 by omega, show k + 2 - j ≠ 1 by omega,
        show k + 2 - j ≠ 2 by omega]

/-- The Frobenius theory at the regular singular point `0` of the reduced equation: the series
converges on every disc, and solves `z ψ'' + (2ℓ + 2) ψ' + (2 + ε z) ψ = 0` on the slit disc. -/
private theorem coulombEnergyFReduced_regularSingular (ε : ℝ) (ℓ : ℕ) (R : ℝ) :
    (∀ z : ℂ, ‖z‖ < R → Summable fun k ↦ (coulombEnergyCoeff ε ℓ k : ℂ) * z ^ k) ∧
      ∀ z ∈ slitPlane, ‖z‖ < R →
        z * deriv (deriv (coulombEnergyFReduced ε ℓ)) z +
          (2 * ℓ + 2) * deriv (coulombEnergyFReduced ε ℓ) z +
            (2 + ε * z) * coulombEnergyFReduced ε ℓ z = 0 := by
  -- `z f(z) = 2ℓ + 2` and `z² g(z) = 2z + ε z²` for `f(z) = (2ℓ + 2)/z`, `g(z) = (2 + ε z)/z`
  have hf : ∀ z : ℂ, 0 < ‖z - 0‖ → ‖z - 0‖ < R →
      HasSum (fun s ↦ (if s = 0 then 2 * (ℓ : ℂ) + 2 else 0) * (z - 0) ^ s)
        ((z - 0) * ((2 * ℓ + 2) / z)) := by
    intro z hz _
    rw [sub_zero] at hz ⊢
    rw [mul_div_cancel₀ _ (norm_pos_iff.mp hz)]
    have h : HasSum (fun s : ℕ ↦ if s = 0 then 2 * (ℓ : ℂ) + 2 else 0) (2 * ℓ + 2) :=
      hasSum_ite_eq 0 (2 * (ℓ : ℂ) + 2)
    convert h using 2 with s
    split_ifs with hs <;> simp [hs]
  have hg : ∀ z : ℂ, 0 < ‖z - 0‖ → ‖z - 0‖ < R →
      HasSum (fun s ↦ (if s = 1 then 2 else if s = 2 then (ε : ℂ) else 0) * (z - 0) ^ s)
        ((z - 0) ^ 2 * ((2 + ε * z) / z)) := by
    intro z hz _
    rw [sub_zero] at hz ⊢
    have hz0 : z ≠ 0 := norm_pos_iff.mp hz
    have h := hasSum_sum_of_ne_finset_zero (L := .unconditional ℕ) (s := {1, 2})
      (f := fun s ↦ (if s = 1 then 2 else if s = 2 then (ε : ℂ) else 0) * z ^ s) fun s hs ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
        simp [hs.1, hs.2]
    convert h using 1
    simp
    field_simp
  obtain ⟨hs, -, he⟩ := regularSingular_solution hf hg (by simp)
    (fun s _ ↦ coulombEnergyCoeff_frobenius ε ℓ s)
    (w := coulombEnergyFReduced ε ℓ) (by funext z; simp [coulombEnergyFReduced])
  refine ⟨fun z hz ↦ by simpa using hs z (by simpa using hz), fun z hz hzR ↦ ?_⟩
  have h := he z (by simpa using hz) (by simpa using hzR)
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  field_simp at h
  linear_combination h

/-- The series `∑ α_k z^k` converges for every complex `z`. -/
theorem summable_coulombEnergyCoeff_mul_pow (ε : ℝ) (ℓ : ℕ) (z : ℂ) :
    Summable fun k ↦ (coulombEnergyCoeff ε ℓ k : ℂ) * z ^ k :=
  (coulombEnergyFReduced_regularSingular ε ℓ (‖z‖ + 1)).1 z (by linarith)

/-- `ψ(z) = ∑ α_k z^k` as a `HasSum`, for every complex `z`. -/
theorem hasSum_coulombEnergyFReduced (ε : ℝ) (ℓ : ℕ) (z : ℂ) :
    HasSum (fun k ↦ (coulombEnergyCoeff ε ℓ k : ℂ) * z ^ k) (coulombEnergyFReduced ε ℓ z) :=
  (summable_coulombEnergyCoeff_mul_pow ε ℓ z).hasSum

/-- The series `∑ α_k r^k` converges for every real `r`. -/
theorem summable_coulombEnergyCoeff_mul_pow_real (ε : ℝ) (ℓ : ℕ) (r : ℝ) :
    Summable fun k ↦ coulombEnergyCoeff ε ℓ k * r ^ k :=
  (summable_ofReal.mp <| by simpa using summable_coulombEnergyCoeff_mul_pow ε ℓ r)

/-- The reduced function `ψ` is analytic on `ℂ`. -/
theorem analyticOnNhd_coulombEnergyFReduced (ε : ℝ) (ℓ : ℕ) :
    AnalyticOnNhd ℂ (coulombEnergyFReduced ε ℓ) univ := by
  have h := hasFPowerSeriesOnBall_tsum_mul_pow (fun k ↦ (coulombEnergyCoeff ε ℓ k : ℂ))
    (r := ⊤) (by simp) (FormalMultilinearSeries.le_radius_ofScalars_of_summable _
      fun z _ _ ↦ summable_coulombEnergyCoeff_mul_pow ε ℓ z)
  exact fun z _ ↦ h.analyticAt_of_mem (by simp)

/-- The reduced function `ψ` is entire. -/
theorem differentiable_coulombEnergyFReduced (ε : ℝ) (ℓ : ℕ) :
    Differentiable ℂ (coulombEnergyFReduced ε ℓ) := fun z ↦
  (analyticOnNhd_coulombEnergyFReduced ε ℓ z (mem_univ z)).differentiableAt

/-- `ψ(0) = α₀`. -/
@[simp]
theorem coulombEnergyFReduced_zero (ε : ℝ) (ℓ : ℕ) :
    coulombEnergyFReduced ε ℓ 0 = coulombEnergyCoeff ε ℓ 0 := by
  rw [coulombEnergyFReduced, tsum_eq_single 0 fun k hk ↦ by simp [hk]]
  simp

/-- The reduced Coulomb equation `z ψ'' + (2ℓ + 2) ψ' + (2 + ε z) ψ = 0` for
`ψ(z) = ∑ α_k z^k`, at every complex `z`. -/
theorem coulombEnergyFReduced_ode (ε : ℝ) (ℓ : ℕ) (z : ℂ) :
    z * deriv (deriv (coulombEnergyFReduced ε ℓ)) z +
        (2 * ℓ + 2) * deriv (coulombEnergyFReduced ε ℓ) z +
      (2 + ε * z) * coulombEnergyFReduced ε ℓ z = 0 := by
  have hψ := analyticOnNhd_coulombEnergyFReduced ε ℓ
  have hψ' := hψ.deriv
  have hψ'' := hψ'.deriv
  have hE : AnalyticOnNhd ℂ (fun z ↦ z * deriv (deriv (coulombEnergyFReduced ε ℓ)) z +
      (2 * ℓ + 2) * deriv (coulombEnergyFReduced ε ℓ) z +
        (2 + ε * z) * coulombEnergyFReduced ε ℓ z) univ := fun w hw ↦ by
    have := hψ w hw
    have := hψ' w hw
    have := hψ'' w hw
    fun_prop
  refine hE.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ 1) ?_
    (mem_univ z)
  filter_upwards [isOpen_slitPlane.mem_nhds one_mem_slitPlane] with w hw
  exact (coulombEnergyFReduced_regularSingular ε ℓ (‖w‖ + 1)).2 w hw (by linarith)

/-! ### Uniqueness of entire solutions of the reduced equation -/

/-- The derivatives `D n = ψ⁽ⁿ⁾(0)` of an entire solution of the reduced Coulomb equation satisfy
`(ℓ + 1) D 1 + D 0 = 0` and `(n + 2ℓ + 3) D (n + 2) + 2 D (n + 1) + ε (n + 1) D n = 0`. -/
private theorem iteratedDeriv_zero_of_coulomb_ode {ε : ℝ} {ℓ : ℕ} {ψ : ℂ → ℂ}
    (hψ : Differentiable ℂ ψ)
    (hode : ∀ z, z * deriv (deriv ψ) z + (2 * ℓ + 2) * deriv ψ z + (2 + ε * z) * ψ z = 0) :
    ((ℓ : ℂ) + 1) * iteratedDeriv 1 ψ 0 + iteratedDeriv 0 ψ 0 = 0 ∧
      ∀ n : ℕ, ((n : ℂ) + 2 * ℓ + 3) * iteratedDeriv (n + 2) ψ 0 +
        2 * iteratedDeriv (n + 1) ψ 0 + ε * (n + 1) * iteratedDeriv n ψ 0 = 0 := by
  refine ⟨by simpa using (by linear_combination hode 0 / 2 :
    ((ℓ : ℂ) + 1) * deriv ψ 0 + ψ 0 = 0), fun n ↦ ?_⟩
  have hc : ContDiff ℂ ∞ ψ := hψ.contDiff
  have h0' : ContDiff ℂ (n + 1) ψ := hc.of_le (mod_cast le_top)
  have h1' : ContDiff ℂ (n + 1) (deriv ψ) := (hc.iterate_deriv 1).of_le (mod_cast le_top)
  have h2' : ContDiff ℂ (n + 1) (deriv (deriv ψ)) := (hc.iterate_deriv 2).of_le (mod_cast le_top)
  -- the `(n + 1)`-th derivative of `z G(z)` at `0` is `(n + 1) G⁽ⁿ⁾(0)`
  have hmul : ∀ {G : ℂ → ℂ}, ContDiff ℂ (n + 1) G →
      iteratedDeriv (n + 1) (fun z ↦ z * G z) 0 = (n + 1) * iteratedDeriv n G 0 := by
    intro G hG
    simpa using iteratedDeriv_pow_sub_smul (a := 0) (n + 1) 1 hG.contDiffAt
  have hE : (fun z ↦ z * deriv (deriv ψ) z + ((2 * ℓ + 2) * deriv ψ z +
      (2 * ψ z + ε * (z * ψ z)))) = fun _ ↦ 0 := funext fun z ↦ by linear_combination hode z
  have h := congrArg (fun F ↦ iteratedDeriv (n + 1) F 0) hE
  simp only [iteratedDeriv_const, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false] at h
  rw [iteratedDeriv_fun_add (by fun_prop) (by fun_prop), hmul h2',
    iteratedDeriv_fun_add (by fun_prop) (by fun_prop), iteratedDeriv_const_mul_field,
    iteratedDeriv_fun_add (by fun_prop) (by fun_prop), iteratedDeriv_const_mul_field,
    iteratedDeriv_const_mul_field, hmul h0'] at h
  simp only [iteratedDeriv_succ'] at h ⊢
  linear_combination h

/-- An entire solution `ψ` of the reduced Coulomb equation
`z ψ'' + (2ℓ + 2) ψ' + (2 + ε z) ψ = 0` with `ψ(0) = α₀` is `∑ α_k z^k`. -/
theorem hasSum_coulombEnergyCoeff_of_ode {ε : ℝ} {ℓ : ℕ} {ψ : ℂ → ℂ} (hψ : Differentiable ℂ ψ)
    (h0 : ψ 0 = coulombEnergyCoeff ε ℓ 0)
    (hode : ∀ z, z * deriv (deriv ψ) z + (2 * ℓ + 2) * deriv ψ z + (2 + ε * z) * ψ z = 0)
    (z : ℂ) : HasSum (fun k ↦ (coulombEnergyCoeff ε ℓ k : ℂ) * z ^ k) (ψ z) := by
  obtain ⟨h1, hrec⟩ := iteratedDeriv_zero_of_coulomb_ode hψ hode
  -- `ψ⁽ⁿ⁾(0) = n! α_n`, by two-step induction
  have hmain : ∀ n, iteratedDeriv n ψ 0 = n ! * coulombEnergyCoeff ε ℓ n ∧
      iteratedDeriv (n + 1) ψ 0 = (n + 1)! * coulombEnergyCoeff ε ℓ (n + 1) := by
    intro n
    induction n with
    | zero =>
      have hα := congrArg (fun x : ℝ ↦ (x : ℂ)) (coulombEnergyCoeff_one_mul ε ℓ)
      push_cast at hα
      have hl : (ℓ : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero ℓ
      refine ⟨by simpa using h0, mul_left_cancel₀ hl ?_⟩
      rw [iteratedDeriv_zero, h0] at h1
      linear_combination h1 - hα
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have h := hrec n
      have hα := congrArg (fun x : ℝ ↦ (x : ℂ)) (coulombEnergyCoeff_recurrence ε ℓ n)
      push_cast at hα
      rw [ih.1, ih.2] at h
      have hne : (n : ℂ) + 2 * ℓ + 3 ≠ 0 := by exact_mod_cast (by omega : n + 2 * ℓ + 3 ≠ 0)
      apply mul_left_cancel₀ hne
      simp only [Nat.factorial_succ, Nat.cast_mul] at h ⊢
      push_cast at h ⊢
      linear_combination h - ((n : ℂ) + 1) * n ! * hα
  convert Complex.hasSum_taylorSeries_of_entire hψ 0 z using 1
  funext k
  rw [sub_zero, smul_eq_mul, smul_eq_mul, (hmain k).1]
  have : (k ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  field_simp

/-- An entire solution of the reduced Coulomb equation with value `α₀` at `0` is
`TauCeti.coulombEnergyFReduced`. -/
theorem eq_coulombEnergyFReduced_of_ode {ε : ℝ} {ℓ : ℕ} {ψ : ℂ → ℂ} (hψ : Differentiable ℂ ψ)
    (h0 : ψ 0 = coulombEnergyCoeff ε ℓ 0)
    (hode : ∀ z, z * deriv (deriv ψ) z + (2 * ℓ + 2) * deriv ψ z + (2 + ε * z) * ψ z = 0) :
    ψ = coulombEnergyFReduced ε ℓ :=
  funext fun z ↦ (hasSum_coulombEnergyCoeff_of_ode hψ h0 hode z).unique
    (hasSum_coulombEnergyFReduced ε ℓ z)

/-! ### The Kummer form -/

/-- For `ε κ² = -1`, the Kummer form `2^{ℓ+1} e^{-z/κ} 𝐌(ℓ + 1 - κ, 2ℓ + 2, 2z/κ)` solves the
reduced Coulomb equation `z ψ'' + (2ℓ + 2) ψ' + (2 + ε z) ψ = 0`: it is `2κ⁻¹ e^{-z/κ}` times
Kummer's equation at `2z/κ`. -/
private theorem coulombKummer_ode {ε : ℝ} {κ : ℂ} (hεκ : (ε : ℂ) * κ ^ 2 = -1) (ℓ : ℕ)
    (z : ℂ) :
    let u := fun w : ℂ ↦ 2 ^ (ℓ + 1) * cexp (-w / κ) *
      regularizedHGFun {(ℓ : ℂ) + 1 - κ} {2 * (ℓ : ℂ) + 2} (2 * w / κ)
    z * deriv (deriv u) z + (2 * ℓ + 2) * deriv u z + (2 + ε * z) * u z = 0 := by
  intro u
  have hκ : κ ≠ 0 := by
    rintro rfl
    simp at hεκ
  set a : ℂ := (ℓ : ℂ) + 1 - κ
  set b : ℂ := 2 * (ℓ : ℂ) + 2
  set F := regularizedHGFun {a} {b}
  set F₁ := regularizedHGFun {a + 1} {b + 1}
  set F₂ := regularizedHGFun {a + 1 + 1} {b + 1 + 1}
  set C : ℂ := 2 ^ (ℓ + 1)
  have hx : ∀ w : ℂ, HasDerivAt (fun w : ℂ ↦ 2 * w / κ) (2 / κ) w := fun w ↦ by
    simpa using ((hasDerivAt_id w).const_mul 2).div_const κ
  have he : ∀ w : ℂ, HasDerivAt (fun w : ℂ ↦ cexp (-w / κ)) (cexp (-w / κ) * (-1 / κ)) w :=
    fun w ↦ by simpa [neg_div] using ((hasDerivAt_id w).neg.div_const κ).cexp
  have hF : ∀ w : ℂ, HasDerivAt (fun w ↦ F (2 * w / κ)) (a * F₁ (2 * w / κ) * (2 / κ)) w :=
    fun w ↦ (hasDerivAt_regularizedHGFun_singleton a b _).comp w (hx w)
  have hF₁ : ∀ w : ℂ, HasDerivAt (fun w ↦ F₁ (2 * w / κ))
      ((a + 1) * F₂ (2 * w / κ) * (2 / κ)) w :=
    fun w ↦ (hasDerivAt_regularizedHGFun_singleton (a + 1) (b + 1) _).comp w (hx w)
  have hu' : deriv u = fun w ↦ C * (cexp (-w / κ) * (-1 / κ)) * F (2 * w / κ) +
      C * cexp (-w / κ) * (a * F₁ (2 * w / κ) * (2 / κ)) :=
    funext fun w ↦ (((he w).const_mul C).mul (hF w)).deriv
  have hu'' : deriv (deriv u) z =
      C * (cexp (-z / κ) * (-1 / κ) * (-1 / κ)) * F (2 * z / κ) +
        C * (cexp (-z / κ) * (-1 / κ)) * (a * F₁ (2 * z / κ) * (2 / κ)) +
      (C * (cexp (-z / κ) * (-1 / κ)) * (a * F₁ (2 * z / κ) * (2 / κ)) +
        C * cexp (-z / κ) * (a * ((a + 1) * F₂ (2 * z / κ) * (2 / κ)) * (2 / κ))) := by
    rw [hu']
    exact (((((he z).mul_const (-1 / κ)).const_mul C).mul (hF z)).add
      (((he z).const_mul C).mul (((hF₁ z).const_mul a).mul_const (2 / κ)))).deriv
  -- Kummer's equation at `2z/κ`
  have hK := regularizedHGFun_singleton_ode a b (2 * z / κ)
  rw [Function.iterate_succ_apply', Function.iterate_one, deriv_regularizedHGFun_singleton,
    ((hasDerivAt_regularizedHGFun_singleton (a + 1) (b + 1) _).const_mul a).deriv] at hK
  rw [hu'', hu']
  have hc : κ⁻¹ * κ = 1 := inv_mul_cancel₀ hκ
  simp only [u, a, b] at hK ⊢
  linear_combination (2 * κ⁻¹ * C * cexp (-z / κ)) * hK +
    (C * cexp (-z / κ) * F (2 * z / κ) * z * κ⁻¹ ^ 2) * hεκ -
    (C * cexp (-z / κ) * F (2 * z / κ) * (z * ε * (1 + κ⁻¹ * κ) + 2)) * hc

/-- For `ε κ² = -1` (that is, `κ = ±(-1/ε)^{1/2}`), the reduced function is
`ψ(z) = 2^{ℓ+1} e^{-z/κ} 𝐌(ℓ + 1 - κ, 2ℓ + 2, 2z/κ)`. -/
theorem coulombEnergyFReduced_eq_kummer {ε : ℝ} {κ : ℂ} (hεκ : (ε : ℂ) * κ ^ 2 = -1) (ℓ : ℕ)
    (z : ℂ) :
    coulombEnergyFReduced ε ℓ z = 2 ^ (ℓ + 1) * cexp (-z / κ) *
      regularizedHGFun {(ℓ : ℂ) + 1 - κ} {2 * (ℓ : ℂ) + 2} (2 * z / κ) := by
  have hF : Differentiable ℂ (regularizedHGFun {(ℓ : ℂ) + 1 - κ} {2 * (ℓ : ℂ) + 2}) :=
    differentiable_regularizedHGFun_of_card_le (by simp)
  refine (congrFun (eq_coulombEnergyFReduced_of_ode (by fun_prop) ?_
    (coulombKummer_ode hεκ ℓ)) z).symm
  have hG : Gamma (2 * (ℓ : ℂ) + 2) = ((2 * ℓ + 1 : ℕ) ! : ℂ) := by
    rw [show 2 * (ℓ : ℂ) + 2 = ((2 * ℓ + 1 : ℕ) : ℂ) + 1 by push_cast; ring,
      Gamma_nat_eq_factorial]
  simp [regularizedHGFun_zero, hG, div_eq_mul_inv]

/-! ### The regular Coulomb function -/

/-- `f(ε, ℓ; r) = r^{ℓ+1} ψ(r)` with `ψ(z) = ∑ α_k z^k`. -/
theorem ofReal_coulombEnergyF (ε : ℝ) (ℓ : ℕ) (r : ℝ) :
    (coulombEnergyF ε ℓ r : ℂ) = (r : ℂ) ^ (ℓ + 1) * coulombEnergyFReduced ε ℓ r := by
  simp [coulombEnergyF, coulombEnergyFReduced, ofReal_tsum]

/-- On `ℝ`, `f(ε, ℓ; ·)` is the real part of the entire function `Φ(z) = z^{ℓ+1} ψ(z)`. -/
private theorem coulombEnergyF_eq_re (ε : ℝ) (ℓ : ℕ) :
    coulombEnergyF ε ℓ = fun x : ℝ ↦ ((x : ℂ) ^ (ℓ + 1) * coulombEnergyFReduced ε ℓ x).re :=
  funext fun x ↦ by rw [← ofReal_coulombEnergyF, ofReal_re]

/-- The regular Coulomb function `f(ε, ℓ; ·)` is real analytic on `ℝ`. -/
theorem analyticOnNhd_coulombEnergyF (ε : ℝ) (ℓ : ℕ) :
    AnalyticOnNhd ℝ (coulombEnergyF ε ℓ) univ := by
  rw [coulombEnergyF_eq_re]
  exact fun x _ ↦ AnalyticAt.re_ofReal
    ((analyticAt_id.pow (ℓ + 1)).mul (analyticOnNhd_coulombEnergyFReduced ε ℓ x (mem_univ _)))

/-- The regular Coulomb function `f(ε, ℓ; ·)` is smooth. -/
theorem contDiff_coulombEnergyF (ε : ℝ) (ℓ : ℕ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (coulombEnergyF ε ℓ) :=
  contDiff_iff_contDiffAt.2 fun x ↦ (analyticOnNhd_coulombEnergyF ε ℓ x (mem_univ x)).contDiffAt

/-- The regular Coulomb function `f(ε, ℓ; ·)` is differentiable. -/
theorem differentiable_coulombEnergyF (ε : ℝ) (ℓ : ℕ) :
    Differentiable ℝ (coulombEnergyF ε ℓ) := fun x ↦
  (analyticOnNhd_coulombEnergyF ε ℓ x (mem_univ x)).differentiableAt

/-! ### Joint analyticity in `(ε, r)` -/

/-- The coefficients `α_k` at a complex energy `w`, by the recursion of
`TauCeti.coulombEnergyCoeff`. -/
private def coulombEnergyCoeffC (w : ℂ) (ℓ : ℕ) : ℕ → ℂ
  | 0 => 2 ^ (ℓ + 1) / ((2 * ℓ + 1)! : ℂ)
  | 1 => -(2 ^ (ℓ + 1) / ((2 * ℓ + 1)! : ℂ)) / ((ℓ : ℂ) + 1)
  | k + 2 =>
      -(2 * coulombEnergyCoeffC w ℓ (k + 1) + w * coulombEnergyCoeffC w ℓ k) /
        (((k : ℂ) + 2) * ((k : ℂ) + 2 * ℓ + 3))

/-- At a real energy the complex coefficients are the real ones. -/
private theorem ofReal_coulombEnergyCoeff (ε : ℝ) (ℓ : ℕ) :
    ∀ k, (coulombEnergyCoeff ε ℓ k : ℂ) = coulombEnergyCoeffC ε ℓ k
  | 0 => by
    rw [coulombEnergyCoeff_zero, coulombEnergyCoeffC]
    push_cast
    rfl
  | 1 => by
    rw [coulombEnergyCoeff_one, coulombEnergyCoeffC]
    push_cast
    rfl
  | k + 2 => by
    rw [coulombEnergyCoeff_add_two, coulombEnergyCoeffC, ← ofReal_coulombEnergyCoeff ε ℓ (k + 1),
      ← ofReal_coulombEnergyCoeff ε ℓ k]
    push_cast
    rfl

/-- Each complex coefficient is a polynomial, hence an entire function, of the energy. -/
private theorem differentiable_coulombEnergyCoeffC (ℓ : ℕ) :
    ∀ k, Differentiable ℂ fun w ↦ coulombEnergyCoeffC w ℓ k
  | 0 => by
    simp only [coulombEnergyCoeffC]
    fun_prop
  | 1 => by
    simp only [coulombEnergyCoeffC]
    fun_prop
  | k + 2 => by
    have h₁ := differentiable_coulombEnergyCoeffC ℓ (k + 1)
    have h₀ := differentiable_coulombEnergyCoeffC ℓ k
    simp only [coulombEnergyCoeffC]
    fun_prop

/-- The bound `|α_k(w)| ≤ α₀ (2 + |w|)^k / k!`, uniform for bounded `w`. -/
private theorem norm_coulombEnergyCoeffC_le (w : ℂ) (ℓ : ℕ) :
    ∀ k, ‖coulombEnergyCoeffC w ℓ k‖ ≤
      2 ^ (ℓ + 1) / ((2 * ℓ + 1)! : ℝ) * (2 + ‖w‖) ^ k / k !
  | 0 => by
    rw [coulombEnergyCoeffC, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_ofNat]
    simp
  | 1 => by
    have hℓ : (1 : ℝ) ≤ ‖(ℓ : ℂ) + 1‖ := by
      rw [← Nat.cast_add_one, Complex.norm_natCast]
      exact_mod_cast Nat.le_add_left 1 ℓ
    rw [coulombEnergyCoeffC, norm_div, norm_neg, norm_div, norm_pow, Complex.norm_natCast,
      Complex.norm_ofNat, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
    calc 2 ^ (ℓ + 1) / ((2 * ℓ + 1)! : ℝ) / ‖(ℓ : ℂ) + 1‖
        ≤ 2 ^ (ℓ + 1) / ((2 * ℓ + 1)! : ℝ) / 1 := by gcongr
      _ ≤ 2 ^ (ℓ + 1) / ((2 * ℓ + 1)! : ℝ) * (2 + ‖w‖) := by
        rw [div_one]
        exact le_mul_of_one_le_right (by positivity) (by linarith [norm_nonneg w])
  | k + 2 => by
    set a : ℝ := 2 ^ (ℓ + 1) / ((2 * ℓ + 1)! : ℝ)
    set c : ℝ := 2 + ‖w‖
    have hw := norm_nonneg w
    have h₁ := norm_coulombEnergyCoeffC_le w ℓ (k + 1)
    have h₀ := norm_coulombEnergyCoeffC_le w ℓ k
    -- `2c + |w| (k + 1) ≤ c² (k + 2ℓ + 3)`, since `c² ≥ 2c` and `c² ≥ |w|`.
    have key : 2 * c + ‖w‖ * (k + 1) ≤ c ^ 2 * (k + 2 * ℓ + 3) := by
      have hk : (0 : ℝ) ≤ k := k.cast_nonneg
      have hl : (0 : ℝ) ≤ ℓ := ℓ.cast_nonneg
      nlinarith [mul_nonneg hw hk, mul_nonneg (mul_nonneg hw hw) hk, mul_nonneg hw hl]
    have hden :
        ‖((k : ℂ) + 2) * ((k : ℂ) + 2 * ℓ + 3)‖ = ((k : ℝ) + 2) * ((k : ℝ) + 2 * ℓ + 3) := by
      rw [show ((k : ℂ) + 2) * ((k : ℂ) + 2 * ℓ + 3) =
        (((k + 2) * (k + 2 * ℓ + 3) : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
      push_cast
      ring
    rw [coulombEnergyCoeffC, norm_div, norm_neg, hden]
    calc ‖2 * coulombEnergyCoeffC w ℓ (k + 1) + w * coulombEnergyCoeffC w ℓ k‖ /
          (((k : ℝ) + 2) * ((k : ℝ) + 2 * ℓ + 3))
        ≤ (2 * (a * c ^ (k + 1) / (k + 1)!) + ‖w‖ * (a * c ^ k / k !)) /
          (((k : ℝ) + 2) * ((k : ℝ) + 2 * ℓ + 3)) := by
          gcongr
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, Complex.norm_ofNat]
          gcongr
      _ = a * c ^ k * (2 * c + ‖w‖ * (k + 1)) / ((k + 2 * ℓ + 3) * (k + 2)!) := by
          rw [Nat.factorial_succ (k + 1), Nat.factorial_succ k]
          push_cast
          field_simp
          ring
      _ ≤ a * c ^ k * (c ^ 2 * (k + 2 * ℓ + 3)) / ((k + 2 * ℓ + 3) * (k + 2)!) := by
          gcongr
      _ = a * c ^ (k + 2) / (k + 2)! := by
          field_simp
          ring

/-- The real Coulomb coefficients satisfy `|α_k| ≤ α₀ (2 + |ε|)^k / k!`, uniformly in `ℓ`. -/
theorem abs_coulombEnergyCoeff_le (ε : ℝ) (ℓ k : ℕ) :
    |coulombEnergyCoeff ε ℓ k| ≤ coulombEnergyCoeff ε ℓ 0 * (2 + |ε|) ^ k / k ! := by
  have h := norm_coulombEnergyCoeffC_le (ε : ℂ) ℓ k
  rw [← ofReal_coulombEnergyCoeff, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_real, Real.norm_eq_abs] at h
  simpa only [coulombEnergyCoeff_zero] using h

/-- The series `∑ α_k(w) z^k` as a function of the pair `(w, z)`, written as `v : Fin 2 → ℂ`,
is analytic on `ℂ²`. -/
private theorem analyticOnNhd_tsum_coulombEnergyCoeffC (ℓ : ℕ) :
    AnalyticOnNhd ℂ (fun v : Fin 2 → ℂ ↦ ∑' k, coulombEnergyCoeffC (v 0) ℓ k * v 1 ^ k) univ := by
  intro v _
  -- Work on the polydisc `‖x‖ < R`, with the bound `u` of the terms there.
  set R := ‖v‖ + 1
  set a : ℝ := 2 ^ (ℓ + 1) / ((2 * ℓ + 1)! : ℝ)
  set u : ℕ → ℝ := fun k ↦ a * ((2 + R) * R) ^ k / (k ! : ℝ)
  have hu : Summable u := by
    simpa only [u, mul_div_assoc] using (Real.summable_pow_div_factorial ((2 + R) * R)).mul_left a
  have hbound (k : ℕ) {w z : ℂ} (hw : ‖w‖ < R) (hz : ‖z‖ < R) :
      ‖coulombEnergyCoeffC w ℓ k * z ^ k‖ ≤ u k := by
    rw [norm_mul, norm_pow]
    calc ‖coulombEnergyCoeffC w ℓ k‖ * ‖z‖ ^ k ≤ a * (2 + ‖w‖) ^ k / k ! * R ^ k := by
          gcongr
          · exact norm_coulombEnergyCoeffC_le w ℓ k
      _ ≤ a * (2 + R) ^ k / k ! * R ^ k := by gcongr
      _ = u k := by
          simp only [u, mul_pow]
          ring
  have hR (x : Fin 2 → ℂ) (hx : x ∈ Metric.ball 0 R) (i : Fin 2) : ‖x i‖ < R :=
    (norm_le_pi_norm x i).trans_lt (mem_ball_zero_iff.1 hx)
  have hdiff := differentiable_coulombEnergyCoeffC ℓ
  refine analyticOnNhd_tsum_of_summable_norm hu (fun k ↦ ?_) Metric.isOpen_ball
    (fun k x hx ↦ hbound k (hR x hx 0) (hR x hx 1)) v (mem_ball_zero_iff.2 (by linarith))
  have hk := hdiff k
  exact Differentiable.differentiableOn (by fun_prop)

/-- **Joint analyticity** (DLMF 33.14(ii)): the regular Coulomb function `f(ε, ℓ; r)` is real
analytic in `(ε, r)` on `ℝ × ℝ`. -/
theorem analyticOnNhd_coulombEnergyF_joint (ℓ : ℕ) :
    AnalyticOnNhd ℝ (fun p : ℝ × ℝ ↦ coulombEnergyF p.1 ℓ p.2) univ := by
  intro p _
  -- `f(ε, ℓ; r) = r^{ℓ+1} Re G(ε, r)` with `G(w, z) = ∑ α_k(w) z^k` analytic on `ℂ²`.
  set ι : ℝ × ℝ → Fin 2 → ℂ := fun q i ↦ ((![q.1, q.2] i : ℝ) : ℂ)
  have hι : AnalyticAt ℝ ι p := AnalyticAt.pi fun i ↦ by
    fin_cases i
    · exact (ofRealCLM.analyticAt _).comp analyticAt_fst
    · exact (ofRealCLM.analyticAt _).comp analyticAt_snd
  have hf : (fun q : ℝ × ℝ ↦ coulombEnergyF q.1 ℓ q.2) = fun q ↦
      q.2 ^ (ℓ + 1) * (∑' k, coulombEnergyCoeffC (ι q 0) ℓ k * ι q 1 ^ k).re := by
    funext q
    simp only [ι, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      coulombEnergyF_def, ← ofReal_coulombEnergyCoeff, ← ofReal_pow, ← ofReal_mul, ← ofReal_tsum,
      ofReal_re]
  rw [hf]
  exact (analyticAt_snd.pow _).mul (reCLM.analyticAt _ |>.comp
    (((analyticOnNhd_tsum_coulombEnergyCoeffC ℓ) (ι p) (mem_univ _)).restrictScalars.comp hι))

open Asymptotics in
/-- **The behaviour at the origin** (DLMF 33.14(ii)): `f(ε, ℓ; r) ∼ (2r)^{ℓ+1}/(2ℓ + 1)!` as
`r → 0`. -/
theorem isEquivalent_coulombEnergyF_nhds_zero (ε : ℝ) (ℓ : ℕ) :
    coulombEnergyF ε ℓ ~[𝓝 0] fun r ↦ (2 * r) ^ (ℓ + 1) / ((2 * ℓ + 1)! : ℝ) := by
  -- `f(ε, ℓ; r) = r^{ℓ+1} g(r)` with `g(r) = ∑ α_k r^k = Re ψ(r)` continuous and `g(0) = α₀ ≠ 0`.
  set g : ℝ → ℝ := fun r ↦ ∑' k : ℕ, coulombEnergyCoeff ε ℓ k * r ^ k
  have hg : g = fun r : ℝ ↦ (coulombEnergyFReduced ε ℓ r).re := funext fun r ↦ by
    simp only [g, coulombEnergyFReduced, ← ofReal_pow, ← ofReal_mul, ← ofReal_tsum, ofReal_re]
  have hg0 : g 0 = coulombEnergyCoeff ε ℓ 0 := by
    simp only [hg, ofReal_zero, coulombEnergyFReduced_zero, ofReal_re]
  have hα₀ : coulombEnergyCoeff ε ℓ 0 ≠ 0 := by
    rw [coulombEnergyCoeff_zero]
    positivity
  have hcont : Continuous g := by
    rw [hg]
    exact continuous_re.comp ((differentiable_coulombEnergyFReduced ε ℓ).continuous.comp
      continuous_ofReal)
  have hlim : g ~[𝓝 0] Function.const ℝ (coulombEnergyCoeff ε ℓ 0) :=
    (isEquivalent_const_iff_tendsto hα₀).2 (hg0 ▸ hcont.tendsto 0)
  have hf : coulombEnergyF ε ℓ = (fun r : ℝ ↦ r ^ (ℓ + 1)) * g :=
    funext fun r ↦ coulombEnergyF_def ε ℓ r
  have hlead : (fun r : ℝ ↦ (2 * r) ^ (ℓ + 1) / ((2 * ℓ + 1)! : ℝ)) =
      (fun r : ℝ ↦ r ^ (ℓ + 1)) * Function.const ℝ (coulombEnergyCoeff ε ℓ 0) := by
    funext r
    rw [Pi.mul_apply, Function.const_apply, coulombEnergyCoeff_zero, mul_pow]
    ring
  rw [hf, hlead]
  exact IsEquivalent.refl.mul hlim

/-- **The Kummer form of `f`** (DLMF 33.14.5): for `ε ≠ 0`, with `κ` of DLMF 33.14.6,
`f(ε, ℓ; r) = (2r)^{ℓ+1} e^{-r/κ} 𝐌(ℓ + 1 - κ, 2ℓ + 2, 2r/κ)`. -/
theorem coulombEnergyF_eq_kummer {ε : ℝ} (hε : ε ≠ 0) (ℓ : ℕ) (r : ℝ) :
    (coulombEnergyF ε ℓ r : ℂ) =
      (2 * (r : ℂ)) ^ (ℓ + 1) * cexp (-(r : ℂ) / coulombKappa ε r) *
        regularizedHGFun {(ℓ : ℂ) + 1 - coulombKappa ε r} {2 * (ℓ : ℂ) + 2}
          (2 * (r : ℂ) / coulombKappa ε r) := by
  rw [ofReal_coulombEnergyF, coulombEnergyFReduced_eq_kummer (ofReal_mul_coulombKappa_sq hε r),
    mul_pow]
  ring

/-- **The Whittaker form of the entire extension**: for a fixed `κ` with `ε κ² = -1`, the entire
function `Φ(z) = z^{ℓ+1} ψ(z)` is `κ^{ℓ+1} M_{κ,ℓ+1/2}(2z/κ)/(2ℓ + 1)!`, with the Whittaker
function `Complex.whittakerM`. -/
theorem pow_mul_coulombEnergyFReduced_eq_whittakerM {ε : ℝ} {κ : ℂ}
    (hεκ : (ε : ℂ) * κ ^ 2 = -1) (ℓ : ℕ) :
    (fun z : ℂ ↦ z ^ (ℓ + 1) * coulombEnergyFReduced ε ℓ z) =
      fun z ↦ κ ^ (ℓ + 1) * whittakerM κ ((ℓ : ℂ) + 1 / 2) (2 * z / κ) / ((2 * ℓ + 1)! : ℂ) := by
  have hκ : κ ≠ 0 := by
    rintro rfl
    simp at hεκ
  have hf : ((2 * ℓ + 1)! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  -- The parameters of `M_{κ,ℓ+1/2}`: `1/2 + μ - κ = ℓ + 1 - κ`, `1 + 2μ = 2ℓ + 2` and the power
  -- `1/2 + μ = ℓ + 1` is a natural number.
  have ha : 1 / 2 + ((ℓ : ℂ) + 1 / 2) - κ = (ℓ : ℂ) + 1 - κ := by ring
  have hb : 1 + 2 * ((ℓ : ℂ) + 1 / 2) = 2 * (ℓ : ℂ) + 2 := by ring
  have hp : 1 / 2 + ((ℓ : ℂ) + 1 / 2) = ((ℓ + 1 : ℕ) : ℂ) := by
    push_cast
    ring
  have hG : Gamma (2 * (ℓ : ℂ) + 2) = ((2 * ℓ + 1)! : ℂ) := by
    rw [show 2 * (ℓ : ℂ) + 2 = ((2 * ℓ + 1 : ℕ) : ℂ) + 1 by push_cast; ring,
      Gamma_nat_eq_factorial]
  funext z
  rw [coulombEnergyFReduced_eq_kummer hεκ, whittakerM_def, ha, hb, hG, hp, cpow_natCast,
    show -(2 * z / κ / 2) = -z / κ by ring, div_pow]
  field_simp
  ring

/-- **The Whittaker form of `f`** (DLMF 33.14.4): for a fixed `κ` with `ε κ² = -1`,
`f(ε, ℓ; r) = κ^{ℓ+1} M_{κ,ℓ+1/2}(2r/κ)/(2ℓ + 1)!`, with the Whittaker function
`Complex.whittakerM`. -/
theorem coulombEnergyF_eq_whittakerM {ε : ℝ} {κ : ℂ} (hεκ : (ε : ℂ) * κ ^ 2 = -1) (ℓ : ℕ)
    (r : ℝ) :
    (coulombEnergyF ε ℓ r : ℂ) =
      κ ^ (ℓ + 1) * whittakerM κ ((ℓ : ℂ) + 1 / 2) (2 * r / κ) / ((2 * ℓ + 1)! : ℂ) := by
  rw [ofReal_coulombEnergyF]
  exact congrFun (pow_mul_coulombEnergyFReduced_eq_whittakerM hεκ ℓ) r

/-- The entire extension `Φ(z) = z^{ℓ+1} ψ(z)` of `f(ε, ℓ; ·)` solves the Coulomb equation
`Φ'' + (ε + 2/z - ℓ(ℓ + 1)/z²) Φ = 0` at every complex `z ≠ 0`. -/
theorem hasDerivAt_deriv_pow_mul_coulombEnergyFReduced (ε : ℝ) (ℓ : ℕ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (deriv fun z ↦ z ^ (ℓ + 1) * coulombEnergyFReduced ε ℓ z)
      (-((ε : ℂ) + 2 / z - (ℓ : ℂ) * (ℓ + 1) / z ^ 2) *
        (z ^ (ℓ + 1) * coulombEnergyFReduced ε ℓ z)) z := by
  have hψ := differentiable_coulombEnergyFReduced ε ℓ
  have hψ' : Differentiable ℂ (deriv (coulombEnergyFReduced ε ℓ)) := fun z ↦
    ((analyticOnNhd_coulombEnergyFReduced ε ℓ).deriv z (mem_univ z)).differentiableAt
  have hode := coulombEnergyFReduced_ode ε ℓ z
  generalize coulombEnergyFReduced ε ℓ = ψ at hψ hψ' hode ⊢
  have hΦ' : deriv (fun z ↦ z ^ (ℓ + 1) * ψ z) =
      fun z ↦ ((ℓ : ℂ) + 1) * (z ^ ℓ * ψ z) + z ^ (ℓ + 1) * deriv ψ z :=
    funext fun z ↦ (((hasDerivAt_pow (ℓ + 1) z).fun_mul (hψ z).hasDerivAt).congr_deriv (by
      simp only [Nat.add_sub_cancel]
      push_cast
      ring)).deriv
  -- `ℓ z^{ℓ-1} z = ℓ z^ℓ`, also for `ℓ = 0`
  have hA : (ℓ : ℂ) * z ^ (ℓ - 1) * z = ℓ * z ^ ℓ := by
    rcases ℓ with _ | ℓ
    · simp
    · simp [pow_succ]
      ring
  rw [hΦ']
  refine ((((hasDerivAt_pow ℓ z).fun_mul (hψ z).hasDerivAt).const_mul _).fun_add
    ((hasDerivAt_pow (ℓ + 1) z).fun_mul (hψ' z).hasDerivAt)).congr_deriv ?_
  simp only [Nat.add_sub_cancel]
  field_simp
  push_cast
  linear_combination z ^ ℓ * z ^ 2 * hode + ((ℓ : ℂ) + 1) * ψ z * z * hA

/-- The derivative of `f(ε, ℓ; ·)` on `ℝ` is the real part of the derivative of the entire
function `Φ(z) = z^{ℓ+1} ψ(z)` on the real line. -/
theorem deriv_coulombEnergyF (ε : ℝ) (ℓ : ℕ) :
    deriv (coulombEnergyF ε ℓ) =
      fun r : ℝ ↦ (deriv (fun z : ℂ ↦ z ^ (ℓ + 1) * coulombEnergyFReduced ε ℓ z) r).re := by
  have hΦd : Differentiable ℂ fun z : ℂ ↦ z ^ (ℓ + 1) * coulombEnergyFReduced ε ℓ z := by
    have := differentiable_coulombEnergyFReduced ε ℓ
    fun_prop
  rw [coulombEnergyF_eq_re]
  exact funext fun x ↦ (hΦd x).hasDerivAt.real_of_complex.deriv

/-- **The Coulomb equation in the variables `(ε, r)`** (DLMF 33.14.1): for `r ≠ 0`,
`f'' + (ε + 2/r - ℓ(ℓ + 1)/r²) f = 0`. -/
theorem coulombEnergyF_equation (ε : ℝ) (ℓ : ℕ) {r : ℝ} (hr : r ≠ 0) :
    deriv (deriv (coulombEnergyF ε ℓ)) r +
        (ε + 2 / r - (ℓ : ℝ) * (ℓ + 1) / r ^ 2) * coulombEnergyF ε ℓ r = 0 := by
  have h := (hasDerivAt_deriv_pow_mul_coulombEnergyFReduced ε ℓ
    (ofReal_ne_zero.mpr hr)).real_of_complex
  rw [deriv_coulombEnergyF, h.deriv, show (ε : ℂ) + 2 / r - (ℓ : ℂ) * (ℓ + 1) / (r : ℂ) ^ 2 =
    ((ε + 2 / r - (ℓ : ℝ) * (ℓ + 1) / r ^ 2 : ℝ) : ℂ) by push_cast; ring, ← ofReal_neg,
    ← ofReal_coulombEnergyF, ← ofReal_mul, ofReal_re]
  ring

/-! ### The product `A(ε, ℓ)` -/

/-- **The Gamma form of `A(ε, ℓ)`** (DLMF 33.14.12): for `ε ≠ 0`, with `κ` of DLMF 33.14.6 at
`r > 0`, `A(ε, ℓ) = Γ(1 + ℓ + κ)/Γ(κ - ℓ) · κ^{-2ℓ-1}`. At the poles of `Γ(κ - ℓ)` both sides
vanish. -/
theorem coulombEnergyA_eq_gamma {ε : ℝ} (hε : ε ≠ 0) (ℓ : ℕ) :
    (coulombEnergyA ε ℓ : ℂ) =
      Gamma (1 + ℓ + coulombKappa ε 1) / Gamma (coulombKappa ε 1 - ℓ) *
        coulombKappa ε 1 ^ (-(2 * (ℓ : ℤ) + 1)) := by
  set κ := coulombKappa ε 1
  have hκ : κ ≠ 0 := coulombKappa_ne_zero hε 1
  have hεκ := ofReal_mul_coulombKappa_sq hε 1
  have hG : Gamma (1 + ℓ + κ) ≠ 0 := Gamma_ne_zero_of_re_pos (by
    have := re_coulombKappa_nonneg ε one_pos
    simp only [add_re, one_re, natCast_re]
    positivity)
  -- `Γ(1 + ℓ + κ)/Γ(κ - ℓ) = (κ - ℓ)_{2ℓ+1} = κ (κ² - 1²) ⋯ (κ² - ℓ²)`
  have hP : Gamma (1 + ℓ + κ) / Gamma (κ - ℓ) =
      κ * ∏ m ∈ range ℓ, (κ ^ 2 - ((m : ℂ) + 1) ^ 2) := by
    rw [div_eq_mul_inv, inv_Gamma_eq_ascPochhammer_eval_mul_inv_Gamma_add_natCast _ (2 * ℓ + 1),
      mul_prod_sq_sub_sq_eq_descPochhammer_eval, descPochhammer_eval_eq_ascPochhammer]
    rw [show κ - ℓ + ((2 * ℓ + 1 : ℕ) : ℂ) = 1 + ℓ + κ by push_cast; ring,
      show κ + ℓ - ((2 * ℓ + 1 : ℕ) : ℂ) + 1 = κ - ℓ by push_cast; ring]
    field_simp
  rw [hP, zpow_neg, show 2 * (ℓ : ℤ) + 1 = ((2 * ℓ + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
    coulombEnergyA, prod_range_succ']
  push_cast
  have hfac : ∀ m ∈ range ℓ, κ ^ 2 - ((m : ℂ) + 1) ^ 2 =
      κ ^ 2 * (1 + (ε : ℂ) * ((m : ℂ) + 1) ^ 2) := fun m _ ↦ by
    linear_combination -((m : ℂ) + 1) ^ 2 * hεκ
  rw [prod_congr rfl hfac, prod_mul_distrib, prod_const, card_range]
  field_simp
  ring

end TauCeti
