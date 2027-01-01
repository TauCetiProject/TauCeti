/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Laguerre.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Algebra.Polynomial.Derivative
import TauCeti.RingTheory.Polynomial.Laguerre.Recurrence
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.Polynomial.Roots
import TauCeti.Analysis.SpecialFunctions.Laguerre.Measure

/-!
# Laguerre-type bound states of the Klein–Gordon equation in a Coulomb field

For a coupling `0 < a ≤ l + 1 / 2`, the reduced radial Klein–Gordon equation is
`u'' = ((l (l + 1) - a²) / r² - 2 a ε / r + (m² - ε²)) u` on `(0, ∞)`.
This file classifies its solutions of the form
`r ^ (1 / 2 + ν) exp (-κ r) P (2 κ r)`, where
`ν = √((l + 1 / 2)² - a²)`, `κ = √(m² - ε²)` and `P` is a nonzero polynomial.

## Main declarations

* `TauCeti.kgCoulombNu`, `TauCeti.kgCoulombEnergy`, `TauCeti.kgCoulombProfile`: the effective
  angular momentum index, the quantized energies and the exponentially decaying profiles.
* `TauCeti.kgCoulombProfile_solves_iff`: such a profile solves the radial equation if and only if
  the energy is quantized and the polynomial is a multiple of a generalized Laguerre polynomial.
* `TauCeti.kgCoulombProfile_laguerre_deriv_deriv_eq`,
  `TauCeti.integrableOn_kgCoulombProfile_laguerre_sq`,
  `TauCeti.exists_kgCoulombProfile_laguerre_ne_zero`: each quantized energy gives a nonzero
  square-integrable solution.
* `TauCeti.kgCoulombEnergy_sub_isBigO_pow_four`: the quantized energies
  have the nonrelativistic Rydberg expansion up to an error of order `a⁴` as `a → 0`.

## References

* W. Greiner, *Relativistic Quantum Mechanics: Wave Equations*, 3rd ed., Springer, 2000,
  Chapter 1.
* *NIST Digital Library of Mathematical Functions*,
  [Table 18.8.1](https://dlmf.nist.gov/18.8.T1).
-/

public section

namespace TauCeti

open Set MeasureTheory Filter Asymptotics Polynomial

/-- The effective angular momentum index `ν = √((l + 1 / 2)² - a²)` of the radial Klein–Gordon
equation with Coulomb coupling `a`. -/
noncomputable def kgCoulombNu (a : ℝ) (l : ℕ) : ℝ := Real.sqrt (((l : ℝ) + 1 / 2) ^ 2 - a ^ 2)

/-- The quantized Klein–Gordon Coulomb energy of mass `m`, coupling `a`, angular momentum `l`
and radial quantum number `n`. -/
noncomputable def kgCoulombEnergy (m a : ℝ) (l n : ℕ) : ℝ :=
  m * ((n : ℝ) + 1 / 2 + kgCoulombNu a l) /
    Real.sqrt (((n : ℝ) + 1 / 2 + kgCoulombNu a l) ^ 2 + a ^ 2)

/-- The profile `r ^ s * exp (-(κ * r)) * P (2 * κ * r)` on the half-line. -/
noncomputable def kgCoulombProfile (s κ : ℝ) (P : ℝ[X]) (r : ℝ) : ℝ :=
  r ^ s * Real.exp (-(κ * r)) * P.eval (2 * κ * r)

theorem kgCoulombNu_def (a : ℝ) (l : ℕ) :
    kgCoulombNu a l = Real.sqrt (((l : ℝ) + 1 / 2) ^ 2 - a ^ 2) := by unfold kgCoulombNu; rfl

theorem kgCoulombEnergy_def (m a : ℝ) (l n : ℕ) :
    kgCoulombEnergy m a l n = m * ((n : ℝ) + 1 / 2 + kgCoulombNu a l) /
        Real.sqrt (((n : ℝ) + 1 / 2 + kgCoulombNu a l) ^ 2 + a ^ 2) := by
  unfold kgCoulombEnergy; rfl

@[simp]
theorem kgCoulombProfile_apply (s κ : ℝ) (P : ℝ[X]) (r : ℝ) :
    kgCoulombProfile s κ P r = r ^ s * Real.exp (-(κ * r)) * P.eval (2 * κ * r) := by
  unfold kgCoulombProfile; rfl

/-- The effective angular momentum index is nonnegative for every coupling. -/
@[simp]
theorem kgCoulombNu_nonneg (a : ℝ) (l : ℕ) : 0 ≤ kgCoulombNu a l :=
  Real.sqrt_nonneg _

/-- The effective angular momentum index is positive below the critical coupling. -/
theorem kgCoulombNu_pos {a : ℝ} {l : ℕ} (ha : |a| < (l : ℝ) + 1 / 2) :
    0 < kgCoulombNu a l := by
  apply Real.sqrt_pos.2
  obtain ⟨hlo, hhi⟩ := abs_lt.1 ha
  have h := mul_pos (sub_pos.2 hhi) (show 0 < (l : ℝ) + 1 / 2 + a by linarith [hlo])
  nlinarith [h]

/-- The square of the effective angular momentum index up to the critical coupling. -/
theorem sq_kgCoulombNu {a : ℝ} {l : ℕ} (ha : a ^ 2 ≤ ((l : ℝ) + 1 / 2) ^ 2) :
    kgCoulombNu a l ^ 2 = ((l : ℝ) + 1 / 2) ^ 2 - a ^ 2 :=
  Real.sq_sqrt (sub_nonneg.2 ha)

/-- The exponent `1 / 2 + ν` gives the centrifugal coefficient of the radial Klein–Gordon
equation up to the critical coupling. -/
theorem one_half_add_kgCoulombNu_mul_self_sub_one {a : ℝ} {l : ℕ}
    (ha : a ^ 2 ≤ ((l : ℝ) + 1 / 2) ^ 2) :
    (1 / 2 + kgCoulombNu a l) * (1 / 2 + kgCoulombNu a l - 1) =
      (l : ℝ) * ((l : ℝ) + 1) - a ^ 2 := by
  linear_combination sq_kgCoulombNu ha

private theorem sq_sub_sq_kgCoulombEnergy (m a : ℝ) (l n : ℕ) :
    m ^ 2 - kgCoulombEnergy m a l n ^ 2 =
      (m * a / Real.sqrt (((n : ℝ) + 1 / 2 + kgCoulombNu a l) ^ 2 + a ^ 2)) ^ 2 := by
  have hN : 0 < (n : ℝ) + 1 / 2 + kgCoulombNu a l := by
    have := kgCoulombNu_nonneg a l
    positivity
  rw [kgCoulombEnergy_def, div_pow, div_pow, Real.sq_sqrt (by positivity)]
  generalize (n : ℝ) + 1 / 2 + kgCoulombNu a l = N at hN ⊢
  field_simp
  ring

/-- For positive mass, every quantized Klein–Gordon Coulomb energy is positive. -/
@[simp]
theorem kgCoulombEnergy_pos {m : ℝ} (hm : 0 < m) (a : ℝ) (l n : ℕ) :
    0 < kgCoulombEnergy m a l n := by
  have := kgCoulombNu_nonneg a l
  rw [kgCoulombEnergy_def]
  positivity

/-- For nonzero mass and coupling, the square of every quantized Klein–Gordon Coulomb energy is
strictly less than the square of the mass. -/
theorem sq_kgCoulombEnergy_lt {m a : ℝ} (hm : m ≠ 0) (ha : a ≠ 0) (l n : ℕ) :
    kgCoulombEnergy m a l n ^ 2 < m ^ 2 := by
  rw [← sub_pos, sq_sub_sq_kgCoulombEnergy]
  have hN : 0 < (n : ℝ) + 1 / 2 + kgCoulombNu a l := by
    have := kgCoulombNu_nonneg a l
    positivity
  apply sq_pos_of_ne_zero
  exact div_ne_zero (mul_ne_zero hm ha) (Real.sqrt_pos.2 (by positivity)).ne'

/-- For positive mass and nonzero coupling, every quantized Klein–Gordon Coulomb energy is
strictly less than the mass. -/
theorem kgCoulombEnergy_lt {m a : ℝ} (hm : 0 < m) (ha : a ≠ 0) (l n : ℕ) :
    kgCoulombEnergy m a l n < m := by
  have hs := sq_kgCoulombEnergy_lt hm.ne' ha l n
  have hp := kgCoulombEnergy_pos hm a l n
  nlinarith [hs, hp, hm]

/-- The quantization relation between the Klein–Gordon Coulomb energy and its decay rate. -/
theorem mul_kgCoulombEnergy_eq {m a : ℝ} (hm : 0 ≤ m) (ha : 0 ≤ a) (l n : ℕ) :
    a * kgCoulombEnergy m a l n = ((n : ℝ) + 1 / 2 + kgCoulombNu a l) *
      Real.sqrt (m ^ 2 - kgCoulombEnergy m a l n ^ 2) := by
  rw [sq_sub_sq_kgCoulombEnergy, Real.sqrt_sq (by positivity), kgCoulombEnergy_def]
  ring

/-- The quantized Klein–Gordon Coulomb energies scale linearly with the mass. -/
theorem kgCoulombEnergy_eq_mul (m a : ℝ) (l n : ℕ) :
    kgCoulombEnergy m a l n = m * kgCoulombEnergy 1 a l n := by
  rw [kgCoulombEnergy_def, kgCoulombEnergy_def]
  ring

/-- The first derivative of a Klein–Gordon profile on the positive half-line. -/
theorem hasDerivAt_kgCoulombProfile (s κ : ℝ) (P : ℝ[X]) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (kgCoulombProfile s κ P)
      (r ^ s * Real.exp (-(κ * r)) *
        ((s / r - κ) * P.eval (2 * κ * r) + 2 * κ * P.derivative.eval (2 * κ * r))) r := by
  have h₁ := Real.hasDerivAt_rpow_const (x := r) (p := s) (Or.inl hr.ne')
  have h₂ : HasDerivAt (fun x : ℝ => Real.exp (-(κ * x)))
      (Real.exp (-(κ * r)) * (-κ)) r := by
    have := (((hasDerivAt_id r).const_mul κ).neg).exp
    simpa using this
  have h₃ : HasDerivAt (fun x : ℝ => P.eval (2 * κ * x))
      (P.derivative.eval (2 * κ * r) * (2 * κ)) r := by
    have hl : HasDerivAt (fun x : ℝ => 2 * κ * x) (2 * κ) r := by
      simpa using (hasDerivAt_id r).const_mul (2 * κ)
    exact (P.hasDerivAt (2 * κ * r)).comp r hl
  have h := (h₁.mul h₂).mul h₃
  have hfun : kgCoulombProfile s κ P =
      fun x : ℝ => x ^ s * Real.exp (-(κ * x)) * P.eval (2 * κ * x) := by
    funext x
    exact kgCoulombProfile_apply s κ P x
  rw [hfun]
  refine h.congr_deriv ?_
  simp only [Pi.mul_apply]; rw [Real.rpow_sub hr, Real.rpow_one]; field_simp; ring

/-- The second derivative of a Klein–Gordon profile on the positive half-line. -/
theorem deriv_deriv_kgCoulombProfile (s κ : ℝ) (P : ℝ[X]) {r : ℝ} (hr : 0 < r) :
    deriv (deriv (kgCoulombProfile s κ P)) r = r ^ s * Real.exp (-(κ * r)) *
        ((s * (s - 1) / r ^ 2 - 2 * s * κ / r + κ ^ 2) * P.eval (2 * κ * r) +
          4 * κ * (s / r - κ) * P.derivative.eval (2 * κ * r) +
          4 * κ ^ 2 * P.derivative.derivative.eval (2 * κ * r)) := by
  let g : ℝ → ℝ := fun x =>
    s * kgCoulombProfile (s - 1) κ P x - κ * kgCoulombProfile s κ P x +
      2 * κ * kgCoulombProfile s κ P.derivative x
  have hev : deriv (kgCoulombProfile s κ P) =ᶠ[nhds r] g := by
    filter_upwards [Ioi_mem_nhds hr] with x hx
    have hx0 : 0 < x := hx
    rw [(hasDerivAt_kgCoulombProfile s κ P hx0).deriv]; simp only [g, kgCoulombProfile_apply]
    rw [Real.rpow_sub hx0, Real.rpow_one]; field_simp
  rw [hev.deriv_eq]
  have d₁ := (hasDerivAt_kgCoulombProfile (s - 1) κ P hr).const_mul s
  have d₂ := (hasDerivAt_kgCoulombProfile s κ P hr).const_mul κ
  have d₃ := (hasDerivAt_kgCoulombProfile s κ P.derivative hr).const_mul (2 * κ)
  have d : HasDerivAt g _ r := (d₁.sub d₂).add d₃
  rw [d.deriv, Real.rpow_sub hr, Real.rpow_one]; field_simp; ring

/-- A Klein–Gordon profile with nonzero decay rate vanishes on the positive half-line if and only
if its polynomial factor is zero. -/
theorem kgCoulombProfile_eq_zero_on_Ioi_iff {s κ : ℝ} (hκ : κ ≠ 0) {P : ℝ[X]} :
    (∀ r : ℝ, 0 < r → kgCoulombProfile s κ P r = 0) ↔ P = 0 := by
  constructor
  · intro h
    apply Polynomial.eq_zero_of_infinite_isRoot
    have hinf : ((fun r : ℝ => 2 * κ * r) '' Ioi 0).Infinite :=
      (Set.Ioi_infinite (0 : ℝ)).image
        (fun _ _ _ _ hxy => mul_left_cancel₀ (mul_ne_zero two_ne_zero hκ) hxy)
    refine hinf.mono ?_
    rintro _ ⟨r, hr, rfl⟩
    have hr0 : 0 < r := hr
    have hz := h r hr0
    rw [kgCoulombProfile_apply] at hz
    exact (mul_eq_zero.mp hz).resolve_left
      (mul_ne_zero (Real.rpow_pos_of_pos hr0 _).ne' (Real.exp_pos _).ne')
  · rintro rfl r _
    simp [kgCoulombProfile_apply]

private theorem kgCoulomb_equation_iff_polynomial {m a ε : ℝ} {l : ℕ}
    (has : a ^ 2 ≤ ((l : ℝ) + 1 / 2) ^ 2) (hε : ε ^ 2 < m ^ 2) (P : ℝ[X]) :
    (∀ r : ℝ, 0 < r → deriv (deriv (kgCoulombProfile (1 / 2 + kgCoulombNu a l)
        (Real.sqrt (m ^ 2 - ε ^ 2)) P)) r =
        (((l : ℝ) * ((l : ℝ) + 1) - a ^ 2) / r ^ 2 - 2 * a * ε / r + (m ^ 2 - ε ^ 2)) *
          kgCoulombProfile (1 / 2 + kgCoulombNu a l) (Real.sqrt (m ^ 2 - ε ^ 2)) P r) ↔
    X * P.derivative.derivative + (C (2 * (1 / 2 + kgCoulombNu a l)) - X) * P.derivative +
      C (a * ε / Real.sqrt (m ^ 2 - ε ^ 2) - (1 / 2 + kgCoulombNu a l)) * P = 0 := by
  generalize hsdef : 1 / 2 + kgCoulombNu a l = s
  generalize hκdef : Real.sqrt (m ^ 2 - ε ^ 2) = κ
  have hκ : 0 < κ := hκdef ▸ Real.sqrt_pos.2 (sub_pos.2 hε)
  have hκsq : κ ^ 2 = m ^ 2 - ε ^ 2 := hκdef ▸ Real.sq_sqrt (sub_nonneg.2 hε.le)
  have hs : s * (s - 1) = (l : ℝ) * ((l : ℝ) + 1) - a ^ 2 :=
    hsdef ▸ one_half_add_kgCoulombNu_mul_self_sub_one has
  generalize hQ : X * P.derivative.derivative + (C (2 * s) - X) * P.derivative +
      C (a * ε / κ - s) * P = Q
  have key : ∀ r : ℝ, 0 < r → deriv (deriv (kgCoulombProfile s κ P)) r -
        (((l : ℝ) * ((l : ℝ) + 1) - a ^ 2) / r ^ 2 - 2 * a * ε / r + (m ^ 2 - ε ^ 2)) *
          kgCoulombProfile s κ P r =
      (r ^ s * Real.exp (-(κ * r))) * (2 * κ / r) * Q.eval (2 * κ * r) := by
    intro r hr
    rw [deriv_deriv_kgCoulombProfile s κ P hr, kgCoulombProfile_apply, ← hs, ← hκsq, ← hQ]
    simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C]; field_simp; ring
  constructor
  · intro h
    apply (kgCoulombProfile_eq_zero_on_Ioi_iff (s := s) (P := Q) hκ.ne').1
    intro r hr
    have k := key r hr
    rw [h r hr, sub_self] at k
    have hf : 2 * κ / r ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero hκ.ne') hr.ne'
    have hmul : (2 * κ / r) * kgCoulombProfile s κ Q r = 0 := by
      rw [kgCoulombProfile_apply]
      linear_combination -k
    exact (mul_eq_zero.mp hmul).resolve_left hf
  · intro hQ0 r hr
    have k := key r hr
    rw [hQ0, eval_zero, mul_zero] at k; exact sub_eq_zero.1 k

private theorem kgCoulomb_laguerre_polynomial {m a : ℝ} {l : ℕ} (hm : 0 < m) (ha : 0 < a)
    (n : ℕ) (c : ℝ) :
    let ε := kgCoulombEnergy m a l n
    let P := C c * laguerre (2 * kgCoulombNu a l) n
    X * P.derivative.derivative + (C (2 * (1 / 2 + kgCoulombNu a l)) - X) * P.derivative +
      C (a * ε / Real.sqrt (m ^ 2 - ε ^ 2) - (1 / 2 + kgCoulombNu a l)) * P = 0 := by
  dsimp only
  have hε := sq_kgCoulombEnergy_lt hm.ne' ha.ne' l n
  have hrel := mul_kgCoulombEnergy_eq hm.le ha.le l n
  have hκ : 0 < Real.sqrt (m ^ 2 - kgCoulombEnergy m a l n ^ 2) := Real.sqrt_pos.2 (sub_pos.2 hε)
  have hc : a * kgCoulombEnergy m a l n / Real.sqrt (m ^ 2 - kgCoulombEnergy m a l n ^ 2) -
      (1 / 2 + kgCoulombNu a l) = n := by
    rw [hrel, mul_div_cancel_right₀ _ hκ.ne']; ring
  have h2 : 2 * (1 / 2 + kgCoulombNu a l) = 2 * kgCoulombNu a l + 1 := by ring
  rw [hc, h2]; simp only [derivative_C_mul]
  linear_combination C c * Polynomial.X_mul_derivative_derivative_laguerre
    (2 * kgCoulombNu a l) n

private theorem kgCoulomb_polynomial_classification {m a ε : ℝ} {l : ℕ} (hm : 0 < m)
    (ha : 0 < a) (hε : ε ^ 2 < m ^ 2) {P : ℝ[X]} (hP : P ≠ 0)
    (hQ : X * P.derivative.derivative + (C (2 * (1 / 2 + kgCoulombNu a l)) - X) * P.derivative +
      C (a * ε / Real.sqrt (m ^ 2 - ε ^ 2) - (1 / 2 + kgCoulombNu a l)) * P = 0) :
    ε = kgCoulombEnergy m a l P.natDegree ∧
      ∃ c : ℝ, P = C c * laguerre (2 * kgCoulombNu a l) P.natDegree := by
  generalize hν : kgCoulombNu a l = ν at hQ
  generalize hκdef : Real.sqrt (m ^ 2 - ε ^ 2) = κ at hQ
  have hκ : 0 < κ := hκdef ▸ Real.sqrt_pos.2 (sub_pos.2 hε)
  have hκsq : κ ^ 2 = m ^ 2 - ε ^ 2 := hκdef ▸ Real.sq_sqrt (sub_nonneg.2 hε.le)
  have hν0 : 0 ≤ ν := hν ▸ Real.sqrt_nonneg _
  let L : ℝ[X] := X * P.derivative.derivative + (C (2 * ν + 1) - X) * P.derivative +
    C (P.natDegree : ℝ) * P
  have hdec : X * P.derivative.derivative + (C (2 * (1 / 2 + ν)) - X) * P.derivative +
      C (a * ε / κ - (1 / 2 + ν)) * P =
      L + C (a * ε / κ - (1 / 2 + ν) - P.natDegree) * P := by
    have h2 : 2 * (1 / 2 + ν) = 2 * ν + 1 := by ring
    simp only [L, h2, map_sub, sub_mul]; ring
  have hdec' : L + C (a * ε / κ - (1 / 2 + ν) - P.natDegree) * P = 0 := hdec ▸ hQ
  have hL : L.coeff P.natDegree = 0 := by
    simp only [L, Polynomial.coeff_X_mul_derivative_derivative_add_of_natDegree_le
      (2 * ν) P.natDegree (le_refl P.natDegree), sub_self, zero_mul]
  have hc := congrArg (fun p : ℝ[X] => p.coeff P.natDegree) hdec'
  simp only [coeff_add, coeff_C_mul, hL, zero_add, coeff_zero] at hc
  have hlead : P.coeff P.natDegree ≠ 0 := leadingCoeff_ne_zero.2 hP
  have hz : a * ε / κ - (1 / 2 + ν) - P.natDegree = 0 := (mul_eq_zero.mp hc).resolve_right hlead
  have hL0 : L = 0 := by
    rw [hz, map_zero, zero_mul, add_zero] at hdec'; exact hdec'
  refine ⟨?_, P.coeff P.natDegree /
    (laguerre (2 * kgCoulombNu a l) P.natDegree).coeff P.natDegree, ?_⟩
  · have hrel : a * ε = ((P.natDegree : ℝ) + 1 / 2 + ν) * κ := by
      have : a * ε / κ = (P.natDegree : ℝ) + 1 / 2 + ν := by linarith
      exact (div_eq_iff hκ.ne').1 this
    obtain ⟨N, hN⟩ : ∃ N : ℝ, N = (P.natDegree : ℝ) + 1 / 2 + ν := ⟨_, rfl⟩
    rw [← hN] at hrel
    have hNpos : 0 < N := by rw [hN]; positivity
    have hεpos : 0 < ε := by
      have : 0 < a * ε := hrel ▸ mul_pos hNpos hκ
      exact pos_of_mul_pos_right this ha.le
    have hD : 0 < Real.sqrt (N ^ 2 + a ^ 2) := Real.sqrt_pos.2 (by positivity)
    rw [kgCoulombEnergy_def, hν, ← hN, eq_div_iff hD.ne']
    apply (pow_left_inj₀ (mul_pos hεpos hD).le (mul_pos hm hNpos).le two_ne_zero).1
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow]
    have hsq : (a * ε) ^ 2 = (N * κ) ^ 2 := by rw [hrel]
    rw [mul_pow, mul_pow, hκsq] at hsq
    linear_combination hsq
  · rw [hν]
    exact Polynomial.eq_C_mul_laguerre_of_ode le_rfl hL0

/-- **Classification of the Laguerre-type Klein–Gordon Coulomb states.** For a coupling
`0 < a ≤ l + 1 / 2` and an energy with `ε² < m²`, an exponentially decaying profile with a nonzero
polynomial factor solves the reduced radial equation if and only if the energy is the quantized
one for the degree of the polynomial and the polynomial is a multiple of the corresponding
generalized Laguerre polynomial. -/
theorem kgCoulombProfile_solves_iff {m a ε : ℝ} {l : ℕ} (hm : 0 < m) (ha : 0 < a)
    (has : a ≤ (l : ℝ) + 1 / 2) (hε : ε ^ 2 < m ^ 2)
    {P : ℝ[X]} (hP : P ≠ 0) :
    (∀ r : ℝ, 0 < r →
      deriv (deriv (kgCoulombProfile (1 / 2 + kgCoulombNu a l) (Real.sqrt (m ^ 2 - ε ^ 2)) P)) r =
        (((l : ℝ) * ((l : ℝ) + 1) - a ^ 2) / r ^ 2 - 2 * a * ε / r + (m ^ 2 - ε ^ 2)) *
          kgCoulombProfile (1 / 2 + kgCoulombNu a l) (Real.sqrt (m ^ 2 - ε ^ 2)) P r) ↔
    (ε = kgCoulombEnergy m a l P.natDegree ∧
      ∃ c : ℝ, P = C c * laguerre (2 * kgCoulombNu a l) P.natDegree) := by
  have hsq : a ^ 2 ≤ ((l : ℝ) + 1 / 2) ^ 2 :=
    pow_le_pow_left₀ ha.le has 2
  rw [kgCoulomb_equation_iff_polynomial hsq hε P]
  constructor
  · exact kgCoulomb_polynomial_classification hm ha hε hP
  · rintro ⟨rfl, c, hc⟩
    have h := kgCoulomb_laguerre_polynomial (l := l) hm ha P.natDegree c
    dsimp only at h; rw [← hc] at h; exact h

/-- The Klein–Gordon profiles with exponent greater than `-1 / 2` and positive decay rate are
square-integrable on the positive half-line. -/
theorem integrableOn_kgCoulombProfile_sq {s κ : ℝ} (hs : -1 / 2 < s) (hκ : 0 < κ)
    (P : ℝ[X]) : IntegrableOn (fun r => kgCoulombProfile s κ P r ^ 2) (Ioi 0) := by
  have hs' : -1 < 2 * s := by linarith [hs]
  have h := (Polynomial.integrable_laguerreMeasure_iff (α := 2 * s)).1
    (Polynomial.integrable_eval_laguerreMeasure hs' (P ^ 2))
  have hb : 0 < 2 * κ := by positivity
  have hc : IntegrableOn (fun r : ℝ =>
      ((2 * κ * r) ^ (2 * s) * Real.exp (-(2 * κ * r))) • (P ^ 2).eval (2 * κ * r))
      (Ioi 0) := by
    apply (integrableOn_Ioi_comp_mul_left_iff
      (fun x : ℝ => (x ^ (2 * s) * Real.exp (-x)) • (P ^ 2).eval x) 0 hb).2
    simpa only [mul_zero] using h
  have hconst : IntegrableOn (fun r : ℝ => (2 * κ) ^ (-(2 * s)) *
      (((2 * κ * r) ^ (2 * s) * Real.exp (-(2 * κ * r))) • (P ^ 2).eval (2 * κ * r)))
      (Ioi 0) := Integrable.const_mul hc _
  refine hconst.congr_fun (fun r hr => ?_) measurableSet_Ioi
  have hr0 : 0 < r := hr
  simp only [smul_eq_mul, eval_pow, kgCoulombProfile_apply]
  rw [Real.mul_rpow hb.le hr0.le]
  have hcancel : (2 * κ) ^ (-(2 * s)) * (2 * κ) ^ (2 * s) = 1 := by
    rw [← Real.rpow_add hb, neg_add_cancel, Real.rpow_zero]
  have hsq : (r ^ s) ^ 2 = r ^ (2 * s) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]; congr 1; ring
  have hexp : Real.exp (-(κ * r)) ^ 2 = Real.exp (-(2 * κ * r)) := by
    rw [← Real.exp_natCast_mul]; congr 1; ring
  rw [mul_pow, mul_pow, hsq, hexp]
  calc
    (2 * κ) ^ (-(2 * s)) * ((2 * κ) ^ (2 * s) * r ^ (2 * s) *
        Real.exp (-(2 * κ * r)) * P.eval (2 * κ * r) ^ 2)
      = ((2 * κ) ^ (-(2 * s)) * (2 * κ) ^ (2 * s)) *
        (r ^ (2 * s) * Real.exp (-(2 * κ * r)) * P.eval (2 * κ * r) ^ 2) := by ring
    _ = _ := by rw [hcancel, one_mul]

/-- **Solution property of the Klein–Gordon Coulomb bound states.** For a coupling
`0 < a ≤ l + 1 / 2` and every radial quantum number, the generalized Laguerre profile at the
quantized energy solves the reduced radial Klein–Gordon equation. -/
theorem kgCoulombProfile_laguerre_deriv_deriv_eq {m a : ℝ} {l : ℕ} (hm : 0 < m) (ha : 0 < a)
    (has : a ≤ (l : ℝ) + 1 / 2) (n : ℕ) {r : ℝ} (hr : 0 < r) :
    deriv (deriv (kgCoulombProfile (1 / 2 + kgCoulombNu a l)
        (Real.sqrt (m ^ 2 - kgCoulombEnergy m a l n ^ 2))
        (laguerre (2 * kgCoulombNu a l) n))) r =
      (((l : ℝ) * ((l : ℝ) + 1) - a ^ 2) / r ^ 2 - 2 * a * kgCoulombEnergy m a l n / r +
        (m ^ 2 - kgCoulombEnergy m a l n ^ 2)) *
      kgCoulombProfile (1 / 2 + kgCoulombNu a l)
        (Real.sqrt (m ^ 2 - kgCoulombEnergy m a l n ^ 2))
        (laguerre (2 * kgCoulombNu a l) n) r := by
  have hε := sq_kgCoulombEnergy_lt hm.ne' ha.ne' l n
  have hne := Polynomial.laguerre_ne_zero (2 * kgCoulombNu a l) n
  refine (kgCoulombProfile_solves_iff hm ha has hε hne).2 ?_ r hr
  rw [Polynomial.natDegree_laguerre]
  exact ⟨rfl, 1, by simp⟩

/-- For nonzero mass and coupling, the generalized Laguerre profile at each quantized energy is
square-integrable on the positive half-line. -/
theorem integrableOn_kgCoulombProfile_laguerre_sq {m a : ℝ} (hm : m ≠ 0) (ha : a ≠ 0)
    (l n : ℕ) :
    IntegrableOn (fun r => kgCoulombProfile (1 / 2 + kgCoulombNu a l)
      (Real.sqrt (m ^ 2 - kgCoulombEnergy m a l n ^ 2))
      (laguerre (2 * kgCoulombNu a l) n) r ^ 2) (Ioi 0) := by
  have hν := kgCoulombNu_nonneg a l
  exact integrableOn_kgCoulombProfile_sq (by linarith [hν])
    (Real.sqrt_pos.2 (sub_pos.2 (sq_kgCoulombEnergy_lt hm ha l n))) _

/-- For every mass and coupling, the generalized Laguerre profile at each quantized energy is
nonzero somewhere on the positive half-line. -/
theorem exists_kgCoulombProfile_laguerre_ne_zero (m a : ℝ) (l n : ℕ) :
    ∃ r : ℝ, 0 < r ∧
      kgCoulombProfile (1 / 2 + kgCoulombNu a l)
        (Real.sqrt (m ^ 2 - kgCoulombEnergy m a l n ^ 2))
        (laguerre (2 * kgCoulombNu a l) n) r ≠ 0 := by
  generalize Real.sqrt (m ^ 2 - kgCoulombEnergy m a l n ^ 2) = κ
  by_cases hκ : κ = 0
  · subst hκ
    refine ⟨1, one_pos, ?_⟩
    simp only [kgCoulombProfile_apply, Real.one_rpow, zero_mul, neg_zero, Real.exp_zero,
      mul_zero, one_mul, Polynomial.eval_zero_laguerre]
    have hα : 0 < 2 * kgCoulombNu a l + 1 := by
      have := kgCoulombNu_nonneg a l
      linarith
    have hpoch : ∀ k : ℕ, 0 < (ascPochhammer ℝ k).eval (2 * kgCoulombNu a l + 1) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [ascPochhammer_succ_eval]
        exact mul_pos ih (by positivity)
    refine smul_ne_zero ?_ ?_
    · positivity
    · rw [← Polynomial.eval_eq_smeval]
      exact (hpoch n).ne'
  · by_contra h
    push Not at h
    exact Polynomial.laguerre_ne_zero (2 * kgCoulombNu a l) n
      ((kgCoulombProfile_eq_zero_on_Ioi_iff hκ).1 h)

private theorem kgCoulomb_local_bounds (l n : ℕ) {a : ℝ} (ha : |a| ≤ 1 / 4) :
    let N := (n : ℝ) + 1 / 2 + kgCoulombNu a l
    let N₀ := (n : ℝ) + (l : ℝ) + 1
    3 / 4 ≤ N ∧ 0 ≤ N₀ - N ∧ N₀ - N ≤ 2 * a ^ 2 := by
  dsimp only
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have habs := abs_le.1 ha
  have ha2 : a ^ 2 ≤ 1 / 16 := by
    have h := mul_nonneg (sub_nonneg.2 habs.2)
      (show 0 ≤ 1 / 4 + a by linarith [habs.1])
    nlinarith [h]
  have hν0 : 0 ≤ kgCoulombNu a l := kgCoulombNu_nonneg a l
  have hL : 1 / 4 ≤ ((l : ℝ) + 1 / 2) ^ 2 := by nlinarith [hl, sq_nonneg (l : ℝ)]
  have hsq : kgCoulombNu a l ^ 2 = ((l : ℝ) + 1 / 2) ^ 2 - a ^ 2 :=
    sq_kgCoulombNu (by linarith [hL, ha2])
  have hlower : ((l : ℝ) + 1 / 2) / 2 ≤ kgCoulombNu a l := by
    rw [kgCoulombNu_def]
    apply Real.le_sqrt_of_sq_le
    nlinarith [hL, ha2]
  have hupper : kgCoulombNu a l ≤ (l : ℝ) + 1 / 2 := by
    nlinarith [hsq, hν0, hl, sq_nonneg a]
  have hdiff : (((l : ℝ) + 1 / 2) - kgCoulombNu a l) *
      (((l : ℝ) + 1 / 2) + kgCoulombNu a l) = a ^ 2 := by
    linear_combination -hsq
  refine ⟨by linarith [hn, hlower, hl], by linarith [hupper], ?_⟩
  have hden : 1 / 2 ≤ ((l : ℝ) + 1 / 2) + kgCoulombNu a l := by linarith [hl, hν0]
  have hmul := mul_le_mul_of_nonneg_left hden (sub_nonneg.2 hupper)
  nlinarith [hdiff, hmul]

private theorem kgCoulomb_energy_remainder (l n : ℕ) {a : ℝ} (ha : |a| ≤ 1 / 4) :
    let x := a ^ 2 / ((n : ℝ) + 1 / 2 + kgCoulombNu a l) ^ 2
    0 ≤ kgCoulombEnergy 1 a l n - 1 + x / 2 ∧ kgCoulombEnergy 1 a l n - 1 + x / 2 ≤ 4 * a ^ 4 := by
  dsimp only
  generalize hNdef : (n : ℝ) + 1 / 2 + kgCoulombNu a l = N
  have hN : 3 / 4 ≤ N := hNdef ▸ (kgCoulomb_local_bounds l n ha).1
  have hNpos : 0 < N := by linarith
  have ha2 : a ^ 2 ≤ 1 / 16 := by
    obtain ⟨halo, hahi⟩ := abs_le.1 ha
    have h := mul_nonneg (sub_nonneg.2 hahi) (show 0 ≤ 1 / 4 + a by linarith [halo])
    nlinarith [h]
  generalize hx : a ^ 2 / N ^ 2 = x
  have hx0 : 0 ≤ x := hx ▸ (by positivity)
  have hxle : x ≤ 2 * a ^ 2 := by
    rw [← hx, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg a) (show 0 ≤ 2 * N ^ 2 - 1 by nlinarith [hN])]
  have hx1 : x ≤ 1 := by linarith [hxle, ha2]
  have hxs : x ^ 2 ≤ 4 * a ^ 4 := by
    calc x ^ 2 ≤ (2 * a ^ 2) ^ 2 := pow_le_pow_left₀ hx0 hxle 2
      _ = 4 * a ^ 4 := by ring
  generalize hy : Real.sqrt (1 + x) = y
  have hy0 : 0 ≤ y := hy ▸ Real.sqrt_nonneg _
  have hysq : y ^ 2 = 1 + x := hy ▸ Real.sq_sqrt (by linarith)
  have hy1 : 1 ≤ y := by nlinarith [hysq, hx0, hy0]
  have hy2 : y ≤ 2 := by nlinarith [hysq, hx1, hy0]
  have hscalar : 0 ≤ 1 / y - 1 + x / 2 ∧ 1 / y - 1 + x / 2 ≤ x ^ 2 := by
    have hid : (1 / y - 1 + x / 2) * (2 * y) = (y - 1) ^ 2 * (y + 2) := by
      field_simp; rw [← show y ^ 2 - 1 = x by linarith [hysq]]
      ring
    have hlow : 0 ≤ (y - 1) ^ 2 * (y + 2) := by positivity
    have hyd : y - 1 ≤ x / 2 := by nlinarith
    have hup : (y - 1) ^ 2 * (y + 2) ≤ (x / 2) ^ 2 * 4 := by
      have h1 : (y - 1) ^ 2 ≤ (x / 2) ^ 2 := pow_le_pow_left₀ (sub_nonneg.2 hy1) hyd 2
      exact mul_le_mul h1 (by linarith [hy2]) (by linarith [hy0]) (by positivity)
    constructor
    · exact nonneg_of_mul_nonneg_left (hid.symm ▸ hlow) (show 0 < 2 * y by linarith [hy1])
    · apply le_of_mul_le_mul_right (a := 2 * y) ?_ (show 0 < 2 * y by linarith [hy1])
      rw [hid]
      calc
        (y - 1) ^ 2 * (y + 2) ≤ (x / 2) ^ 2 * 4 := hup
        _ = x ^ 2 := by ring
        _ ≤ x ^ 2 * (2 * y) := by
          nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 2 * y - 1 by linarith [hy1])]
  have henergy : kgCoulombEnergy 1 a l n = 1 / y := by
    have hD : Real.sqrt (N ^ 2 + a ^ 2) = N * y := by
      rw [← hy, ← hx]
      have : N ^ 2 + a ^ 2 = N ^ 2 * (1 + a ^ 2 / N ^ 2) := by field_simp
      rw [this, Real.sqrt_mul (sq_nonneg N), Real.sqrt_sq hNpos.le]
    rw [kgCoulombEnergy_def, hNdef, hD, one_mul]; field_simp
  rw [henergy]; exact ⟨hscalar.1, hscalar.2.trans hxs⟩

private theorem kgCoulomb_rydberg_bound (l n : ℕ) {a : ℝ} (ha : |a| ≤ 1 / 4) :
    |kgCoulombEnergy 1 a l n - (1 - a ^ 2 / (2 * ((n : ℝ) + (l : ℝ) + 1) ^ 2))| ≤
      8 * a ^ 4 := by
  have hscalar := kgCoulomb_energy_remainder l n ha
  dsimp only at hscalar
  obtain ⟨hN, hΔ0, hΔ⟩ := kgCoulomb_local_bounds l n ha
  generalize hNdef : (n : ℝ) + 1 / 2 + kgCoulombNu a l = N at hN hΔ0 hΔ
  generalize hN₀def : (n : ℝ) + (l : ℝ) + 1 = N₀ at hΔ0 hΔ ⊢
  have hNpos : 0 < N := by linarith
  have hN₀ : 1 ≤ N₀ := by
    rw [← hN₀def]; linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) l]
  have hN₀pos : 0 < N₀ := by linarith
  have hNsq : 1 / 2 ≤ N ^ 2 := by nlinarith
  rw [hNdef] at hscalar
  generalize hx : a ^ 2 / N ^ 2 = x
  rw [hx] at hscalar
  generalize hz : x - a ^ 2 / N₀ ^ 2 = z
  have hzeq : z * (N ^ 2 * N₀ ^ 2) = a ^ 2 * ((N₀ - N) * (N₀ + N)) := by
    rw [← hz, ← hx]; field_simp; ring
  have hden : 0 < N ^ 2 * N₀ ^ 2 := by positivity
  have hz0 : 0 ≤ z := by
    have : 0 ≤ z * (N ^ 2 * N₀ ^ 2) := by
      rw [hzeq]
      positivity
    exact nonneg_of_mul_nonneg_left this hden
  have hzle : z ≤ 8 * a ^ 4 := by
    apply le_of_mul_le_mul_right (a := N ^ 2 * N₀ ^ 2) ?_ hden
    rw [hzeq]
    have h1 : (N₀ - N) * (N₀ + N) ≤ (2 * a ^ 2) * (2 * N₀) :=
      mul_le_mul hΔ (by linarith) (by linarith) (by positivity)
    have h2 : a ^ 2 * ((N₀ - N) * (N₀ + N)) ≤ a ^ 2 * ((2 * a ^ 2) * (2 * N₀)) :=
      mul_le_mul_of_nonneg_left h1 (sq_nonneg a)
    have h3 : N₀ ≤ 2 * (N ^ 2 * N₀ ^ 2) := by
      nlinarith [mul_le_mul hNsq (show N₀ ≤ N₀ ^ 2 by nlinarith) hN₀pos.le (by positivity)]
    have h4 : a ^ 4 * N₀ ≤ a ^ 4 * (2 * (N ^ 2 * N₀ ^ 2)) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    nlinarith
  rw [abs_le]
  have hxhalf : x / 2 - a ^ 2 / (2 * N₀ ^ 2) = z / 2 := by rw [← hz]; ring
  constructor <;> linarith [hscalar.1, hscalar.2]

/-- **The nonrelativistic Rydberg expansion** of the Klein–Gordon Coulomb energies: as the
coupling tends to zero, the first correction is the hydrogenic term and the remainder is of
order four. -/
theorem kgCoulombEnergy_sub_isBigO_pow_four (m : ℝ) (l n : ℕ) :
    (fun a : ℝ => kgCoulombEnergy m a l n - (m - m * a ^ 2 / (2 * ((n : ℝ) + (l : ℝ) + 1) ^ 2)))
      =O[nhds 0] (fun a : ℝ => a ^ 4) := by
  refine IsBigO.of_bound (|m| * 8) ?_
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)] with a ha
  have ha' : |a| ≤ 1 / 4 := by simpa [Real.dist_eq] using ha
  have hb := kgCoulomb_rydberg_bound l n ha'
  have hfactor : kgCoulombEnergy m a l n - (m - m * a ^ 2 / (2 * ((n : ℝ) + (l : ℝ) + 1) ^ 2)) =
      m * (kgCoulombEnergy 1 a l n - (1 - a ^ 2 / (2 * ((n : ℝ) + (l : ℝ) + 1) ^ 2))) := by
    rw [kgCoulombEnergy_eq_mul m a l n]; ring
  rw [hfactor, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity :
    (0 : ℝ) ≤ a ^ 4)]
  calc
    |m| * |kgCoulombEnergy 1 a l n -
        (1 - a ^ 2 / (2 * ((n : ℝ) + (l : ℝ) + 1) ^ 2))| ≤ |m| * (8 * a ^ 4) :=
      mul_le_mul_of_nonneg_left hb (abs_nonneg m)
    _ = |m| * 8 * a ^ 4 := by ring

end TauCeti

