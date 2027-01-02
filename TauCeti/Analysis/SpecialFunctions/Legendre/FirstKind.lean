/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.ShiftedLegendre
public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Basic
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.ChebyshevLegendre
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Transformations
import TauCeti.Analysis.SpecialFunctions.Legendre.Branch
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.Legendre.Equation
import TauCeti.Analysis.SpecialFunctions.Legendre.GeneralizedEquation
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss
import TauCeti.RingTheory.Polynomial.ShiftedLegendre.Rodrigues

/-!
# The Legendre functions of the first kind

For complex degree `ν` and order `μ`, the Ferrers function of the first kind and the associated
Legendre function of the first kind are (DLMF 14.3.1, 14.3.6)

`ferrersP ν μ z = ((1 + z) / (1 - z))^{μ/2} 𝐅(ν + 1, -ν; 1 - μ; (1 - z) / 2)`,
`associatedLegendreP ν μ z = ((z + 1) / (z - 1))^{μ/2} 𝐅(ν + 1, -ν; 1 - μ; (1 - z) / 2)`,

where `𝐅 = Complex.regularizedGaussHypergeometric` is the principal branch of Olver's regularized
Gauss hypergeometric function and the powers are principal. They are the principal solutions of
the associated Legendre equation `(1 - z²) w'' - 2 z w' + (ν (ν + 1) - μ² / (1 - z²)) w = 0`. The
Ferrers function is holomorphic on the doubly cut plane
`D = {z | 1 - z ∈ slitPlane ∧ 1 + z ∈ slitPlane} = ℂ \ ((-∞, -1] ∪ [1, ∞))`, and is real on
`(-1, 1)` for real `ν`, `μ`; the associated Legendre function is holomorphic on the cut plane
`U = {z | z - 1 ∈ slitPlane} = ℂ \ (-∞, 1]`, and is real on `(1, ∞)` for real `ν`, `μ`. Off these
domains the values are junk with no classical meaning, although some identities here (the degree
symmetry, holomorphy in the degree, the polynomial cases) are stated on larger sets. Using the
regularized `𝐅` makes the definitions meaningful for every order, including `μ = 1, 2, …`, where
`Γ(1 - μ)` has a pole.

This file defines both functions and proves the properties that follow directly from the
definitions and from the principal branch of `𝐅`: joint holomorphy in the degree, the order and
the variable; holomorphy in the degree and in the order separately; conjugation; the degree
symmetry `ν ↦ -ν - 1`; agreement with the Legendre polynomials at integer degree and order
zero; and the associated Legendre equation, on the whole of `D`, respectively `U`.
Euler's transformation (DLMF 15.8.1) also gives hypergeometric forms at order `-μ` for every
complex `μ`.

## Main definitions

* `Complex.ferrersP ν μ z`: the Ferrers function of the first kind, DLMF's upright `P^μ_ν(z)`.
* `Complex.associatedLegendreP ν μ z`: the associated Legendre function of the first kind
  `P^μ_ν(z)`.

## Main results

* `Complex.analyticAt_ferrersP`, `Complex.analyticAt_associatedLegendreP`: joint holomorphy in
  `(ν, μ, z)` for `z` in `D`, respectively `U`; `Complex.analyticOnNhd_ferrersP`,
  `Complex.analyticOnNhd_associatedLegendreP`: holomorphy in the variable.
* `Complex.differentiable_ferrersP_degree`, `Complex.differentiable_ferrersP_order` and their
  `associatedLegendreP` versions: entire in the degree, and entire in the order for `z ≠ 1`.
* `Complex.ferrersP_eq_mul_regularizedGaussHypergeometric`: for `1 - z ∈ slitPlane`,
  `ferrersP ν μ = 2^μ w` with `w` the solution `Complex.generalizedLegendre_solution` at equal
  orders `μ₁ = μ₂ = μ` (DLMF 14.29.1, 15.8.1).
* `Complex.associatedLegendreP_cosh`: at `cosh t` the hypergeometric argument of `P^μ_ν` is
  `-sinh²(t / 2)`.
* `Complex.ferrersP_conj`, `Complex.associatedLegendreP_conj`:
  `f (conj ν) (conj μ) (conj z) = conj (f ν μ z)` (DLMF §14.2(ii), §14.21(i));
  `Complex.ferrersP_ofReal_im`, `Complex.associatedLegendreP_ofReal_im`: for real `ν`, `μ` the
  functions are real at real `x < 1`, respectively `x > 1`.
* `Complex.ferrersP_neg_sub_one`, `Complex.associatedLegendreP_neg_sub_one`: the degree symmetry
  `ferrersP (-ν - 1) μ = ferrersP ν μ` and
  `associatedLegendreP (-ν - 1) μ = associatedLegendreP ν μ` (DLMF 14.9.5, 14.9.11).
* `Complex.ferrersP_nat_eq_shiftedLegendre`, `Complex.associatedLegendreP_nat_eq_shiftedLegendre`:
  at degree `n : ℕ`
  and order `0` both are the Legendre polynomial `Pₙ(z)`, Mathlib's `Polynomial.shiftedLegendre n`
  evaluated at `(1 - z) / 2` (DLMF 14.7.1).
* `Complex.ferrersP_legendreEquation`, `Complex.associatedLegendreP_legendreEquation`: both solve
  the associated Legendre equation, on `D`, respectively `U` (DLMF 14.2.2, 14.21.1).
* `Complex.ferrersP_neg_order_eq_mul_regularizedGaussHypergeometric`: for `1 - z ∈ slitPlane`,
  `ferrersP ν (-μ) z = 2^{-μ} (1 - z²)^{μ/2} F`, where
  `F = 𝐅(ν + μ + 1, μ - ν; μ + 1; (1 - z)/2)`.
* `Complex.associatedLegendreP_neg_order_eq_mul_regularizedGaussHypergeometric`:
  for `z - 1 ∈ slitPlane`,
  `P^{-μ}_ν(z) = 2^{-μ} (z - 1)^{μ/2} (z + 1)^{μ/2} F` with the same `F`.

## Implementation notes

The degree, then the order, then the argument are the arguments, as in DLMF's `P^μ_ν(z)`. The
normalization is Olver's and DLMF's: for `m : ℕ`, `ferrersP ν m` carries the factor `(-1)^m` of
DLMF 14.6.1, `ferrersP ν m x = (-1)^m (1 - x²)^{m/2} d^m/dx^m ferrersP ν 0 x`. The two names
keep DLMF's distinction between the Ferrers function on the doubly cut plane and the associated
Legendre function on the cut plane.

The equation is proved where `‖1 - z‖ < 2`, where `𝐅` is the sum of its series: with the variable
`t = (1 - z) / 2` and the prefactor removed it is Gauss's hypergeometric equation, as in
`AnalyticAt.generalizedLegendreEquation_mul_comp_of_hypergeometricEquation` with orders `μ` and
`-μ`, and the logarithmic derivatives of the prefactors are
`Complex.hasDerivAt_one_add_div_one_sub_cpow` and `Complex.hasDerivAt_add_one_div_sub_one_cpow`.
It is then carried to all of `D`, respectively `U`, by the identity theorem
(`AnalyticOnNhd.legendreEquation_of_preconnected_of_eventually`).

## References

* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, 1974, Ch. 5, (12.02),
  §12.2, (12.04)–(12.10), and §15.1, (15.03).
* N. N. Lebedev, *Special Functions and Their Applications*, (7.12.4)–(7.12.5) and (7.12.21).
* NIST *Digital Library of Mathematical Functions*, 14.2.2, 14.3.1, 14.3.6, 14.6.1, 14.7.1,
  14.9.5, 14.9.11, 14.21.1, §14.2(ii) and §14.21(i), <https://dlmf.nist.gov/14.3>.
-/

public section

open Set Polynomial Filter
open scoped ComplexConjugate Topology

namespace Complex

/-! ### Definitions -/

/-- The **Ferrers function of the first kind** (DLMF's upright `P^μ_ν(z)`) of degree `ν` and
order `μ` (DLMF 14.3.1): `((1 + z) / (1 - z))^{μ/2} 𝐅(ν + 1, -ν; 1 - μ; (1 - z) / 2)`, with the
principal power and the principal branch `𝐅` of the regularized Gauss hypergeometric function. It
is holomorphic on the doubly cut plane `ℂ \ ((-∞, -1] ∪ [1, ∞))`; its values off that set are
junk. -/
noncomputable def ferrersP (ν μ z : ℂ) : ℂ :=
  ((1 + z) / (1 - z)) ^ (μ / 2) * regularizedGaussHypergeometric (ν + 1) (-ν) (1 - μ) ((1 - z) / 2)

theorem ferrersP_def (ν μ z : ℂ) :
    ferrersP ν μ z = ((1 + z) / (1 - z)) ^ (μ / 2) *
      regularizedGaussHypergeometric (ν + 1) (-ν) (1 - μ) ((1 - z) / 2) := (rfl)

/-- **The solution at equal orders is a Ferrers function** (DLMF 14.29.1, 14.3.1, 15.8.1). For
`1 − z ∈ slitPlane`,
`ferrersP ν μ z = 2^μ (1 − z)^{−μ/2} (1 + z)^{−μ/2} 𝐅(ν + 1 − μ, −ν − μ; 1 − μ; (1 − z)/2)`, so the
solution of `generalizedLegendre_solution` with `μ₁ = μ₂ = μ` is `2^{−μ} ferrersP ν μ`; here
`𝐅 = regularizedGaussHypergeometric`. On the cut `(−∞, −1]` both sides are `0`, the value of `𝐅`
off its cut plane. -/
theorem ferrersP_eq_mul_regularizedGaussHypergeometric (ν μ : ℂ) {z : ℂ}
    (hz₁ : 1 - z ∈ slitPlane) :
    ferrersP ν μ z = 2 ^ μ * ((1 - z) ^ (-μ / 2) * (1 + z) ^ (-μ / 2) *
      regularizedGaussHypergeometric (ν + 1 - μ) (-ν - μ) (1 - μ) ((1 - z) / 2)) := by
  by_cases hz₂ : 1 + z ∈ slitPlane
  swap
  · have ht : 1 - (1 - z) / 2 ∉ slitPlane := one_sub_one_sub_div_two_mem_slitPlane_iff.not.2 hz₂
    simp only [ferrersP_def, regularizedGaussHypergeometric_of_one_sub_notMem_slitPlane ht,
      mul_zero]
  -- Euler's transformation turns `𝐅(ν + 1 − μ, −ν − μ; 1 − μ; t)` into
  -- `(1 − t)^μ 𝐅(−ν, ν + 1; 1 − μ; t)`, with `1 − t = (1 + z)/2`.
  have he := regularizedGaussHypergeometric_euler (ν + 1 - μ) (-ν - μ) (1 - μ) ((1 - z) / 2)
  rw [show 1 - μ - (ν + 1 - μ) - (-ν - μ) = μ by ring, show 1 - μ - (ν + 1 - μ) = -ν by ring,
    show 1 - μ - (-ν - μ) = ν + 1 by ring, show 1 - (1 - z) / 2 = (1 + z) / 2 by ring,
    regularizedGaussHypergeometric_comm (-ν)] at he
  have hpow := cpow_neg_mul_div_ofReal_cpow_add (μ / 2) (μ / 2) (1 + z)
    (r := 2) (by norm_num) (Or.inl (slitPlane_ne_zero hz₂))
  rw [add_halves, ofReal_ofNat] at hpow
  rw [ferrersP_def, one_add_div_one_sub_cpow hz₁ hz₂, he, neg_div,
    ← div_mul_cancel₀ ((1 + z) ^ (μ / 2)) (cpow_ne_zero_iff.mpr (Or.inl two_ne_zero)),
    ← hpow]
  ring

/-- The **associated Legendre function of the first kind** `P^μ_ν(z)` of degree `ν` and order `μ`
(DLMF 14.3.6): `((z + 1) / (z - 1))^{μ/2} 𝐅(ν + 1, -ν; 1 - μ; (1 - z) / 2)`, with the principal
power and the principal branch `𝐅` of the regularized Gauss hypergeometric function. It is
holomorphic on the cut plane `ℂ \ (-∞, 1]`; its values off that set are junk. -/
noncomputable def associatedLegendreP (ν μ z : ℂ) : ℂ :=
  ((z + 1) / (z - 1)) ^ (μ / 2) * regularizedGaussHypergeometric (ν + 1) (-ν) (1 - μ) ((1 - z) / 2)

theorem associatedLegendreP_def (ν μ z : ℂ) :
    associatedLegendreP ν μ z = ((z + 1) / (z - 1)) ^ (μ / 2) *
      regularizedGaussHypergeometric (ν + 1) (-ν) (1 - μ) ((1 - z) / 2) := (rfl)

/-- At order `0` the Ferrers function and the associated Legendre function of the first kind are
the same function `𝐅(ν + 1, -ν; 1; (1 - z) / 2)`, at every `z`. -/
theorem associatedLegendreP_zero_eq_ferrersP (ν z : ℂ) :
    associatedLegendreP ν 0 z = ferrersP ν 0 z := by
  simp [associatedLegendreP_def, ferrersP_def]

/-- The associated Legendre function of the first kind at `cosh t`, with its hypergeometric
argument `(1 - cosh t) / 2` written as `-sinh²(t / 2)`:
`P^μ_ν(cosh t) = ((cosh t + 1) / (cosh t - 1))^{μ/2} 𝐅(ν + 1, -ν; 1 - μ; -sinh²(t / 2))`,
for every real `t`. -/
theorem associatedLegendreP_cosh (ν μ : ℂ) (t : ℝ) :
    associatedLegendreP ν μ (Real.cosh t) =
      (((Real.cosh t : ℂ) + 1) / ((Real.cosh t : ℂ) - 1)) ^ (μ / 2) *
        regularizedGaussHypergeometric (ν + 1) (-ν) (1 - μ) (-(Real.sinh (t / 2) : ℂ) ^ 2) := by
  rw [associatedLegendreP_def]
  congr 2
  rw [Real.cosh_eq_one_add_two_mul_sinh_half_sq]
  simp only [ofReal_add, ofReal_mul, ofReal_pow, ofReal_one, ofReal_ofNat]
  ring

/-! ### Holomorphy -/

attribute [local fun_prop] analyticAt_fst analyticAt_snd

/-- The hypergeometric factor `(ν, μ, z) ↦ 𝐅(ν + 1, -ν; 1 - μ; (1 - z) / 2)` shared by both
functions is jointly holomorphic wherever `1 + z ∈ slitPlane`. -/
private theorem analyticAt_regularizedGaussHypergeometric_legendre {ν μ z : ℂ}
    (hz : 1 + z ∈ slitPlane) :
    AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => regularizedGaussHypergeometric (p.1 + 1) (-p.1)
      (1 - p.2.1) ((1 - p.2.2) / 2)) (ν, μ, z) := by
  have hf : AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => (p.1 + 1, -p.1, 1 - p.2.1, (1 - p.2.2) / 2))
      (ν, μ, z) := by
    fun_prop
  exact (analyticAt_regularizedGaussHypergeometric (x := (ν + 1, -ν, 1 - μ, (1 - z) / 2))
    (one_sub_one_sub_div_two_mem_slitPlane_iff.2 hz)).comp_of_eq hf rfl

/-- **Joint holomorphy** of the Ferrers function: `(ν, μ, z) ↦ ferrersP ν μ z` is analytic at every
point with `z` in the doubly cut plane `ℂ \ ((-∞, -1] ∪ [1, ∞))`. -/
theorem analyticAt_ferrersP {ν μ z : ℂ} (hz₁ : 1 - z ∈ slitPlane) (hz₂ : 1 + z ∈ slitPlane) :
    AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => ferrersP p.1 p.2.1 p.2.2) (ν, μ, z) := by
  simp only [ferrersP_def]
  refine AnalyticAt.mul ?_ (analyticAt_regularizedGaussHypergeometric_legendre hz₂)
  refine AnalyticAt.cpow ?_ (by fun_prop) (one_add_div_one_sub_mem_slitPlane_iff.2 ⟨hz₁, hz₂⟩)
  exact (analyticAt_const.add (by fun_prop)).div (analyticAt_const.sub (by fun_prop))
    (slitPlane_ne_zero hz₁)

/-- **Joint holomorphy** of the associated Legendre function: `(ν, μ, z) ↦ P^μ_ν(z)` is analytic
at every point with `z` in the cut plane `ℂ \ (-∞, 1]`. -/
theorem analyticAt_associatedLegendreP {ν μ z : ℂ} (hz : z - 1 ∈ slitPlane) :
    AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => associatedLegendreP p.1 p.2.1 p.2.2) (ν, μ, z) := by
  simp only [associatedLegendreP_def]
  refine AnalyticAt.mul ?_ (analyticAt_regularizedGaussHypergeometric_legendre
    (add_comm z 1 ▸ add_one_mem_slitPlane_of_sub_one_mem_slitPlane hz))
  refine AnalyticAt.cpow ?_ (by fun_prop) (add_one_div_sub_one_mem_slitPlane hz)
  exact (by fun_prop : AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => p.2.2 + 1) (ν, μ, z)).div
    (by fun_prop) (slitPlane_ne_zero hz)

/-- `ferrersP ν μ` is holomorphic on the doubly cut plane `ℂ \ ((-∞, -1] ∪ [1, ∞))`. -/
theorem analyticOnNhd_ferrersP (ν μ : ℂ) :
    AnalyticOnNhd ℂ (ferrersP ν μ) {z | 1 - z ∈ slitPlane ∧ 1 + z ∈ slitPlane} :=
  fun _ hz => (analyticAt_ferrersP hz.1 hz.2).comp
    (f := fun w : ℂ => (ν, μ, w)) (by fun_prop)

/-- `P^μ_ν` is holomorphic on the cut plane `ℂ \ (-∞, 1]`. -/
theorem analyticOnNhd_associatedLegendreP (ν μ : ℂ) :
    AnalyticOnNhd ℂ (associatedLegendreP ν μ) {z | z - 1 ∈ slitPlane} :=
  fun _ hz => (analyticAt_associatedLegendreP hz).comp
    (f := fun w : ℂ => (ν, μ, w)) (by fun_prop)

/-- At order zero the power prefactor is constant, so `P_ν` is holomorphic throughout
the larger cut plane `ℂ ∖ (-∞, -1]`, including at `z = 1`. -/
theorem analyticOnNhd_associatedLegendreP_zero (ν : ℂ) :
    AnalyticOnNhd ℂ (associatedLegendreP ν 0) {z | 1 + z ∈ slitPlane} := by
  intro z hz
  have h := (analyticAt_regularizedGaussHypergeometric_legendre (ν := ν) (μ := 0) hz).comp
    (x := z) (f := fun w : ℂ => (ν, 0, w)) (by fun_prop)
  simpa [Function.comp_def, funext (associatedLegendreP_def ν 0)] using h

/-- At every `z`, `ferrersP ν μ z` is entire in the degree `ν`. -/
theorem differentiable_ferrersP_degree (μ z : ℂ) : Differentiable ℂ fun ν => ferrersP ν μ z := by
  simp only [ferrersP_def]
  exact ((differentiable_fun_id.add_const 1).regularizedGaussHypergeometric
    differentiable_fun_id.neg (differentiable_const (1 - μ)) ((1 - z) / 2)).const_mul _

/-- At every `z`, `P^μ_ν(z)` is entire in the degree `ν`. -/
theorem differentiable_associatedLegendreP_degree (μ z : ℂ) :
    Differentiable ℂ fun ν => associatedLegendreP ν μ z := by
  simp only [associatedLegendreP_def]
  exact ((differentiable_fun_id.add_const 1).regularizedGaussHypergeometric
    differentiable_fun_id.neg (differentiable_const (1 - μ)) ((1 - z) / 2)).const_mul _

/-- For a base `b` that is nonzero wherever `1 + z ∈ slitPlane`, the product
`b^{μ/2} 𝐅(ν + 1, -ν; 1 - μ; (1 - z) / 2)` of both functions is entire in the order `μ`. -/
private theorem differentiable_cpow_mul_legendre_order (ν : ℂ) {z b : ℂ}
    (hb : 1 + z ∈ slitPlane → b ≠ 0) :
    Differentiable ℂ fun μ =>
      b ^ (μ / 2) * regularizedGaussHypergeometric (ν + 1) (-ν) (1 - μ) ((1 - z) / 2) := by
  by_cases hz₂ : 1 + z ∈ slitPlane
  · exact ((differentiable_id.div_const 2).const_cpow (Or.inl (hb hz₂))).mul
      ((differentiable_const (ν + 1)).regularizedGaussHypergeometric
        (differentiable_const (-ν)) (differentiable_const 1 |>.sub differentiable_fun_id)
        ((1 - z) / 2))
  · simp [hz₂]

/-- For `z ≠ 1`, `ferrersP ν μ z` is entire in the order `μ`. -/
theorem differentiable_ferrersP_order (ν : ℂ) {z : ℂ} (hz : z ≠ 1) :
    Differentiable ℂ fun μ => ferrersP ν μ z := by
  simp only [ferrersP_def]
  exact differentiable_cpow_mul_legendre_order ν fun hz₂ =>
    div_ne_zero (slitPlane_ne_zero hz₂) (sub_ne_zero.2 (Ne.symm hz))

/-- For `z ≠ 1`, `P^μ_ν(z)` is entire in the order `μ`. -/
theorem differentiable_associatedLegendreP_order (ν : ℂ) {z : ℂ} (hz : z ≠ 1) :
    Differentiable ℂ fun μ => associatedLegendreP ν μ z := by
  simp only [associatedLegendreP_def]
  exact differentiable_cpow_mul_legendre_order ν fun hz₂ =>
    div_ne_zero (add_comm 1 z ▸ slitPlane_ne_zero hz₂) (sub_ne_zero.2 hz)

/-! ### Conjugation -/

/-- Conjugating the parameters and the argument of the hypergeometric factor conjugates it. -/
private theorem regularizedGaussHypergeometric_legendre_conj (ν μ z : ℂ) :
    regularizedGaussHypergeometric (conj ν + 1) (-conj ν) (1 - conj μ) ((1 - conj z) / 2) =
      conj (regularizedGaussHypergeometric (ν + 1) (-ν) (1 - μ) ((1 - z) / 2)) := by
  rw [← regularizedGaussHypergeometric_conj]
  simp [map_div₀, map_ofNat]

/-- A principal power of a point of the slit plane, with the exponent `μ / 2`, commutes with
conjugation of the base and of `μ`. -/
private theorem conj_cpow_div_two {w : ℂ} (hw : w ∈ slitPlane) (μ : ℂ) :
    conj w ^ (conj μ / 2) = conj (w ^ (μ / 2)) := by
  rw [conj_cpow _ _ (slitPlane_arg_ne_pi hw)]
  simp [map_div₀, map_ofNat]

/-- **Conjugation** (DLMF §14.2(ii)):
`ferrersP (conj ν) (conj μ) (conj z) = conj (ferrersP ν μ z)` wherever `1 - z ∈ slitPlane`; in
particular `ferrersP ν μ x` is real for real `ν`, `μ` and `-1 < x < 1`. -/
theorem ferrersP_conj (ν μ : ℂ) {z : ℂ} (hz : 1 - z ∈ slitPlane) :
    ferrersP (conj ν) (conj μ) (conj z) = conj (ferrersP ν μ z) := by
  by_cases hz₂ : 1 + z ∈ slitPlane
  · have hw := one_add_div_one_sub_mem_slitPlane_iff.2 ⟨hz, hz₂⟩
    have hb : (1 + conj z) / (1 - conj z) = conj ((1 + z) / (1 - z)) := by simp [map_div₀]
    rw [ferrersP_def, ferrersP_def, regularizedGaussHypergeometric_legendre_conj, hb,
      conj_cpow_div_two hw, map_mul]
  · have hz₂' : 1 + conj z ∉ slitPlane := by
      rwa [← map_one (starRingEnd ℂ), ← map_add, conj_mem_slitPlane]
    simp [ferrersP_def, hz₂, hz₂']

/-- **Conjugation** (DLMF §14.21(i)):
`associatedLegendreP (conj ν) (conj μ) (conj z) = conj (associatedLegendreP ν μ z)` on the cut
plane `ℂ \ (-∞, 1]`; in particular `P^μ_ν(x)` is real for real `ν`, `μ` and `x > 1`. -/
theorem associatedLegendreP_conj (ν μ : ℂ) {z : ℂ} (hz : z - 1 ∈ slitPlane) :
    associatedLegendreP (conj ν) (conj μ) (conj z) = conj (associatedLegendreP ν μ z) := by
  have hb : (conj z + 1) / (conj z - 1) = conj ((z + 1) / (z - 1)) := by simp [map_div₀]
  rw [associatedLegendreP_def, associatedLegendreP_def,
    regularizedGaussHypergeometric_legendre_conj, hb,
    conj_cpow_div_two (add_one_div_sub_one_mem_slitPlane hz), map_mul]

/-- **Reality** (DLMF §14.2(ii)): for real `ν`, `μ` and real `x < 1`, `ferrersP ν μ x` is real. -/
theorem ferrersP_ofReal_im {ν μ x : ℝ} (hx : x < 1) : (ferrersP ν μ x).im = 0 := by
  have hz : 1 - (x : ℂ) ∈ slitPlane := by
    rw [← ofReal_one, ← ofReal_sub]
    exact ofReal_mem_slitPlane.2 (sub_pos.2 hx)
  have h := ferrersP_conj ν μ hz
  simp only [conj_ofReal] at h
  exact conj_eq_iff_im.1 h.symm

/-- **Reality** (DLMF §14.21(i)): for real `ν`, `μ` and real `x > 1`, `P^μ_ν(x)` is real. -/
theorem associatedLegendreP_ofReal_im {ν μ x : ℝ} (hx : 1 < x) :
    (associatedLegendreP ν μ x).im = 0 := by
  have hz : (x : ℂ) - 1 ∈ slitPlane := by
    rw [← ofReal_one, ← ofReal_sub]
    exact ofReal_mem_slitPlane.2 (sub_pos.2 hx)
  have h := associatedLegendreP_conj ν μ hz
  simp only [conj_ofReal] at h
  exact conj_eq_iff_im.1 h.symm

/-! ### The degree symmetry -/

/-- The hypergeometric factor is invariant under `ν ↦ -ν - 1`, by the symmetry of `𝐅` in its upper
parameters. -/
private theorem regularizedGaussHypergeometric_legendre_neg_sub_one (ν μ z : ℂ) :
    regularizedGaussHypergeometric (-ν - 1 + 1) (-(-ν - 1)) (1 - μ) ((1 - z) / 2) =
      regularizedGaussHypergeometric (ν + 1) (-ν) (1 - μ) ((1 - z) / 2) := by
  rw [regularizedGaussHypergeometric_comm, show -(-ν - 1) = ν + 1 by ring,
    show -ν - 1 + 1 = -ν by ring]

/-- **The degree symmetry** (DLMF 14.9.5): `ferrersP (-ν - 1) μ z = ferrersP ν μ z`, at every
`z`. -/
@[simp]
theorem ferrersP_neg_sub_one (ν μ z : ℂ) : ferrersP (-ν - 1) μ z = ferrersP ν μ z := by
  rw [ferrersP_def, ferrersP_def, regularizedGaussHypergeometric_legendre_neg_sub_one]

/-- **The degree symmetry** (DLMF 14.9.11): `P^μ_{-ν-1}(z) = P^μ_ν(z)`, at every `z`. -/
@[simp]
theorem associatedLegendreP_neg_sub_one (ν μ z : ℂ) :
    associatedLegendreP (-ν - 1) μ z = associatedLegendreP ν μ z := by
  rw [associatedLegendreP_def, associatedLegendreP_def,
    regularizedGaussHypergeometric_legendre_neg_sub_one]

/-! ### Integer degree and order zero -/

/-- **The Legendre polynomials** (DLMF 14.7.1): for `n : ℕ`, `ferrersP n 0 z = Pₙ(z)`, Mathlib's
shifted Legendre polynomial evaluated at `(1 - z) / 2`, wherever `1 + z ∈ slitPlane` (in
particular on the doubly cut plane). -/
theorem ferrersP_nat_eq_shiftedLegendre (n : ℕ) {z : ℂ} (hz : 1 + z ∈ slitPlane) :
    ferrersP n 0 z = ((shiftedLegendre n).map (Int.castRingHom ℂ)).eval ((1 - z) / 2) := by
  have h := Gamma_mul_regularizedGaussHGFun (a := -n) (b := n + 1) (c := 1) (z := (1 - z) / 2)
    (ne_neg_natCast_of_re_pos (by norm_num))
  rw [Gamma_one, one_mul] at h
  rw [ferrersP_def, zero_div, cpow_zero, one_mul, sub_zero, regularizedGaussHypergeometric_comm,
    regularizedGaussHypergeometric_neg_natCast_eq_regularizedGaussHGFun _ _ _
      (one_sub_one_sub_div_two_mem_slitPlane_iff.2 hz), h,
    TauCeti.shiftedLegendre_eval_eq_ordinaryHypergeometric]

/-- **The Legendre polynomials** (DLMF 14.7.1): for `n : ℕ`, `P^0_n(z) = Pₙ(z)`, Mathlib's shifted
Legendre polynomial evaluated at `(1 - z) / 2`, wherever `1 + z ∈ slitPlane` (in particular on
the cut plane `ℂ \ (-∞, 1]`). -/
theorem associatedLegendreP_nat_eq_shiftedLegendre (n : ℕ) {z : ℂ} (hz : 1 + z ∈ slitPlane) :
    associatedLegendreP n 0 z =
      ((shiftedLegendre n).map (Int.castRingHom ℂ)).eval ((1 - z) / 2) := by
  rw [associatedLegendreP_zero_eq_ferrersP, ferrersP_nat_eq_shiftedLegendre n hz]

/-- `ferrersP 1 0 z = z` wherever `1 + z ∈ slitPlane` (DLMF 14.5.6). -/
theorem ferrersP_one_zero {z : ℂ} (hz : 1 + z ∈ slitPlane) : ferrersP 1 0 z = z := by
  have h := ferrersP_nat_eq_shiftedLegendre 1 hz
  rwa [Nat.cast_one, legP_one] at h

/-- `P^0_1(z) = z` wherever `1 + z ∈ slitPlane`. -/
theorem associatedLegendreP_one_zero {z : ℂ} (hz : 1 + z ∈ slitPlane) :
    associatedLegendreP 1 0 z = z := by
  rw [associatedLegendreP_zero_eq_ferrersP, ferrersP_one_zero hz]

/-! ### The associated Legendre equation -/

/-- Near a point `z ≠ 1` with `‖1 - z‖ < 2`, a function `p · 𝐅(ν + 1, -ν; 1 - μ; (1 - ·) / 2)`
whose prefactor `p` has logarithmic derivative `μ / (1 - x²)` near `z` solves the associated
Legendre equation at every point near `z`: there `𝐅` is the sum of its series, and the equation
follows from Gauss's equation. -/
private theorem legendreEquation_mul_regularizedGaussHypergeometric {ν μ z : ℂ} {p : ℂ → ℂ}
    (hz₁ : z ≠ 1) (hz : ‖1 - z‖ < 2)
    (hp : ∀ᶠ x in 𝓝 z, HasDerivAt p (p x * (μ / (1 - x ^ 2))) x) :
    let w : ℂ → ℂ := fun x =>
      p x * regularizedGaussHypergeometric (ν + 1) (-ν) (1 - μ) ((1 - x) / 2)
    ∀ᶠ x in 𝓝 z, (1 - x ^ 2) * deriv^[2] w x - 2 * x * deriv w x +
      (ν * (ν + 1) - μ ^ 2 / (1 - x ^ 2)) * w x = 0 := by
  intro w
  have hnorm {x : ℂ} (hx : ‖1 - x‖ < 2) : ‖(1 - x) / 2‖ < 1 := by
    rw [norm_div, RCLike.norm_ofNat]
    linarith
  have hz₂ : 1 + z ≠ 0 := slitPlane_ne_zero
    (one_sub_one_sub_div_two_mem_slitPlane_iff.mp (one_sub_mem_slitPlane_of_norm_lt_one (hnorm hz)))
  -- Near `z`, `w` is `p` times the hypergeometric series at `(1 - x) / 2`.
  have hball : ∀ᶠ x in 𝓝 z, ‖1 - x‖ < 2 :=
    (continuous_const.sub continuous_id).norm.continuousAt.eventually_lt continuousAt_const hz
  have hw : w =ᶠ[𝓝 z] fun x =>
      p x * regularizedGaussHGFun (ν + 1) (-ν) (1 - μ) ((1 - x) / 2) := by
    filter_upwards [hball] with x hx
    simp only [w, regularizedGaussHypergeometric_eq_regularizedGaussHGFun _ _ _ (hnorm hx)]
  -- The prefactor has the logarithmic derivative `μ / (2 (1 - x)) - (-μ) / (2 (1 + x))` of the
  -- generalized equation with orders `μ` and `-μ`.
  have hne : ∀ᶠ x in 𝓝 z, 1 - x ≠ 0 ∧ 1 + x ≠ 0 :=
    ((continuous_const.sub continuous_id).continuousAt.eventually_ne
      (sub_ne_zero.2 (Ne.symm hz₁))).and
      ((continuous_const.add continuous_id).continuousAt.eventually_ne hz₂)
  have hp' : ∀ᶠ x in 𝓝 z,
      HasDerivAt p (p x * (μ / (2 * (1 - x)) - -μ / (2 * (1 + x)))) x := by
    filter_upwards [hp, hne] with x hx ⟨hx₁, hx₂⟩
    refine hx.congr_deriv ?_
    have h : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
    rw [h]
    field_simp
    ring
  filter_upwards [eventually_eventually_nhds.2 hp', hw.eventuallyEq_nhds, hball, hne]
    with x hpx hwx hx ⟨hx₁, hx₂⟩
  have key := (analyticAt_regularizedGaussHGFun (ν + 1) (-ν) (1 - μ) (hnorm hx)
    ).generalizedLegendreEquation_mul_comp_of_hypergeometricEquation hx₁ hx₂ hpx
    (by simpa using regularizedGaussHGFun_ode (ν + 1) (-ν) (1 - μ) (hnorm hx))
  rw [neg_sq, TauCeti.generalizedLegendreEquation_self_iff hx₁ hx₂] at key
  rw [Function.iterate_succ_apply, Function.iterate_one] at key ⊢
  rwa [hwx.deriv.deriv_eq, hwx.deriv_eq, hwx.self_of_nhds]

/-- **The associated Legendre equation** for the Ferrers function of the first kind (DLMF 14.2.2;
Olver, Ch. 5 (12.02) and §15.1): on the doubly cut plane `ℂ \ ((-∞, -1] ∪ [1, ∞))`,
`w = ferrersP ν μ` solves `(1 - z²) w'' - 2 z w' + (ν (ν + 1) - μ² / (1 - z²)) w = 0`, for all
complex `ν`, `μ`. The equation depends on `μ` only through `μ²`, so `ferrersP ν (-μ)` solves the
same equation. -/
theorem ferrersP_legendreEquation (ν μ : ℂ) {z : ℂ} (hz₁ : 1 - z ∈ slitPlane)
    (hz₂ : 1 + z ∈ slitPlane) :
    (1 - z ^ 2) * deriv^[2] (ferrersP ν μ) z - 2 * z * deriv (ferrersP ν μ) z +
      (ν * (ν + 1) - μ ^ 2 / (1 - z ^ 2)) * ferrersP ν μ z = 0 := by
  have hD := isOpen_setOf_one_sub_mem_slitPlane_and_one_add_mem_slitPlane
  have h0 : (0 : ℂ) ∈ {z : ℂ | 1 - z ∈ slitPlane ∧ 1 + z ∈ slitPlane} := by
    simp [one_mem_slitPlane]
  refine (analyticOnNhd_ferrersP ν μ).legendreEquation_of_preconnected_of_eventually
    isConnected_setOf_one_sub_mem_slitPlane_and_one_add_mem_slitPlane.isPreconnected ?_ h0 ?_
    ⟨hz₁, hz₂⟩
  · exact fun _ hx => slitPlane_ne_zero (one_sub_sq_mem_slitPlane_iff.mpr hx)
  -- Near `0` the equation follows from Gauss's equation for the hypergeometric series.
  exact legendreEquation_mul_regularizedGaussHypergeometric zero_ne_one (by norm_num)
    ((hD.eventually_mem h0).mono fun y hy =>
      (hasDerivAt_one_add_div_one_sub_cpow (μ / 2) hy.1 hy.2).congr_deriv (by ring))

/-- **The associated Legendre equation** for the associated Legendre function of the first kind
(DLMF 14.2.2, 14.21.1; Olver, Ch. 5 (12.02)): on the cut plane `ℂ \ (-∞, 1]`,
`w = associatedLegendreP ν μ` solves `(1 - z²) w'' - 2 z w' + (ν (ν + 1) - μ² / (1 - z²)) w = 0`,
for all complex `ν`, `μ`. The equation depends on `μ` only through `μ²`, so
`associatedLegendreP ν (-μ)` solves the same equation. -/
theorem associatedLegendreP_legendreEquation (ν μ : ℂ) {z : ℂ} (hz : z - 1 ∈ slitPlane) :
    (1 - z ^ 2) * deriv^[2] (associatedLegendreP ν μ) z -
      2 * z * deriv (associatedLegendreP ν μ) z +
      (ν * (ν + 1) - μ ^ 2 / (1 - z ^ 2)) * associatedLegendreP ν μ z = 0 := by
  have hU := isOpen_setOf_sub_one_mem_slitPlane
  have h2 : (2 : ℂ) ∈ {z : ℂ | z - 1 ∈ slitPlane} := by
    norm_num [one_mem_slitPlane]
  refine (analyticOnNhd_associatedLegendreP ν μ).legendreEquation_of_preconnected_of_eventually
    isConnected_setOf_sub_one_mem_slitPlane.isPreconnected ?_ h2 ?_ hz
  · intro x hx
    rw [show 1 - x ^ 2 = -((x - 1) * (x + 1)) by ring]
    exact neg_ne_zero.2 (mul_ne_zero (slitPlane_ne_zero hx)
      (slitPlane_ne_zero (add_one_mem_slitPlane_of_sub_one_mem_slitPlane hx)))
  -- Near `2` the equation follows from Gauss's equation for the hypergeometric series.
  exact legendreEquation_mul_regularizedGaussHypergeometric (by norm_num) (by norm_num)
    ((hU.eventually_mem h2).mono fun y hy =>
      (hasDerivAt_add_one_div_sub_one_cpow (μ / 2)
        (add_one_div_sub_one_mem_slitPlane hy)).congr_deriv (by ring))

local notation "𝐅" => regularizedGaussHypergeometric

/-! ### Hypergeometric forms -/

/-- Euler's transformation (DLMF 15.8.1) of the hypergeometric factor of the order `-μ`. -/
private theorem regularizedGaussHypergeometric_legendre_neg_order (ν z μ : ℂ) :
    𝐅 (ν + 1) (-ν) (1 - -μ) ((1 - z) / 2) =
      (2 ^ μ)⁻¹ * (1 + z) ^ μ * 𝐅 (ν + μ + 1) (μ - ν) (μ + 1) ((1 - z) / 2) := by
  rw [regularizedGaussHypergeometric_euler, regularizedGaussHypergeometric_comm]
  congr 1
  · rw [show 1 - (1 - z) / 2 = (1 + z) / 2 by ring,
      show 1 - -μ - (ν + 1) - -ν = μ by ring]
    simpa [div_eq_inv_mul] using TauCeti.div_ofReal_cpow (r := 2) (by norm_num) (1 + z) μ
  · congr 1 <;> ring

/-- The Ferrers function of the first kind of **order** `-μ`, for every `ν`:
`ferrersP ν (-μ) z = 2^{-μ} (1 - z²)^{μ/2} 𝐅(ν + μ + 1, μ - ν; μ + 1; (1 - z)/2)`. If
`1 - z ∈ slitPlane` and `1 + z ∉ slitPlane`, both sides have the junk value `0`. -/
theorem ferrersP_neg_order_eq_mul_regularizedGaussHypergeometric (ν μ : ℂ) {z : ℂ}
    (hz : 1 - z ∈ slitPlane) :
    ferrersP ν (-μ) z = (2 ^ μ)⁻¹ * (1 - z ^ 2) ^ (μ / 2) *
      𝐅 (ν + μ + 1) (μ - ν) (μ + 1) ((1 - z) / 2) := by
  by_cases hz₂ : 1 + z ∈ slitPlane
  swap
  · simp [ferrersP_def, hz₂]
  rw [ferrersP_eq_mul_regularizedGaussHypergeometric ν (-μ) hz, one_sub_sq_cpow hz hz₂,
    cpow_neg, neg_neg, ← mul_assoc]
  congr 2 <;> ring

/-- The associated Legendre function of the first kind of **order** `-μ`, for
every `ν`:
`P^{-μ}_ν(z) = 2^{-μ} (z - 1)^{μ/2} (z + 1)^{μ/2} 𝐅(ν + μ + 1, μ - ν; μ + 1; (1 - z)/2)`. -/
theorem associatedLegendreP_neg_order_eq_mul_regularizedGaussHypergeometric (ν μ : ℂ) {z : ℂ}
    (hz : z - 1 ∈ slitPlane) :
    associatedLegendreP ν (-μ) z =
      (2 ^ μ)⁻¹ * ((z - 1) ^ (μ / 2) * (z + 1) ^ (μ / 2)) *
        𝐅 (ν + μ + 1) (μ - ν) (μ + 1) ((1 - z) / 2) := by
  have h : 1 + z ≠ 0 := by
    rw [add_comm]
    exact slitPlane_ne_zero (add_one_mem_slitPlane_of_sub_one_mem_slitPlane hz)
  have hpow := cpow_neg_mul_div_ofReal_cpow_add (μ / 2) (μ / 2) (1 + z) (r := 1)
    zero_le_one (Or.inl h)
  simp only [add_halves, ofReal_one, div_one, one_cpow] at hpow
  rw [associatedLegendreP_def, regularizedGaussHypergeometric_legendre_neg_order,
    add_one_div_sub_one_cpow hz, add_comm z 1, neg_div, neg_neg, ← hpow]
  ring

end Complex
