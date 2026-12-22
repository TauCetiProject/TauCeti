/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.ShiftedLegendre
public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.ChebyshevLegendre
import TauCeti.Analysis.SpecialFunctions.Legendre.Branch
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
symmetry `ν ↦ -ν - 1`; and agreement with the Legendre polynomials at integer degree and order
zero.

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

## Implementation notes

The degree, then the order, then the argument are the arguments, as in DLMF's `P^μ_ν(z)`. The
normalization is Olver's and DLMF's: for `m : ℕ`, `ferrersP ν m` carries the factor `(-1)^m` of
DLMF 14.6.1, `ferrersP ν m x = (-1)^m (1 - x²)^{m/2} d^m/dx^m ferrersP ν 0 x`. The two names
keep DLMF's distinction between the Ferrers function on the doubly cut plane and the associated
Legendre function on the cut plane.

## References

* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, 1974, Ch. 5, §12.2,
  (12.04)–(12.10), and §15.1, (15.03).
* N. N. Lebedev, *Special Functions and Their Applications*, (7.12.4)–(7.12.5) and (7.12.21).
* NIST *Digital Library of Mathematical Functions*, 14.3.1, 14.3.6, 14.6.1, 14.7.1, 14.9.5,
  14.9.11, §14.2(ii) and §14.21(i), <https://dlmf.nist.gov/14.3>.
-/

public section

open Set Polynomial
open scoped ComplexConjugate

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

/-- If `1 + z ∉ slitPlane`, the hypergeometric factor of both functions is the junk value `0`. -/
private theorem regularizedGaussHypergeometric_legendre_of_one_add_notMem_slitPlane {z : ℂ}
    (hz : 1 + z ∉ slitPlane) (ν μ : ℂ) :
    regularizedGaussHypergeometric (ν + 1) (-ν) (1 - μ) ((1 - z) / 2) = 0 :=
  regularizedGaussHypergeometric_of_one_sub_notMem_slitPlane
    (mt one_sub_one_sub_div_two_mem_slitPlane_iff.1 hz)

/-- Along any holomorphic curve `t ↦ (ν(t), μ(t))` of parameters, the hypergeometric factor of
both functions is holomorphic, at every `z`; off `1 + z ∈ slitPlane` it is identically `0`. -/
private theorem differentiable_regularizedGaussHypergeometric_legendre_comp (z : ℂ)
    {g : ℂ → ℂ × ℂ} (hg : Differentiable ℂ g) :
    Differentiable ℂ fun t =>
      regularizedGaussHypergeometric ((g t).1 + 1) (-(g t).1) (1 - (g t).2) ((1 - z) / 2) := by
  by_cases hz : 1 + z ∈ slitPlane
  · intro t
    have h : DifferentiableAt ℂ (fun s => ((g s).1, (g s).2, z)) t := by fun_prop
    exact (analyticAt_regularizedGaussHypergeometric_legendre (ν := (g t).1) (μ := (g t).2)
      hz).differentiableAt.comp t h
  · simp only [regularizedGaussHypergeometric_legendre_of_one_add_notMem_slitPlane hz]
    exact differentiable_const 0

/-- At every `z`, `ferrersP ν μ z` is entire in the degree `ν`. -/
theorem differentiable_ferrersP_degree (μ z : ℂ) : Differentiable ℂ fun ν => ferrersP ν μ z := by
  simp only [ferrersP_def]
  exact (differentiable_regularizedGaussHypergeometric_legendre_comp z
    (g := fun ν => (ν, μ)) (by fun_prop)).const_mul _

/-- At every `z`, `P^μ_ν(z)` is entire in the degree `ν`. -/
theorem differentiable_associatedLegendreP_degree (μ z : ℂ) :
    Differentiable ℂ fun ν => associatedLegendreP ν μ z := by
  simp only [associatedLegendreP_def]
  exact (differentiable_regularizedGaussHypergeometric_legendre_comp z
    (g := fun ν => (ν, μ)) (by fun_prop)).const_mul _

/-- For a base `b` that is nonzero wherever `1 + z ∈ slitPlane`, the product
`b^{μ/2} 𝐅(ν + 1, -ν; 1 - μ; (1 - z) / 2)` of both functions is entire in the order `μ`. -/
private theorem differentiable_cpow_mul_legendre_order (ν : ℂ) {z b : ℂ}
    (hb : 1 + z ∈ slitPlane → b ≠ 0) :
    Differentiable ℂ fun μ =>
      b ^ (μ / 2) * regularizedGaussHypergeometric (ν + 1) (-ν) (1 - μ) ((1 - z) / 2) := by
  by_cases hz₂ : 1 + z ∈ slitPlane
  · exact ((differentiable_id.div_const 2).const_cpow (Or.inl (hb hz₂))).mul
      (differentiable_regularizedGaussHypergeometric_legendre_comp z
        (g := fun μ => (ν, μ)) (by fun_prop))
  · simp only [regularizedGaussHypergeometric_legendre_of_one_add_notMem_slitPlane hz₂, mul_zero]
    exact differentiable_const 0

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
    simp only [ferrersP_def,
      regularizedGaussHypergeometric_legendre_of_one_add_notMem_slitPlane hz₂,
      regularizedGaussHypergeometric_legendre_of_one_add_notMem_slitPlane hz₂', mul_zero, map_zero]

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

end Complex
