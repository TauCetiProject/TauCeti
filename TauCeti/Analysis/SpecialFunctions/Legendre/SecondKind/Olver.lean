/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Derivative.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Transformations
import TauCeti.Analysis.SpecialFunctions.Legendre.Branch
import TauCeti.Analysis.SpecialFunctions.Legendre.GeneralizedEquation
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# The associated Legendre functions of the second kind

For complex degree `ν` and order `μ`, Olver's associated Legendre function is (DLMF 14.3.7, 14.3.10)

`𝑸^μ_ν(z) = π^{1/2} (z - 1)^{μ/2} (z + 1)^{μ/2} (2^{ν+1} z^{ν+μ+1})⁻¹
  𝐅(ν/2 + μ/2 + 1, ν/2 + μ/2 + 1/2; ν + 3/2; z⁻²)`,

where `𝐅 = Complex.regularizedGaussHypergeometric` is the principal branch of the regularized Gauss
hypergeometric function and the powers are principal. The associated Legendre function of the second
kind is `Q^μ_ν(z) = e^{μπi} Γ(ν + μ + 1) 𝑸^μ_ν(z)`. Both are holomorphic on the cut plane
`U = {z | z - 1 ∈ slitPlane} = ℂ \ (-∞, 1]`, and both solve the associated Legendre equation
`(1 - z²) w'' - 2 z w' + (ν (ν + 1) - μ² / (1 - z²)) w = 0` there. Olver's function is defined for
all `ν` and `μ`, while `Q^μ_ν` is undefined for `ν + μ = -1, -2, …`; at these parameters
`Complex.associatedLegendreQ` has the junk value `0`.

The separate definition `Complex.legendreQ` uses Heine's integral for real `t > 1` and
`-1 < re ν`. This file leaves its comparison with `associatedLegendreQ ν 0` open.

The product `(z - 1)^{μ/2} (z + 1)^{μ/2}` is holomorphic on `U`. The principal power
`(z² - 1)^{μ/2}` is not: it jumps across the imaginary axis.

## Main definitions

* `Complex.olverLegendreQ ν μ z`: Olver's function `𝑸^μ_ν(z)`.
* `Complex.associatedLegendreQ ν μ z`: the associated Legendre function `Q^μ_ν(z)`.

## Main results

* `Complex.analyticAt_olverLegendreQ`, `Complex.analyticAt_associatedLegendreQ`: joint holomorphy
  in `(ν, μ, z)` for `z ∈ U`, in the second case for `ν + μ ∉ {-1, -2, …}`;
  `Complex.analyticOnNhd_olverLegendreQ`, `Complex.analyticOnNhd_associatedLegendreQ`: holomorphy
  in the variable.
* `Complex.differentiable_olverLegendreQ_parameters`: for `z ≠ 0`, `𝑸^μ_ν(z)` is jointly entire
  in the degree and order.
* `Complex.olverLegendreQ_conj`: for `z ∈ slitPlane`, in particular on `U`, conjugating the degree,
  order and argument conjugates `𝑸`.
* `Complex.olverLegendreQ_ofReal_im`: for real `ν`, `μ` it is real at real `x > 0`.
* `Complex.olverLegendreQ_neg_order`: the order symmetry `𝑸^{-μ}_ν(z) = 𝑸^μ_ν(z)` for `z ≠ 0`
  (DLMF 14.9.14).
* `Complex.olverLegendreQ_legendreEquation`, `Complex.olverLegendreQ_neg_sub_one_legendreEquation`,
  `Complex.associatedLegendreQ_legendreEquation`: on `U`, `𝑸^μ_ν`, `𝑸^μ_{-ν-1}` and `Q^μ_ν` solve
  the associated Legendre equation of degree `ν` and order `μ`.

## References

* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, 1974, Ch. 5, (12.02),
  §12.2, (12.04)–(12.10), and §15.1.
* NIST *Digital Library of Mathematical Functions*, 14.3.7, 14.3.10, 14.9.14, 14.21.1, 15.8.1 and
  §14.21(i), <https://dlmf.nist.gov/14.3>.
-/

public section

open scoped ComplexConjugate

namespace Complex

/-! ### Definitions -/

/-- **Olver's associated Legendre function** `𝑸^μ_ν(z)` of degree `ν` and order `μ` (DLMF 14.3.7
with 14.3.10):
`π^{1/2} (z - 1)^{μ/2} (z + 1)^{μ/2} (2^{ν+1} z^{ν+μ+1})⁻¹
  𝐅(ν/2 + μ/2 + 1, ν/2 + μ/2 + 1/2; ν + 3/2; z⁻²)`,
with principal powers and the principal branch `𝐅` of the regularized Gauss hypergeometric function.
It is holomorphic on the cut plane `ℂ \ (-∞, 1]`; its values off that set are junk. -/
noncomputable def olverLegendreQ (ν μ z : ℂ) : ℂ :=
  (Real.sqrt Real.pi : ℂ) * (z - 1) ^ (μ / 2) * (z + 1) ^ (μ / 2) *
    (2 ^ (ν + 1) * z ^ (ν + μ + 1))⁻¹ *
    regularizedGaussHypergeometric (ν / 2 + μ / 2 + 1) (ν / 2 + μ / 2 + 1 / 2) (ν + 3 / 2)
      ((z ^ 2)⁻¹)

theorem olverLegendreQ_def (ν μ z : ℂ) :
    olverLegendreQ ν μ z = (Real.sqrt Real.pi : ℂ) * (z - 1) ^ (μ / 2) * (z + 1) ^ (μ / 2) *
      (2 ^ (ν + 1) * z ^ (ν + μ + 1))⁻¹ *
      regularizedGaussHypergeometric (ν / 2 + μ / 2 + 1) (ν / 2 + μ / 2 + 1 / 2) (ν + 3 / 2)
        ((z ^ 2)⁻¹) := (rfl)

/-- **The associated Legendre function of the second kind**
`Q^μ_ν(z) = e^{μπi} Γ(ν + μ + 1) 𝑸^μ_ν(z)` (DLMF 14.3.10). It is undefined for
`ν + μ = -1, -2, …`, where the value here is `0`, and it is holomorphic in `z` on the cut plane
`ℂ \ (-∞, 1]`. -/
noncomputable def associatedLegendreQ (ν μ z : ℂ) : ℂ :=
  exp (μ * Real.pi * I) * Gamma (ν + μ + 1) * olverLegendreQ ν μ z

theorem associatedLegendreQ_def (ν μ z : ℂ) :
    associatedLegendreQ ν μ z = exp (μ * Real.pi * I) * Gamma (ν + μ + 1) * olverLegendreQ ν μ z :=
  (rfl)

/-- For `ν + μ = -1, -2, …`, where `Q^μ_ν` is undefined, `associatedLegendreQ` is `0`. -/
theorem associatedLegendreQ_eq_zero {ν μ : ℂ} {n : ℕ} (h : ν + μ = -(n + 1)) (z : ℂ) :
    associatedLegendreQ ν μ z = 0 := by
  rw [associatedLegendreQ_def, h, neg_add_rev, neg_add_cancel_comm, Gamma_neg_nat_eq_zero, mul_zero,
    zero_mul]

/-- At order `0`, `Q^0_ν(z) = Γ(ν + 1) 𝑸^0_ν(z)`. -/
theorem associatedLegendreQ_zero_order (ν z : ℂ) :
    associatedLegendreQ ν 0 z = Gamma (ν + 1) * olverLegendreQ ν 0 z := by
  simp [associatedLegendreQ_def]

/-! ### Holomorphy -/

attribute [local fun_prop] analyticAt_fst analyticAt_snd

/-- **Joint holomorphy** of Olver's function: `(ν, μ, z) ↦ 𝑸^μ_ν(z)` is analytic at every point
with `z` in the cut plane `ℂ \ (-∞, 1]`. -/
theorem analyticAt_olverLegendreQ {ν μ z : ℂ} (hz : z - 1 ∈ slitPlane) :
    AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => olverLegendreQ p.1 p.2.1 p.2.2) (ν, μ, z) := by
  have hz₀ := mem_slitPlane_of_sub_one_mem_slitPlane hz
  have hz₁ := add_one_mem_slitPlane_of_sub_one_mem_slitPlane hz
  have hinv : AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => (p.2.2 ^ 2)⁻¹) (ν, μ, z) :=
    AnalyticAt.inv (by fun_prop) (pow_ne_zero 2 (slitPlane_ne_zero hz₀))
  have hpow {b e : ℂ × ℂ × ℂ → ℂ} (hb : AnalyticAt ℂ b (ν, μ, z)) (he : AnalyticAt ℂ e (ν, μ, z))
      (h : b (ν, μ, z) ∈ slitPlane) : AnalyticAt ℂ (fun p => b p ^ e p) (ν, μ, z) := hb.cpow he h
  simp only [olverLegendreQ_def]
  refine (((analyticAt_const.mul (hpow (by fun_prop) (by fun_prop) hz)).mul
    (hpow (by fun_prop) (by fun_prop) hz₁)).mul
    (((hpow analyticAt_const (by fun_prop) (ofNat_mem_slitPlane 2)).mul
      (hpow (by fun_prop) (by fun_prop) hz₀)).inv ?_)).mul ?_
  · simp [cpow_eq_zero_iff, slitPlane_ne_zero hz₀]
  · exact (analyticAt_regularizedGaussHypergeometric
      (x := (ν / 2 + μ / 2 + 1, ν / 2 + μ / 2 + 1 / 2, ν + 3 / 2, (z ^ 2)⁻¹))
      (one_sub_inv_sq_mem_slitPlane hz)).comp_of_eq
        (f := fun p : ℂ × ℂ × ℂ =>
          (p.1 / 2 + p.2.1 / 2 + 1, p.1 / 2 + p.2.1 / 2 + 1 / 2, p.1 + 3 / 2, (p.2.2 ^ 2)⁻¹))
        (by fun_prop) rfl

/-- **Joint holomorphy** of the associated Legendre function of the second kind, at every point
with `z` in the cut plane `ℂ \ (-∞, 1]` and `ν + μ ∉ {-1, -2, …}`. -/
theorem analyticAt_associatedLegendreQ {ν μ z : ℂ} (h : ∀ n : ℕ, ν + μ ≠ -(n + 1))
    (hz : z - 1 ∈ slitPlane) :
    AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => associatedLegendreQ p.1 p.2.1 p.2.2) (ν, μ, z) := by
  simp only [associatedLegendreQ_def]
  exact ((by fun_prop : AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => exp (p.2.1 * Real.pi * I)) _).mul
    ((analyticAt_Gamma fun n hn => h n (by linear_combination hn)).comp_of_eq
      (f := fun p : ℂ × ℂ × ℂ => p.1 + p.2.1 + 1) (by fun_prop) rfl)).mul
    (analyticAt_olverLegendreQ hz)

/-- `𝑸^μ_ν` is holomorphic on the cut plane `ℂ \ (-∞, 1]`. -/
theorem analyticOnNhd_olverLegendreQ (ν μ : ℂ) :
    AnalyticOnNhd ℂ (olverLegendreQ ν μ) {z | z - 1 ∈ slitPlane} :=
  fun _ hz => (analyticAt_olverLegendreQ hz).comp (f := fun w : ℂ => (ν, μ, w)) (by fun_prop)

/-- `Q^μ_ν` is holomorphic on the cut plane `ℂ \ (-∞, 1]`, for all `ν` and `μ` (for
`ν + μ = -1, -2, …` it is the junk value `0`). -/
theorem analyticOnNhd_associatedLegendreQ (ν μ : ℂ) :
    AnalyticOnNhd ℂ (associatedLegendreQ ν μ) {z | z - 1 ∈ slitPlane} := by
  rw [funext (associatedLegendreQ_def ν μ)]
  exact fun z hz => analyticAt_const.mul (analyticOnNhd_olverLegendreQ ν μ z hz)

/-- On `[-1, 1] \ {0}` the hypergeometric factor, and with it `olverLegendreQ`, is the junk value
`0`. -/
@[simp]
theorem olverLegendreQ_of_one_sub_inv_sq_notMem_slitPlane (ν μ : ℂ) {z : ℂ}
    (hz : 1 - (z ^ 2)⁻¹ ∉ slitPlane) : olverLegendreQ ν μ z = 0 := by
  rw [olverLegendreQ_def, regularizedGaussHypergeometric_of_one_sub_notMem_slitPlane hz, mul_zero]

/-- On `[-1, 1] \ {0}`, the associated function also has the junk value `0`. -/
@[simp]
theorem associatedLegendreQ_of_one_sub_inv_sq_notMem_slitPlane (ν μ : ℂ) {z : ℂ}
    (hz : 1 - (z ^ 2)⁻¹ ∉ slitPlane) : associatedLegendreQ ν μ z = 0 := by
  rw [associatedLegendreQ_def, olverLegendreQ_of_one_sub_inv_sq_notMem_slitPlane ν μ hz, mul_zero]

/-- For `z ≠ 0`, `𝑸^μ_ν(z)` is jointly entire in the degree and order. -/
theorem differentiable_olverLegendreQ_parameters {z : ℂ} (hz : z ≠ 0) :
    Differentiable ℂ fun p : ℂ × ℂ => olverLegendreQ p.1 p.2 z := by
  by_cases h : 1 - (z ^ 2)⁻¹ ∈ slitPlane
  swap
  · simp only [olverLegendreQ_of_one_sub_inv_sq_notMem_slitPlane _ _ h]
    exact differentiable_const 0
  obtain ⟨h₁, h₂⟩ := sub_one_ne_zero_and_add_one_ne_zero_of_one_sub_inv_sq_mem_slitPlane h
  have hF : Differentiable ℂ fun p : ℂ × ℂ =>
      regularizedGaussHypergeometric (p.1 / 2 + p.2 / 2 + 1)
        (p.1 / 2 + p.2 / 2 + 1 / 2) (p.1 + 3 / 2) ((z ^ 2)⁻¹) :=
    .regularizedGaussHypergeometric (by fun_prop) (by fun_prop) (by fun_prop) _
  have hz₁ : Differentiable ℂ fun p : ℂ × ℂ => (z - 1) ^ (p.2 / 2) :=
    .const_cpow (by fun_prop) (.inl h₁)
  have hz₂ : Differentiable ℂ fun p : ℂ × ℂ => (z + 1) ^ (p.2 / 2) :=
    .const_cpow (by fun_prop) (.inl h₂)
  have ht : Differentiable ℂ fun p : ℂ × ℂ => (2 : ℂ) ^ (p.1 + 1) :=
    .const_cpow (by fun_prop) (.inl two_ne_zero)
  have hz' : Differentiable ℂ fun p : ℂ × ℂ => z ^ (p.1 + p.2 + 1) :=
    .const_cpow (by fun_prop) (.inl hz)
  simp only [olverLegendreQ_def]
  exact (((hz₁.const_mul _).mul hz₂).mul
    ((ht.mul hz').fun_inv fun _ => by simp [cpow_eq_zero_iff, hz])).mul hF

/-- For `z ≠ 0`, `𝑸^μ_ν(z)` is entire in the degree `ν`. -/
theorem differentiable_olverLegendreQ_degree (μ : ℂ) {z : ℂ} (hz : z ≠ 0) :
    Differentiable ℂ fun ν => olverLegendreQ ν μ z := by
  exact (differentiable_olverLegendreQ_parameters hz).comp
    (differentiable_id.prodMk (differentiable_const μ))

/-- For `z ≠ 0`, `𝑸^μ_ν(z)` is entire in the order `μ`. -/
theorem differentiable_olverLegendreQ_order (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    Differentiable ℂ fun μ => olverLegendreQ ν μ z := by
  exact (differentiable_olverLegendreQ_parameters hz).comp
    ((differentiable_const ν).prodMk differentiable_id)

/-! ### Conjugation -/

/-- **Conjugation** (DLMF §14.21(i)): `𝑸` at `conj ν`, `conj μ`, `conj z` is the conjugate of
`𝑸^μ_ν(z)`, for `z` in the slit plane, in particular in the cut plane `ℂ \ (-∞, 1]`. On `(0, 1]`
both sides are the junk value `0`. -/
theorem olverLegendreQ_conj (ν μ : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    olverLegendreQ (conj ν) (conj μ) (conj z) = conj (olverLegendreQ ν μ z) := by
  by_cases h : 1 - (z ^ 2)⁻¹ ∈ slitPlane
  swap
  · have h' : 1 - (conj z ^ 2)⁻¹ ∉ slitPlane := by
      simpa using mt conj_mem_slitPlane.1 h
    rw [olverLegendreQ_of_one_sub_inv_sq_notMem_slitPlane _ _ h,
      olverLegendreQ_of_one_sub_inv_sq_notMem_slitPlane _ _ h', map_zero]
  have hz₁ : z - 1 ∈ slitPlane := by
    by_contra hn
    have him : z.im = 0 := by simpa using im_eq_zero_of_notMem_slitPlane hn
    simp only [mem_slitPlane_iff, him, sub_re, one_re, sub_im, one_im, sub_zero, ne_eq,
      not_true_eq_false, or_false, sub_pos, not_lt] at hn hz
    exact one_sub_inv_sq_mem_slitPlane_iff.1 h
      ⟨z.re, ⟨⟨by linarith, hn⟩, hz.ne'⟩, ext rfl (by simp [him])⟩
  have hpow {w : ℂ} (hw : w ∈ slitPlane) (s : ℂ) : conj (w ^ s) = conj w ^ conj s := by
    rw [conj_cpow _ _ (slitPlane_arg_ne_pi hw), conj_conj]
  simp only [olverLegendreQ_def, map_mul, map_inv₀, hpow hz, hpow hz₁,
    hpow (add_one_mem_slitPlane_of_sub_one_mem_slitPlane hz₁), ← TauCeti.ofNat_cpow_conj,
    ← regularizedGaussHypergeometric_conj, conj_ofReal, map_add, map_sub, map_div₀, map_pow,
    map_one, map_ofNat]

/-- **Reality** (DLMF §14.21(i)): for real `ν`, `μ` and real `x > 0`, in particular `x > 1`,
`𝑸^μ_ν(x)` is real. -/
theorem olverLegendreQ_ofReal_im {ν μ x : ℝ} (hx : 0 < x) : (olverLegendreQ ν μ x).im = 0 :=
  conj_eq_iff_im.1 (by
    simpa only [conj_ofReal] using (olverLegendreQ_conj ν μ (ofReal_mem_slitPlane.2 hx)).symm)

/-! ### The order symmetry -/

/-- **The order symmetry** `𝑸^{-μ}_ν(z) = 𝑸^μ_ν(z)` for `z ≠ 0`, in particular on the cut plane
`ℂ \ (-∞, 1]` (DLMF 14.9.14), from Euler's transformation of `𝐅` (DLMF 15.8.1). -/
@[simp]
theorem olverLegendreQ_neg_order (ν μ : ℂ) {z : ℂ} (hz₀ : z ≠ 0) :
    olverLegendreQ ν (-μ) z = olverLegendreQ ν μ z := by
  by_cases hz : 1 - (z ^ 2)⁻¹ ∈ slitPlane
  swap
  · simp only [olverLegendreQ_of_one_sub_inv_sq_notMem_slitPlane ν _ hz]
  obtain ⟨hz₂, hz₁⟩ := sub_one_ne_zero_and_add_one_ne_zero_of_one_sub_inv_sq_mem_slitPlane hz
  rw [olverLegendreQ_def, olverLegendreQ_def, regularizedGaussHypergeometric_euler
      (ν / 2 + μ / 2 + 1), regularizedGaussHypergeometric_comm (ν + 3 / 2 - (ν / 2 + μ / 2 + 1)),
    show ν + 3 / 2 - (ν / 2 + μ / 2 + 1) - (ν / 2 + μ / 2 + 1 / 2) = -μ by ring,
    show ν + 3 / 2 - (ν / 2 + μ / 2 + 1 / 2) = ν / 2 + -μ / 2 + 1 by ring,
    show ν + 3 / 2 - (ν / 2 + μ / 2 + 1) = ν / 2 + -μ / 2 + 1 / 2 by ring,
    one_sub_inv_sq_cpow hz₀ hz]
  have h {w : ℂ} (hw : w ≠ 0) : w ^ (μ / 2) * w ^ (-μ) = w ^ (-μ / 2) := by
    rw [← cpow_add _ _ hw]
    ring_nf
  have h' : (z ^ (ν + μ + 1))⁻¹ * (z ^ (- -μ) * z ^ (- -μ)) = (z ^ (ν + -μ + 1))⁻¹ := by
    rw [← cpow_neg, ← cpow_neg, ← cpow_add _ _ hz₀, ← cpow_add _ _ hz₀]
    ring_nf
  rw [← h hz₂, ← h hz₁, mul_inv, mul_inv, ← h']
  ring

/-! ### The associated Legendre equation -/

/-- **`𝑸^μ_ν` solves the associated Legendre equation** (DLMF 14.21.1) on the cut plane
`ℂ \ (-∞, 1]`. -/
theorem olverLegendreQ_legendreEquation (ν μ : ℂ) {z : ℂ} (hz : z - 1 ∈ slitPlane) :
    (1 - z ^ 2) * deriv^[2] (olverLegendreQ ν μ) z - 2 * z * deriv (olverLegendreQ ν μ) z +
      (ν * (ν + 1) - μ ^ 2 / (1 - z ^ 2)) * olverLegendreQ ν μ z = 0 := by
  have hF := one_sub_inv_sq_mem_slitPlane hz
  have h := TauCeti.legendreEquation_of_hypergeometricEquation_inv_sq hz
    (analyticOnNhd_regularizedGaussHypergeometric _ _ _ _ hF)
    (regularizedGaussHypergeometric_hypergeometricEquation (ν / 2 + μ / 2 + 1)
      (ν / 2 + μ / 2 + 1 / 2) (ν + 3 / 2) hF)
  have hQ (y : ℂ) : olverLegendreQ ν μ y = (Real.sqrt Real.pi : ℂ) * (2 ^ (ν + 1))⁻¹ *
      ((y - 1) ^ (μ / 2) * (y + 1) ^ (μ / 2) * y ^ (-(ν + μ + 1)) *
        regularizedGaussHypergeometric (ν / 2 + μ / 2 + 1) (ν / 2 + μ / 2 + 1 / 2) (ν + 3 / 2)
          ((y ^ 2)⁻¹)) := by
    rw [olverLegendreQ_def, cpow_neg, mul_inv]
    ring
  dsimp only at h
  rw [← iteratedDeriv_eq_iterate] at h ⊢
  simp only [funext hQ, iteratedDeriv_const_mul_field, deriv_const_mul_field]
  linear_combination (Real.sqrt Real.pi : ℂ) * (2 ^ (ν + 1))⁻¹ * h

/-- `𝑸^μ_{-ν-1}` solves the associated Legendre equation of degree `ν` and order `μ` on the cut
plane `ℂ \ (-∞, 1]`. -/
theorem olverLegendreQ_neg_sub_one_legendreEquation (ν μ : ℂ) {z : ℂ} (hz : z - 1 ∈ slitPlane) :
    (1 - z ^ 2) * deriv^[2] (olverLegendreQ (-ν - 1) μ) z -
      2 * z * deriv (olverLegendreQ (-ν - 1) μ) z +
      (ν * (ν + 1) - μ ^ 2 / (1 - z ^ 2)) * olverLegendreQ (-ν - 1) μ z = 0 := by
  linear_combination olverLegendreQ_legendreEquation (-ν - 1) μ hz

/-- **`Q^μ_ν` solves the associated Legendre equation** (DLMF 14.21.1) on the cut plane
`ℂ \ (-∞, 1]`. -/
theorem associatedLegendreQ_legendreEquation (ν μ : ℂ) {z : ℂ} (hz : z - 1 ∈ slitPlane) :
    (1 - z ^ 2) * deriv^[2] (associatedLegendreQ ν μ) z -
      2 * z * deriv (associatedLegendreQ ν μ) z +
      (ν * (ν + 1) - μ ^ 2 / (1 - z ^ 2)) * associatedLegendreQ ν μ z = 0 := by
  have h := olverLegendreQ_legendreEquation ν μ hz
  rw [← iteratedDeriv_eq_iterate] at h ⊢
  simp only [funext (associatedLegendreQ_def ν μ), iteratedDeriv_const_mul_field,
    deriv_const_mul_field]
  linear_combination exp (μ * Real.pi * I) * Gamma (ν + μ + 1) * h

end Complex
