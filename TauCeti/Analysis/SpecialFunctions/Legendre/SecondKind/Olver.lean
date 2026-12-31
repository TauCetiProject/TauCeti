/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Basic
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Derivative.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Transformations
import TauCeti.Analysis.SpecialFunctions.Legendre.Branch
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.Pow.Inversion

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
* `Complex.differentiable_olverLegendreQ_degree`, `Complex.differentiable_olverLegendreQ_order`:
  for `z ≠ 0`, `𝑸^μ_ν(z)` is entire in the degree and in the order.
* `Complex.olverLegendreQ_conj`: `𝑸` at the conjugate degree, order and argument is the conjugate of
  `𝑸`; `Complex.olverLegendreQ_ofReal_im`: for real `ν`, `μ` it is real at real `x > 0`.
* `Complex.olverLegendreQ_neg_order`: the order symmetry `𝑸^{-μ}_ν(z) = 𝑸^μ_ν(z)` for `z ≠ 0`
  (DLMF 14.9.14).
* `TauCeti.legendreEquation_of_hypergeometricEquation_inv_sq`: the associated Legendre equation in
  the variable `z⁻²`.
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

/-- At order `0`, `Q_ν(z) = Γ(ν + 1) 𝑸_ν(z)`. -/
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
theorem olverLegendreQ_of_one_sub_inv_sq_notMem_slitPlane (ν μ : ℂ) {z : ℂ}
    (hz : 1 - (z ^ 2)⁻¹ ∉ slitPlane) : olverLegendreQ ν μ z = 0 := by
  rw [olverLegendreQ_def, regularizedGaussHypergeometric_of_one_sub_notMem_slitPlane hz, mul_zero]

/-- For `1 - z⁻²` in the slit plane, neither `z - 1` nor `z + 1` vanishes. -/
private theorem sub_one_ne_zero_and_add_one_ne_zero {z : ℂ} (hz : 1 - (z ^ 2)⁻¹ ∈ slitPlane) :
    z - 1 ≠ 0 ∧ z + 1 ≠ 0 := by
  constructor <;> intro h
  · simp [sub_eq_zero.1 h] at hz
  · simp [eq_neg_of_add_eq_zero_left h] at hz

/-- For `z ≠ 0`, `𝑸^μ_ν(z)` is entire in the degree `ν`. -/
theorem differentiable_olverLegendreQ_degree (μ : ℂ) {z : ℂ} (hz : z ≠ 0) :
    Differentiable ℂ fun ν => olverLegendreQ ν μ z := by
  have hF : Differentiable ℂ fun ν => regularizedGaussHypergeometric (ν / 2 + μ / 2 + 1)
      (ν / 2 + μ / 2 + 1 / 2) (ν + 3 / 2) ((z ^ 2)⁻¹) :=
    .regularizedGaussHypergeometric (by fun_prop) (by fun_prop) (by fun_prop) _
  have h₂ : Differentiable ℂ fun ν : ℂ => (2 : ℂ) ^ (ν + 1) :=
    .const_cpow (by fun_prop) (.inl two_ne_zero)
  have hz' : Differentiable ℂ fun ν : ℂ => z ^ (ν + μ + 1) := .const_cpow (by fun_prop) (.inl hz)
  simp only [olverLegendreQ_def]
  exact (((h₂.mul hz').fun_inv fun ν => by simp [cpow_eq_zero_iff, hz]).const_mul _).mul hF

/-- For `z ≠ 0`, `𝑸^μ_ν(z)` is entire in the order `μ`. -/
theorem differentiable_olverLegendreQ_order (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    Differentiable ℂ fun μ => olverLegendreQ ν μ z := by
  by_cases h : 1 - (z ^ 2)⁻¹ ∈ slitPlane
  swap
  · simp only [olverLegendreQ_of_one_sub_inv_sq_notMem_slitPlane ν _ h]
    exact differentiable_const 0
  obtain ⟨h₁, h₂⟩ := sub_one_ne_zero_and_add_one_ne_zero h
  have hF : Differentiable ℂ fun μ => regularizedGaussHypergeometric (ν / 2 + μ / 2 + 1)
      (ν / 2 + μ / 2 + 1 / 2) (ν + 3 / 2) ((z ^ 2)⁻¹) :=
    .regularizedGaussHypergeometric (by fun_prop) (by fun_prop) (by fun_prop) _
  have hz₁ : Differentiable ℂ fun μ : ℂ => (z - 1) ^ (μ / 2) :=
    .const_cpow (by fun_prop) (.inl h₁)
  have hz₂ : Differentiable ℂ fun μ : ℂ => (z + 1) ^ (μ / 2) :=
    .const_cpow (by fun_prop) (.inl h₂)
  have hz' : Differentiable ℂ fun μ : ℂ => z ^ (ν + μ + 1) := .const_cpow (by fun_prop) (.inl hz)
  simp only [olverLegendreQ_def]
  exact (((hz₁.const_mul _).mul hz₂).mul
    ((hz'.const_mul _).fun_inv fun μ => by simp [cpow_eq_zero_iff, hz])).mul hF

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

/-- For `z ≠ 0` with `1 - z⁻²` in the slit plane, in particular on the cut plane `ℂ \ (-∞, 1]`, the
principal power of `1 - z⁻²` splits: `(1 - z⁻²)^s = (z - 1)^s (z + 1)^s z^{-s} z^{-s}`. -/
theorem one_sub_inv_sq_cpow {z : ℂ} (hz₀ : z ≠ 0) (hz : 1 - (z ^ 2)⁻¹ ∈ slitPlane) (s : ℂ) :
    (1 - (z ^ 2)⁻¹) ^ s = (z - 1) ^ s * (z + 1) ^ s * (z ^ (-s) * z ^ (-s)) := by
  obtain ⟨h₁, h₂⟩ := one_sub_sq_mem_slitPlane_iff.1 (inv_pow z 2 ▸ hz)
  rw [← inv_pow, one_sub_sq_cpow h₁ h₂, one_sub_inv_cpow hz₀, one_add_inv_cpow hz₀ h₂]
  ring

/-- **The order symmetry** `𝑸^{-μ}_ν(z) = 𝑸^μ_ν(z)` for `z ≠ 0`, in particular on the cut plane
`ℂ \ (-∞, 1]` (DLMF 14.9.14), from Euler's transformation of `𝐅` (DLMF 15.8.1). -/
@[simp]
theorem olverLegendreQ_neg_order (ν μ : ℂ) {z : ℂ} (hz₀ : z ≠ 0) :
    olverLegendreQ ν (-μ) z = olverLegendreQ ν μ z := by
  by_cases hz : 1 - (z ^ 2)⁻¹ ∈ slitPlane
  swap
  · simp only [olverLegendreQ_of_one_sub_inv_sq_notMem_slitPlane ν _ hz]
  obtain ⟨hz₂, hz₁⟩ := sub_one_ne_zero_and_add_one_ne_zero hz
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

end Complex

/-! ### The associated Legendre equation -/

namespace TauCeti

open Complex

/-- The logarithmic derivative of `(z - 1)^{μ/2} (z + 1)^{μ/2} z^{-(ν+μ+1)}`. -/
private theorem hasDerivAt_sub_one_cpow_mul_add_one_cpow_mul_cpow (ν μ : ℂ) {z : ℂ}
    (hz : z - 1 ∈ slitPlane) :
    HasDerivAt (fun y => (y - 1) ^ (μ / 2) * (y + 1) ^ (μ / 2) * y ^ (-(ν + μ + 1)))
      ((z - 1) ^ (μ / 2) * (z + 1) ^ (μ / 2) * z ^ (-(ν + μ + 1)) *
        (μ * z / (z ^ 2 - 1) - (ν + μ + 1) / z)) z := by
  have hz₀ := mem_slitPlane_of_sub_one_mem_slitPlane hz
  have hz₁ := add_one_mem_slitPlane_of_sub_one_mem_slitPlane hz
  have hpow {f : ℂ → ℂ} (hf : HasDerivAt f 1 z) (hs : f z ∈ slitPlane) (s : ℂ) :
      HasDerivAt (fun y => f y ^ s) (f z ^ s * (s / f z)) z := by
    refine (hf.cpow_const hs).congr_deriv ?_
    rw [cpow_sub _ _ (slitPlane_ne_zero hs), cpow_one]
    ring
  refine (((hpow ((hasDerivAt_id' z).sub_const 1) hz _).fun_mul
    (hpow ((hasDerivAt_id' z).add_const 1) hz₁ _)).fun_mul
    (hpow (hasDerivAt_id' z) hz₀ _)).congr_deriv ?_
  rw [show z ^ 2 - 1 = (z - 1) * (z + 1) by ring]
  field_simp [slitPlane_ne_zero hz, slitPlane_ne_zero hz₁, slitPlane_ne_zero hz₀]
  ring

/-- **The associated Legendre equation in the variable `z⁻²`** (DLMF 14.21.1, 14.3.7, 15.10.1). Let
`z` lie in the cut plane `ℂ \ (-∞, 1]`, and let `u` be analytic at `t = z⁻²` and solve the
hypergeometric equation `t (1 - t) u′′ + (c - (a + b + 1) t) u′ - a b u = 0` there, with
`a = ν/2 + μ/2 + 1`, `b = ν/2 + μ/2 + 1/2`, `c = ν + 3/2`. Then
`w(z) = (z - 1)^{μ/2} (z + 1)^{μ/2} z^{-(ν+μ+1)} u(z⁻²)` solves the associated Legendre equation
`(1 - z²) w′′ - 2 z w′ + (ν (ν + 1) - μ² / (1 - z²)) w = 0` at `z`. -/
theorem legendreEquation_of_hypergeometricEquation_inv_sq {ν μ z : ℂ} {u : ℂ → ℂ}
    (hz : z - 1 ∈ slitPlane) (hu : AnalyticAt ℂ u ((z ^ 2)⁻¹))
    (h : (z ^ 2)⁻¹ * (1 - (z ^ 2)⁻¹) * deriv^[2] u ((z ^ 2)⁻¹) +
        (ν + 3 / 2 - (ν / 2 + μ / 2 + 1 + (ν / 2 + μ / 2 + 1 / 2) + 1) * (z ^ 2)⁻¹) *
          deriv u ((z ^ 2)⁻¹) -
        (ν / 2 + μ / 2 + 1) * (ν / 2 + μ / 2 + 1 / 2) * u ((z ^ 2)⁻¹) = 0) :
    let w : ℂ → ℂ := fun y =>
      (y - 1) ^ (μ / 2) * (y + 1) ^ (μ / 2) * y ^ (-(ν + μ + 1)) * u ((y ^ 2)⁻¹)
    (1 - z ^ 2) * deriv^[2] w z - 2 * z * deriv w z +
      (ν * (ν + 1) - μ ^ 2 / (1 - z ^ 2)) * w z = 0 := by
  intro w
  have hz₀ := slitPlane_ne_zero (mem_slitPlane_of_sub_one_mem_slitPlane hz)
  have hz₁ := slitPlane_ne_zero (add_one_mem_slitPlane_of_sub_one_mem_slitPlane hz)
  have hz' : z ^ 2 - 1 ≠ 0 := by
    rw [show z ^ 2 - 1 = (z - 1) * (z + 1) by ring]
    exact mul_ne_zero (slitPlane_ne_zero hz) hz₁
  have : 1 - z ^ 2 ≠ 0 := by rwa [← neg_ne_zero, neg_sub]
  have hp := (isOpen_setOf_sub_one_mem_slitPlane.eventually_mem hz).mono fun _ hy =>
    hasDerivAt_sub_one_cpow_mul_add_one_cpow_mul_cpow ν μ hy
  have hpa := analyticAt_iff_eventually_differentiableAt.2 (hp.mono fun _ hy => hy.differentiableAt)
  have hφa : AnalyticAt ℂ (fun y : ℂ => (y ^ 2)⁻¹) z :=
    AnalyticAt.inv (by fun_prop) (pow_ne_zero 2 hz₀)
  have hℓ : HasDerivAt (fun y : ℂ => μ * y / (y ^ 2 - 1) - (ν + μ + 1) / y)
      (-μ * (z ^ 2 + 1) / (z ^ 2 - 1) ^ 2 + (ν + μ + 1) / z ^ 2) z := by
    refine ((((hasDerivAt_id' z).const_mul μ).fun_div
      ((hasDerivAt_pow 2 z).sub_const 1) hz').fun_sub
      ((hasDerivAt_const z (ν + μ + 1)).fun_div (hasDerivAt_id' z) hz₀)).congr_deriv ?_
    field_simp
    ring
  have hφ {y : ℂ} (hy : y ≠ 0) : HasDerivAt (fun y : ℂ => (y ^ 2)⁻¹) (-2 / y ^ 3) y := by
    refine ((hasDerivAt_pow 2 y).fun_inv (pow_ne_zero 2 hy)).congr_deriv ?_
    field_simp
    ring
  have hφ' : HasDerivAt (deriv fun y : ℂ => (y ^ 2)⁻¹) (6 / z ^ 4) z := by
    have hd : HasDerivAt (fun y : ℂ => -2 / y ^ 3) (6 / z ^ 4) z := by
      refine ((hasDerivAt_const z (-2 : ℂ)).fun_div (hasDerivAt_pow 3 z)
        (pow_ne_zero 3 hz₀)).congr_deriv ?_
      field_simp
      ring
    exact hd.congr_of_eventuallyEq ((eventually_ne_nhds hz₀).mono fun y hy => (hφ hy).deriv)
  rw [Function.iterate_succ_apply, Function.iterate_one] at h ⊢
  simp only [w]
  rw [(hpa.hasDerivAt_deriv_mul_comp hφa hu).deriv,
    (hpa.deriv_mul_comp_eventuallyEq hφa hu).self_of_nhds]
  beta_reduce
  rw [(hasDerivAt_deriv_of_eventually_hasDerivAt_mul hp hℓ).deriv, hp.self_of_nhds.deriv,
    (hφ hz₀).deriv, hφ'.deriv]
  linear_combination (norm := skip)
    -4 / z ^ 2 * ((z - 1) ^ (μ / 2) * (z + 1) ^ (μ / 2) * z ^ (-(ν + μ + 1))) * h
  field_simp
  ring

end TauCeti

namespace Complex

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
