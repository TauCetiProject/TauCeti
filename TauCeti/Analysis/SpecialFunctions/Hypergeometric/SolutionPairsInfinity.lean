/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.AbelIdentity
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.SolutionPairs
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.Pow.Inversion
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss

/-!
# The pair of local solutions of the hypergeometric equation at `∞`

The hypergeometric equation (DLMF 15.10.1)

`z (1 − z) w'' + (c − (a + b + 1) z) w′ − a b w = 0`

has a regular singular point at `∞`, with exponents `a` and `b`. In regularized form, with
`𝐅 = Complex.regularizedGaussHGFun` and principal powers, its local solutions there (DLMF 15.10.6)
are

`z^{−a} 𝐅(a, a − c + 1; a − b + 1; 1/z)` and `z^{−b} 𝐅(b, b − c + 1; b − a + 1; 1/z)`,

where the series in `1/z` converge, that is, for `‖z‖ > 1`. This file proves, for all complex `a`,
`b`, `c`, that these functions are holomorphic and solve 15.10.1 on the part of the cut plane
`ℂ \ (−∞, 1] = {z | z − 1 ∈ slitPlane}` outside the closed unit disk, and computes their Wronskian

`𝒲{z^{−a} 𝐅(a, a − c + 1; a − b + 1; 1/z), z^{−b} 𝐅(b, b − c + 1; b − a + 1; 1/z)}`
`= (sin π(a − b) / π) z^{−c} (z − 1)^{c−a−b−1}`,

the regularized form of DLMF 15.10.7. So the pair is fundamental exactly when `a − b ∉ ℤ`, and then
every solution of 15.10.1 on a preconnected open subset of that set is a combination of the pair
with constant coefficients. For `ordinaryHypergeometric`, with `a − b + 1` and `b − a + 1` off the
poles of `Γ`, the Wronskian is `(a − b) z^{−c} (z − 1)^{c−a−b−1}` (DLMF 15.10.7).

## Main results

* `TauCeti.hypergeometricEquation_cpow_mul_comp_inv`: if `u` solves 15.10.1 at `1/z` for the
  parameters `(a, a − c + 1, a − b + 1)`, then `z^{−a} u(1/z)` solves it at `z` for `(a, b, c)`.
* `Complex.differentiableOn_cpow_neg_mul_regularizedGaussHGFun_inv`,
  `Complex.cpow_neg_mul_regularizedGaussHGFun_inv_ode`: the solutions at `∞`.
* `Complex.wronskian_cpow_neg_mul_regularizedGaussHGFun_inv`,
  `Complex.wronskian_cpow_neg_mul_regularizedGaussHGFun_inv_ne_zero_iff`,
  `Complex.wronskian_cpow_neg_mul_ordinaryHypergeometric_inv`: the Wronskian at `∞`.
* `IsOpen.exists_eq_mul_add_mul_regularizedGaussHGFun_inv_of_hypergeometricEquation`: the pair at
  `∞` spans the solutions for `a − b ∉ ℤ`.

## Implementation notes

With `t = 1/z`, the first solution is `z^{−a}` times the first solution `𝐅(a, B; C; t)` at `0` for
the parameters `(a, B, C) = (a, a − c + 1, a − b + 1)`, and on the slit plane the second is
`z^{−a}` times the second solution `t^{1−C} 𝐅(a − C + 1, B − C + 1; 2 − C; t)` at `0`, since
`(1/z)^{b−a} = z^{a−b}` there. The Wronskian is therefore `−z^{−2a−2}` times the Wronskian of the
pair at `0` (`Complex.wronskian_regularizedGaussHGFun_cpow_mul`) at `t`, and
`(1 − 1/z)^p = (z − 1)^p z^{−p}` (`Complex.one_sub_inv_cpow`) gives the printed
form. The restriction `‖z‖ > 1` is that of the series; the continuation to all of
`ℂ \ (−∞, 1]` needs the principal branch of `𝐅` off the disk.

The approach follows B. Braams, `lean-DLMF`,
<https://github.com/bjbraams/lean-DLMF>, file `DLMF/Hypergeometric/Basic/GaussEquation.lean`
(`iteratedDeriv_two_cpow_mul_recip`, `infinity_first_ode`, `infinity_wronskian`), adapted to the
regularized function and extended from `Re z > 1` to the cut plane outside the unit disk.

## References

* NIST *Digital Library of Mathematical Functions*, 15.10.1, 15.10.6–15.10.7,
  <https://dlmf.nist.gov/15.10>.
* G. E. Andrews, R. Askey and R. Roy, *Special Functions*, Cambridge University Press, 1999, §2.3,
  p. 77.
* R. Beals and R. Wong, *Special Functions: A Graduate Text*, Cambridge University Press, 2010,
  (8.2.6)–(8.2.8), pp. 268–269.
* N. M. Temme, *Special Functions: An Introduction to the Classical Functions of Mathematical
  Physics*, Wiley, 1996, §5.4, p. 115.
-/

public section

noncomputable section

open Complex Filter
open scoped Real Topology

namespace TauCeti

/-- The derivative of `w ↦ w^s u(w⁻¹)` at a point `z` of the slit plane. -/
private theorem hasDerivAt_cpow_mul_comp_inv {s z : ℂ} {u : ℂ → ℂ} (hz : z ∈ slitPlane)
    (hu : DifferentiableAt ℂ u z⁻¹) :
    HasDerivAt (fun w => w ^ s * u w⁻¹) (z ^ (s - 1) * (s * u z⁻¹ - z⁻¹ * deriv u z⁻¹)) z := by
  have hz₀ := slitPlane_ne_zero hz
  have hp := (hasDerivAt_id z).cpow_const (c := s) hz
  have hi := hu.hasDerivAt.comp z (hasDerivAt_inv hz₀)
  refine (hp.mul hi).congr_deriv ?_
  rw [id, Function.comp_apply, ← mul_cpow_sub_one hz₀ s]
  field_simp
  ring

/-- **The inversion `z ↦ 1/z`** of the hypergeometric equation (DLMF 15.10.1): if `u` is analytic at
`z⁻¹` and solves 15.10.1 there with parameters `(a, a − c + 1, a − b + 1)`, then
`w(z) = z^{−a} u(z⁻¹)` solves 15.10.1 at `z` with parameters `(a, b, c)`, for `z` in the slit
plane. -/
theorem hypergeometricEquation_cpow_mul_comp_inv {a b c z : ℂ} {u : ℂ → ℂ} (hz : z ∈ slitPlane)
    (hu : AnalyticAt ℂ u z⁻¹)
    (h : z⁻¹ * (1 - z⁻¹) * deriv^[2] u z⁻¹ +
        (a - b + 1 - (a + (a - c + 1) + 1) * z⁻¹) * deriv u z⁻¹ - a * (a - c + 1) * u z⁻¹ = 0) :
    z * (1 - z) * deriv^[2] (fun w => w ^ (-a) * u w⁻¹) z +
        (c - (a + b + 1) * z) * deriv (fun w => w ^ (-a) * u w⁻¹) z -
      a * b * (z ^ (-a) * u z⁻¹) = 0 := by
  have hz₀ := slitPlane_ne_zero hz
  have hev : ∀ᶠ w in 𝓝 z, w ∈ slitPlane ∧ AnalyticAt ℂ u w⁻¹ :=
    (isOpen_slitPlane.eventually_mem hz).and
      ((tendsto_inv₀ hz₀).eventually hu.eventually_analyticAt)
  have hd : deriv (fun w => w ^ (-a) * u w⁻¹) =ᶠ[𝓝 z]
      fun w => w ^ (-a - 1) * (-a * u w⁻¹ - w⁻¹ * deriv u w⁻¹) := by
    filter_upwards [hev] with w hw
    exact (hasDerivAt_cpow_mul_comp_inv hw.1 hw.2.differentiableAt).deriv
  have hi := hasDerivAt_inv hz₀
  have h2 : HasDerivAt (fun w => w ^ (-a - 1) * (-a * u w⁻¹ - w⁻¹ * deriv u w⁻¹))
      ((-a - 1) * z ^ (-a - 1 - 1) * (-a * u z⁻¹ - z⁻¹ * deriv u z⁻¹) +
        z ^ (-a - 1) * (-a * (deriv u z⁻¹ * -(z ^ 2)⁻¹) -
          (-(z ^ 2)⁻¹ * deriv u z⁻¹ + z⁻¹ * (deriv (deriv u) z⁻¹ * -(z ^ 2)⁻¹)))) z := by
    have hp := (hasDerivAt_id z).cpow_const (c := -a - 1) hz
    have hu₁ := hu.differentiableAt.hasDerivAt.comp z hi
    have hu₂ := hu.deriv.differentiableAt.hasDerivAt.comp z hi
    exact (hp.mul ((hu₁.const_mul (-a)).sub (hi.mul hu₂))).congr_deriv (by simp)
  rw [Function.iterate_succ_apply, Function.iterate_one] at h ⊢
  rw [hd.deriv_eq, h2.deriv, (hasDerivAt_cpow_mul_comp_inv hz hu.differentiableAt).deriv,
    ← mul_cpow_sub_one hz₀ (-a), ← mul_cpow_sub_one hz₀ (-a - 1)]
  generalize z ^ (-a - 1 - 1) = P
  obtain ⟨t, rfl⟩ : ∃ t, z = t⁻¹ := ⟨z⁻¹, (inv_inv z).symm⟩
  have ht : t ≠ 0 := by
    rintro rfl
    simp at hz₀
  simp only [inv_inv] at h ⊢
  field_simp
  linear_combination -P * t * h

end TauCeti

namespace Complex

/-- On the slit plane, `w^{−b} x = w^{−a} ((1/w)^{b−a} x)`. -/
private theorem cpow_neg_mul_eq_cpow_neg_mul_inv_cpow_mul {w : ℂ} (hw : w ∈ slitPlane)
    (a b x : ℂ) : w ^ (-b) * x = w ^ (-a) * (w⁻¹ ^ (b - a) * x) := by
  rw [inv_cpow _ _ (slitPlane_arg_ne_pi hw), ← cpow_neg, ← mul_assoc,
    ← cpow_add _ _ (slitPlane_ne_zero hw), show -a + -(b - a) = -b by ring]

/-- The first solution at `∞`, `z^{−a} 𝐅(a, a − c + 1; a − b + 1; 1/z)`, is holomorphic on the
part of the cut plane `ℂ \ (−∞, 1]` outside the closed unit disk. -/
theorem differentiableOn_cpow_neg_mul_regularizedGaussHGFun_inv (a b c : ℂ) :
    DifferentiableOn ℂ (fun w => w ^ (-a) * regularizedGaussHGFun a (a - c + 1) (a - b + 1) w⁻¹)
      {z | z - 1 ∈ slitPlane ∧ 1 < ‖z‖} := by
  intro z hz
  have hzs := mem_slitPlane_of_sub_one_mem_slitPlane hz.1
  have ht₁ : ‖z⁻¹‖ < 1 := by simpa using inv_lt_one_of_one_lt₀ hz.2
  exact (((hasDerivAt_id z).cpow_const (c := -a) hzs).differentiableAt.mul
    ((analyticAt_regularizedGaussHGFun _ _ _ ht₁).differentiableAt.comp z
      (differentiableAt_inv (slitPlane_ne_zero hzs)))).differentiableWithinAt

/-- **The first solution at `∞`** (DLMF 15.10.6): on the cut plane `ℂ \ (−∞, 1]` outside the closed
unit disk, `w = z^{−a} 𝐅(a, a − c + 1; a − b + 1; 1/z)` satisfies the hypergeometric equation
`z (1 − z) w'' + (c − (a + b + 1) z) w′ − a b w = 0`, for all complex `a`, `b`, `c`. Exchanging
`a` and `b` gives the second solution `z^{−b} 𝐅(b, b − c + 1; b − a + 1; 1/z)`, since the equation
is symmetric in `a` and `b`. -/
theorem cpow_neg_mul_regularizedGaussHGFun_inv_ode (a b c : ℂ) {z : ℂ} (hz : z - 1 ∈ slitPlane)
    (hz₁ : 1 < ‖z‖) :
    z * (1 - z) *
        deriv^[2] (fun w => w ^ (-a) * regularizedGaussHGFun a (a - c + 1) (a - b + 1) w⁻¹) z +
      (c - (a + b + 1) * z) *
        deriv (fun w => w ^ (-a) * regularizedGaussHGFun a (a - c + 1) (a - b + 1) w⁻¹) z -
      a * b * (z ^ (-a) * regularizedGaussHGFun a (a - c + 1) (a - b + 1) z⁻¹) = 0 := by
  have ht₁ : ‖z⁻¹‖ < 1 := by simpa using inv_lt_one_of_one_lt₀ hz₁
  exact TauCeti.hypergeometricEquation_cpow_mul_comp_inv
    (mem_slitPlane_of_sub_one_mem_slitPlane hz) (analyticAt_regularizedGaussHGFun _ _ _ ht₁)
    (regularizedGaussHGFun_ode _ _ _ ht₁)

/-- **The Wronskian of the regularized pair at `∞`** (DLMF 15.10.7 in regularized form): on the cut
plane `ℂ \ (−∞, 1]` outside the closed unit disk, for all complex `a`, `b`, `c`,
`𝒲{z^{−a} 𝐅(a, a − c + 1; a − b + 1; 1/z), z^{−b} 𝐅(b, b − c + 1; b − a + 1; 1/z)}`
`= (sin π(a − b) / π) z^{−c} (z − 1)^{c−a−b−1}`. -/
theorem wronskian_cpow_neg_mul_regularizedGaussHGFun_inv (a b c : ℂ) {z : ℂ}
    (hz : z - 1 ∈ slitPlane) (hz₁ : 1 < ‖z‖) :
    z ^ (-a) * regularizedGaussHGFun a (a - c + 1) (a - b + 1) z⁻¹ *
          deriv (fun w => w ^ (-b) * regularizedGaussHGFun b (b - c + 1) (b - a + 1) w⁻¹) z -
        deriv (fun w => w ^ (-a) * regularizedGaussHGFun a (a - c + 1) (a - b + 1) w⁻¹) z *
          (z ^ (-b) * regularizedGaussHGFun b (b - c + 1) (b - a + 1) z⁻¹) =
      sin (π * (a - b)) / π * z ^ (-c) * (z - 1) ^ (c - a - b - 1) := by
  have hzs := mem_slitPlane_of_sub_one_mem_slitPlane hz
  have hz₀ := slitPlane_ne_zero hzs
  have ht := inv_mem_slitPlane_iff.mpr hzs
  have ht₁ : ‖z⁻¹‖ < 1 := by simpa using inv_lt_one_of_one_lt₀ hz₁
  -- the pair at `0` for the parameters `(a, a − c + 1, a − b + 1)`, at `1/z`
  have h0 := wronskian_regularizedGaussHGFun_cpow_mul a (a - c + 1) (a - b + 1) ht ht₁
  have hpow : z⁻¹ ^ (-(a - b + 1)) = z ^ (a - b + 1) := by
    rw [inv_cpow _ _ (slitPlane_arg_ne_pi hzs), cpow_neg, inv_inv]
  rw [show a - (a - b + 1) + 1 = b by ring, show a - c + 1 - (a - b + 1) + 1 = b - c + 1 by ring,
    show 2 - (a - b + 1) = b - a + 1 by ring, show 1 - (a - b + 1) = b - a by ring,
    show a - b + 1 - a - (a - c + 1) - 1 = c - a - b - 1 by ring, mul_add, mul_one, sin_add_pi,
    hpow, one_sub_inv_cpow hz₀] at h0
  -- the second function is `z^{−a}` times the second solution at `0`, evaluated at `1/z`
  have hev : (fun w => w ^ (-b) * regularizedGaussHGFun b (b - c + 1) (b - a + 1) w⁻¹) =ᶠ[𝓝 z]
      fun w =>
        w ^ (-a) * (w⁻¹ ^ (b - a) * regularizedGaussHGFun b (b - c + 1) (b - a + 1) w⁻¹) := by
    filter_upwards [isOpen_slitPlane.eventually_mem hzs] with w hw
    exact cpow_neg_mul_eq_cpow_neg_mul_inv_cpow_mul hw a b _
  have hg₂ : DifferentiableAt ℂ
      (fun w => w ^ (b - a) * regularizedGaussHGFun b (b - c + 1) (b - a + 1) w) z⁻¹ :=
    ((hasDerivAt_id _).cpow_const (c := b - a) ht).differentiableAt.mul
      (analyticAt_regularizedGaussHGFun _ _ _ ht₁).differentiableAt
  rw [hev.deriv_eq, cpow_neg_mul_eq_cpow_neg_mul_inv_cpow_mul hzs a b,
    (TauCeti.hasDerivAt_cpow_mul_comp_inv hzs hg₂).deriv,
    (TauCeti.hasDerivAt_cpow_mul_comp_inv hzs
      (analyticAt_regularizedGaussHGFun _ _ _ ht₁).differentiableAt).deriv]
  have key :
      z ^ (-a) * z ^ (-a - 1) * z ^ (a - b + 1) * z ^ (-(c - a - b - 1)) = z ^ (-c) * z := by
    rw [← cpow_add _ _ hz₀, ← cpow_add _ _ hz₀, ← cpow_add _ _ hz₀,
      ← TauCeti.cpow_add_one_of_ne_zero hz₀]
    ring_nf
  have hzi : z * z⁻¹ = 1 := mul_inv_cancel₀ hz₀
  linear_combination (-(z ^ (-a) * z ^ (-a - 1) * z⁻¹)) * h0
    + (sin (π * (a - b)) / π * z⁻¹ * (z - 1) ^ (c - a - b - 1)) * key
    + (sin (π * (a - b)) / π * z ^ (-c) * (z - 1) ^ (c - a - b - 1)) * hzi

/-- The Wronskian of the regularized pair at `∞` does not vanish at a point of the cut plane
`ℂ \ (−∞, 1]` outside the closed unit disk exactly when `a − b ∉ ℤ`. -/
theorem wronskian_cpow_neg_mul_regularizedGaussHGFun_inv_ne_zero_iff (a b : ℂ) {c z : ℂ}
    (hz : z - 1 ∈ slitPlane) (hz₁ : 1 < ‖z‖) :
    z ^ (-a) * regularizedGaussHGFun a (a - c + 1) (a - b + 1) z⁻¹ *
          deriv (fun w => w ^ (-b) * regularizedGaussHGFun b (b - c + 1) (b - a + 1) w⁻¹) z -
        deriv (fun w => w ^ (-a) * regularizedGaussHGFun a (a - c + 1) (a - b + 1) w⁻¹) z *
          (z ^ (-b) * regularizedGaussHGFun b (b - c + 1) (b - a + 1) z⁻¹) ≠ 0 ↔
      ∀ n : ℤ, a - b ≠ n := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [wronskian_cpow_neg_mul_regularizedGaussHGFun_inv a b c hz hz₁, Ne, mul_eq_zero,
    mul_eq_zero, div_eq_zero_iff, sin_eq_zero_iff]
  simp only [cpow_eq_zero_iff, slitPlane_ne_zero (mem_slitPlane_of_sub_one_mem_slitPlane hz),
    slitPlane_ne_zero hz, false_and, hπ, or_false, not_exists]
  exact forall_congr' fun n => not_congr (by rw [mul_comm, mul_left_inj' hπ])

/-- **The Wronskian of the pair at `∞`** (DLMF 15.10.7): if neither `a − b + 1` nor `b − a + 1` is a
nonpositive integer, then on the cut plane `ℂ \ (−∞, 1]` outside the closed unit disk
`𝒲{z^{−a} F(a, a − c + 1; a − b + 1; 1/z), z^{−b} F(b, b − c + 1; b − a + 1; 1/z)}`
`= (a − b) z^{−c} (z − 1)^{c−a−b−1}`. -/
theorem wronskian_cpow_neg_mul_ordinaryHypergeometric_inv {a b c z : ℂ}
    (hab : ∀ k : ℕ, a - b + 1 ≠ -k) (hba : ∀ k : ℕ, b - a + 1 ≠ -k)
    (hz : z - 1 ∈ slitPlane) (hz₁ : 1 < ‖z‖) :
    z ^ (-a) * ordinaryHypergeometric a (a - c + 1) (a - b + 1) z⁻¹ *
          deriv (fun w => w ^ (-b) * ordinaryHypergeometric b (b - c + 1) (b - a + 1) w⁻¹) z -
        deriv (fun w => w ^ (-a) * ordinaryHypergeometric a (a - c + 1) (a - b + 1) w⁻¹) z *
          (z ^ (-b) * ordinaryHypergeometric b (b - c + 1) (b - a + 1) z⁻¹) =
      (a - b) * z ^ (-c) * (z - 1) ^ (c - a - b - 1) := by
  have hΓ := Gamma_ne_zero hab
  have hΓ₂ := Gamma_ne_zero hba
  have hF : (fun w => w ^ (-a) * ordinaryHypergeometric a (a - c + 1) (a - b + 1) w⁻¹) =
      fun w => Gamma (a - b + 1) *
        (w ^ (-a) * regularizedGaussHGFun a (a - c + 1) (a - b + 1) w⁻¹) :=
    funext fun w => by rw [← ordinaryHypergeometric_div_Gamma_eq hab]; field_simp
  have hG : (fun w => w ^ (-b) * ordinaryHypergeometric b (b - c + 1) (b - a + 1) w⁻¹) =
      fun w => Gamma (b - a + 1) *
        (w ^ (-b) * regularizedGaussHGFun b (b - c + 1) (b - a + 1) w⁻¹) :=
    funext fun w => by rw [← ordinaryHypergeometric_div_Gamma_eq hba]; field_simp
  have hFz := congrFun hF z
  have hGz := congrFun hG z
  have hW := wronskian_cpow_neg_mul_regularizedGaussHGFun_inv a b c hz hz₁
  -- `sin π(a − b) / π = (a − b) / (Γ(a − b + 1) Γ(b − a + 1))`
  have hs := one_sub_mul_inv_Gamma_mul_inv_Gamma_two_sub (a - b + 1)
  rw [show 2 - (a - b + 1) = b - a + 1 by ring, mul_add, mul_one, sin_add_pi] at hs
  have hΓΓ : Gamma (a - b + 1) * Gamma (b - a + 1) * (sin (π * (a - b)) / π) = a - b := by
    rw [← neg_neg (sin _ / _), ← neg_div, ← hs]
    field_simp
    ring
  rw [hF, hG, deriv_const_mul_field', deriv_const_mul_field']
  rw [hFz, hGz]
  linear_combination Gamma (a - b + 1) * Gamma (b - a + 1) * hW +
    z ^ (-c) * (z - 1) ^ (c - a - b - 1) * hΓΓ

/-- **The regularized pair at `∞` spans the solutions** for `a − b ∉ ℤ`: on a preconnected open set
`U` in the cut plane `ℂ \ (−∞, 1]` outside the closed unit disk, every holomorphic solution `w` of
the hypergeometric equation (DLMF 15.10.1) is
`A z^{−a} 𝐅(a, a − c + 1; a − b + 1; 1/z) + B z^{−b} 𝐅(b, b − c + 1; b − a + 1; 1/z)` with
constants `A`, `B`. -/
theorem _root_.IsOpen.exists_eq_mul_add_mul_regularizedGaussHGFun_inv_of_hypergeometricEquation
    {a b c : ℂ} {U : Set ℂ} {w : ℂ → ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hUs : U ⊆ {z | z - 1 ∈ slitPlane ∧ 1 < ‖z‖}) (hab : ∀ n : ℤ, a - b ≠ n)
    (hw : DifferentiableOn ℂ w U)
    (hw' : ∀ z ∈ U, z * (1 - z) * deriv (deriv w) z + (c - (a + b + 1) * z) * deriv w z -
      a * b * w z = 0) :
    ∃ A B : ℂ, ∀ z ∈ U,
      w z = A * (z ^ (-a) * regularizedGaussHGFun a (a - c + 1) (a - b + 1) z⁻¹) +
        B * (z ^ (-b) * regularizedGaussHGFun b (b - c + 1) (b - a + 1) z⁻¹) := by
  obtain rfl | ⟨z₀, hz₀⟩ := U.eq_empty_or_nonempty
  · exact ⟨0, 0, fun z hz => hz.elim⟩
  refine hU.exists_eq_mul_add_mul_of_hypergeometricEquation hUc
    ((differentiableOn_cpow_neg_mul_regularizedGaussHGFun_inv a b c).mono hUs)
    ((differentiableOn_cpow_neg_mul_regularizedGaussHGFun_inv b a c).mono hUs) hw
    (fun z hz => ?_) (fun z hz => ?_) hw' hz₀
    ((wronskian_cpow_neg_mul_regularizedGaussHGFun_inv_ne_zero_iff a b (hUs hz₀).1
      (hUs hz₀).2).mpr hab)
  · have h := cpow_neg_mul_regularizedGaussHGFun_inv_ode a b c (hUs hz).1 (hUs hz).2
    rwa [Function.iterate_succ_apply, Function.iterate_one] at h
  · -- the equation is symmetric in `a` and `b`
    have h := cpow_neg_mul_regularizedGaussHGFun_inv_ode b a c (hUs hz).1 (hUs hz).2
    rw [Function.iterate_succ_apply, Function.iterate_one] at h
    linear_combination h

end Complex
