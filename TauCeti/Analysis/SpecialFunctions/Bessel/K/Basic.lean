/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.ComplexI
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import TauCeti.Analysis.Complex.IntegerCompl
import TauCeti.Analysis.SpecialFunctions.Bessel.HalfOrder
import TauCeti.Analysis.SpecialFunctions.Gamma.Reciprocal.Reflection
import TauCeti.Analysis.SpecialFunctions.Pow.TwoDivPi
import TauCeti.Analysis.SpecialFunctions.Trigonometric.DivSinPi
import TauCeti.Analysis.SpecialFunctions.Trigonometric.TwoMulIntMulPi

/-!
# The modified Bessel function `K_ν` of a complex argument

For a complex order `ν` that is not an integer, the modified Bessel function of the second kind
(Macdonald's function) is

`K_ν(z) = ½π (I_{−ν}(z) − I_ν(z)) / sin νπ`          (DLMF 10.27.4),

and, for `z ≠ 0`, at an integer order `n` it is

`K_n(z) = ½ (−1)^{n−1} (∂_ν I_ν(z)|_{ν=n} + ∂_ν I_ν(z)|_{ν=−n})`          (DLMF 10.27.5),

with the principal power in `Complex.besselI`. The Lean definition uses totalized `deriv`: at
`z = 0`, `deriv` in the order returns `0` everywhere, including its default value at `ν = 0`,
where `I_ν(0)` is discontinuous. Thus `K_n(0) = 0`. As for `Complex.besselY`, the two cases glue
together: for `z ≠ 0`, the numerator `I_{−ν}(z) − I_ν(z)` vanishes at each integer `n`, and
`sin νπ` has a simple zero there. The integer value of `K_ν(z)` is `π/2` times the ratio of their
slopes, giving the holomorphic extension with value 10.27.5. Thus `ν ↦ K_ν(z)` is entire.
For `z ≠ 0`, the product identity `I_ν K_{ν+1} + I_{ν+1} K_ν = 1/z` extends from noninteger to
integer orders by continuity. At `z = 0`, `K_ν(0) = 0` is checked separately, as is the product
identity with the totalized value `1/0 = 0`.

The recurrences DLMF 10.29.1–10.29.2 for `K_ν` follow from those of `I_{±ν}` off the integers,
and extend to integer orders by continuity in `ν`. At an integer order, the derivative of
`K_n(z)` in `z` is computed by exchanging the derivatives in `z` and in `ν` of the jointly
analytic `(ν, z) ↦ I_ν(z)`. This gives the derivative of `K_ν` on the slit plane for every order,
hence the holomorphy of `K_ν` there and the modified Bessel equation DLMF 10.25.1.

## Main definitions

* `Complex.besselK`: the modified Bessel function `K_ν(z)`.

## Main results

* `Complex.besselK_eq_div_sin`, `Complex.besselK_intCast`: the values 10.27.4 off the integers
  and 10.27.5 at the integers.
* `Complex.besselK_neg`: `K_{−ν} = K_ν` (DLMF 10.27.3).
* `Complex.besselK_zero_right`: `K_ν(0) = 0`, a junk value.
* `Complex.differentiable_besselK_left`: for every `z`, `ν ↦ K_ν(z)` is entire.
* `Complex.besselI_mul_besselI_neg_sub_one_sub`,
  `Complex.besselI_mul_deriv_besselI_neg_sub`: the Wronskian
  `𝒲{I_ν, I_{−ν}} = I_ν I′_{−ν} − I′_ν I_{−ν} = −2 sin(νπ)/(πz)` (DLMF 10.28.1), in the cross
  product form `I_ν I_{−ν−1} − I_{ν+1} I_{−ν}` for every `z`, and on the slit plane.
* `Complex.besselI_mul_besselK_add`: `I_ν K_{ν+1} + I_{ν+1} K_ν = 1/z` (DLMF 10.28.2), for every
  order and argument.
* `Complex.besselK_sub_one_sub_besselK_add_one`, `Complex.besselK_sub_one_add_besselK_add_one`:
  `K_{ν−1} − K_{ν+1} = −(2ν/z) K_ν` and `K_{ν−1} + K_{ν+1} = −2 K′_ν` (DLMF 10.29.1 for
  `e^{νπi} K_ν`), for every order.
* `Complex.hasDerivAt_besselK`, `Complex.hasDerivAt_besselK'`, `Complex.deriv_besselK`:
  `K′_ν = (ν/z) K_ν − K_{ν+1} = −K_{ν−1} − (ν/z) K_ν` on the slit plane (DLMF 10.29.2).
* `Complex.analyticOnNhd_besselK`: `K_ν` is holomorphic on the slit plane.
* `Complex.besselK_ode`: the modified Bessel equation DLMF 10.25.1 for `K_ν`, for every order.
* `Complex.besselK_mul_deriv_besselI_sub`: the Wronskian `𝒲{K_ν, I_ν} = 1/z` (DLMF 10.28.2).
* `Complex.hasDerivAt_cpow_mul_besselK`, `Complex.hasDerivAt_cpow_neg_mul_besselK`: the
  derivatives of `z^{±ν} K_ν(z)` (DLMF 10.29.4 with `k = 1`).
* `Complex.besselK_one_half`: `K_{1/2}(z) = (π/(2z))^{1/2} e^{−z}` off the negative real axis
  (DLMF 10.39.2).

## References

* *NIST Digital Library of Mathematical Functions*, §§10.25, 10.27, 10.28, 10.29 and 10.39,
  <https://dlmf.nist.gov/10.27>.
* N. M. Temme, *Special Functions: An Introduction to the Classical Functions of Mathematical
  Physics*, Wiley, 1996, (9.25)–(9.31), pp. 232–233, and (9.34)–(9.36), p. 234.
* N. N. Lebedev, *Special Functions and Their Applications*, Dover, 1972, (5.7.1)–(5.7.5),
  pp. 108–109.
* G. E. Andrews, R. Askey and R. Roy, *Special Functions*, Cambridge University Press, 1999,
  (4.12.1)–(4.12.3), pp. 222–223.

The statements follow B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/Bessel/Basic/SecondKind.lean` (`besselK_eq_dslope`, `wronskian_besselI_neg`,
`besselK_mul_besselI_succ_add`, `besselK_neg`); the removable singularities at the integers are
handled by `Complex.differentiable_of_eq_div_sin`, shared with Tau Ceti's `Complex.besselY`.
The recurrences and the derivative of `K_ν` follow the proofs of the same facts for
`Complex.besselY`. The constancy argument for the product of regularized `₀F₁` series in
`besselI_mul_besselI_neg_sub_one_sub` follows B. Braams'
`Complex.regularizedHGFun_zero_singleton_mul_sub_mul`.
-/

public section

noncomputable section

open Filter Set
open scoped Real Topology

namespace Complex

open scoped Classical in
/-- The modified Bessel function `K_ν(z)`: DLMF 10.27.4 off the integers, and DLMF 10.27.5,
`K_n = ½ (−1)^{n−1} (∂_ν I_ν|_{ν=n} + ∂_ν I_ν|_{ν=−n})`, at an integer order `n`, with `(−1)^{n−1}`
written `−cos(nπ)`. This is the classical formula for `z ≠ 0`; at `z = 0`, totalized `deriv`
gives `K_n(0) = 0`, even though the order derivative of `I_ν(0)` does not exist at `ν = 0`. -/
@[pp_nodot]
def besselK (ν z : ℂ) : ℂ :=
  if ∃ n : ℤ, (n : ℂ) = ν then
    -cos (ν * π) / 2 * (deriv (fun μ => besselI μ z) ν + deriv (fun μ => besselI μ z) (-ν))
  else (π : ℂ) / 2 * (besselI (-ν) z - besselI ν z) / sin (ν * π)

/-- Off the integers, `K_ν(z) = ½π (I_{−ν}(z) − I_ν(z)) / sin νπ` (DLMF 10.27.4). -/
theorem besselK_eq_div_sin {ν : ℂ} (hν : ∀ n : ℤ, ν ≠ n) (z : ℂ) :
    besselK ν z = π / 2 * (besselI (-ν) z - besselI ν z) / sin (ν * π) := by
  rw [besselK, ite_eq_right]
  rintro ⟨n, rfl⟩
  exact hν n rfl

/-- At an integer order, `K_n(z) = ½ (−1)^{n−1} (∂_ν I_ν(z)|_{ν=n} + ∂_ν I_ν(z)|_{ν=−n})`
(DLMF 10.27.5 for `z ≠ 0`). The identity holds for all `z` with Lean’s totalized `deriv`; at
`z = 0` the derivatives and `K_n(0)` are `0`. -/
theorem besselK_intCast (n : ℤ) (z : ℂ) :
    besselK n z = -(-1) ^ n / 2 *
      (deriv (fun μ => besselI μ z) n + deriv (fun μ => besselI μ z) (-n)) := by
  rw [besselK, ite_eq_left ⟨n, rfl⟩, cos_int_mul_pi]

/-- `K_ν` is even in the order: `K_{−ν}(z) = K_ν(z)` (DLMF 10.27.3), for every `ν` and `z`. -/
@[simp]
theorem besselK_neg (ν z : ℂ) : besselK (-ν) z = besselK ν z := by
  have hiff : (∃ n : ℤ, (n : ℂ) = -ν) ↔ ∃ n : ℤ, (n : ℂ) = ν :=
    ⟨fun ⟨n, hn⟩ => ⟨-n, by push_cast; rw [hn, neg_neg]⟩,
      fun ⟨n, hn⟩ => ⟨-n, by push_cast; rw [hn]⟩⟩
  by_cases h : ∃ n : ℤ, (n : ℂ) = ν
  · simp [besselK, hiff, h, add_comm]
  · simp [besselK, hiff, h]
    ring

/-- At `z = 0`, `K_ν(0) = 0` for every order: a junk value, since `K_ν` has a singularity at
`0` (DLMF 10.30.2–10.30.3). -/
@[simp]
theorem besselK_zero_right (ν : ℂ) : besselK ν 0 = 0 := by
  by_cases h : ∃ n : ℤ, (n : ℂ) = ν
  · simp only [besselK, ite_eq_left h, deriv_besselI_left_zero, add_zero, mul_zero]
  · have hν : ν ≠ 0 := fun h0 => h ⟨0, by rw [h0, Int.cast_zero]⟩
    simp [besselK, h, hν]

/-- `K_ν(z)` is an entire function of the order `ν`: for `z ≠ 0`, the quotient DLMF 10.27.4 has
removable singularities at the integers, where its values are DLMF 10.27.5; at `z = 0` it is
the junk value `0`. -/
theorem differentiable_besselK_left (z : ℂ) : Differentiable ℂ fun ν => besselK ν z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp only [besselK_zero_right]
    exact differentiable_const 0
  have hI := differentiable_besselI_left hz
  refine differentiable_of_eq_div_sin (f := fun μ => π / 2 * (besselI (-μ) z - besselI μ z))
    (((hI.comp differentiable_neg).sub hI).const_mul _) (fun n => ?_)
    (fun ν hν => besselK_eq_div_sin hν z) (fun n => ?_)
  · rw [besselI_neg_int, sub_self, mul_zero]
  -- At an integer `n`, the ratio of the slopes is l'Hôpital's value DLMF 10.27.5.
  have hf' : HasDerivAt (fun μ => π / 2 * (besselI (-μ) z - besselI μ z))
      (π / 2 * (deriv (fun μ => besselI μ z) (-n) * (-1) - deriv (fun μ => besselI μ z) n)) n :=
    (((hI _).hasDerivAt.comp (n : ℂ) (hasDerivAt_neg (n : ℂ))).sub (hI n).hasDerivAt).const_mul _
  rw [hf'.deriv, besselK_intCast]
  field_simp
  ring

/-! ### Wronskians -/

/-- The Wronskian of `I_ν` and `I_{−ν}` (DLMF 10.28.1) in cross-product form:
`I_ν(z) I_{−ν−1}(z) − I_{ν+1}(z) I_{−ν}(z) = −2 sin(νπ)/(πz)`, for every `ν` and `z`; at `z = 0`
both sides vanish. -/
theorem besselI_mul_besselI_neg_sub_one_sub (ν z : ℂ) :
    besselI ν z * besselI (-ν - 1) z - besselI (ν + 1) z * besselI (-ν) z =
      -2 * sin (ν * π) / (π * z) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp only [besselI_zero, mul_zero, div_zero]
    split_ifs <;> simp_all
  -- The product `𝐅(ν + 1; x) 𝐅(−ν; x) − x 𝐅(ν + 2; x) 𝐅(1 − ν; x)` of regularized `₀F₁`
  -- series has derivative zero, so it equals its value `Γ(ν + 1)⁻¹ Γ(−ν)⁻¹` at `x = 0`.
  have hd := hasDerivAt_regularizedHGFun_zero_singleton
  have hΦ (w : ℂ) : HasDerivAt (fun x => regularizedHGFun 0 {ν + 1} x *
      regularizedHGFun 0 {-ν} x - x * (regularizedHGFun 0 {ν + 2} x *
        regularizedHGFun 0 {1 - ν} x)) 0 w := by
    have h := ((hd (ν + 1) w).mul (hd (-ν) w)).sub
      ((hasDerivAt_id' w).mul ((hd (ν + 2) w).mul (hd (1 - ν) w)))
    have c₁ := regularizedHGFun_zero_singleton_eq_mul_add_mul (ν + 1) w
    have c₂ := regularizedHGFun_zero_singleton_eq_mul_add_mul (-ν) w
    -- Put all shifted orders in the same polynomial normal form before cancellation.
    ring_nf at h c₁ c₂ ⊢
    simp only [Pi.mul_apply] at h
    refine h.congr_deriv ?_
    linear_combination regularizedHGFun 0 {2 + ν} w * c₂ + regularizedHGFun 0 {1 - ν} w * c₁
  have hS := is_const_of_deriv_eq_zero (fun w => (hΦ w).differentiableAt)
    (fun w => (hΦ w).deriv) ((z / 2) ^ 2) 0
  simp only [zero_mul, sub_zero, regularizedHGFun_zero, regularizedHGFunCoeff_zero_singleton,
    Nat.factorial_zero, Nat.cast_one, one_mul, Nat.cast_zero, add_zero] at hS
  have hΓ := inv_Gamma_mul_inv_Gamma_one_sub (ν + 1)
  simp only [sub_add_eq_sub_sub, sub_sub_cancel_left, mul_add, mul_one, sin_add_pi] at hΓ
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  have hp₁ : (z / 2) ^ ν * (z / 2) ^ (-ν - 1) = 2 / z := by
    rw [← cpow_add _ _ hz2]
    simp only [← add_sub_assoc, add_neg_cancel, zero_sub, cpow_neg_one, inv_div]
  have hp₂ : (z / 2) ^ (ν + 1) * (z / 2) ^ (-ν) = 2 / z * (z / 2) ^ 2 := by
    rw [← cpow_add _ _ hz2]
    simp only [add_neg_cancel_comm, cpow_one]
    field_simp
  simp only [besselI_def]
  -- Match the shifted orders used in the constant product identity.
  simp only [sub_add_cancel, add_assoc, one_add_one_eq_two, neg_add_eq_sub]
  rw [mul_comm ν]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  calc
    _ = 2 / z * (regularizedHGFun 0 {ν + 1} ((z / 2) ^ 2) *
        regularizedHGFun 0 {-ν} ((z / 2) ^ 2) - (z / 2) ^ 2 *
        (regularizedHGFun 0 {ν + 2} ((z / 2) ^ 2) *
          regularizedHGFun 0 {1 - ν} ((z / 2) ^ 2))) := by
      linear_combination
        (regularizedHGFun 0 {ν + 1} ((z / 2) ^ 2) * regularizedHGFun 0 {-ν} ((z / 2) ^ 2)) * hp₁ -
        (regularizedHGFun 0 {ν + 2} ((z / 2) ^ 2) * regularizedHGFun 0 {1 - ν} ((z / 2) ^ 2)) * hp₂
    _ = 2 / z * ((Gamma (ν + 1))⁻¹ * (Gamma (-ν))⁻¹) := by rw [hS]
    _ = _ := by rw [hΓ]; field_simp

/-- **DLMF 10.28.1**, the Wronskian `𝒲{I_ν, I_{−ν}} = I_ν I′_{−ν} − I′_ν I_{−ν} = −2 sin(νπ)/(πz)`
on the slit plane. -/
theorem besselI_mul_deriv_besselI_neg_sub (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    besselI ν z * deriv (besselI (-ν)) z - deriv (besselI ν) z * besselI (-ν) z =
      -2 * sin (ν * π) / (π * z) := by
  rw [(hasDerivAt_besselI' (-ν) hz).deriv, deriv_besselI ν hz,
    ← besselI_mul_besselI_neg_sub_one_sub ν z]
  ring

/-- **DLMF 10.28.2**: `I_ν(z) K_{ν+1}(z) + I_{ν+1}(z) K_ν(z) = 1/z`, for every order `ν` and every
`z`; at `z = 0` both sides vanish. -/
theorem besselI_mul_besselK_add (ν z : ℂ) :
    besselI ν z * besselK (ν + 1) z + besselI (ν + 1) z * besselK ν z = 1 / z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have hI := differentiable_besselI_left hz
  have hK := differentiable_besselK_left z
  have h₁ := (differentiable_id (𝕜 := ℂ)).add_const (1 : ℂ)
  have hf : Continuous fun ν => besselI ν z * besselK (ν + 1) z + besselI (ν + 1) z * besselK ν z :=
    ((hI.continuous.mul (hK.comp h₁).continuous).add ((hI.comp h₁).continuous.mul hK.continuous))
  refine congrFun (hf.ext_on dense_integerComplement continuous_const fun c hc => ?_) ν
  dsimp only
  have hc' : ∀ n : ℤ, c ≠ n := fun n hn => (mem_integerComplement_iff.mp hc) ⟨n, hn.symm⟩
  have hc₁ : ∀ n : ℤ, c + 1 ≠ n := fun n hn =>
    (mem_integerComplement_iff.mp ((add_intCast_mem_integerComplement 1).mpr hc))
      ⟨n, by simpa using hn.symm⟩
  have hs : sin (c * π) ≠ 0 := by
    rw [mul_comm]
    exact sin_pi_mul_ne_zero hc
  have hW := besselI_mul_besselI_neg_sub_one_sub c z
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  simp only [besselK_eq_div_sin hc', besselK_eq_div_sin hc₁, add_mul, one_mul, sin_add_pi,
    neg_add, sub_eq_add_neg] at hW ⊢
  field_simp at hW ⊢
  linear_combination (-1 : ℂ) * hW

/-! ### Recurrences and the derivative of `K_ν` -/

/-- The first identity of DLMF 10.29.1 for `K_ν`, after dividing out `e^{νπi}`:
`K_{ν−1}(z) − K_{ν+1}(z) = −(2ν/z) K_ν(z)`, for every order `ν` and every `z`. -/
theorem besselK_sub_one_sub_besselK_add_one (ν z : ℂ) :
    besselK (ν - 1) z - besselK (ν + 1) z = -(2 * ν / z * besselK ν z) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have hK := (differentiable_besselK_left z).continuous
  refine congrFun (Continuous.ext_on
    (f := fun ν => besselK (ν - 1) z - besselK (ν + 1) z)
    (g := fun ν => -(2 * ν / z * besselK ν z)) dense_integerComplement
    ((hK.comp (continuous_sub_right 1)).sub (hK.comp (continuous_id.add continuous_const)))
    (((continuous_const.mul continuous_id).div_const z).mul hK).neg fun c hc => ?_) ν
  have hc' : ∀ n : ℤ, c ≠ n := fun n hn => (mem_integerComplement_iff.mp hc) ⟨n, hn.symm⟩
  have hc₁ : ∀ n : ℤ, c + 1 ≠ n := fun n hn =>
    (mem_integerComplement_iff.mp ((add_intCast_mem_integerComplement 1).mpr hc))
      ⟨n, by simpa using hn.symm⟩
  have hc₂ : ∀ n : ℤ, c - 1 ≠ n := fun n hn =>
    (mem_integerComplement_iff.mp ((add_intCast_mem_integerComplement (-1)).mpr hc))
      ⟨n, by simpa [sub_eq_add_neg] using hn.symm⟩
  have hs : sin (π * c) ≠ 0 := sin_pi_mul_ne_zero hc
  have h₁ := two_mul_self_mul_besselI c z
  have h₂ := two_mul_self_mul_besselI (-c) z
  simp only [besselK_eq_div_sin hc', besselK_eq_div_sin hc₁, besselK_eq_div_sin hc₂, sub_mul,
    add_mul, one_mul, sin_add_pi, sin_sub_pi, neg_add', neg_sub', sub_neg_eq_add] at h₂ ⊢
  field_simp
  linear_combination -(h₁ + h₂)

/-- The derivative of `K_n` at an integer order `n`. -/
private theorem hasDerivAt_besselK_intCast (n : ℤ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (besselK n) (n / z * besselK n z - besselK (n + 1) z) z := by
  refine (((hasDerivAt_deriv_besselI_left n hz).add
    (hasDerivAt_deriv_besselI_left (-n) hz)).const_mul (-(-1 : ℂ) ^ n / 2)).congr_deriv ?_
      |>.congr_of_eventuallyEq (Eventually.of_forall (besselK_intCast n))
  have hrec := deriv_besselI_left_sub_one_sub_add_one z (-n)
  have hI := besselI_neg_int n z
  rw [show (n : ℂ) + 1 = ((n + 1 : ℤ) : ℂ) by push_cast; ring, besselK_intCast, besselK_intCast,
    zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0)]
  push_cast
  rw [show -((n : ℂ) + 1) = -n - 1 by ring]
  linear_combination ((-1 : ℂ) ^ n / 2) * hrec + ((-1 : ℂ) ^ n / (2 * z)) * hI

/-- The derivative of `K_ν` on the slit plane, for every order (DLMF 10.29.2):
`K_ν′(z) = (ν / z) K_ν(z) − K_{ν+1}(z)`. -/
theorem hasDerivAt_besselK (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (besselK ν) (ν / z * besselK ν z - besselK (ν + 1) z) z := by
  by_cases hν : ∃ n : ℤ, (n : ℂ) = ν
  · obtain ⟨n, rfl⟩ := hν
    exact hasDerivAt_besselK_intCast n hz
  push Not at hν
  have hν' : ∀ n : ℤ, ν ≠ n := fun n h => hν n h.symm
  have hν₁ : ∀ n : ℤ, ν + 1 ≠ n := fun n h => hν (n - 1) (by push_cast; rw [← h]; ring)
  refine ((((hasDerivAt_besselI' (-ν) hz).sub (hasDerivAt_besselI ν hz)).const_mul
    ((π : ℂ) / 2)).div_const (sin (ν * π))).congr_deriv ?_
      |>.congr_of_eventuallyEq (Eventually.of_forall (besselK_eq_div_sin hν'))
  simp only [besselK_eq_div_sin hν', besselK_eq_div_sin hν₁, add_mul, one_mul, sin_add_pi,
    neg_add']
  ring

/-- The derivative of `K_ν` on the slit plane, in the form
`K_ν′(z) = −K_{ν−1}(z) − (ν / z) K_ν(z)` (DLMF 10.29.2). -/
theorem hasDerivAt_besselK' (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (besselK ν) (-besselK (ν - 1) z - ν / z * besselK ν z) z := by
  refine (hasDerivAt_besselK ν hz).congr_deriv ?_
  linear_combination besselK_sub_one_sub_besselK_add_one ν z

/-- The derivative of `K_ν` on the slit plane, as a value of `deriv`:
`K_ν′(z) = (ν / z) K_ν(z) − K_{ν+1}(z)`. -/
theorem deriv_besselK (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (besselK ν) z = ν / z * besselK ν z - besselK (ν + 1) z :=
  (hasDerivAt_besselK ν hz).deriv

/-- The second identity of DLMF 10.29.1 for `K_ν`, after dividing out `e^{νπi}`:
`K_{ν−1}(z) + K_{ν+1}(z) = −2 K_ν′(z)` on the slit plane. -/
theorem besselK_sub_one_add_besselK_add_one (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    besselK (ν - 1) z + besselK (ν + 1) z = -(2 * deriv (besselK ν) z) := by
  rw [deriv_besselK ν hz]
  linear_combination besselK_sub_one_sub_besselK_add_one ν z

/-- `K_ν` is holomorphic on the slit plane, for every order `ν`. -/
theorem analyticOnNhd_besselK (ν : ℂ) : AnalyticOnNhd ℂ (besselK ν) slitPlane :=
  DifferentiableOn.analyticOnNhd (fun _ hz => (hasDerivAt_besselK ν hz).differentiableAt
    |>.differentiableWithinAt) isOpen_slitPlane

/-- **The modified Bessel equation** (DLMF 10.25.1) for `K_ν`: on the slit plane,
`z² K_ν′′(z) + z K_ν′(z) − (z² + ν²) K_ν(z) = 0`, for every complex order `ν`. -/
theorem besselK_ode (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    z ^ 2 * deriv^[2] (besselK ν) z + z * deriv (besselK ν) z - (z ^ 2 + ν ^ 2) * besselK ν z =
      0 := by
  have hK₁ := (hasDerivAt_besselK' (ν + 1) hz).neg
  rw [add_sub_cancel_right] at hK₁
  exact modified_bessel_ode_of_hasDerivAt (g := fun w => -besselK (ν + 1) w) (slitPlane_ne_zero hz)
    (eventually_of_mem (isOpen_slitPlane.mem_nhds hz) fun w hw =>
      (hasDerivAt_besselK ν hw).congr_deriv (by ring))
    (hK₁.congr_deriv (by ring))

/-- **DLMF 10.28.2**, the Wronskian `𝒲{K_ν, I_ν} = K_ν I′_ν − K′_ν I_ν = 1/z` on the slit plane. -/
theorem besselK_mul_deriv_besselI_sub (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    besselK ν z * deriv (besselI ν) z - deriv (besselK ν) z * besselI ν z = 1 / z := by
  rw [deriv_besselI ν hz, deriv_besselK ν hz, ← besselI_mul_besselK_add ν z]
  ring

/-- The derivative of `z^ν K_ν(z)` on the slit plane is `−z^ν K_{ν−1}(z)` (DLMF 10.29.4 with
`k = 1`, after dividing out `e^{νπi}`). -/
theorem hasDerivAt_cpow_mul_besselK (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (fun w => w ^ ν * besselK ν w) (-(z ^ ν * besselK (ν - 1) z)) z := by
  have hz0 := slitPlane_ne_zero hz
  refine (((hasDerivAt_id' z).cpow_const (c := ν) hz).mul (hasDerivAt_besselK' ν hz)).congr_deriv
    ?_
  rw [cpow_sub _ _ hz0, cpow_one]
  field_simp
  ring

/-- The derivative of `z^{−ν} K_ν(z)` on the slit plane is `−z^{−ν} K_{ν+1}(z)` (DLMF 10.29.4
with `k = 1`, after dividing out `e^{νπi}`). -/
theorem hasDerivAt_cpow_neg_mul_besselK (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (fun w => w ^ (-ν) * besselK ν w) (-(z ^ (-ν) * besselK (ν + 1) z)) z := by
  have hz0 := slitPlane_ne_zero hz
  refine (((hasDerivAt_id' z).cpow_const (c := -ν) hz).mul (hasDerivAt_besselK ν hz)).congr_deriv
    ?_
  rw [cpow_sub _ _ hz0, cpow_one]
  field_simp
  ring

/-! ### The order `1/2` -/

/-- Off the negative real axis, `K_{1/2}(z) = (π/(2z))^{1/2} e^{−z}` with the principal power
(DLMF 10.39.2); at `z = 0` both sides are `0`. -/
theorem besselK_one_half {z : ℂ} (hz : z.arg ≠ π) :
    besselK (1 / 2) z = (π / (2 * z)) ^ (1 / 2 : ℂ) * exp (-z) := by
  have hsin : sin (1 / 2 * π) = 1 := by
    rw [one_div, inv_mul_eq_div, sin_pi_div_two]
  have hν : ∀ n : ℤ, (1 / 2 : ℂ) ≠ n := by
    intro n hn
    have h := hsin
    rw [hn, sin_int_mul_pi] at h
    exact zero_ne_one h
  rw [besselK_eq_div_sin hν, hsin, div_one, besselI_neg_one_half hz, besselI_one_half hz]
  calc
    _ = π / 2 * (2 / (π * z)) ^ (1 / 2 : ℂ) * (cosh z - sinh z) := by ring
    _ = _ := by rw [← pi_div_two_mul_cpow_one_half, cosh_sub_sinh]

end Complex
