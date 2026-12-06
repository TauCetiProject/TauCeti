/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.ComplexI
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.Complex.IntegerCompl
import TauCeti.Analysis.SpecialFunctions.Bessel.HalfOrder
import TauCeti.Analysis.SpecialFunctions.Gamma.Reciprocal.Reflection
import TauCeti.Analysis.SpecialFunctions.Pow.TwoDivPi
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.SpecialFunctions.Trigonometric.TwoMulIntMulPi

/-!
# The modified Bessel function `K_ν` of a complex argument

For a complex order `ν` that is not an integer, the modified Bessel function of the second kind
(Macdonald's function) is

`K_ν(z) = ½π (I_{−ν}(z) − I_ν(z)) / sin νπ`          (DLMF 10.27.4),

and at an integer order `n` it is

`K_n(z) = ½ (−1)^{n−1} (∂_ν I_ν(z)|_{ν=n} + ∂_ν I_ν(z)|_{ν=−n})`          (DLMF 10.27.5),

with the principal power in `Complex.besselI`. As for `Complex.besselY`, the two cases glue
together: near an integer `n` both the numerator `I_{−ν}(z) − I_ν(z)` and `sin νπ` vanish to first
order, so `K_ν(z)` is the ratio of their slopes at `n`, which is holomorphic in `ν` and takes the
value 10.27.5 at `n`. Hence `ν ↦ K_ν(z)` is entire, and the identities between
`I_ν` and `K_ν` that hold off the integers extend to every order by continuity.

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
* `Complex.besselK_one_half`: `K_{1/2}(z) = (π/(2z))^{1/2} e^{−z}` off the negative real axis
  (DLMF 10.39.2).

## References

* *NIST Digital Library of Mathematical Functions*, §§10.27, 10.28 and 10.39,
  <https://dlmf.nist.gov/10.27>.
* N. M. Temme, *Special Functions: An Introduction to the Classical Functions of Mathematical
  Physics*, Wiley, 1996, (9.25)–(9.31), pp. 232–233.
* N. N. Lebedev, *Special Functions and Their Applications*, Dover, 1972, (5.7.1)–(5.7.5),
  pp. 108–109.
* G. E. Andrews, R. Askey and R. Roy, *Special Functions*, Cambridge University Press, 1999,
  (4.12.1)–(4.12.3), pp. 222–223.

The statements follow B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/Bessel/Basic/SecondKind.lean` (`besselK_eq_dslope`, `wronskian_besselI_neg`,
`besselK_mul_besselI_succ_add`, `besselK_neg`); the removable-singularity argument follows Tau
Ceti's `Complex.besselY`.
-/

public section

noncomputable section

open Filter Set
open scoped Real Topology

namespace Complex

open scoped Classical in
/-- The modified Bessel function `K_ν(z)`: DLMF 10.27.4 off the integers, and DLMF 10.27.5,
`K_n = ½ (−1)^{n−1} (∂_ν I_ν|_{ν=n} + ∂_ν I_ν|_{ν=−n})`, at an integer order `n`, with `(−1)^{n−1}`
written `−cos(nπ)`. -/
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
(DLMF 10.27.5). -/
theorem besselK_intCast (n : ℤ) (z : ℂ) :
    besselK n z = -(-1) ^ n / 2 *
      (deriv (fun μ => besselI μ z) n + deriv (fun μ => besselI μ z) (-n)) := by
  rw [besselK, ite_eq_left ⟨n, rfl⟩, cos_int_mul_pi]

/-- `K_ν` is even in the order: `K_{−ν}(z) = K_ν(z)` (DLMF 10.27.3), for every `ν` and `z`. -/
theorem besselK_neg (ν z : ℂ) : besselK (-ν) z = besselK ν z := by
  have hiff : (∃ n : ℤ, (n : ℂ) = -ν) ↔ ∃ n : ℤ, (n : ℂ) = ν :=
    ⟨fun ⟨n, hn⟩ => ⟨-n, by push_cast; rw [hn, neg_neg]⟩,
      fun ⟨n, hn⟩ => ⟨-n, by push_cast; rw [hn]⟩⟩
  by_cases h : ∃ n : ℤ, (n : ℂ) = ν
  · rw [besselK, besselK, ite_eq_left (hiff.mpr h), ite_eq_left h, neg_mul, cos_neg, neg_neg,
      add_comm]
  · rw [besselK, besselK, ite_eq_right (mt hiff.mp h), ite_eq_right h, neg_neg, neg_mul, sin_neg,
      div_neg,
      ← neg_div, ← mul_neg, neg_sub]

/-- The order derivative of `μ ↦ I_μ(0)`, which is `1` at `μ = 0` and `0` elsewhere, vanishes
everywhere: the function is locally constant off `0` and discontinuous at `0`. -/
private theorem deriv_besselI_left_zero (μ : ℂ) : deriv (fun μ => besselI μ 0) μ = 0 := by
  simp only [besselI_zero]
  rcases eq_or_ne μ 0 with rfl | hμ
  · refine deriv_zero_of_not_differentiableAt fun hd => ?_
    have h := hd.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    have h0 : Tendsto (fun μ : ℂ => if μ = 0 then (1 : ℂ) else 0) (𝓝[≠] 0) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun μ hμ => (ite_eq_right hμ).symm)
    simpa using tendsto_nhds_unique h h0
  · refine (Filter.EventuallyEq.deriv_eq (f := fun _ => (0 : ℂ)) ?_).trans (deriv_const μ 0)
    filter_upwards [isOpen_ne.mem_nhds hμ] with ν hν
    exact ite_eq_right hν

/-- At `z = 0`, `K_ν(0) = 0` for every order: a junk value, since `K_ν` has a singularity at
`0` (DLMF 10.30.2–10.30.3). -/
@[simp]
theorem besselK_zero_right (ν : ℂ) : besselK ν 0 = 0 := by
  by_cases h : ∃ n : ℤ, (n : ℂ) = ν
  · rw [besselK, ite_eq_left h, deriv_besselI_left_zero, deriv_besselI_left_zero, add_zero,
      mul_zero]
  · have hν : ν ≠ 0 := fun h0 => h ⟨0, by rw [h0, Int.cast_zero]⟩
    rw [besselK, ite_eq_right h, besselI_zero, besselI_zero, ite_eq_right (neg_ne_zero.mpr hν),
      ite_eq_right hν,
      sub_zero, mul_zero, zero_div]

/-- Near an integer `n`, `K_ν(z)` is `½π` times the ratio of the slopes at `n` of the numerator
`I_{−ν}(z) − I_ν(z)` and the denominator `sin νπ` of DLMF 10.27.4; both vanish at `n`. -/
private theorem besselK_eventuallyEq_dslope_div_dslope (z : ℂ) (n : ℤ) :
    (besselK · z) =ᶠ[𝓝 (n : ℂ)] fun ν =>
      π / 2 * dslope (fun μ => besselI (-μ) z - besselI μ z) n ν /
        dslope (fun μ => sin (μ * π)) n ν := by
  rcases eq_or_ne z 0 with rfl | hz
  · -- At `z = 0` the numerator vanishes identically, and both sides are `0`.
    have h0 : (fun μ : ℂ => besselI (-μ) 0 - besselI μ 0) = fun _ => 0 := by
      funext μ
      simp [besselI_zero]
    refine Eventually.of_forall fun ν => ?_
    dsimp only
    rw [h0, besselK_zero_right]
    rcases eq_or_ne ν n with rfl | hne
    · simp [dslope_same]
    · simp [dslope_of_ne _ hne, slope]
  have hI := differentiable_besselI_left hz
  have hfn : besselI (-n) z - besselI n z = 0 := by rw [besselI_neg_int, sub_self]
  have hsn : sin (n * π) = 0 := sin_int_mul_pi n
  have hsq : ((-1 : ℂ) ^ n) ^ 2 = 1 := by
    rw [← zpow_natCast, ← zpow_mul]
    exact (even_two.mul_left n).neg_one_zpow
  filter_upwards [Metric.ball_mem_nhds (n : ℂ) one_pos] with ν hν
  rcases eq_or_ne ν n with rfl | hne
  · -- At `n` itself, the ratio of the derivatives is l'Hôpital's value DLMF 10.27.5.
    have hf' : HasDerivAt (fun μ => besselI (-μ) z - besselI μ z)
        (deriv (fun μ => besselI μ z) (-n) * (-1) - deriv (fun μ => besselI μ z) n) n :=
      ((hI _).hasDerivAt.comp (n : ℂ) (hasDerivAt_neg (n : ℂ))).sub (hI n).hasDerivAt
    have hs' : deriv (fun μ : ℂ => sin (μ * π)) n = π * (-1) ^ n := by
      simpa only [mul_comm] using deriv_sin_pi_mul_intCast n
    rw [dslope_same, dslope_same, hf'.deriv, hs', besselK_intCast]
    have h₀ : ((-1 : ℂ) ^ n) ≠ 0 := zpow_ne_zero _ (by norm_num)
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp
    linear_combination -(deriv (fun μ => besselI μ z) n + deriv (fun μ => besselI μ z) (-n)) * hsq
  · -- Away from `n`, the ball contains no integer, and the slopes cancel the factor `ν - n`.
    rw [besselK_eq_div_sin (TauCeti.ne_intCast_of_mem_ball hν hne), dslope_of_ne _ hne,
      dslope_of_ne _ hne]
    simp only [slope_def_field, hfn, hsn, sub_zero, mul_div_assoc]
    rw [div_div_div_cancel_right₀ (sub_ne_zero.mpr hne)]

/-- `K_ν(z)` is an entire function of the order `ν`: for `z ≠ 0`, the quotient DLMF 10.27.4 has
removable singularities at the integers, where its values are DLMF 10.27.5; at `z = 0` it is
the junk value `0`. -/
theorem differentiable_besselK_left (z : ℂ) : Differentiable ℂ fun ν => besselK ν z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp only [besselK_zero_right]
    exact differentiable_const 0
  have hI := differentiable_besselI_left hz
  have hf : Differentiable ℂ fun μ => besselI (-μ) z - besselI μ z :=
    (hI.comp differentiable_neg).sub hI
  have hs : Differentiable ℂ fun μ : ℂ => sin (μ * π) := by fun_prop
  intro ν₀
  by_cases hs₀ : sin (ν₀ * π) = 0
  · obtain ⟨n, hn⟩ := sin_eq_zero_iff.mp hs₀
    obtain rfl : ν₀ = n := mul_right_cancel₀ (ofReal_ne_zero.mpr Real.pi_ne_zero) hn
    refine DifferentiableAt.congr_of_eventuallyEq ?_ (besselK_eventuallyEq_dslope_div_dslope z n)
    have hd (g : ℂ → ℂ) (hg : Differentiable ℂ g) : DifferentiableAt ℂ (dslope g n) n :=
      ((differentiableOn_dslope univ_mem).mpr hg.differentiableOn).differentiableAt univ_mem
    refine ((hd _ hf).const_mul _).div (hd _ hs) ?_
    have hs' : deriv (fun μ : ℂ => sin (μ * π)) n = π * (-1) ^ n := by
      simpa only [mul_comm] using deriv_sin_pi_mul_intCast n
    rw [dslope_same, hs']
    exact mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) (zpow_ne_zero _ (by norm_num))
  · refine DifferentiableAt.congr_of_eventuallyEq
      (((hf ν₀).const_mul (π / 2 : ℂ)).div (hs ν₀) hs₀) ?_
    filter_upwards [(hs ν₀).continuousAt.eventually_ne hs₀] with ν hν
    rw [Pi.div_apply, besselK_eq_div_sin (fun m hm => hν (by rw [hm, sin_int_mul_pi])) z]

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
    rw [show ν + 1 + 1 = ν + 2 by ring, show ν + 2 + 1 = ν + 1 + 2 by ring,
      show -ν + 1 = 1 - ν by ring, show 1 - ν + 1 = -ν + 2 by ring] at h
    simp only [Pi.mul_apply] at h
    rw [show ν + 1 + 1 = ν + 2 by ring] at c₁
    rw [show -ν + 1 = 1 - ν by ring] at c₂
    refine h.congr_deriv ?_
    linear_combination regularizedHGFun 0 {ν + 2} w * c₂ + regularizedHGFun 0 {1 - ν} w * c₁
  have hS := is_const_of_deriv_eq_zero (fun w => (hΦ w).differentiableAt)
    (fun w => (hΦ w).deriv) ((z / 2) ^ 2) 0
  simp only [zero_mul, sub_zero, regularizedHGFun_zero, regularizedHGFunCoeff_zero_singleton,
    Nat.factorial_zero, Nat.cast_one, one_mul, Nat.cast_zero, add_zero] at hS
  have hΓ := inv_Gamma_mul_inv_Gamma_one_sub (ν + 1)
  rw [show 1 - (ν + 1) = -ν by ring, mul_add, mul_one, sin_add_pi] at hΓ
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  have hp₁ : (z / 2) ^ ν * (z / 2) ^ (-ν - 1) = 2 / z := by
    rw [← cpow_add _ _ hz2, show ν + (-ν - 1) = -1 by ring, cpow_neg_one, inv_div]
  have hp₂ : (z / 2) ^ (ν + 1) * (z / 2) ^ (-ν) = 2 / z * (z / 2) ^ 2 := by
    rw [← cpow_add _ _ hz2, show ν + 1 + -ν = 1 by ring, cpow_one]
    field_simp
  simp only [besselI_def]
  rw [show -ν - 1 + 1 = -ν by ring, show ν + 1 + 1 = ν + 2 by ring,
    show -ν + 1 = 1 - ν by ring, mul_comm ν]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [mul_mul_mul_comm, hp₁, mul_mul_mul_comm, hp₂, mul_assoc, ← mul_sub, hS, hΓ]
  field_simp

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
  have hc' : ∀ n : ℤ, c ≠ n := fun n hn => hc ⟨n, hn.symm⟩
  have hc₁ : ∀ n : ℤ, c + 1 ≠ n := fun n hn => hc' (n - 1) (by push_cast; linear_combination hn)
  have hs : sin (c * π) ≠ 0 := fun h => by
    obtain ⟨n, hn⟩ := sin_eq_zero_iff.mp h
    exact hc' n (mul_right_cancel₀ (ofReal_ne_zero.mpr Real.pi_ne_zero) hn)
  have hW := besselI_mul_besselI_neg_sub_one_sub c z
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [besselK_eq_div_sin hc', besselK_eq_div_sin hc₁, add_mul, one_mul, sin_add_pi,
    show -(c + 1) = -c - 1 by ring]
  field_simp at hW ⊢
  linear_combination (-1 : ℂ) * hW

/-! ### The order `1/2` -/

/-- Off the negative real axis, `K_{1/2}(z) = (π/(2z))^{1/2} e^{−z}` with the principal power
(DLMF 10.39.2); at `z = 0` both sides are `0`. -/
theorem besselK_one_half {z : ℂ} (hz : z.arg ≠ π) :
    besselK (1 / 2) z = (π / (2 * z)) ^ (1 / 2 : ℂ) * exp (-z) := by
  have hν : ∀ n : ℤ, (1 / 2 : ℂ) ≠ n := fun n hn => by
    have h : ((2 * n : ℤ) : ℂ) = 1 := by push_cast; linear_combination -2 * hn
    have h' : 2 * n = 1 := by exact_mod_cast h
    omega
  have hsin : sin (1 / 2 * π) = 1 := by
    rw [one_div, inv_mul_eq_div, sin_pi_div_two]
  rw [besselK_eq_div_sin hν, hsin, div_one, besselI_neg_one_half hz, besselI_one_half hz,
    pi_div_two_mul_cpow_one_half, ← cosh_sub_sinh, ← mul_sub, mul_assoc]

end Complex
