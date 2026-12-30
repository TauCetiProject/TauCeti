/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Inversion
import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.EvenFunctions
import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.HalfPeriod
import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.Order
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Periods
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Quadratic
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Zeros

/-!
# The Weierstrass function and the Jacobian elliptic functions

Let `0 < τ.im`, let `℘` be the Weierstrass function of the lattice `ℤτ + ℤ`, let `K = jacobiK τ` be
the quarter period and `k = thetaModulus τ` the modulus. Then

  `(2K)⁻² ℘(u/(2K)) = ns²(u|τ) − (1 + k²)/3`

away from the zeros of `θ_s(·|τ)`, which correspond to the points of the lattice. At a lattice point
`℘` and `ns` have poles and take the junk value `0`, and the identity fails if `k² ≠ −1`.

The function `z ↦ ns²(2Kz|τ)` has the periods `1` and `τ`, is even, and its only pole in a period
cell is the double pole at `0`. So it is `a ℘ + b` with constants `a`, `b`. The principal parts at
`0` give `a = (2K)⁻²`. At the half-periods `1/2`, `(1 + τ)/2`, `τ/2` it has the values `1`, `k²`,
`0`, and the three values of `℘` add up to `0`; so `b = (1 + k²)/3`.

## Main results

* `TauCeti.nevilleTheta_s_two_mul_jacobiK_mul_eq_zero_iff`: `θ_s(2Kz|τ) = 0` exactly on `ℤτ + ℤ`.
* `TauCeti.weierstrassP_eq_jacobiGlaisherTau_n_s_sq` gives
  `(2K)⁻² ℘(z) = ns²(2Kz|τ) − (1 + k²)/3` off the lattice `ℤτ + ℤ`.
* `TauCeti.weierstrassP_div_two_mul_jacobiK` gives the same law at `z = u/(2K)` when `θ_s(u|τ) ≠ 0`.
* `TauCeti.weierstrassP_one_half`, `TauCeti.weierstrassP_one_add_tau_div_two`,
  `TauCeti.weierstrassP_tau_div_two`: the values of `(2K)⁻² ℘` at the half-periods.
* `TauCeti.weierstrassP_jacobiK` combines the law at `u/(2K)` with the three half-period values.
* `TauCeti.weierstrassP_add_one_half_sub`, `TauCeti.weierstrassP_add_one_add_tau_div_two_sub`,
  `TauCeti.weierstrassP_add_tau_div_two_sub`: the translates `℘(z + ωⱼ) − eⱼ` by the half-periods in
  terms of `sc²`, `sd²` and `sn²`.

## References

* D. F. Lawden, *Elliptic Functions and Applications*, Springer, 1989, (6.9.10)–(6.9.11), p. 163.
* E. T. Whittaker, G. N. Watson, *A Course of Modern Analysis*, 4th ed., §22.351, p. 505.
* J. V. Armitage, W. F. Eberlein, *Elliptic Functions*, Cambridge University Press, 2006,
  (7.54)–(7.59), pp. 178–179.
* NIST *Digital Library of Mathematical Functions*, §23.6(ii).
-/

public section

open Complex Filter Topology UpperHalfPlane

namespace TauCeti

variable {τ : ℂ} (hτ : 0 < τ.im)

/-- The zeros of `θ_s(·|τ)` in the variable `z = u/(2K)` are the points of the lattice `ℤτ + ℤ`. -/
theorem nevilleTheta_s_two_mul_jacobiK_mul_eq_zero_iff (z : ℂ) :
    nevilleTheta .s τ (2 * jacobiK τ * z) = 0 ↔ z ∈ (mk τ hτ).periodPair.lattice := by
  rw [(nevilleTheta_eq_zero_iff hτ _).1, PeriodPair.mem_lattice, exists_comm]
  refine exists_congr fun n ↦ exists_congr fun m ↦ ?_
  rw [periodPair_ω₁, periodPair_ω₂, mul_one, show 2 * m * jacobiK τ + 2 * n * τ * jacobiK τ =
    2 * jacobiK τ * (n * τ + m) by ring, mul_right_inj' (two_mul_jacobiK_ne_zero hτ), eq_comm]

/-! ### The function `ns²(2Kz)` -/

/-- The function `ns²(2Kz|τ)` has the periods `ℤτ + ℤ`. -/
private theorem jacobiGlaisherTau_n_s_sq_add (z : ℂ) (l : (mk τ hτ).periodPair.lattice) :
    jacobiGlaisherTau .n .s τ (2 * jacobiK τ * (z + l)) ^ 2 =
      jacobiGlaisherTau .n .s τ (2 * jacobiK τ * z) ^ 2 := by
  obtain ⟨n, m, h⟩ := PeriodPair.mem_lattice.1 l.property
  rw [periodPair_ω₁, periodPair_ω₂, mul_one] at h
  rw [← h, show 2 * jacobiK τ * (z + (n * τ + m)) = 2 * jacobiK τ * z +
    (2 * m * jacobiK τ + 2 * n * τ * jacobiK τ) by ring, jacobiGlaisherTau_add_lattice, mul_pow,
    ← zpow_natCast, ← zpow_mul, Nat.cast_ofNat, (even_two.mul_left _).neg_one_zpow, one_mul]

/-- As `z → 0`, `z² ns²(2Kz|τ)` tends to `(2K)⁻²`. For `τ.im ≤ 0` both are `0`, since `K = 0`. -/
private theorem tendsto_sq_mul_jacobiGlaisherTau_n_s_sq :
    Tendsto (fun z ↦ z ^ 2 * jacobiGlaisherTau .n .s τ (2 * jacobiK τ * z) ^ 2) (𝓝[≠] 0)
      (𝓝 ((2 * jacobiK τ) ^ 2)⁻¹) := by
  rcases le_or_gt τ.im 0 with hτ' | hτ'
  · have hK₀ : jacobiK τ = 0 := by rw [jacobiK_def, jacobiThetaThree_undef 0 hτ']; ring
    have h : Tendsto (fun z : ℂ ↦ z ^ 2 * jacobiGlaisherTau .n .s τ 0 ^ 2) (𝓝 0)
        (𝓝 (0 ^ 2 * jacobiGlaisherTau .n .s τ 0 ^ 2)) :=
      ((continuous_pow 2).mul continuous_const).tendsto 0
    simpa [hK₀] using h.mono_left nhdsWithin_le_nhds
  have hK := two_mul_jacobiK_ne_zero hτ'
  have hm : Tendsto (fun z ↦ 2 * jacobiK τ * z) (𝓝[≠] 0) (𝓝[≠] 0) := by
    have h := ((Homeomorph.mulLeft₀ _ hK).map_punctured_nhds_eq 0).le
    simp only [Homeomorph.coe_mulLeft₀, mul_zero] at h
    exact h
  have h := (((tendsto_mul_jacobiGlaisherTau_s τ .n).comp hm).pow 2).const_mul
    ((2 * jacobiK τ) ^ 2)⁻¹
  rw [nevilleTheta_n_zero hτ', one_pow, mul_one] at h
  refine h.congr fun z ↦ ?_
  rw [Function.comp_apply, mul_assoc, mul_pow (2 * jacobiK τ), mul_pow z,
    inv_mul_cancel_left₀ (pow_ne_zero 2 hK)]

/-- The function `ns²(2Kz|τ)` is `(2K)⁻² ℘(z)` up to an additive constant. -/
private theorem exists_jacobiGlaisherTau_n_s_sq_eq_add : ∃ b : ℂ,
    ∀ z ∉ (mk τ hτ).periodPair.lattice, jacobiGlaisherTau .n .s τ (2 * jacobiK τ * z) ^ 2 =
      (mk τ hτ).periodPair.weierstrassP z / (2 * jacobiK τ) ^ 2 + b := by
  set L := (mk τ hτ).periodPair
  set f : ℂ → ℂ := fun z ↦ jacobiGlaisherTau .n .s τ (2 * jacobiK τ * z) ^ 2
  have hK := two_mul_jacobiK_ne_zero hτ
  have hg : AnalyticAt ℂ (fun z ↦ 2 * jacobiK τ * z) 0 := by fun_prop
  have ha : AnalyticOnNhd ℂ f (L.lattice : Set ℂ)ᶜ := by
    refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) L.isClosed_lattice.isOpen_compl
    have h := hasDerivAt_jacobiGlaisherTau .n .s (u := 2 * jacobiK τ * z)
      ((nevilleTheta_s_two_mul_jacobiK_mul_eq_zero_iff hτ z).not.2 hz)
    exact ((h.differentiableAt.comp z (by fun_prop)).pow 2).differentiableWithinAt
  have hm : MeromorphicAt (fun z ↦ jacobiGlaisherTau .n .s τ (2 * jacobiK τ * z)) 0 :=
    (meromorphic_jacobiGlaisherTau_of_any .n .s τ _).comp_analyticAt hg
  -- `ns` has a simple pole at `0`
  have hord : (↑(-2 * ((1 : ℕ) : ℤ)) : WithTop ℤ) ≤ meromorphicOrderAt f 0 := by
    have h : meromorphicOrderAt (fun z ↦ jacobiGlaisherTau .n .s τ (2 * jacobiK τ * z)) 0 = -1 := by
      rw [← meromorphicOrderAt_jacobiGlaisherTau_of_eq_zero_right hτ (p := .n) (by decide)
        ((congrArg _ (mul_zero (2 * jacobiK τ))).trans (nevilleTheta_s_zero τ))]
      exact meromorphicOrderAt_comp_of_deriv_ne_zero hg (by simpa [deriv_const_mul_field] using hK)
    rw [fun_meromorphicOrderAt_pow hm, h]
    exact le_of_eq (by norm_cast)
  obtain ⟨P, hP, hf⟩ := L.exists_eval_weierstrassP_of_even ha (hm.fun_pow 2)
    (fun l z _ ↦ jacobiGlaisherTau_n_s_sq_add hτ z l)
    (.of_forall fun z ↦ by simp only [f, mul_neg, jacobiGlaisherTau_neg_sq]) hord
  obtain ⟨a, b, rfl⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one hP
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hf
  refine ⟨b, fun z hz ↦ ?_⟩
  -- compare the principal parts at `0`
  have h₁ : Tendsto (fun z ↦ z ^ 2 * f z) (𝓝[≠] 0) (𝓝 a) := by
    have h := ((L.tendsto_sub_sq_mul_weierstrassP (zero_mem _)).const_mul a).add
      ((((continuous_pow 2).tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds).mul_const b)
    simp only [sub_zero, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_mul, add_zero] at h
    refine h.congr' ?_
    filter_upwards [L.eventually_notMem_lattice 0] with z hz
    rw [hf hz]
    ring
  rw [← inv_mul_eq_div, ← tendsto_nhds_unique h₁ tendsto_sq_mul_jacobiGlaisherTau_n_s_sq]
  exact hf hz

/-! ### The half-periods -/

/-- The half-periods `1/2`, `(1 + τ)/2`, `τ/2` are not in the lattice `ℤτ + ℤ`. -/
private theorem half_notMem_lattice : (1 / 2 : ℂ) ∉ (mk τ hτ).periodPair.lattice ∧
    (1 + τ) / 2 ∉ (mk τ hτ).periodPair.lattice ∧ τ / 2 ∉ (mk τ hτ).periodPair.lattice := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using (mk τ hτ).periodPair.ω₂_div_two_notMem_lattice
  · simpa [add_comm] using ((mk τ hτ).periodPair.div_two_mem_lattice_iff 1 1).not.mpr
      (fun h ↦ Int.not_even_one h.1)
  · simpa using (mk τ hτ).periodPair.ω₁_div_two_notMem_lattice

include hτ in
/-- The squares `ns²` at the quarter periods `K`, `K + τK`, `τK` are `1`, `k²`, `0`. -/
private theorem jacobiGlaisherTau_n_s_sq_quarterPeriods :
    jacobiGlaisherTau .n .s τ (2 * jacobiK τ * (1 / 2)) ^ 2 = 1 ∧
      jacobiGlaisherTau .n .s τ (2 * jacobiK τ * ((1 + τ) / 2)) ^ 2 = thetaModulus τ ^ 2 ∧
      jacobiGlaisherTau .n .s τ (2 * jacobiK τ * (τ / 2)) ^ 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show 2 * jacobiK τ * (1 / 2) = 0 + jacobiK τ by ring, jacobiGlaisherTau_n_s_add_jacobiK,
      jacobiGlaisherTau_def, nevilleTheta_d_zero hτ, nevilleTheta_c_zero hτ, div_one, one_pow]
  · rw [show 2 * jacobiK τ * ((1 + τ) / 2) = 0 + jacobiK τ + τ * jacobiK τ by ring,
      jacobiGlaisherTau_n_s_add_jacobiK_add_tau_mul_jacobiK, jacobiGlaisherTau_def,
      nevilleTheta_d_zero hτ, nevilleTheta_c_zero hτ, div_one, mul_one]
  · rw [show 2 * jacobiK τ * (τ / 2) = 0 + τ * jacobiK τ by ring,
      jacobiGlaisherTau_n_s_add_tau_mul_jacobiK, jacobiSnTau_zero, mul_zero, zero_pow two_ne_zero]

/-- **`℘` and `ns²`** (Whittaker–Watson §22.351) in the variable `z = u/(2K)`: off the lattice
`ℤτ + ℤ`, `(2K)⁻² ℘(z) = ns²(2Kz|τ) − (1 + k²)/3`, with `K = jacobiK τ` and `k = thetaModulus τ`. At
the lattice points both `℘` and `ns` take the junk value `0`. -/
theorem weierstrassP_eq_jacobiGlaisherTau_n_s_sq {z : ℂ} (hz : z ∉ (mk τ hτ).periodPair.lattice) :
    (mk τ hτ).periodPair.weierstrassP z / (2 * jacobiK τ) ^ 2 =
      jacobiGlaisherTau .n .s τ (2 * jacobiK τ * z) ^ 2 - (1 + thetaModulus τ ^ 2) / 3 := by
  obtain ⟨b, hb⟩ := exists_jacobiGlaisherTau_n_s_sq_eq_add hτ
  obtain ⟨h₁, h₂, h₃⟩ := half_notMem_lattice hτ
  obtain ⟨n₁, n₂, n₃⟩ := jacobiGlaisherTau_n_s_sq_quarterPeriods hτ
  have m₁ : (1 : ℂ) ∈ (mk τ hτ).periodPair.lattice := by
    simpa using (mk τ hτ).periodPair.ω₂_mem_lattice
  have m₃ : τ ∈ (mk τ hτ).periodPair.lattice := by
    simpa using (mk τ hτ).periodPair.ω₁_mem_lattice
  -- the values of `℘` at the half-periods add up to `0`
  have h := (mk τ hτ).periodPair.weierstrassP_add_add_eq_zero h₁ h₂ h₃
    (by rwa [mul_one_div_cancel two_ne_zero])
    (by rw [mul_div_cancel₀ _ two_ne_zero]; exact add_mem m₁ m₃)
    (by rwa [mul_div_cancel₀ _ two_ne_zero])
    (fun h ↦ h₃ (by convert neg_mem h using 1; ring))
    (fun h ↦ h₂ (by convert add_mem h m₃ using 1; ring))
    (fun h ↦ h₁ (by convert h using 1; ring))
  linear_combination hb _ h₁ / 3 + hb _ h₂ / 3 + hb _ h₃ / 3 - hb z hz +
    h / (3 * (2 * jacobiK τ) ^ 2) - (n₁ + n₂ + n₃) / 3

/-- **`℘` and `ns²`** (Lawden (6.9.10)): where `θ_s(u|τ) ≠ 0`,
`(2K)⁻² ℘(u/(2K)) = ns²(u|τ) − (1 + k²)/3`, where `℘` belongs to the lattice `ℤτ + ℤ`. -/
theorem weierstrassP_div_two_mul_jacobiK {u : ℂ} (hu : nevilleTheta .s τ u ≠ 0) :
    (mk τ hτ).periodPair.weierstrassP (u / (2 * jacobiK τ)) / (2 * jacobiK τ) ^ 2 =
      jacobiGlaisherTau .n .s τ u ^ 2 - (1 + thetaModulus τ ^ 2) / 3 := by
  have hK : 2 * jacobiK τ * (u / (2 * jacobiK τ)) = u :=
    mul_div_cancel₀ _ (two_mul_jacobiK_ne_zero hτ)
  rw [weierstrassP_eq_jacobiGlaisherTau_n_s_sq hτ, hK]
  rwa [← nevilleTheta_s_two_mul_jacobiK_mul_eq_zero_iff, hK]

/-- The value `e₁` of `℘` at the half-period `1/2`: `(2K)⁻² ℘(1/2) = (2 − k²)/3`. -/
theorem weierstrassP_one_half :
    (mk τ hτ).periodPair.weierstrassP (1 / 2) / (2 * jacobiK τ) ^ 2 =
      (2 - thetaModulus τ ^ 2) / 3 := by
  rw [weierstrassP_eq_jacobiGlaisherTau_n_s_sq hτ (half_notMem_lattice hτ).1,
    (jacobiGlaisherTau_n_s_sq_quarterPeriods hτ).1]
  ring

/-- The value `e₂` of `℘` at the half-period `(1 + τ)/2`:
`(2K)⁻² ℘((1 + τ)/2) = (2k² − 1)/3`. -/
theorem weierstrassP_one_add_tau_div_two :
    (mk τ hτ).periodPair.weierstrassP ((1 + τ) / 2) / (2 * jacobiK τ) ^ 2 =
      (2 * thetaModulus τ ^ 2 - 1) / 3 := by
  rw [weierstrassP_eq_jacobiGlaisherTau_n_s_sq hτ (half_notMem_lattice hτ).2.1,
    (jacobiGlaisherTau_n_s_sq_quarterPeriods hτ).2.1]
  ring

/-- The value `e₃` of `℘` at the half-period `τ/2`: `(2K)⁻² ℘(τ/2) = −(1 + k²)/3`. -/
theorem weierstrassP_tau_div_two :
    (mk τ hτ).periodPair.weierstrassP (τ / 2) / (2 * jacobiK τ) ^ 2 =
      -(1 + thetaModulus τ ^ 2) / 3 := by
  rw [weierstrassP_eq_jacobiGlaisherTau_n_s_sq hτ (half_notMem_lattice hτ).2.2,
    (jacobiGlaisherTau_n_s_sq_quarterPeriods hτ).2.2]
  ring

open TauCeti.Real (legendreK) in
open scoped PeriodPair in
/-- The values of `℘` at the half-periods `1/2`, `(1 + τ)/2` and `τ/2` of the lattice `ℤτ + ℤ`
for a real modulus `0 < |k| < 1` and `τ = iK(k′)/K(k)`. -/
theorem weierstrassP_half_periods_of_modulus {k : ℝ} (hk₀ : k ≠ 0) (hk : k ^ 2 < 1) :
    let τ : ℍ := mk _ (im_I_mul_legendreK_div_pos hk₀ hk)
    ℘[τ.periodPair] (1 / 2) = ((2 * legendreK k) ^ 2 * (2 - k ^ 2) / 3 : ℝ) ∧
      ℘[τ.periodPair] ((1 + τ) / 2) = ((2 * legendreK k) ^ 2 * (2 * k ^ 2 - 1) / 3 : ℝ) ∧
      ℘[τ.periodPair] (τ / 2) = (-((2 * legendreK k) ^ 2 * (1 + k ^ 2) / 3) : ℝ) := by
  intro τ
  have hK2 := pow_ne_zero 2 (two_mul_jacobiK_ne_zero τ.im_pos)
  obtain ⟨hm, hK⟩ : thetaModulus τ = (|k| : ℝ) ∧ jacobiK τ = legendreK k :=
    thetaModulus_jacobiK_I_mul_legendreK_div hk₀ hk
  refine ⟨((div_eq_iff hK2).1 (weierstrassP_one_half τ.im_pos)).trans ?_,
    ((div_eq_iff hK2).1 (weierstrassP_one_add_tau_div_two τ.im_pos)).trans ?_,
    ((div_eq_iff hK2).1 (weierstrassP_tau_div_two τ.im_pos)).trans ?_⟩ <;>
  · rw [hK, hm, ← ofReal_pow, sq_abs]
    push_cast
    ring

/-- **`℘` in terms of the Jacobian elliptic functions** (Lawden (6.9.10)–(6.9.11)): the law
`(2K)⁻² ℘(u/(2K)) = ns²(u|τ) − (1 + k²)/3` for the lattice `ℤτ + ℤ`, where `θ_s(u|τ) ≠ 0`, together
with the three values of `℘` at the half-periods. -/
theorem weierstrassP_jacobiK {u : ℂ} (hu : nevilleTheta .s τ u ≠ 0) :
    let L := (mk τ hτ).periodPair
    let K := jacobiK τ
    let k := thetaModulus τ
    L.weierstrassP (u / (2 * K)) / (2 * K) ^ 2 = jacobiGlaisherTau .n .s τ u ^ 2 - (1 + k ^ 2) / 3 ∧
      L.weierstrassP (1 / 2) / (2 * K) ^ 2 = (2 - k ^ 2) / 3 ∧
      L.weierstrassP ((1 + τ) / 2) / (2 * K) ^ 2 = (2 * k ^ 2 - 1) / 3 ∧
      L.weierstrassP (τ / 2) / (2 * K) ^ 2 = -(1 + k ^ 2) / 3 :=
  ⟨weierstrassP_div_two_mul_jacobiK hτ hu, weierstrassP_one_half hτ,
    weierstrassP_one_add_tau_div_two hτ, weierstrassP_tau_div_two hτ⟩

/-! ### Translation by the half-periods -/

/-- **Translation of `℘` by `1/2`** (Lawden (6.9.11)): where `θ_c(u|τ) ≠ 0`,
`(2K)⁻² (℘(u/(2K) + 1/2) − e₁) = k′² sc²(u|τ)`, with `e₁ = ℘(1/2)` and
`k′ = thetaComplModulus τ`. -/
theorem weierstrassP_add_one_half_sub {u : ℂ} (hu : nevilleTheta .c τ u ≠ 0) :
    ((mk τ hτ).periodPair.weierstrassP (u / (2 * jacobiK τ) + 1 / 2) -
        (mk τ hτ).periodPair.weierstrassP (1 / 2)) / (2 * jacobiK τ) ^ 2 =
      thetaComplModulus τ ^ 2 * jacobiGlaisherTau .s .c τ u ^ 2 := by
  have hK := right_ne_zero_of_mul (two_mul_jacobiK_ne_zero hτ)
  have hs : nevilleTheta .s τ (u + jacobiK τ) ≠ 0 := fun h ↦ hu <| by
    obtain ⟨m, n, hmn⟩ := (nevilleTheta_eq_zero_iff hτ _).1.1 h
    exact (nevilleTheta_eq_zero_iff hτ u).2.1.2 ⟨m - 1, n, by push_cast; linear_combination hmn⟩
  rw [show u / (2 * jacobiK τ) + 1 / 2 = (u + jacobiK τ) / (2 * jacobiK τ) by field_simp, sub_div,
    weierstrassP_div_two_mul_jacobiK hτ hs, weierstrassP_one_half,
    jacobiGlaisherTau_n_s_add_jacobiK, jacobiGlaisherTau_def, jacobiGlaisherTau_def]
  obtain ⟨h₁, h₂, -⟩ := nevilleTheta_sq_add_sq τ u
  field_simp
  linear_combination 3 * h₂ - 3 * h₁ - 3 * nevilleTheta .s τ u ^ 2 *
    thetaModulus_sq_add_thetaComplModulus_sq hτ

/-- **Translation of `℘` by `(1 + τ)/2`** (Lawden (6.9.11)): where `θ_d(u|τ) ≠ 0`,
`(2K)⁻² (℘(u/(2K) + (1 + τ)/2) − e₂) = −k² k′² sd²(u|τ)`, with `e₂ = ℘((1 + τ)/2)`,
`k = thetaModulus τ` and `k′ = thetaComplModulus τ`. -/
theorem weierstrassP_add_one_add_tau_div_two_sub {u : ℂ} (hu : nevilleTheta .d τ u ≠ 0) :
    ((mk τ hτ).periodPair.weierstrassP (u / (2 * jacobiK τ) + (1 + τ) / 2) -
        (mk τ hτ).periodPair.weierstrassP ((1 + τ) / 2)) / (2 * jacobiK τ) ^ 2 =
      -(thetaModulus τ ^ 2 * thetaComplModulus τ ^ 2 * jacobiGlaisherTau .s .d τ u ^ 2) := by
  have hK := right_ne_zero_of_mul (two_mul_jacobiK_ne_zero hτ)
  have hs : nevilleTheta .s τ (u + jacobiK τ + τ * jacobiK τ) ≠ 0 := fun h ↦ hu <| by
    obtain ⟨m, n, hmn⟩ := (nevilleTheta_eq_zero_iff hτ _).1.1 h
    exact (nevilleTheta_eq_zero_iff hτ u).2.2.1.2
      ⟨m - 1, n - 1, by push_cast; linear_combination hmn⟩
  rw [show u / (2 * jacobiK τ) + (1 + τ) / 2 =
      (u + jacobiK τ + τ * jacobiK τ) / (2 * jacobiK τ) by field_simp; ring, sub_div,
    weierstrassP_div_two_mul_jacobiK hτ hs, weierstrassP_one_add_tau_div_two,
    jacobiGlaisherTau_n_s_add_jacobiK_add_tau_mul_jacobiK, jacobiGlaisherTau_def,
    jacobiGlaisherTau_def]
  obtain ⟨h₁, h₂, -⟩ := nevilleTheta_sq_add_sq τ u
  field_simp
  linear_combination 3 * thetaModulus τ ^ 2 * (h₁ - h₂ + nevilleTheta .s τ u ^ 2 *
    thetaModulus_sq_add_thetaComplModulus_sq hτ)

/-- **Translation of `℘` by `τ/2`** (Lawden (6.9.11)): where `θ_n(u|τ) ≠ 0`,
`(2K)⁻² (℘(u/(2K) + τ/2) − e₃) = k² sn²(u|τ)`, with `e₃ = ℘(τ/2)` and `k = thetaModulus τ`. -/
theorem weierstrassP_add_tau_div_two_sub {u : ℂ} (hu : nevilleTheta .n τ u ≠ 0) :
    ((mk τ hτ).periodPair.weierstrassP (u / (2 * jacobiK τ) + τ / 2) -
        (mk τ hτ).periodPair.weierstrassP (τ / 2)) / (2 * jacobiK τ) ^ 2 =
      thetaModulus τ ^ 2 * jacobiSnTau τ u ^ 2 := by
  have hK := right_ne_zero_of_mul (two_mul_jacobiK_ne_zero hτ)
  have hs : nevilleTheta .s τ (u + τ * jacobiK τ) ≠ 0 := fun h ↦ hu <| by
    obtain ⟨m, n, hmn⟩ := (nevilleTheta_eq_zero_iff hτ _).1.1 h
    exact (nevilleTheta_eq_zero_iff hτ u).2.2.2.2
      ⟨m, n - 1, by push_cast; linear_combination hmn⟩
  rw [show u / (2 * jacobiK τ) + τ / 2 = (u + τ * jacobiK τ) / (2 * jacobiK τ) by field_simp,
    sub_div, weierstrassP_div_two_mul_jacobiK hτ hs, weierstrassP_tau_div_two,
    jacobiGlaisherTau_n_s_add_tau_mul_jacobiK]
  ring

end TauCeti
