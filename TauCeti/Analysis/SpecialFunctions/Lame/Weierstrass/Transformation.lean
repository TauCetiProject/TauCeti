/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Inversion
public import TauCeti.Analysis.SpecialFunctions.Lame.Weierstrass.Form
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Weierstrass
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Zeros
import TauCeti.Topology.Separation.Hausdorff

/-!
# From the Jacobi form to the Weierstrass form of Lamé's equation

Let `τ` be in the upper half-plane, `K = jacobiK τ`, `k = thetaModulus τ`, and let `℘` be the
Weierstrass function of the lattice `ℤτ + ℤ`. The substitution `z = 2Ku + τK`, `τK = iK′`, takes
Lamé's equation in the complex plane,

  `w′′(z) + (h − ν(ν + 1) k² sn²(z|τ)) w(z) = 0`,

to its Weierstrass form for `Λ(u) = w(2Ku + iK′)`,

  `Λ′′(u) = (ν(ν + 1) ℘(u) + B) Λ(u)`, `B = (2K)² (ν(ν + 1)(1 + k²)/3 − h)`

(DLMF 29.2.6–29.2.9, where `B = −g`). For a real modulus `0 < |k| < 1`, we choose the purely
imaginary representative `τ = iK(k′)/K(k)`.

## Main results

* `UpperHalfPlane.lame_iff_lame_weierstrass`: the two equations are equivalent for a function
  holomorphic on an open set, for every complex `ν` and `h`.
* `UpperHalfPlane.isLameWeierstrassSolution_iff`: the same for an integer order, with
  `PeriodPair.IsLameWeierstrassSolution`.
* `TauCeti.lame_iff_lame_weierstrass_of_modulus` and
  `TauCeti.isLameWeierstrassSolution_iff_of_modulus` give the corresponding equivalences for a
  real modulus `k`, with `z = 2K(k)u + iK(k′)`.
* `TauCeti.lame_weierstrass_constants`: the constants `e₁ = (2K)²(2 − k²)/3`,
  `e₂ = (2K)²(2k² − 1)/3`, `e₃ = −(2K)²(1 + k²)/3` satisfy the conditions of DLMF 29.2.6.

## Implementation notes

The poles of `sn(z|τ)` at `z = 2mK + (2n + 1)iK′` correspond under the substitution to poles of
`℘(u)` at `u = m + nτ`. Lean assigns the value `0` to each function at its poles, so
the pointwise equations there read `w′′ + h w = 0` and `Λ′′ = B Λ`. These extra conditions can
exclude classical solutions. For example, when `n = 1`, a local solution with a double zero at
the pole has nonzero second derivative there. For the classical interpretation, take `U` disjoint
from the poles of `sn`.

The pointwise equations remain equivalent at the poles. Multiplying the shifted equation
by `θ_s²(v)` with `v = z − iK′` and passing to the limit gives `ν(ν + 1) w(z) = 0` at the pole.

The proof follows `lameWeierstrassForm_of_isLameSolutionOn` in `DLMF/Lame/WeierstrassForm.lean` of
B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), which has one implication for
`0 < k < 1`; the argument at the poles is redone here with the Neville theta functions.

## References

* NIST *Digital Library of Mathematical Functions*, (29.2.6)–(29.2.9), <https://dlmf.nist.gov/29.2>.
* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, 4th ed., Cambridge University
  Press, 1927, §23.4, pp. 554–555.
-/

public section

open Complex Filter Topology UpperHalfPlane
open scoped PeriodPair

namespace TauCeti

/-! ### The equation at the poles -/

/-- If `w` is holomorphic near a pole `z₀ = v₀ + iK′` of `sn(·|τ)` and solves Lamé's equation
(with `c = ν(ν + 1)`) away from the poles, then `c w(z₀) = 0`. -/
private theorem mul_eq_zero_of_nevilleTheta_s_eq_zero (τ : ℍ) (c h : ℂ) {w : ℂ → ℂ} {v₀ : ℂ}
    (hw : AnalyticAt ℂ w (v₀ + τ * jacobiK τ)) (hv₀ : nevilleTheta .s τ v₀ = 0)
    (hode : ∀ᶠ v in 𝓝 v₀, nevilleTheta .s τ v ≠ 0 →
      deriv (deriv w) (v + τ * jacobiK τ) +
        (h - c * thetaModulus τ ^ 2 * jacobiSnTau τ (v + τ * jacobiK τ) ^ 2) *
          w (v + τ * jacobiK τ) = 0) :
    c * w (v₀ + τ * jacobiK τ) = 0 := by
  have hk : thetaModulus τ ≠ 0 := thetaModulus_ne_zero τ.im_pos
  have hθ (p : JacobiLetter) : ContinuousAt (nevilleTheta p τ) v₀ :=
    (differentiable_nevilleTheta p τ).continuous.continuousAt
  have hs : ∀ᶠ v in 𝓝[≠] v₀, nevilleTheta .s τ v ≠ 0 :=
    (differentiable_nevilleTheta .s τ v₀).hasDerivAt.eventually_ne
      (deriv_nevilleTheta_ne_zero_of_eq_zero τ.im_pos hv₀)
  have hshift : ContinuousAt (fun v : ℂ ↦ v + τ * jacobiK τ) v₀ := by fun_prop
  have hw₀ : ContinuousAt (fun v ↦ w (v + τ * jacobiK τ)) v₀ :=
    ContinuousAt.comp (f := fun v ↦ v + τ * jacobiK τ) hw.continuousAt hshift
  have hw₂ : ContinuousAt (fun v ↦ deriv (deriv w) (v + τ * jacobiK τ)) v₀ :=
    ContinuousAt.comp (f := fun v ↦ v + τ * jacobiK τ) hw.deriv.deriv.continuousAt hshift
  -- the equation multiplied by `θ_s²(v)`, with `k sn(v + iK′) = θ_n(v)/θ_s(v)`
  have heq : (fun v ↦ c * nevilleTheta .n τ v ^ 2 * w (v + τ * jacobiK τ)) =ᶠ[𝓝[≠] v₀]
      fun v ↦ nevilleTheta .s τ v ^ 2 *
        (deriv (deriv w) (v + τ * jacobiK τ) + h * w (v + τ * jacobiK τ)) := by
    filter_upwards [hs, hode.filter_mono nhdsWithin_le_nhds] with v hv hode
    have h := hode hv
    rw [jacobiSnTau_add_tau_mul_jacobiK, jacobiGlaisherTau_def] at h
    field_simp at h
    linear_combination -h
  have h₀ : c * nevilleTheta .n τ v₀ ^ 2 * w (v₀ + τ * jacobiK τ) = nevilleTheta .s τ v₀ ^ 2 *
      (deriv (deriv w) (v₀ + τ * jacobiK τ) + h * w (v₀ + τ * jacobiK τ)) :=
    ContinuousAt.eq_of_eventuallyEq_nhdsNE
      ((continuousAt_const.mul ((hθ .n).pow 2)).mul hw₀)
      (((hθ .s).pow 2).mul (hw₂.add (continuousAt_const.mul hw₀))) heq
  have hn : nevilleTheta .n τ v₀ ≠ 0 :=
    nevilleTheta_ne_zero_of_eq_zero τ.im_pos (by decide) hv₀
  rw [hv₀, zero_pow two_ne_zero, zero_mul, mul_right_comm] at h₀
  exact (mul_eq_zero.1 h₀).resolve_right (pow_ne_zero 2 hn)

/-! ### The equivalence of the two forms -/

/-- The two equations at one point `u`, for numbers `X` and `W` in place of `w′′` and `w`: they are
equivalent if `2Ku + iK′` is not a pole of `sn(·|τ)`, or if `c W = 0`. -/
private theorem lame_iff_lame_weierstrass_at (τ : ℍ) (c h X W u : ℂ)
    (hu : nevilleTheta .s τ (2 * jacobiK τ * u) ≠ 0 ∨ c * W = 0) :
    X + (h - c * thetaModulus τ ^ 2 *
        jacobiSnTau τ (2 * jacobiK τ * u + τ * jacobiK τ) ^ 2) * W = 0 ↔
      (2 * jacobiK τ) ^ 2 * X = (c * ℘[τ.periodPair] u +
        (2 * jacobiK τ) ^ 2 * (c * (1 + thetaModulus τ ^ 2) / 3 - h)) * W := by
  have hK := mul_ne_zero two_ne_zero (jacobiK_ne_zero τ.im_pos)
  have hK2 := pow_ne_zero 2 hK
  rcases hu with hu | hu
  · have hk : thetaModulus τ ≠ 0 := thetaModulus_ne_zero τ.im_pos
    have hP : ℘[τ.periodPair] u = (jacobiGlaisherTau .n .s τ (2 * jacobiK τ * u) ^ 2 -
        (1 + thetaModulus τ ^ 2) / 3) * (2 * jacobiK τ) ^ 2 := by
      have := weierstrassP_div_two_mul_jacobiK τ.im_pos hu
      rwa [mul_div_cancel_left₀ _ hK, div_eq_iff hK2] at this
    have hsn : thetaModulus τ ^ 2 * jacobiSnTau τ (2 * jacobiK τ * u + τ * jacobiK τ) ^ 2 =
        jacobiGlaisherTau .n .s τ (2 * jacobiK τ * u) ^ 2 := by
      rw [jacobiSnTau_add_tau_mul_jacobiK, mul_pow, inv_pow, mul_inv_cancel_left₀
        (pow_ne_zero 2 hk)]
    rw [hP, mul_assoc c, hsn, ← mul_right_inj' hK2, mul_zero, ← sub_eq_zero (a := _ * X)]
    refine Eq.congr_left ?_
    ring
  · rw [← mul_right_inj' hK2, mul_zero, ← sub_eq_zero (a := _ * X)]
    refine Eq.congr_left ?_
    linear_combination (℘[τ.periodPair] u + (2 * jacobiK τ) ^ 2 * (1 + thetaModulus τ ^ 2) / 3 -
      (2 * jacobiK τ) ^ 2 * thetaModulus τ ^ 2 *
        jacobiSnTau τ (2 * jacobiK τ * u + τ * jacobiK τ) ^ 2) * hu

end TauCeti

open TauCeti

namespace UpperHalfPlane

/-- **The Weierstrass form of Lamé's equation** (DLMF 29.2.6–29.2.9): with `K = jacobiK τ`,
`k = thetaModulus τ` and `iK′ = τK`, a function `w` holomorphic on an open set `U` solves
`w′′ + (h − ν(ν + 1) k² sn²(z|τ)) w = 0` on `U` if and only if `Λ(u) = w(2Ku + iK′)` solves
`Λ′′ = (ν(ν + 1) ℘ + B) Λ`, `B = (2K)² (ν(ν + 1)(1 + k²)/3 − h)`, for `2Ku + iK′ ∈ U`. Here `℘` is
the Weierstrass function of the lattice `ℤτ + ℤ`.
At poles, the equations use Lean’s values `sn = 0` and `℘ = 0`. -/
theorem lame_iff_lame_weierstrass (τ : ℍ) (ν h : ℂ) {w : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hw : DifferentiableOn ℂ w U) :
    (∀ z ∈ U, deriv (deriv w) z +
        (h - ν * (ν + 1) * thetaModulus τ ^ 2 * jacobiSnTau τ z ^ 2) * w z = 0) ↔
      ∀ u : ℂ, 2 * jacobiK τ * u + τ * jacobiK τ ∈ U →
        deriv (deriv fun u ↦ w (2 * jacobiK τ * u + τ * jacobiK τ)) u =
          (ν * (ν + 1) * ℘[τ.periodPair] u +
            (2 * jacobiK τ) ^ 2 * (ν * (ν + 1) * (1 + thetaModulus τ ^ 2) / 3 - h)) *
              w (2 * jacobiK τ * u + τ * jacobiK τ) := by
  have hm := mul_left_surjective₀ (mul_ne_zero two_ne_zero (jacobiK_ne_zero τ.im_pos))
  have hsurj : Function.Surjective fun u : ℂ ↦ 2 * jacobiK τ * u + τ * jacobiK τ :=
    (add_right_surjective (τ * jacobiK τ)).comp hm
  -- if the first equation holds away from the poles, then `ν(ν + 1) w = 0` at the poles
  have hpole (H : ∀ u : ℂ, 2 * jacobiK τ * u + τ * jacobiK τ ∈ U →
      nevilleTheta .s τ (2 * jacobiK τ * u) ≠ 0 →
        deriv (deriv w) (2 * jacobiK τ * u + τ * jacobiK τ) + (h - ν * (ν + 1) *
          thetaModulus τ ^ 2 * jacobiSnTau τ (2 * jacobiK τ * u + τ * jacobiK τ) ^ 2) *
            w (2 * jacobiK τ * u + τ * jacobiK τ) = 0)
      (u : ℂ) (hu : 2 * jacobiK τ * u + τ * jacobiK τ ∈ U) :
      nevilleTheta .s τ (2 * jacobiK τ * u) ≠ 0 ∨
        ν * (ν + 1) * w (2 * jacobiK τ * u + τ * jacobiK τ) = 0 := by
    refine or_iff_not_imp_left.2 fun hs ↦ mul_eq_zero_of_nevilleTheta_s_eq_zero τ _ h
      (hw.analyticAt (hU.mem_nhds hu)) (not_not.1 hs) ?_
    have hc : ContinuousAt (fun v : ℂ ↦ v + τ * jacobiK τ) (2 * jacobiK τ * u) := by fun_prop
    filter_upwards [hc.preimage_mem_nhds (hU.mem_nhds hu)] with v hv hsv
    obtain ⟨u, rfl⟩ := hm v
    exact H u hv hsv
  have hd := iteratedDeriv_comp_mul_left 2 (2 * jacobiK τ) (fun z ↦ w (z + τ * jacobiK τ))
  rw [iteratedDeriv_comp_add_const] at hd
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, smul_eq_mul] at hd
  rw [hsurj.forall, hd]
  exact ⟨fun H u hu ↦ (lame_iff_lame_weierstrass_at τ _ h _ _ u
      (hpole (fun u hu _ ↦ H u hu) u hu)).1 (H u hu),
    fun H u hu ↦ (lame_iff_lame_weierstrass_at τ _ h _ _ u
      (hpole (fun u hu hs ↦ (lame_iff_lame_weierstrass_at τ _ h _ _ u (.inl hs)).2 (H u hu))
        u hu)).2 (H u hu)⟩

/-- **The Weierstrass form of Lamé's equation of integer order**: a function `w` holomorphic on an
open set `U` solves `w′′ + (h − n(n + 1) k² sn²(z|τ)) w = 0` on `U` if and only if
`u ↦ w(2Ku + iK′)` is a solution in the sense of `PeriodPair.IsLameWeierstrassSolution` for the
lattice `ℤτ + ℤ` and the parameter `B = (2K)² (n(n + 1)(1 + k²)/3 − h)`, on the set of `u` with
`2Ku + iK′ ∈ U`. At poles, the equations use Lean’s values `sn = 0` and `℘ = 0`. -/
theorem isLameWeierstrassSolution_iff (τ : ℍ) (n : ℕ) (h : ℂ) {w : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hw : DifferentiableOn ℂ w U) :
    τ.periodPair.IsLameWeierstrassSolution n
        ((2 * jacobiK τ) ^ 2 * (n * (n + 1) * (1 + thetaModulus τ ^ 2) / 3 - h))
        (fun u ↦ w (2 * jacobiK τ * u + τ * jacobiK τ))
        ((fun u ↦ 2 * jacobiK τ * u + τ * jacobiK τ) ⁻¹' U) ↔
      ∀ z ∈ U, deriv (deriv w) z +
        (h - n * (n + 1) * thetaModulus τ ^ 2 * jacobiSnTau τ z ^ 2) * w z = 0 := by
  rw [PeriodPair.isLameWeierstrassSolution_def, τ.lame_iff_lame_weierstrass n h hU hw]
  exact and_iff_right (hw.comp (by fun_prop) fun _ hu ↦ hu)

end UpperHalfPlane

namespace TauCeti

open TauCeti.Real (legendreK)

/-! ### Real moduli -/

/-- **The Weierstrass form of Lamé's equation for a modulus `0 < |k| < 1`**
(DLMF 29.2.6–29.2.9): with `K = legendreK k`, `K′ = legendreK √(1 − k²)` and `τ = iK′/K`, a function
`w` holomorphic on an open set `U` solves `w′′ + (h − ν(ν + 1) k² sn²(z|τ)) w = 0` on `U` if and
only if `u ↦ w(2Ku + iK′)` solves the Weierstrass form for the lattice `ℤτ + ℤ` and
`B = (2K)² (ν(ν + 1)(1 + k²)/3 − h)`, on the set of `u` with `2Ku + iK′ ∈ U`.
At poles, the equations use Lean’s values `sn = 0` and `℘ = 0`. -/
theorem lame_iff_lame_weierstrass_of_modulus {k : ℝ} (hk₀ : k ≠ 0) (hk : k ^ 2 < 1)
    (ν h : ℂ) {w : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hw : DifferentiableOn ℂ w U) :
    (∀ z ∈ U, deriv (deriv w) z + (h - ν * (ν + 1) * k ^ 2 *
        jacobiSnTau (I * (legendreK √(1 - k ^ 2) / legendreK k : ℝ)) z ^ 2) * w z = 0) ↔
      ∀ u : ℂ, 2 * legendreK k * u + I * legendreK √(1 - k ^ 2) ∈ U →
        deriv (deriv fun u ↦ w (2 * legendreK k * u + I * legendreK √(1 - k ^ 2))) u =
          (ν * (ν + 1) * ℘[(mk _ (im_I_mul_legendreK_div_pos hk₀ hk)).periodPair] u +
            (2 * legendreK k) ^ 2 * (ν * (ν + 1) * (1 + k ^ 2) / 3 - h)) *
              w (2 * legendreK k * u + I * legendreK √(1 - k ^ 2)) := by
  obtain ⟨hτ, hτK⟩ := thetaModulus_jacobiK_I_mul_legendreK_div hk₀ hk
  have hK : (legendreK k : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.legendreK_pos hk).ne'
  have hK' : I * ((legendreK √(1 - k ^ 2) / legendreK k : ℝ) : ℂ) * legendreK k =
      I * legendreK √(1 - k ^ 2) := by
    rw [ofReal_div, mul_assoc, div_mul_cancel₀ _ hK]
  have hsq : ((|k| : ℝ) : ℂ) ^ 2 = k ^ 2 := by rw [← ofReal_pow, sq_abs, ofReal_pow]
  simpa only [coe_mk, hτ, hτK, hK', hsq] using
    (mk _ (im_I_mul_legendreK_div_pos hk₀ hk)).lame_iff_lame_weierstrass ν h hU hw

/-- The integer-order case of `lame_iff_lame_weierstrass_of_modulus` for `0 < |k| < 1`,
expressed using `PeriodPair.IsLameWeierstrassSolution`.
At poles, the equations use Lean’s values `sn = 0` and `℘ = 0`. -/
theorem isLameWeierstrassSolution_iff_of_modulus {k : ℝ} (hk₀ : k ≠ 0) (hk : k ^ 2 < 1) (n : ℕ)
    (h : ℂ) {w : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hw : DifferentiableOn ℂ w U) :
    (mk _ (im_I_mul_legendreK_div_pos hk₀ hk)).periodPair.IsLameWeierstrassSolution n
        ((2 * legendreK k) ^ 2 * (n * (n + 1) * (1 + k ^ 2) / 3 - h))
        (fun u ↦ w (2 * legendreK k * u + I * legendreK √(1 - k ^ 2)))
        ((fun u : ℂ ↦ 2 * legendreK k * u + I * legendreK √(1 - k ^ 2)) ⁻¹' U) ↔
      ∀ z ∈ U, deriv (deriv w) z + (h - n * (n + 1) * k ^ 2 *
        jacobiSnTau (I * (legendreK √(1 - k ^ 2) / legendreK k : ℝ)) z ^ 2) * w z = 0 := by
  rw [PeriodPair.isLameWeierstrassSolution_def,
    lame_iff_lame_weierstrass_of_modulus hk₀ hk n h hU hw]
  exact and_iff_right (hw.comp (by fun_prop) fun _ hu ↦ hu)

/-- **The constants of the Weierstrass form** (DLMF 29.2.6): for `k² < 1`, `K = legendreK k`,
`e₁ = (2K)²(2 − k²)/3`, `e₂ = (2K)²(2k² − 1)/3` and `e₃ = −(2K)²(1 + k²)/3` one has `e₂ < e₁`,
`e₁ + e₂ + e₃ = 0`, `(e₂ − e₃)/(e₁ − e₃) = k²` and `e₁ − e₃ = (2K)²`, and `e₃ < e₂` if `k ≠ 0`. -/
theorem lame_weierstrass_constants {k : ℝ} (hk : k ^ 2 < 1) :
    let K := legendreK k
    let e₁ := (2 * K) ^ 2 * (2 - k ^ 2) / 3
    let e₂ := (2 * K) ^ 2 * (2 * k ^ 2 - 1) / 3
    let e₃ := -((2 * K) ^ 2 * (1 + k ^ 2) / 3)
    e₂ < e₁ ∧ (k ≠ 0 → e₃ < e₂) ∧ e₁ + e₂ + e₃ = 0 ∧ (e₂ - e₃) / (e₁ - e₃) = k ^ 2 ∧
      e₁ - e₃ = (2 * K) ^ 2 := by
  intro K e₁ e₂ e₃
  have hK : 0 < (2 * K) ^ 2 := pow_pos (mul_pos two_pos (Real.legendreK_pos hk)) 2
  have h₁₃ : e₁ - e₃ = (2 * K) ^ 2 := by simp only [e₁, e₃]; ring
  have h₂₃ : e₂ - e₃ = k ^ 2 * (2 * K) ^ 2 := by simp only [e₂, e₃]; ring
  refine ⟨sub_pos.1 ?_, fun hk₀ ↦ sub_pos.1 (h₂₃ ▸ mul_pos (sq_pos_of_ne_zero hk₀) hK), ?_, ?_, h₁₃⟩
  · rw [show e₁ - e₂ = (1 - k ^ 2) * (2 * K) ^ 2 by simp only [e₁, e₂]; ring]
    exact mul_pos (sub_pos.2 hk) hK
  · simp only [e₁, e₂, e₃]
    ring
  · rw [h₁₃, h₂₃, mul_div_cancel_right₀ _ hK.ne']

end TauCeti
