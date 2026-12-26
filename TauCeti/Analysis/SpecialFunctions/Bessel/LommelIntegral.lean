/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.J.Basic
import TauCeti.Analysis.SpecialFunctions.Bessel.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Recurrence
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lommel's integrals of products of two Bessel functions

If `𝒞` and `𝒟` are solutions of the recurrences of the Bessel functions of order `ν`, then
(DLMF 10.22.4 and 10.22.5)

```text
d/dz [z (a 𝒞_{ν+1}(az) 𝒟_ν(bz) − b 𝒞_ν(az) 𝒟_{ν+1}(bz))] = (a² − b²) z 𝒞_ν(az) 𝒟_ν(bz),
d/dz [z² (2 𝒞_ν(az) 𝒟_ν(az) − 𝒞_{ν−1}(az) 𝒟_{ν+1}(az) − 𝒞_{ν+1}(az) 𝒟_{ν−1}(az)) / 4]
  = z 𝒞_ν(az) 𝒟_ν(az).
```

Both are proved once for functions satisfying first-order recurrences with a sign parameter `σ`,
so that they apply to `J_ν`, `Y_ν` and the Hankel functions (`σ = 1`) and to the modified Bessel
functions `I_ν` and `e^{νπi} K_ν` (`σ = −1`), and then stated for `J_ν` on the slit plane. The
factor `e^{νπi}` makes the signs of `K` alternate with the order: for `𝒞_ν = K_ν` itself, take
`−K_{ν+1}` and `−K_{ν−1}` as the functions of orders `ν + 1` and `ν − 1`.

For `Re ν > −1`, and for negative integers `ν` (where `J_ν = (−1)^ν J_{−ν}`), the primitives for
`J_ν` vanish at `0`, and integration over `[0, x]` gives, for all complex `a`, `b` and all real `x`,

```text
(a² − b²) ∫₀ˣ t J_ν(at) J_ν(bt) dt = x (a J_{ν+1}(ax) J_ν(bx) − b J_ν(ax) J_{ν+1}(bx)),
∫₀ˣ t J_ν(at)² dt = x² (J_ν(ax)² − J_{ν−1}(ax) J_{ν+1}(ax)) / 2.
```

No condition on `a` and `b` relative to the cut of `J_ν` is needed: for real `t > 0` the principal
power satisfies `(at)^ν = a^ν t^ν`, so `t ↦ J_ν(at)` is `a^ν t^ν` times an entire function of `t`
for every complex `a`. In particular `J_ν(a ·)` and `J_ν(b ·)` are orthogonal on `[0, x]` with
weight `t` when `J_ν(ax) = J_ν(bx) = 0` and `a² ≠ b²`, for arbitrary complex zeros; with `b` the
conjugate of `a` this is the classical route to the reality of the zeros of `J_ν` for real
`ν > −1`. The orthogonality relation is stated for every order `ν`: when the integrand is not
integrable, its integral is `0` by convention.

## Main results

* `HasDerivAt.mul_sub_of_bessel_recurrence`, `HasDerivAt.sq_mul_sub_of_bessel_recurrence`:
  Lommel's two primitives, for functions satisfying the recurrences.
* `Complex.hasDerivAt_mul_besselJ_mul_besselJ_sub`,
  `Complex.hasDerivAt_sq_div_two_mul_besselJ_sq_sub`: the two primitives for `J_ν` on the slit
  plane.
* `Complex.intervalIntegrable_pow_mul_besselJ_mul_besselJ`,
  `Complex.tendsto_pow_mul_besselJ_mul_besselJ_nhdsGT_zero`: integrability and the limit as
  `t → 0⁺` of `tⁿ J_μ(at) J_ν(bt)`.
* `Complex.intervalIntegrable_mul_besselJ_mul_besselJ`: integrability of `t J_ν(at) J_ν(bt)`
  for `Re ν > −1` or negative integer `ν`.
* `Complex.sq_sub_sq_mul_integral_mul_besselJ_mul_besselJ`, `Complex.integral_mul_besselJ_sq`:
  Lommel's integrals over `[0, x]`.
* `Complex.integral_mul_besselJ_mul_besselJ_eq_zero`,
  `Complex.integral_mul_besselJ_sq_of_besselJ_eq_zero`: orthogonality and normalization at zeros of
  `J_ν`.

The proofs are adapted from B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>),
`DLMF/Bessel/Lommel.lean`, which treats `J_ν` with positive real `a`, `b` on `[0, 1]`.

## References

* NIST *Digital Library of Mathematical Functions*, §10.22(i), 10.22.4–10.22.5, and 10.22.37,
  <https://dlmf.nist.gov/10.22>.
* N. N. Lebedev, *Special Functions and Their Applications*, Dover, 1972, §5.14, (5.14.3)–(5.14.6),
  pp. 128–129.
* N. M. Temme, *Special Functions: An Introduction to the Classical Functions of Mathematical
  Physics*, Wiley, 1996, p. 245.
-/

public section

open Filter MeasureTheory Set Topology

namespace Complex

/-! ### The primitives for solutions of the recurrences -/

section Recurrence

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]

/-- **Lommel's first primitive** (DLMF 10.22.4). Let `u`, `u₁` satisfy the recurrences
`u′ = (ν/z) u − a σ u₁` and `u₁′ = a u − ((ν + 1)/z) u₁` at `z ≠ 0`, as do
`u(z) = J_ν(az)`, `u₁(z) = J_{ν+1}(az)` with `σ = 1`, and let `v`, `v₁` satisfy them with `b` in
place of `a`. Then `z (a u₁ v − b u v₁)` has derivative `(a² − b²) z u v` at `z`. The variable may
be real or complex. -/
theorem _root_.HasDerivAt.mul_sub_of_bessel_recurrence {u u₁ v v₁ : 𝕜 → ℂ} {ν σ a b : ℂ} {z : 𝕜}
    (hu : HasDerivAt u (ν / algebraMap 𝕜 ℂ z * u z - a * σ * u₁ z) z)
    (hu₁ : HasDerivAt u₁ (a * u z - (ν + 1) / algebraMap 𝕜 ℂ z * u₁ z) z)
    (hv : HasDerivAt v (ν / algebraMap 𝕜 ℂ z * v z - b * σ * v₁ z) z)
    (hv₁ : HasDerivAt v₁ (b * v z - (ν + 1) / algebraMap 𝕜 ℂ z * v₁ z) z) (hz : z ≠ 0) :
    HasDerivAt (fun w => algebraMap 𝕜 ℂ w * (a * u₁ w * v w - b * u w * v₁ w))
      ((a ^ 2 - b ^ 2) * algebraMap 𝕜 ℂ z * u z * v z) z := by
  have hz' : algebraMap 𝕜 ℂ z ≠ 0 := (map_ne_zero _).2 hz
  have hid : HasDerivAt (algebraMap 𝕜 ℂ) 1 z := by
    simpa only [coe_algebraMapCLM, map_one] using (algebraMapCLM 𝕜 ℂ).hasDerivAt (x := z)
  refine (hid.mul
    (((hu₁.const_mul a).mul hv).sub ((hu.const_mul b).mul hv₁))).congr_deriv ?_
  simp only [Pi.sub_apply, Pi.mul_apply, one_mul]
  field_simp
  ring

/-- **Lommel's second primitive** (DLMF 10.22.5). Let `u₀`, `u`, `u₁` satisfy at `z` the
recurrences of `𝒞_{ν−1}(az)`, `𝒞_ν(az)`, `𝒞_{ν+1}(az)`, for instance those of `J` with `σ = 1`, and
let `v₀`, `v`, `v₁` satisfy the same recurrences. Then `z² (2 u v − u₀ v₁ − u₁ v₀) / 4` has
derivative `z u v` at `z`. The variable may be real or complex. -/
theorem _root_.HasDerivAt.sq_mul_sub_of_bessel_recurrence {u₀ u u₁ v₀ v v₁ : 𝕜 → ℂ} {ν σ a : ℂ}
    {z : 𝕜}
    (hu₀ : HasDerivAt u₀ ((ν - 1) / algebraMap 𝕜 ℂ z * u₀ z - a * σ * u z) z)
    (hu : HasDerivAt u (a / 2 * (u₀ z - σ * u₁ z)) z)
    (hu₁ : HasDerivAt u₁ (a * u z - (ν + 1) / algebraMap 𝕜 ℂ z * u₁ z) z)
    (hv₀ : HasDerivAt v₀ ((ν - 1) / algebraMap 𝕜 ℂ z * v₀ z - a * σ * v z) z)
    (hv : HasDerivAt v (a / 2 * (v₀ z - σ * v₁ z)) z)
    (hv₁ : HasDerivAt v₁ (a * v z - (ν + 1) / algebraMap 𝕜 ℂ z * v₁ z) z) :
    HasDerivAt
      (fun w => algebraMap 𝕜 ℂ w ^ 2 * (2 * u w * v w - u₀ w * v₁ w - u₁ w * v₀ w) / 4)
      (algebraMap 𝕜 ℂ z * u z * v z) z := by
  have hid : HasDerivAt (algebraMap 𝕜 ℂ) 1 z := by
    simpa only [coe_algebraMapCLM, map_one] using (algebraMapCLM 𝕜 ℂ).hasDerivAt (x := z)
  refine (((hid.pow 2).mul
    ((((hu.const_mul 2).mul hv).sub (hu₀.mul hv₁)).sub (hu₁.mul hv₀))).div_const 4).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one, Pi.sub_apply, Pi.mul_apply,
    Pi.pow_apply]
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have hz' : algebraMap 𝕜 ℂ z ≠ 0 := (map_ne_zero _).2 hz
  field_simp
  ring

end Recurrence

/-! ### The primitives for `J_ν` -/

section Scaled

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]

/-- Lommel's first primitive for `J_ν`, from the derivative formula for `w ↦ J_μ(cw)`. -/
private theorem hasDerivAt_mul_besselJ_mul_besselJ_sub_aux (ν : ℂ) {a b : ℂ} {z : 𝕜}
    (h : ∀ c ∈ ({a, b} : Set ℂ), ∀ μ, HasDerivAt (fun w => besselJ μ (c * algebraMap 𝕜 ℂ w))
      (μ / algebraMap 𝕜 ℂ z * besselJ μ (c * algebraMap 𝕜 ℂ z) -
        c * besselJ (μ + 1) (c * algebraMap 𝕜 ℂ z)) z) :
    HasDerivAt (fun w => algebraMap 𝕜 ℂ w *
        (a * besselJ (ν + 1) (a * algebraMap 𝕜 ℂ w) * besselJ ν (b * algebraMap 𝕜 ℂ w) -
          b * besselJ ν (a * algebraMap 𝕜 ℂ w) * besselJ (ν + 1) (b * algebraMap 𝕜 ℂ w)))
      ((a ^ 2 - b ^ 2) * algebraMap 𝕜 ℂ z * besselJ ν (a * algebraMap 𝕜 ℂ z) *
        besselJ ν (b * algebraMap 𝕜 ℂ z)) z := by
  rcases eq_or_ne z 0 with rfl | hz
  · -- `J₁(cw)` has derivative `c/2` at `0`, so the formula for order `1` forces `a = b = 0`
    have h0 (c : ℂ) (hc : c ∈ ({a, b} : Set ℂ)) : c = 0 := by
      simpa [besselJ_zero] using
        (h c hc 1).besselJ_const_mul_sub_one_of_add_one.unique (h c hc 1)
    simp [h0 a (by simp), h0 b (by simp), hasDerivAt_const]
  have h₁ (c : ℂ) (hc : c ∈ ({a, b} : Set ℂ)) :=
    (h c hc (ν + 1)).besselJ_const_mul_sub_one_of_add_one
  simp only [add_sub_cancel_right] at h₁
  exact HasDerivAt.mul_sub_of_bessel_recurrence (σ := 1)
    (by simpa only [mul_one] using h a (by simp) ν) (h₁ a (by simp))
    (by simpa only [mul_one] using h b (by simp) ν) (h₁ b (by simp)) hz

/-- Lommel's second primitive for `J_ν`, from the derivative formula for `w ↦ J_μ(aw)`. -/
private theorem hasDerivAt_sq_div_two_mul_besselJ_sq_sub_aux (ν : ℂ) {a : ℂ} {z : 𝕜}
    (h : ∀ μ, HasDerivAt (fun w => besselJ μ (a * algebraMap 𝕜 ℂ w))
      (μ / algebraMap 𝕜 ℂ z * besselJ μ (a * algebraMap 𝕜 ℂ z) -
        a * besselJ (μ + 1) (a * algebraMap 𝕜 ℂ z)) z) :
    HasDerivAt (fun w => algebraMap 𝕜 ℂ w ^ 2 / 2 * (besselJ ν (a * algebraMap 𝕜 ℂ w) ^ 2 -
        besselJ (ν - 1) (a * algebraMap 𝕜 ℂ w) * besselJ (ν + 1) (a * algebraMap 𝕜 ℂ w)))
      (algebraMap 𝕜 ℂ z * besselJ ν (a * algebraMap 𝕜 ℂ z) ^ 2) z := by
  have h₀ : HasDerivAt (fun w => besselJ (ν - 1) (a * algebraMap 𝕜 ℂ w))
      ((ν - 1) / algebraMap 𝕜 ℂ z * besselJ (ν - 1) (a * algebraMap 𝕜 ℂ z) -
        a * 1 * besselJ ν (a * algebraMap 𝕜 ℂ z)) z := by
    simpa only [sub_add_cancel, mul_one] using h (ν - 1)
  have h₁ := (h (ν + 1)).besselJ_const_mul_sub_one_of_add_one
  rw [add_sub_cancel_right] at h₁
  have h₂ := (h ν).congr_deriv (g' := a / 2 * (besselJ (ν - 1) (a * algebraMap 𝕜 ℂ z) -
      1 * besselJ (ν + 1) (a * algebraMap 𝕜 ℂ z))) (by
    linear_combination ((h ν).unique (h ν).besselJ_const_mul_sub_one_of_add_one) / 2)
  convert HasDerivAt.sq_mul_sub_of_bessel_recurrence (σ := 1)
    (u := fun w => besselJ ν (a * algebraMap 𝕜 ℂ w))
    (v := fun w => besselJ ν (a * algebraMap 𝕜 ℂ w)) h₀ h₂ h₁ h₀ h₂ h₁ using 1
  · funext w
    ring
  · ring

end Scaled

/-- **Lommel's first primitive for `J_ν`** (DLMF 10.22.4): the function
`z (a J_{ν+1}(az) J_ν(bz) − b J_ν(az) J_{ν+1}(bz))` has derivative `(a² − b²) z J_ν(az) J_ν(bz)`
wherever `az` and `bz` lie on the slit plane. -/
theorem hasDerivAt_mul_besselJ_mul_besselJ_sub (ν : ℂ) {a b z : ℂ} (ha : a * z ∈ slitPlane)
    (hb : b * z ∈ slitPlane) :
    HasDerivAt (fun w => w * (a * besselJ (ν + 1) (a * w) * besselJ ν (b * w) -
        b * besselJ ν (a * w) * besselJ (ν + 1) (b * w)))
      ((a ^ 2 - b ^ 2) * z * besselJ ν (a * z) * besselJ ν (b * z)) z := by
  have h := hasDerivAt_mul_besselJ_mul_besselJ_sub_aux (𝕜 := ℂ) ν (a := a) (b := b) (z := z)
  simp only [Algebra.algebraMap_self_apply] at h
  refine h ?_
  rintro c (rfl | rfl) μ
  exacts [hasDerivAt_besselJ_const_mul μ ha, hasDerivAt_besselJ_const_mul μ hb]

/-- **Lommel's second primitive for `J_ν`** (DLMF 10.22.5 with `𝒞 = 𝒟 = J`): the function
`(z²/2) (J_ν(az)² − J_{ν−1}(az) J_{ν+1}(az))` has derivative `z J_ν(az)²` wherever `az` lies on the
slit plane. -/
theorem hasDerivAt_sq_div_two_mul_besselJ_sq_sub (ν : ℂ) {a z : ℂ} (ha : a * z ∈ slitPlane) :
    HasDerivAt (fun w => w ^ 2 / 2 *
        (besselJ ν (a * w) ^ 2 - besselJ (ν - 1) (a * w) * besselJ (ν + 1) (a * w)))
      (z * besselJ ν (a * z) ^ 2) z := by
  have h := hasDerivAt_sq_div_two_mul_besselJ_sq_sub_aux (𝕜 := ℂ) ν (a := a) (z := z)
  simp only [Algebra.algebraMap_self_apply] at h
  exact h fun μ => hasDerivAt_besselJ_const_mul μ ha

/-! ### Behaviour at `0` -/

/-- For `t > 0` the product `tⁿ J_μ(at) J_ν(bt)` is `t^{n + μ + ν}` times a continuous function. -/
private theorem pow_mul_besselJ_mul_besselJ_eq (n : ℕ) (μ ν a b : ℂ) {t : ℝ} (ht : 0 < t) :
    (t : ℂ) ^ n * besselJ μ (a * t) * besselJ ν (b * t) = (t : ℂ) ^ (n + μ + ν) *
      (a ^ μ * b ^ ν * besselJEntire μ (a ^ 2 * (t : ℂ) ^ 2) *
        besselJEntire ν (b ^ 2 * (t : ℂ) ^ 2)) := by
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  rw [besselJ_mul_ofReal μ a ht.le, besselJ_mul_ofReal ν b ht.le, cpow_add _ _ ht0,
    cpow_add _ _ ht0, cpow_natCast]
  ring

private theorem continuous_besselJEntire_mul (μ ν a b : ℂ) :
    Continuous fun t : ℝ => a ^ μ * b ^ ν * besselJEntire μ (a ^ 2 * (t : ℂ) ^ 2) *
      besselJEntire ν (b ^ 2 * (t : ℂ) ^ 2) := by
  have hμ := (differentiable_besselJEntire μ).continuous
  have hν := (differentiable_besselJEntire ν).continuous
  fun_prop

/-- For `Re μ + Re ν + n > 0`, `tⁿ J_μ(at) J_ν(bt)` tends to `0` as `t → 0⁺`, for all complex `a`
and `b`. -/
theorem tendsto_pow_mul_besselJ_mul_besselJ_nhdsGT_zero {n : ℕ} {μ ν : ℂ}
    (h : 0 < n + μ.re + ν.re) (a b : ℂ) :
    Tendsto (fun t : ℝ => (t : ℂ) ^ n * besselJ μ (a * t) * besselJ ν (b * t)) (𝓝[>] 0)
      (𝓝 0) := by
  have h' : 0 < (n + μ + ν).re := by simpa using h
  have hc := ((continuousAt_ofReal_cpow_const 0 (n + μ + ν) (Or.inl h')).mul
    (continuous_besselJEntire_mul μ ν a b).continuousAt).tendsto
  simp only [Pi.mul_apply, ofReal_zero] at hc
  rw [zero_cpow (fun h0 => h'.ne' (by rw [h0, zero_re])), zero_mul] at hc
  refine (hc.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (pow_mul_besselJ_mul_besselJ_eq n μ ν a b ht).symm

/-- For `Re μ + Re ν + n > −1`, `tⁿ J_μ(at) J_ν(bt)` is integrable on every interval with endpoint
`0`, for all complex `a` and `b`. -/
theorem intervalIntegrable_pow_mul_besselJ_mul_besselJ {n : ℕ} {μ ν : ℂ}
    (h : -1 < n + μ.re + ν.re) (a b : ℂ) (x : ℝ) :
    IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ n * besselJ μ (a * t) * besselJ ν (b * t))
      volume 0 x := by
  have key (a b : ℂ) {x : ℝ} (hx : 0 ≤ x) : IntervalIntegrable
      (fun t : ℝ => (t : ℂ) ^ n * besselJ μ (a * t) * besselJ ν (b * t)) volume 0 x := by
    refine ((intervalIntegral.intervalIntegrable_cpow' (r := n + μ + ν) (by simpa using h)
      ).mul_continuousOn (continuous_besselJEntire_mul μ ν a b).continuousOn).congr ?_
    intro t ht
    rw [uIoc_of_le hx] at ht
    exact (pow_mul_besselJ_mul_besselJ_eq n μ ν a b ht.1).symm
  rcases le_total 0 x with hx | hx
  · exact key a b hx
  · have h := ((IntervalIntegrable.iff_comp_neg (by finiteness)).1
      (key (-a) (-b) (neg_nonneg.2 hx))).const_mul ((-1) ^ n)
    simp only [neg_zero, neg_neg] at h
    refine h.congr fun t _ => ?_
    simp only [ofReal_neg, neg_mul_neg]
    rw [← mul_assoc, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg]

/-- For integer orders `k` and `l` the product `tⁿ J_k(at) J_l(bt)` is continuous in `t`. -/
private theorem continuous_pow_mul_besselJ_int_mul_besselJ_int (n : ℕ) (k l : ℤ) (a b : ℂ) :
    Continuous fun t : ℝ => (t : ℂ) ^ n * besselJ k (a * t) * besselJ l (b * t) := by
  have h (m : ℤ) : Continuous (besselJ m) :=
    continuous_iff_continuousAt.2 fun z => (analyticAt_besselJ_int m z).continuousAt
  fun_prop

/-- For `Re ν > −1` or `ν` a negative integer, `t J_ν(at) J_ν(bt)` is integrable on every interval
with endpoint `0`. -/
theorem intervalIntegrable_mul_besselJ_mul_besselJ {ν : ℂ}
    (hν : -1 < ν.re ∨ Gamma (ν + 1) = 0) (a b : ℂ) (x : ℝ) :
    IntervalIntegrable (fun t : ℝ => (t : ℂ) * besselJ ν (a * t) * besselJ ν (b * t))
      volume 0 x := by
  rcases hν with hν | hν
  · simpa only [pow_one] using intervalIntegrable_pow_mul_besselJ_mul_besselJ (n := 1) (μ := ν)
      (ν := ν) (by rw [Nat.cast_one]; linarith) a b x
  · obtain ⟨k, _, rfl⟩ := (Gamma_add_one_eq_zero_iff _).1 hν
    simpa only [pow_one] using
      (continuous_pow_mul_besselJ_int_mul_besselJ_int 1 k k a b).intervalIntegrable 0 x

/-- For `Re ν > −1` or `ν` a negative integer, and integers `j`, `k` with `j + k + n ≥ 2`, `n ≠ 0`,
`tⁿ J_{ν+j}(at) J_{ν+k}(bt)` tends to `0` as `t → 0⁺`. -/
private theorem tendsto_pow_mul_besselJ_add_mul_besselJ_add_nhdsGT_zero {ν : ℂ}
    (hν : -1 < ν.re ∨ Gamma (ν + 1) = 0) {n : ℕ} (hn : n ≠ 0) (j k : ℤ)
    (hjk : (2 : ℝ) ≤ n + j + k) (a b : ℂ) :
    Tendsto (fun t : ℝ => (t : ℂ) ^ n * besselJ (ν + j) (a * t) * besselJ (ν + k) (b * t))
      (𝓝[>] 0) (𝓝 0) := by
  rcases hν with hν | hν
  · exact tendsto_pow_mul_besselJ_mul_besselJ_nhdsGT_zero
      (by simp only [add_re, intCast_re]; linarith) a b
  · obtain ⟨l, _, rfl⟩ := (Gamma_add_one_eq_zero_iff _).1 hν
    have h := ((continuous_pow_mul_besselJ_int_mul_besselJ_int n (l + j) (l + k) a b).tendsto
      0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa only [Int.cast_add, ofReal_zero, zero_pow hn, zero_mul] using h

/-! ### Lommel's integrals over `[0, x]` -/

/-- **Lommel's first integral** (DLMF 10.22.4 over `[0, x]`): for `Re ν > −1` or `ν` a negative
integer (that is, `Γ(ν + 1) = 0` in Mathlib's convention for poles), all complex `a`, `b` and all
real `x`,
`(a² − b²) ∫₀ˣ t J_ν(at) J_ν(bt) dt = x (a J_{ν+1}(ax) J_ν(bx) − b J_ν(ax) J_{ν+1}(bx))`. -/
theorem sq_sub_sq_mul_integral_mul_besselJ_mul_besselJ {ν : ℂ}
    (hν : -1 < ν.re ∨ Gamma (ν + 1) = 0) (a b : ℂ) (x : ℝ) :
    (a ^ 2 - b ^ 2) * ∫ t in (0 : ℝ)..x, (t : ℂ) * besselJ ν (a * t) * besselJ ν (b * t) =
      x * (a * besselJ (ν + 1) (a * x) * besselJ ν (b * x) -
        b * besselJ ν (a * x) * besselJ (ν + 1) (b * x)) := by
  -- for `x > 0` the first primitive vanishes at `0⁺`; `x < 0` follows by `(a, b) ↦ (-a, -b)`
  have key (a b : ℂ) {x : ℝ} (hx : 0 < x) :
      (a ^ 2 - b ^ 2) * ∫ t in (0 : ℝ)..x, (t : ℂ) * besselJ ν (a * t) * besselJ ν (b * t) =
        x * (a * besselJ (ν + 1) (a * x) * besselJ ν (b * x) -
          b * besselJ ν (a * x) * besselJ (ν + 1) (b * x)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine (TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto_nhdsGT (m := 0)
      (G := fun t : ℝ => (t : ℂ) * (a * besselJ (ν + 1) (a * t) * besselJ ν (b * t) -
        b * besselJ ν (a * t) * besselJ (ν + 1) (b * t))) hx (fun t ht => ?_) ?_ ?_).trans
      (sub_zero _)
    · have h := hasDerivAt_mul_besselJ_mul_besselJ_sub_aux (𝕜 := ℝ) ν (a := a) (b := b) (z := t)
      simp only [coe_algebraMap] at h
      simpa only [mul_assoc] using
        h fun c _ μ => hasDerivAt_besselJ_const_mul_ofReal μ c ht.1.ne'
    · simpa only [mul_assoc] using
        (intervalIntegrable_mul_besselJ_mul_besselJ hν a b x).const_mul (a ^ 2 - b ^ 2)
    · have h₁ := (tendsto_pow_mul_besselJ_add_mul_besselJ_add_nhdsGT_zero hν
        one_ne_zero 1 0 (by norm_num) a b).const_mul a
      have h₂ := (tendsto_pow_mul_besselJ_add_mul_besselJ_add_nhdsGT_zero hν
        one_ne_zero 0 1 (by norm_num) a b).const_mul b
      simp only [Int.cast_one, Int.cast_zero, add_zero] at h₁ h₂
      simpa only [mul_zero, sub_zero] using (h₁.sub h₂).congr fun t => by ring
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [TauCeti.intervalIntegral.integral_eq_neg_integral_comp_neg, neg_zero]
    have h := key (-a) (-b) (neg_pos.2 hx)
    simp only [ofReal_neg, neg_sq, neg_mul, mul_neg, neg_neg] at h ⊢
    rw [intervalIntegral.integral_neg]
    linear_combination h
  · simp
  · exact key a b hx

/-- **Lommel's second integral** (DLMF 10.22.5 over `[0, x]`): for `Re ν > −1` or `ν` a negative
integer (that is, `Γ(ν + 1) = 0` in Mathlib's convention for poles), every complex `a` and every
real `x`,
`∫₀ˣ t J_ν(at)² dt = (x²/2) (J_ν(ax)² − J_{ν−1}(ax) J_{ν+1}(ax))`. -/
theorem integral_mul_besselJ_sq {ν : ℂ} (hν : -1 < ν.re ∨ Gamma (ν + 1) = 0) (a : ℂ) (x : ℝ) :
    ∫ t in (0 : ℝ)..x, (t : ℂ) * besselJ ν (a * t) ^ 2 =
      x ^ 2 / 2 * (besselJ ν (a * x) ^ 2 - besselJ (ν - 1) (a * x) * besselJ (ν + 1) (a * x)) := by
  have key (a : ℂ) {x : ℝ} (hx : 0 < x) : ∫ t in (0 : ℝ)..x, (t : ℂ) * besselJ ν (a * t) ^ 2 =
      x ^ 2 / 2 *
        (besselJ ν (a * x) ^ 2 - besselJ (ν - 1) (a * x) * besselJ (ν + 1) (a * x)) := by
    refine (TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto_nhdsGT (m := 0)
      (G := fun t : ℝ => (t : ℂ) ^ 2 / 2 *
        (besselJ ν (a * t) ^ 2 - besselJ (ν - 1) (a * t) * besselJ (ν + 1) (a * t))) hx
      (fun t ht => ?_) ?_ ?_).trans (sub_zero _)
    · have h := hasDerivAt_sq_div_two_mul_besselJ_sq_sub_aux (𝕜 := ℝ) ν (a := a) (z := t)
      simp only [coe_algebraMap] at h
      exact h fun μ => hasDerivAt_besselJ_const_mul_ofReal μ a ht.1.ne'
    · simpa only [sq, mul_assoc] using intervalIntegrable_mul_besselJ_mul_besselJ hν a a x
    · have h₁ := (tendsto_pow_mul_besselJ_add_mul_besselJ_add_nhdsGT_zero hν
        two_ne_zero 0 0 (by norm_num) a a).const_mul 2⁻¹
      have h₂ := (tendsto_pow_mul_besselJ_add_mul_besselJ_add_nhdsGT_zero hν
        two_ne_zero (-1) 1 (by norm_num) a a).const_mul 2⁻¹
      simp only [Int.cast_one, Int.cast_neg, Int.cast_zero, add_zero, ← sub_eq_add_neg] at h₁ h₂
      simpa only [mul_zero, sub_zero] using (h₁.sub h₂).congr fun t => by ring
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [TauCeti.intervalIntegral.integral_eq_neg_integral_comp_neg, neg_zero]
    simpa using key (-a) (neg_pos.2 hx)
  · simp
  · exact key a hx

/-- For `Re ν ≤ −1` with `ν` not a negative integer, and `a`, `b` nonzero, `t J_ν(at) J_ν(bt)` is
not integrable at `0`: it is `t^{1 + 2ν}` times a continuous function that does not vanish at
`0`. -/
private theorem not_intervalIntegrable_mul_besselJ_mul_besselJ {ν a b : ℂ} {x : ℝ} (hx : 0 < x)
    (hν : ν.re ≤ -1) (hΓ : Gamma (ν + 1) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    ¬IntervalIntegrable (fun t : ℝ => (t : ℂ) * besselJ ν (a * t) * besselJ ν (b * t))
      volume 0 x := by
  intro hi
  have hc := continuous_besselJEntire_mul ν ν a b
  set F : ℝ → ℂ := fun t => a ^ ν * b ^ ν * besselJEntire ν (a ^ 2 * (t : ℂ) ^ 2) *
    besselJEntire ν (b ^ 2 * (t : ℂ) ^ 2)
  have hF0 : F 0 ≠ 0 := by simp [F, hΓ, ha, hb, cpow_eq_zero_iff]
  obtain ⟨δ, hδ, hFδ⟩ := Metric.eventually_nhds_iff.1 (hc.continuousAt.eventually_ne hF0)
  set y := min x (δ / 2)
  have hy : 0 < y := lt_min hx (half_pos hδ)
  have hF (t : ℝ) (ht : t ∈ Icc 0 y) : F t ≠ 0 := hFδ <| by
    rw [Real.dist_0_eq_abs, abs_of_nonneg ht.1]
    linarith [ht.2.trans (min_le_right x (δ / 2))]
  have hi' : IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ (1 + ν + ν)) volume 0 y := by
    have hsub : uIcc 0 y ⊆ uIcc 0 x := by
      rw [uIcc_of_le hy.le, uIcc_of_le hx.le]
      exact Icc_subset_Icc_right (min_le_left _ _)
    refine ((hi.mono_set hsub).mul_continuousOn (g := fun t => (F t)⁻¹) ?_).congr fun t ht => ?_
    · rw [uIcc_of_le hy.le]
      exact hc.continuousOn.inv₀ hF
    · rw [uIoc_of_le hy.le] at ht
      have h := pow_mul_besselJ_mul_besselJ_eq 1 ν ν a b ht.1
      simp only [pow_one, Nat.cast_one] at h
      exact (congrArg (· * (F t)⁻¹) h).trans (mul_inv_cancel_right₀ (hF t ⟨ht.1.le, ht.2⟩) _)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hy.le,
    intervalIntegral.integrableOn_Ioo_cpow_iff hy] at hi'
  simp only [add_re, one_re] at hi'
  linarith

/-- **Orthogonality at zeros** (DLMF 10.22.37 for distinct zeros): if `ax` and `bx` are zeros of
`J_ν`, real or complex, and `a² ≠ b²`, then `∫₀ˣ t J_ν(at) J_ν(bt) dt = 0`. For `Re ν > −1`
and for negative integers `ν` the integrand is integrable
(`Complex.intervalIntegrable_mul_besselJ_mul_besselJ`). For other orders it need not be,
and the integral is then `0` by convention. -/
theorem integral_mul_besselJ_mul_besselJ_eq_zero {ν a b : ℂ} {x : ℝ}
    (hab : a ^ 2 ≠ b ^ 2) (ha : besselJ ν (a * x) = 0) (hb : besselJ ν (b * x) = 0) :
    ∫ t in (0 : ℝ)..x, (t : ℂ) * besselJ ν (a * t) * besselJ ν (b * t) = 0 := by
  -- for `Re ν > −1` and for negative integers `ν` this is Lommel's first integral
  by_cases hν : -1 < ν.re ∨ Gamma (ν + 1) = 0
  · have h := sq_sub_sq_mul_integral_mul_besselJ_mul_besselJ hν a b x
    rw [ha, hb, mul_zero, mul_zero, zero_mul, sub_zero, mul_zero] at h
    exact (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 hab)
  -- for the other orders the integrand is not integrable, or `a b = 0` and it vanishes
  obtain ⟨hν, hΓ⟩ := not_or.1 hν
  rw [not_lt] at hν
  have hν0 : ν ≠ 0 := fun h => by norm_num [h] at hν
  rcases eq_or_ne a 0 with rfl | ha0
  · simp [besselJ_zero, hν0]
  rcases eq_or_ne b 0 with rfl | hb0
  · simp [besselJ_zero, hν0]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [TauCeti.intervalIntegral.integral_eq_neg_integral_comp_neg, neg_zero]
    simpa using intervalIntegral.integral_undef (not_intervalIntegrable_mul_besselJ_mul_besselJ
      (neg_pos.2 hx) hν hΓ (neg_ne_zero.2 ha0) (neg_ne_zero.2 hb0))
  · exact intervalIntegral.integral_same
  · exact intervalIntegral.integral_undef
      (not_intervalIntegrable_mul_besselJ_mul_besselJ hx hν hΓ ha0 hb0)

/-- **Normalization at a zero** (DLMF 10.22.37 for equal zeros): for `Re ν > −1`, or `ν` a negative
integer (that is, `Γ(ν + 1) = 0` in Mathlib's convention for poles) with `a ≠ 0` when `ν = −1`, if
`ax` is a zero of `J_ν`, real or complex, then `∫₀ˣ t J_ν(at)² dt = x² J_{ν+1}(ax)² / 2`.
The case `ν = −1`, `a = 0` is an exception: there the two sides are `0` and `x² / 2`. -/
theorem integral_mul_besselJ_sq_of_besselJ_eq_zero {ν a : ℂ} {x : ℝ}
    (hν : -1 < ν.re ∨ Gamma (ν + 1) = 0 ∧ (ν = -1 → a ≠ 0)) (ha : besselJ ν (a * x) = 0) :
    ∫ t in (0 : ℝ)..x, (t : ℂ) * besselJ ν (a * t) ^ 2 =
      x ^ 2 * besselJ (ν + 1) (a * x) ^ 2 / 2 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have h' : besselJ (ν - 1) (a * x) * besselJ (ν + 1) (a * x) = -besselJ (ν + 1) (a * x) ^ 2 := by
    rcases eq_or_ne a 0 with rfl | ha0
    · have hν1 : ν + 1 ≠ 0 := fun h1 => by
        rcases hν with hν | ⟨-, hν⟩
        · have := congrArg re h1
          simp only [add_re, one_re, zero_re] at this
          linarith
        · exact hν (eq_neg_of_add_eq_zero_left h1) rfl
      simp [besselJ_zero, hν1]
    · have h := two_mul_self_mul_besselJ ν (a * x)
      rw [ha, mul_zero, ← mul_add] at h
      linear_combination besselJ (ν + 1) (a * x) *
        (mul_eq_zero.1 h.symm).resolve_left (mul_ne_zero ha0 (ofReal_ne_zero.2 hx))
  rw [integral_mul_besselJ_sq (hν.imp_right And.left), ha, h']
  ring

end Complex
