/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.J.Basic
import TauCeti.Analysis.SpecialFunctions.Bessel.Basic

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
functions (`σ = −1`), and then stated for `J_ν` on the slit plane.

For `Re ν > −1` the primitives for `J_ν` vanish at `0`, and integration over `[0, x]` gives, for
all complex `a`, `b` and all real `x`,

```text
(a² − b²) ∫₀ˣ t J_ν(at) J_ν(bt) dt = x (a J_{ν+1}(ax) J_ν(bx) − b J_ν(ax) J_{ν+1}(bx)),
∫₀ˣ t J_ν(at)² dt = x² (J_ν(ax)² − J_{ν−1}(ax) J_{ν+1}(ax)) / 2.
```

No condition on `a` and `b` relative to the cut of `J_ν` is needed: for real `t > 0` the principal
power satisfies `(at)^ν = a^ν t^ν`, so `t ↦ J_ν(at)` is `a^ν t^ν` times an entire function of `t`
for every complex `a`. In particular `J_ν(a ·)` and `J_ν(b ·)` are orthogonal on `[0, x]` with
weight `t` when `J_ν(ax) = J_ν(bx) = 0` and `a² ≠ b²`, for arbitrary complex zeros; with `b` the
conjugate of `a` this is the classical route to the reality of the zeros of `J_ν` for real
`ν > −1`.

## Main results

* `Complex.hasDerivAt_lommel`, `Complex.hasDerivAt_lommel_self`: the two primitives, for functions
  satisfying the recurrences.
* `Complex.hasDerivAt_lommel_besselJ`, `Complex.hasDerivAt_lommel_besselJ_self`: the two
  primitives for `J_ν` on the slit plane.
* `Complex.besselJ_mul_ofReal`: `J_ν(at) = a^ν t^ν E_ν(a² t²)` for real `t ≥ 0`, with `E_ν` entire.
* `Complex.hasDerivAt_besselJ_mul_ofReal`, `Complex.hasDerivAt_besselJ_mul_ofReal'`: the derivative
  of `t ↦ J_ν(at)` at real `t ≠ 0`, for every complex `a`.
* `Complex.intervalIntegrable_pow_mul_besselJ_mul_besselJ`,
  `Complex.tendsto_pow_mul_besselJ_mul_besselJ`: integrability and the limit `0` at `0` of
  `tⁿ J_μ(at) J_ν(bt)`.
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
theorem hasDerivAt_lommel {u u₁ v v₁ : 𝕜 → ℂ} {ν σ a b : ℂ} {z : 𝕜} (hz : z ≠ 0)
    (hu : HasDerivAt u (ν / algebraMap 𝕜 ℂ z * u z - a * σ * u₁ z) z)
    (hu₁ : HasDerivAt u₁ (a * u z - (ν + 1) / algebraMap 𝕜 ℂ z * u₁ z) z)
    (hv : HasDerivAt v (ν / algebraMap 𝕜 ℂ z * v z - b * σ * v₁ z) z)
    (hv₁ : HasDerivAt v₁ (b * v z - (ν + 1) / algebraMap 𝕜 ℂ z * v₁ z) z) :
    HasDerivAt (fun w => algebraMap 𝕜 ℂ w * (a * u₁ w * v w - b * u w * v₁ w))
      ((a ^ 2 - b ^ 2) * algebraMap 𝕜 ℂ z * u z * v z) z := by
  have hz' : algebraMap 𝕜 ℂ z ≠ 0 := (map_ne_zero _).2 hz
  refine ((algebraMapCLM 𝕜 ℂ).hasDerivAt.mul
    (((hu₁.const_mul a).mul hv).sub ((hu.const_mul b).mul hv₁))).congr_deriv ?_
  simp
  field_simp
  ring

/-- **Lommel's second primitive** (DLMF 10.22.5). Let `u₀`, `u`, `u₁` satisfy at `z ≠ 0` the
recurrences of `𝒞_{ν−1}(az)`, `𝒞_ν(az)`, `𝒞_{ν+1}(az)`, for instance those of `J` with `σ = 1`, and
let `v₀`, `v`, `v₁` satisfy the same recurrences. Then `z² (2 u v − u₀ v₁ − u₁ v₀) / 4` has
derivative `z u v` at `z`. The variable may be real or complex. -/
theorem hasDerivAt_lommel_self {u₀ u u₁ v₀ v v₁ : 𝕜 → ℂ} {ν σ a : ℂ} {z : 𝕜} (hz : z ≠ 0)
    (hu₀ : HasDerivAt u₀ ((ν - 1) / algebraMap 𝕜 ℂ z * u₀ z - a * σ * u z) z)
    (hu : HasDerivAt u (a / 2 * (u₀ z - σ * u₁ z)) z)
    (hu₁ : HasDerivAt u₁ (a * u z - (ν + 1) / algebraMap 𝕜 ℂ z * u₁ z) z)
    (hv₀ : HasDerivAt v₀ ((ν - 1) / algebraMap 𝕜 ℂ z * v₀ z - a * σ * v z) z)
    (hv : HasDerivAt v (a / 2 * (v₀ z - σ * v₁ z)) z)
    (hv₁ : HasDerivAt v₁ (a * v z - (ν + 1) / algebraMap 𝕜 ℂ z * v₁ z) z) :
    HasDerivAt
      (fun w => algebraMap 𝕜 ℂ w ^ 2 * (2 * u w * v w - u₀ w * v₁ w - u₁ w * v₀ w) / 4)
      (algebraMap 𝕜 ℂ z * u z * v z) z := by
  have hz' : algebraMap 𝕜 ℂ z ≠ 0 := (map_ne_zero _).2 hz
  refine ((((algebraMapCLM 𝕜 ℂ).hasDerivAt.pow 2).mul
    ((((hu.const_mul 2).mul hv).sub (hu₀.mul hv₁)).sub (hu₁.mul hv₀))).div_const 4).congr_deriv ?_
  simp
  field_simp
  ring

end Recurrence

/-! ### The primitives for `J_ν` -/

/-- The recurrence `(2ν/z) J_ν(az) = a (J_{ν−1}(az) + J_{ν+1}(az))` for `z ≠ 0` and every `a`. -/
private theorem two_mul_div_mul_besselJ_mul (ν a : ℂ) {z : ℂ} (hz : z ≠ 0) :
    2 * (ν / z) * besselJ ν (a * z) =
      a * (besselJ (ν - 1) (a * z) + besselJ (ν + 1) (a * z)) := by
  rw [show 2 * (ν / z) * besselJ ν (a * z) = 2 * ν * besselJ ν (a * z) / z by ring,
    two_mul_self_mul_besselJ]
  field_simp

section Scaled

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]

/-- The formula `(ν/z) J_ν(az) − a J_{ν+1}(az)` for the derivative of `w ↦ J_ν(aw)` at `z ≠ 0`
implies the formula `a J_{ν−1}(az) − (ν/z) J_ν(az)`. -/
private theorem hasDerivAt_besselJ_mul_of_succ {ν a : ℂ} {z : 𝕜} (hz : z ≠ 0)
    (h : HasDerivAt (fun w => besselJ ν (a * algebraMap 𝕜 ℂ w))
      (ν / algebraMap 𝕜 ℂ z * besselJ ν (a * algebraMap 𝕜 ℂ z) -
        a * besselJ (ν + 1) (a * algebraMap 𝕜 ℂ z)) z) :
    HasDerivAt (fun w => besselJ ν (a * algebraMap 𝕜 ℂ w))
      (a * besselJ (ν - 1) (a * algebraMap 𝕜 ℂ z) -
        ν / algebraMap 𝕜 ℂ z * besselJ ν (a * algebraMap 𝕜 ℂ z)) z := by
  refine h.congr_deriv ?_
  linear_combination two_mul_div_mul_besselJ_mul ν a ((map_ne_zero (algebraMap 𝕜 ℂ)).2 hz)

/-- Lommel's first primitive for `J_ν`, from the derivative formula for `w ↦ J_μ(cw)`. -/
private theorem hasDerivAt_lommel_besselJ_aux (ν : ℂ) {a b : ℂ} {z : 𝕜} (hz : z ≠ 0)
    (h : ∀ c ∈ ({a, b} : Set ℂ), ∀ μ, HasDerivAt (fun w => besselJ μ (c * algebraMap 𝕜 ℂ w))
      (μ / algebraMap 𝕜 ℂ z * besselJ μ (c * algebraMap 𝕜 ℂ z) -
        c * besselJ (μ + 1) (c * algebraMap 𝕜 ℂ z)) z) :
    HasDerivAt (fun w => algebraMap 𝕜 ℂ w *
        (a * besselJ (ν + 1) (a * algebraMap 𝕜 ℂ w) * besselJ ν (b * algebraMap 𝕜 ℂ w) -
          b * besselJ ν (a * algebraMap 𝕜 ℂ w) * besselJ (ν + 1) (b * algebraMap 𝕜 ℂ w)))
      ((a ^ 2 - b ^ 2) * algebraMap 𝕜 ℂ z * besselJ ν (a * algebraMap 𝕜 ℂ z) *
        besselJ ν (b * algebraMap 𝕜 ℂ z)) z := by
  have h₁ (c : ℂ) (hc : c ∈ ({a, b} : Set ℂ)) := hasDerivAt_besselJ_mul_of_succ hz (h c hc (ν + 1))
  simp only [add_sub_cancel_right] at h₁
  exact hasDerivAt_lommel (σ := 1) hz (by simpa only [mul_one] using h a (by simp) ν)
    (h₁ a (by simp)) (by simpa only [mul_one] using h b (by simp) ν) (h₁ b (by simp))

/-- Lommel's second primitive for `J_ν`, from the derivative formula for `w ↦ J_μ(aw)`. -/
private theorem hasDerivAt_lommel_besselJ_self_aux (ν : ℂ) {a : ℂ} {z : 𝕜} (hz : z ≠ 0)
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
  have h₁ := hasDerivAt_besselJ_mul_of_succ hz (h (ν + 1))
  rw [add_sub_cancel_right] at h₁
  have h₂ := (h ν).congr_deriv (g' := a / 2 * (besselJ (ν - 1) (a * algebraMap 𝕜 ℂ z) -
      1 * besselJ (ν + 1) (a * algebraMap 𝕜 ℂ z))) (by
    linear_combination
      two_mul_div_mul_besselJ_mul ν a ((map_ne_zero (algebraMap 𝕜 ℂ)).2 hz) / 2)
  convert hasDerivAt_lommel_self (σ := 1) (u := fun w => besselJ ν (a * algebraMap 𝕜 ℂ w))
    (v := fun w => besselJ ν (a * algebraMap 𝕜 ℂ w)) hz h₀ h₂ h₁ h₀ h₂ h₁ using 1
  · funext w
    ring
  · ring

end Scaled

/-- The derivative of `w ↦ J_ν(aw)` at `z`, for `az` on the slit plane. -/
private theorem hasDerivAt_besselJ_mul (ν : ℂ) {a z : ℂ} (h : a * z ∈ slitPlane) :
    HasDerivAt (fun w => besselJ ν (a * w))
      (ν / z * besselJ ν (a * z) - a * besselJ (ν + 1) (a * z)) z := by
  have h0 := slitPlane_ne_zero h
  refine ((hasDerivAt_besselJ ν h).comp z ((hasDerivAt_id' z).const_mul a)).congr_deriv ?_
  have ha := left_ne_zero_of_mul h0
  have hz := right_ne_zero_of_mul h0
  field_simp

/-- **Lommel's first primitive for `J_ν`** (DLMF 10.22.4): the function
`z (a J_{ν+1}(az) J_ν(bz) − b J_ν(az) J_{ν+1}(bz))` has derivative `(a² − b²) z J_ν(az) J_ν(bz)`
wherever `az` and `bz` lie on the slit plane. -/
theorem hasDerivAt_lommel_besselJ (ν : ℂ) {a b z : ℂ} (ha : a * z ∈ slitPlane)
    (hb : b * z ∈ slitPlane) :
    HasDerivAt (fun w => w * (a * besselJ (ν + 1) (a * w) * besselJ ν (b * w) -
        b * besselJ ν (a * w) * besselJ (ν + 1) (b * w)))
      ((a ^ 2 - b ^ 2) * z * besselJ ν (a * z) * besselJ ν (b * z)) z := by
  refine hasDerivAt_lommel_besselJ_aux ν (right_ne_zero_of_mul (slitPlane_ne_zero ha)) ?_
  rintro c (rfl | rfl) μ
  exacts [hasDerivAt_besselJ_mul μ ha, hasDerivAt_besselJ_mul μ hb]

/-- **Lommel's second primitive for `J_ν`** (DLMF 10.22.5 with `𝒞 = 𝒟 = J`): the function
`(z²/2) (J_ν(az)² − J_{ν−1}(az) J_{ν+1}(az))` has derivative `z J_ν(az)²` wherever `az` lies on the
slit plane. -/
theorem hasDerivAt_lommel_besselJ_self (ν : ℂ) {a z : ℂ} (ha : a * z ∈ slitPlane) :
    HasDerivAt (fun w => w ^ 2 / 2 *
        (besselJ ν (a * w) ^ 2 - besselJ (ν - 1) (a * w) * besselJ (ν + 1) (a * w)))
      (z * besselJ ν (a * z) ^ 2) z :=
  hasDerivAt_lommel_besselJ_self_aux ν (right_ne_zero_of_mul (slitPlane_ne_zero ha))
    fun μ => hasDerivAt_besselJ_mul μ ha

/-! ### The function `t ↦ J_ν(at)` of a real variable -/

/-- For real `t ≥ 0` and every complex `a`, `J_ν(at) = a^ν t^ν E_ν(a² t²)` with the entire
function `E_ν = besselJEntire ν`. -/
theorem besselJ_mul_ofReal (ν a : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    besselJ ν (a * t) = a ^ ν * (t : ℂ) ^ ν * besselJEntire ν (a ^ 2 * (t : ℂ) ^ 2) := by
  rw [besselJ_eq_cpow_mul_besselJEntire, mul_ofReal_cpow a ht, mul_pow]

/-- For every complex `a`, the function `t ↦ J_ν(at)` of a real variable has derivative
`(ν/t) J_ν(at) − a J_{ν+1}(at)` at every `t ≠ 0`. There is no condition on `at` relative to the cut
of `J_ν`: along the real half-lines `t > 0` and `t < 0` the principal power `(at)^ν` is a constant
multiple of `|t|^ν`. -/
theorem hasDerivAt_besselJ_mul_ofReal (ν a : ℂ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun s : ℝ => besselJ ν (a * s))
      (ν / t * besselJ ν (a * t) - a * besselJ (ν + 1) (a * t)) t := by
  have key (a : ℂ) {t : ℝ} (ht : 0 < t) : HasDerivAt (fun s : ℝ => besselJ ν (a * s))
      (ν / t * besselJ ν (a * t) - a * besselJ (ν + 1) (a * t)) t := by
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
    have hp := (hasDerivAt_id' (t : ℂ)).cpow_const (c := ν) (Or.inl ht)
    have hE := (hasDerivAt_besselJEntire ν (a ^ 2 * (t : ℂ) ^ 2)).comp (t : ℂ)
      ((hasDerivAt_pow 2 (t : ℂ)).const_mul (a ^ 2))
    have h := ((hp.const_mul (a ^ ν)).mul hE).comp_ofReal
    refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioi_mem_nhds ht] with s hs
      exact besselJ_mul_ofReal ν a (le_of_lt hs)
    · have ha : a * a ^ (ν + 1) = a ^ 2 * a ^ ν := by
        rcases eq_or_ne a 0 with rfl | ha
        · simp
        · rw [cpow_add _ _ ha, cpow_one]
          ring
      rw [besselJ_mul_ofReal ν a ht.le, besselJ_mul_ofReal (ν + 1) a ht.le, cpow_sub _ _ ht0,
        cpow_add (x := (t : ℂ)) _ _ ht0, cpow_one]
      simp only [Function.comp_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
      generalize besselJEntire (ν + 1) (a ^ 2 * (t : ℂ) ^ 2) = E
      field_simp
      linear_combination (t : ℂ) ^ ν * (t : ℂ) ^ 2 * E * ha
  rcases ht.lt_or_gt with ht | ht
  · have h := (key (-a) (neg_pos.2 ht)).scomp t (hasDerivAt_neg t)
    refine (h.congr_of_eventuallyEq (.of_forall fun s => ?_)).congr_deriv ?_
    · simp
    · simp [sub_eq_add_neg, div_neg]
  · exact key a ht

/-- For every complex `a`, the function `t ↦ J_ν(at)` of a real variable has derivative
`a J_{ν−1}(at) − (ν/t) J_ν(at)` at every `t ≠ 0`. -/
theorem hasDerivAt_besselJ_mul_ofReal' (ν a : ℂ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun s : ℝ => besselJ ν (a * s))
      (a * besselJ (ν - 1) (a * t) - ν / t * besselJ ν (a * t)) t :=
  hasDerivAt_besselJ_mul_of_succ (𝕜 := ℝ) ht (hasDerivAt_besselJ_mul_ofReal ν a ht)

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
theorem tendsto_pow_mul_besselJ_mul_besselJ {n : ℕ} {μ ν : ℂ} (h : 0 < n + μ.re + ν.re)
    (a b : ℂ) :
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

/-! ### Lommel's integrals over `[0, x]` -/

/-- If `G` has derivative `g` on `(0, ∞)` and tends to `0` at `0⁺`, then `∫₀ˣ g = G x` for `x > 0`,
when `g` is integrable on `[0, x]`. -/
private theorem integral_eq_of_hasDerivAt_of_tendsto_zero {G g : ℝ → ℂ} {x : ℝ} (hx : 0 < x)
    (hd : ∀ t, 0 < t → HasDerivAt G (g t) t) (hi : IntervalIntegrable g volume 0 x)
    (h0 : Tendsto G (𝓝[>] 0) (𝓝 0)) : ∫ t in (0 : ℝ)..x, g t = G x := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hx (fun t ht => hd t ht.1) hi h0
    ((hd x hx).continuousAt.tendsto.mono_left nhdsWithin_le_nhds), sub_zero]

/-- Reflection of an integral from `0` to `x`. -/
private theorem integral_zero_eq_integral_zero_neg (g : ℝ → ℂ) (x : ℝ) :
    ∫ t in (0 : ℝ)..x, g t = ∫ t in (0 : ℝ)..-x, -g (-t) := by
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_neg, neg_neg, neg_zero,
    ← intervalIntegral.integral_symm]

/-- **Lommel's first integral** (DLMF 10.22.4 over `[0, x]`): for `Re ν > −1`, all complex `a`, `b`
and all real `x`,
`(a² − b²) ∫₀ˣ t J_ν(at) J_ν(bt) dt = x (a J_{ν+1}(ax) J_ν(bx) − b J_ν(ax) J_{ν+1}(bx))`. -/
theorem sq_sub_sq_mul_integral_mul_besselJ_mul_besselJ {ν : ℂ} (hν : -1 < ν.re) (a b : ℂ)
    (x : ℝ) :
    (a ^ 2 - b ^ 2) * ∫ t in (0 : ℝ)..x, (t : ℂ) * besselJ ν (a * t) * besselJ ν (b * t) =
      x * (a * besselJ (ν + 1) (a * x) * besselJ ν (b * x) -
        b * besselJ ν (a * x) * besselJ (ν + 1) (b * x)) := by
  -- for `x > 0` the first primitive vanishes at `0⁺`; `x < 0` follows by `(a, b) ↦ (-a, -b)`
  have key (a b : ℂ) {x : ℝ} (hx : 0 < x) :
      (a ^ 2 - b ^ 2) * ∫ t in (0 : ℝ)..x, (t : ℂ) * besselJ ν (a * t) * besselJ ν (b * t) =
        x * (a * besselJ (ν + 1) (a * x) * besselJ ν (b * x) -
          b * besselJ ν (a * x) * besselJ (ν + 1) (b * x)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine integral_eq_of_hasDerivAt_of_tendsto_zero
      (G := fun t : ℝ => (t : ℂ) * (a * besselJ (ν + 1) (a * t) * besselJ ν (b * t) -
        b * besselJ ν (a * t) * besselJ (ν + 1) (b * t))) hx (fun t ht => ?_) ?_ ?_
    · simpa only [coe_algebraMap, mul_assoc] using hasDerivAt_lommel_besselJ_aux (𝕜 := ℝ) ν ht.ne'
        fun c _ μ => hasDerivAt_besselJ_mul_ofReal μ c ht.ne'
    · simpa using (intervalIntegrable_pow_mul_besselJ_mul_besselJ (n := 1) (μ := ν) (ν := ν)
        (by norm_num; linarith) a b x).const_mul (a ^ 2 - b ^ 2)
    · have h₁ := (tendsto_pow_mul_besselJ_mul_besselJ (n := 1) (μ := ν + 1) (ν := ν)
        (by norm_num; linarith) a b).const_mul a
      have h₂ := (tendsto_pow_mul_besselJ_mul_besselJ (n := 1) (μ := ν) (ν := ν + 1)
        (by norm_num; linarith) a b).const_mul b
      simpa only [mul_zero, sub_zero] using (h₁.sub h₂).congr fun t => by ring
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [integral_zero_eq_integral_zero_neg]
    have h := key (-a) (-b) (neg_pos.2 hx)
    simp only [ofReal_neg, neg_sq, neg_mul, mul_neg, neg_neg] at h ⊢
    linear_combination h
  · simp
  · exact key a b hx

/-- **Lommel's second integral** (DLMF 10.22.5 over `[0, x]`): for `Re ν > −1`, every complex `a`
and every real `x`, `∫₀ˣ t J_ν(at)² dt = (x²/2) (J_ν(ax)² − J_{ν−1}(ax) J_{ν+1}(ax))`. -/
theorem integral_mul_besselJ_sq {ν : ℂ} (hν : -1 < ν.re) (a : ℂ) (x : ℝ) :
    ∫ t in (0 : ℝ)..x, (t : ℂ) * besselJ ν (a * t) ^ 2 =
      x ^ 2 / 2 * (besselJ ν (a * x) ^ 2 - besselJ (ν - 1) (a * x) * besselJ (ν + 1) (a * x)) := by
  have key (a : ℂ) {x : ℝ} (hx : 0 < x) : ∫ t in (0 : ℝ)..x, (t : ℂ) * besselJ ν (a * t) ^ 2 =
      x ^ 2 / 2 *
        (besselJ ν (a * x) ^ 2 - besselJ (ν - 1) (a * x) * besselJ (ν + 1) (a * x)) := by
    refine integral_eq_of_hasDerivAt_of_tendsto_zero
      (G := fun t : ℝ => (t : ℂ) ^ 2 / 2 *
        (besselJ ν (a * t) ^ 2 - besselJ (ν - 1) (a * t) * besselJ (ν + 1) (a * t))) hx
      (fun t ht => ?_) ?_ ?_
    · exact hasDerivAt_lommel_besselJ_self_aux (𝕜 := ℝ) ν ht.ne'
        fun μ => hasDerivAt_besselJ_mul_ofReal μ a ht.ne'
    · simpa [sq, mul_assoc] using intervalIntegrable_pow_mul_besselJ_mul_besselJ (n := 1) (μ := ν)
        (ν := ν) (by norm_num; linarith) a a x
    · have h₁ := (tendsto_pow_mul_besselJ_mul_besselJ (n := 2) (μ := ν) (ν := ν)
        (by norm_num; linarith) a a).const_mul 2⁻¹
      have h₂ := (tendsto_pow_mul_besselJ_mul_besselJ (n := 2) (μ := ν - 1) (ν := ν + 1)
        (by norm_num; linarith) a a).const_mul 2⁻¹
      simpa only [mul_zero, sub_zero] using (h₁.sub h₂).congr fun t => by ring
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [integral_zero_eq_integral_zero_neg]
    simpa using key (-a) (neg_pos.2 hx)
  · simp
  · exact key a hx

/-- **Orthogonality at zeros** (DLMF 10.22.37 for distinct zeros): for `Re ν > −1`, if `ax` and
`bx` are zeros of `J_ν`, real or complex, and `a² ≠ b²`, then `∫₀ˣ t J_ν(at) J_ν(bt) dt = 0`. -/
theorem integral_mul_besselJ_mul_besselJ_eq_zero {ν a b : ℂ} {x : ℝ} (hν : -1 < ν.re)
    (hab : a ^ 2 ≠ b ^ 2) (ha : besselJ ν (a * x) = 0) (hb : besselJ ν (b * x) = 0) :
    ∫ t in (0 : ℝ)..x, (t : ℂ) * besselJ ν (a * t) * besselJ ν (b * t) = 0 := by
  have h := sq_sub_sq_mul_integral_mul_besselJ_mul_besselJ hν a b x
  rw [ha, hb, mul_zero, mul_zero, zero_mul, sub_zero, mul_zero] at h
  exact (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 hab)

/-- **Normalization at a zero** (DLMF 10.22.37 for equal zeros): for `Re ν > −1`, if `ax` is a zero
of `J_ν`, real or complex, then `∫₀ˣ t J_ν(at)² dt = x² J_{ν+1}(ax)² / 2`. -/
theorem integral_mul_besselJ_sq_of_besselJ_eq_zero {ν a : ℂ} {x : ℝ} (hν : -1 < ν.re)
    (ha : besselJ ν (a * x) = 0) :
    ∫ t in (0 : ℝ)..x, (t : ℂ) * besselJ ν (a * t) ^ 2 =
      x ^ 2 * besselJ (ν + 1) (a * x) ^ 2 / 2 := by
  have h := two_mul_self_mul_besselJ ν (a * x)
  have h' : besselJ (ν - 1) (a * x) * besselJ (ν + 1) (a * x) = -besselJ (ν + 1) (a * x) ^ 2 := by
    rcases eq_or_ne (a * x) 0 with h0 | h0
    · have hν1 : ν + 1 ≠ 0 := fun h1 => by
        have := congrArg re h1
        simp only [add_re, one_re, zero_re] at this
        linarith
      simp [h0, besselJ_zero, hν1]
    · rw [ha, mul_zero, ← mul_add] at h
      linear_combination besselJ (ν + 1) (a * x) * (mul_eq_zero.1 h.symm).resolve_left h0
  rw [integral_mul_besselJ_sq hν, ha, h']
  ring

end Complex
