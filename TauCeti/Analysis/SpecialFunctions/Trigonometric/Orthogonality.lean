/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# Orthogonality of sines and cosines on `[0, π]` and of cosines on `[-π, π]`

The functions `θ ↦ sin (k θ)`, for `k` a positive natural number, are pairwise orthogonal on the
interval `[0, π]`, each of square norm `π / 2`:

`∫₀^π sin (m θ) · sin (n θ) dθ = (π / 2) · δ_{mn}`.

This file proves that identity for all integer frequencies, where the sign-reversed mode `-m`
contributes a second Kronecker delta, and its normalized form, in which the system
`√(2/π) · sin (k ·)` is orthonormal. The key computation is the single-mode integral
`∫₀^π cos (k θ) dθ = 0` for a nonzero integer `k`, combined with the product-to-sum identity
`2 sin x sin y = cos (x - y) - cos (x + y)`. The affine substitution `θ = π (t - a) / (b - a)`
carries the orthogonality to the Dirichlet sine modes `sin (k π (t - a) / (b - a))` of any interval
`[a, b]`, whose products are the separated Dirichlet eigenfunctions of a box.

For the cosine system the file works over the full period `[-π, π]`: it proves
`∫_{-π}^π cos (m θ) · cos (n θ) dθ = π · (δ_{m,n} + δ_{m,-n})` for all integers `m` and `n`, and
that convolution over a period with `cos (m ·)`, for `m` an integer, sends every `2π`-periodic
function that is integrable over a period, with values in a real normed space, to a combination of
`cos (m ·)` and `sin (m ·)` with constant vectors as coefficients. If the function is almost
everywhere even, the `sin (m ·)` term vanishes.

On `[0, π]`, `TauCeti.integral_cos_int_mul_mul_cos_int_mul` gives the cosine relation for
integer frequencies by evenness. For natural frequencies it is also recorded as
`TauCeti.integral_chebyshevCosine_mul_chebyshevCosine_eq_ite`
(`TauCeti/Analysis/SpecialFunctions/Trigonometric/Chebyshev/Cosine/Transfer.lean`), whose
single-mode integrals are read off `TauCeti.integral_cos_int_mul` below. The two families are
stated separately because the sine system has square norm `π / 2` in *every* degree, while the
degree-`0` cosine mode has square norm `π`.

## Main results

* `TauCeti.integral_cos_int_mul`: `∫₀^π cos (k θ) dθ` is `π` when the integer `k` is zero and `0`
  otherwise, and `TauCeti.integral_cos_int_mul_neg_pi_pi`: `∫_{-π}^π cos (k θ) dθ` is `2π` when
  `k` is zero and `0` otherwise.
* `TauCeti.integral_cos_int_mul_mul_cos_int_mul_neg_pi_pi`: the orthogonality relation
  `∫_{-π}^π cos (m θ) cos (n θ) dθ = π · (δ_{m,n} + δ_{m,-n})` for all integers `m` and `n`.
* `Function.Periodic.integral_cos_int_mul_smul_comp_sub_neg_pi_pi`: for `m` an integer and `g`
  `2π`-periodic and integrable over `[-π, π]`, with values in a real normed space,
  `∫_{-π}^π cos (m φ) • g (t - φ) dφ` is
  `cos (m t) • ∫_{-π}^π cos (m u) • g u du + sin (m t) • ∫_{-π}^π sin (m u) • g u du`, and
  `Function.Periodic.integral_cos_int_mul_smul_comp_sub_neg_pi_pi_of_even`: if moreover `g` is
  almost everywhere even, it is `cos (m t) • ∫_{-π}^π cos (m u) • g u du`.
* `TauCeti.integral_zero_two_pi_complex_cos_int_mul`: over the full period `[0, 2π]`, the
  integral of the complex function `cos (k θ)` is `0` for a nonzero integer `k`.
* `TauCeti.integral_cos_two_pi_mul_int_mul_sub`: over every interval of length `1`, the integral of
  `cos (2πkv - φ)` is `0` for a nonzero integer `k` and every phase `φ`.
* `TauCeti.integral_sin_int_mul_mul_sin_int_mul`: the orthogonality relation
  `∫₀^π sin (m θ) sin (n θ) dθ = (π / 2) · (δ_{m,n} - δ_{m,-n})` for all integers `m` and `n`.
* `TauCeti.integral_sin_int_mul_sq` and `TauCeti.integral_cos_int_mul_sq`: `∫₀^π sin (k θ)² dθ`
  and `∫₀^π cos (k θ)² dθ` are both `π / 2` for a nonzero integer `k`.
* `TauCeti.integral_sin_succ_mul_sin_succ`: the same relation indexed by the positive frequencies
  `m + 1`, where the right-hand side is a plain Kronecker delta, and
  `TauCeti.two_div_pi_mul_integral_sin_succ_mul_sin_succ`, its normalized restatement
  `(2/π) ∫₀^π sin ((m+1) θ) sin ((n+1) θ) dθ = δ_{mn}`, to which the character orthonormality
  of `SU(2)` reduces (`TauCeti/RepresentationTheory/SU2/Weyl/Orthogonality.lean`).
* `TauCeti.integral_sin_mul_sin_eq_zero_of_ne`: the orthogonality transported to an arbitrary
  interval `[a, b]`, for its Dirichlet modes `sin (k π (t - a) / (b - a))` with distinct `k`.

## References

The sine system on `[0, π]` is the classical Fourier sine basis; see for instance
E. M. Stein, R. Shakarchi, *Fourier Analysis: An Introduction*, Princeton (2003), Chapter 2.
-/

public section

namespace TauCeti

/-- `∫₀^π cos (k θ) dθ` for an integer `k`: it is `π` in degree `0`, and vanishes otherwise. -/
theorem integral_cos_int_mul (k : ℤ) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ) * θ) = if k = 0 then Real.pi else 0 := by
  split_ifs with hk
  · simp [hk]
  · simp [intervalIntegral.integral_comp_mul_left _ (Int.cast_ne_zero.mpr hk : (k : ℝ) ≠ 0),
      Real.sin_int_mul_pi]

/-- For a nonzero integer `k`, the integral of the complex function `cos (k θ)` over `[0, 2π]`
vanishes. -/
theorem integral_zero_two_pi_complex_cos_int_mul {k : ℤ} (hk : k ≠ 0) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, Complex.cos (k * θ) = 0 := by
  have hs : Complex.sin (k * (2 * Real.pi)) = 0 := by
    simpa using Complex.sin_add_int_mul_two_pi 0 k
  simp [integral_cos_mul_complex (Int.cast_ne_zero.mpr hk), hs]

/-- For a nonzero integer `k` and every phase `φ`, the integral of `cos (2πkv - φ)` over an interval
of length `1` vanishes. -/
theorem integral_cos_two_pi_mul_int_mul_sub {k : ℤ} (hk : k ≠ 0) (b φ : ℝ) :
    ∫ v in b..b + 1, Real.cos (2 * Real.pi * k * v - φ) = 0 := by
  have hk' : 2 * Real.pi * k ≠ 0 := mul_ne_zero Real.two_pi_pos.ne' (Int.cast_ne_zero.2 hk)
  rw [intervalIntegral.integral_comp_mul_sub (fun x ↦ Real.cos x) hk', integral_cos,
    show 2 * Real.pi * k * (b + 1) - φ = 2 * Real.pi * k * b - φ + k * (2 * Real.pi) by ring,
    Real.sin_add_int_mul_two_pi, sub_self, smul_zero]

/-- `∫_{-π}^π cos (k θ) dθ` for an integer `k`: it is `2π` in degree `0`, and vanishes otherwise. -/
theorem integral_cos_int_mul_neg_pi_pi (k : ℤ) :
    ∫ θ in -Real.pi..Real.pi, Real.cos ((k : ℝ) * θ) = if k = 0 then 2 * Real.pi else 0 := by
  rw [intervalIntegral.integral_eq_two_smul_of_even
      (.of_forall fun θ ↦ by rw [mul_neg, Real.cos_neg]),
    integral_cos_int_mul, smul_eq_mul, mul_ite, mul_zero]

/-- **Orthogonality of the cosine system on `[-π, π]`.** For integers `m` and `n`,
`∫_{-π}^π cos (m θ) cos (n θ) dθ = π · (δ_{m,n} + δ_{m,-n})`. For `m = n = 0` both Kronecker deltas
are `1` and the integral is `2π`. -/
theorem integral_cos_int_mul_mul_cos_int_mul_neg_pi_pi (m n : ℤ) :
    ∫ θ in -Real.pi..Real.pi, Real.cos ((m : ℝ) * θ) * Real.cos ((n : ℝ) * θ)
      = (if m = n then Real.pi else 0) + if m = -n then Real.pi else 0 := by
  -- Product to sum: `2 cos (m θ) cos (n θ) = cos ((m - n) θ) + cos ((m + n) θ)`.
  have hprod (θ : ℝ) : Real.cos ((m : ℝ) * θ) * Real.cos ((n : ℝ) * θ)
      = (Real.cos (((m - n : ℤ) : ℝ) * θ) + Real.cos (((m + n : ℤ) : ℝ) * θ)) / 2 := by
    push_cast
    rw [sub_mul, add_mul, ← Real.two_mul_cos_mul_cos]
    ring
  simp only [hprod]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    integral_cos_int_mul_neg_pi_pi, integral_cos_int_mul_neg_pi_pi]
  simp only [sub_eq_zero, add_eq_zero_iff_eq_neg]
  split_ifs <;> ring

/-- **Orthogonality of cosines on `[0, π]`.** Opposite frequencies give the same cosine,
so both terms contribute at frequency zero. -/
theorem integral_cos_int_mul_mul_cos_int_mul (m n : ℤ) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos (m * θ) * Real.cos (n * θ) =
      (if m = n then Real.pi / 2 else 0) + if m = -n then Real.pi / 2 else 0 := by
  have h := integral_cos_int_mul_mul_cos_int_mul_neg_pi_pi m n
  rw [intervalIntegral.integral_eq_two_smul_of_even
    (.of_forall fun θ ↦ by simp only [mul_neg, Real.cos_neg]), smul_eq_mul] at h
  rw [← mul_right_inj' (two_ne_zero : (2 : ℝ) ≠ 0), h, mul_add]
  simp [mul_ite, mul_div_cancel₀ Real.pi two_ne_zero]

/-- Convolution over a period with the mode `cos (m ·)`, for an integer `m`, gives a combination of
`cos (m ·)` and `sin (m ·)`: for `g : ℝ → E` `2π`-periodic and integrable over `[-π, π]`, with `E` a
real normed space, and every real `t`,
`∫_{-π}^π cos (m φ) • g (t - φ) dφ =
  cos (m t) • ∫_{-π}^π cos (m u) • g u du + sin (m t) • ∫_{-π}^π sin (m u) • g u du`. -/
theorem _root_.Function.Periodic.integral_cos_int_mul_smul_comp_sub_neg_pi_pi {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ → E}
    (hper : Function.Periodic g (2 * Real.pi))
    (hg : IntervalIntegrable g MeasureTheory.volume (-Real.pi) Real.pi) (m : ℤ) (t : ℝ) :
    ∫ φ in -Real.pi..Real.pi, Real.cos (m * φ) • g (t - φ) =
      Real.cos (m * t) • (∫ u in -Real.pi..Real.pi, Real.cos (m * u) • g u) +
        Real.sin (m * t) • ∫ u in -Real.pi..Real.pi, Real.sin (m * u) • g u := by
  let h (u : ℝ) : E := Real.cos (m * (t - u)) • g u
  have hh : Function.Periodic h (2 * Real.pi) := fun u ↦ by
    simp only [h, hper u]
    rw [← Real.cos_sub_int_mul_two_pi (m * (t - u)) m]
    ring_nf
  calc ∫ φ in -Real.pi..Real.pi, Real.cos (m * φ) • g (t - φ)
      = ∫ φ in -Real.pi..Real.pi, h (t - φ) := by simp only [h, sub_sub_cancel]
    _ = ∫ u in -Real.pi..Real.pi, h u := by
      have hshift := hh.intervalIntegral_add_eq (t - Real.pi) (-Real.pi)
      have h₁ : t - Real.pi + 2 * Real.pi = t - -Real.pi := by ring
      have h₂ : -Real.pi + 2 * Real.pi = Real.pi := by ring
      rw [h₁, h₂] at hshift
      rw [intervalIntegral.integral_comp_sub_left h t, hshift]
    _ = ∫ u in -Real.pi..Real.pi, (Real.cos (m * t) • Real.cos (m * u) • g u +
          Real.sin (m * t) • Real.sin (m * u) • g u) := by
      simp only [h, mul_sub, Real.cos_sub, add_smul, mul_smul]
    _ = Real.cos (m * t) • (∫ u in -Real.pi..Real.pi, Real.cos (m * u) • g u) +
          Real.sin (m * t) • ∫ u in -Real.pi..Real.pi, Real.sin (m * u) • g u := by
      rw [intervalIntegral.integral_add ((hg.continuousOn_smul (by fun_prop)).fun_smul _)
        ((hg.continuousOn_smul (by fun_prop)).fun_smul _), intervalIntegral.integral_smul,
        intervalIntegral.integral_smul]

/-- Convolution over a period with the mode `cos (m ·)`, for an integer `m`, multiplies this mode by
a cosine integral when the function is even: for `g : ℝ → E` almost everywhere even, `2π`-periodic
and integrable over `[-π, π]`, with `E` a real normed space, and every real `t`,
`∫_{-π}^π cos (m φ) • g (t - φ) dφ = cos (m t) • ∫_{-π}^π cos (m u) • g u du`. -/
theorem _root_.Function.Periodic.integral_cos_int_mul_smul_comp_sub_neg_pi_pi_of_even {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ → E}
    (hper : Function.Periodic g (2 * Real.pi)) (heven : ∀ᵐ u, g (-u) = g u)
    (hg : IntervalIntegrable g MeasureTheory.volume (-Real.pi) Real.pi) (m : ℤ) (t : ℝ) :
    ∫ φ in -Real.pi..Real.pi, Real.cos (m * φ) • g (t - φ) =
      Real.cos (m * t) • ∫ u in -Real.pi..Real.pi, Real.cos (m * u) • g u := by
  rw [hper.integral_cos_int_mul_smul_comp_sub_neg_pi_pi hg,
    intervalIntegral.integral_eq_zero_of_odd (g := fun u ↦ Real.sin (m * u) • g u)
      (heven.mono fun u hu ↦ by simp only [mul_neg, Real.sin_neg, hu, neg_smul]),
    smul_zero, add_zero]

/-- **Orthogonality of the sine system on `[0, π]`.** For integers `m` and `n`,
`∫₀^π sin (m θ) sin (n θ) dθ = (π / 2) · (δ_{m,n} - δ_{m,-n})`.

Since `θ ↦ sin (k θ)` is odd in `k`, the frequencies `m` and `-m` give the same mode up to sign;
for `m = n = 0` the two Kronecker deltas cancel, matching the identically vanishing integrand. -/
theorem integral_sin_int_mul_mul_sin_int_mul (m n : ℤ) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.sin ((m : ℝ) * θ) * Real.sin ((n : ℝ) * θ)
      = (if m = n then Real.pi / 2 else 0) - if m = -n then Real.pi / 2 else 0 := by
  -- Product to sum: `2 sin (m θ) sin (n θ) = cos ((m - n) θ) - cos ((m + n) θ)`.
  have hprod (θ : ℝ) : Real.sin ((m : ℝ) * θ) * Real.sin ((n : ℝ) * θ)
      = Real.cos (((m - n : ℤ) : ℝ) * θ) / 2 - Real.cos (((m + n : ℤ) : ℝ) * θ) / 2 := by
    push_cast
    rw [sub_mul, add_mul, ← sub_div, ← Real.two_mul_sin_mul_sin]
    ring
  simp only [hprod]
  rw [intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _), intervalIntegral.integral_div,
    intervalIntegral.integral_div, integral_cos_int_mul, integral_cos_int_mul]
  simp only [sub_eq_zero, add_eq_zero_iff_eq_neg]
  split_ifs <;> ring

/-- `∫₀^π sin (k θ)² dθ = π / 2` for a nonzero integer `k`: the square norm of a nonzero sine
mode on `[0, π]`, the diagonal case of `TauCeti.integral_sin_int_mul_mul_sin_int_mul`. -/
theorem integral_sin_int_mul_sq {k : ℤ} (hk : k ≠ 0) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.sin ((k : ℝ) * θ) ^ 2 = Real.pi / 2 := by
  simp_rw [sq]
  rw [integral_sin_int_mul_mul_sin_int_mul, ite_eq_left rfl, ite_eq_right (by omega), sub_zero]

/-- `∫₀^π cos (k θ)² dθ = π / 2` for a nonzero integer `k`: the square norm of a nonzero cosine
mode on `[0, π]`, obtained from `TauCeti.integral_sin_int_mul_sq` since `cos² = 1 - sin²`. -/
theorem integral_cos_int_mul_sq {k : ℤ} (hk : k ≠ 0) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ) * θ) ^ 2 = Real.pi / 2 := by
  simp_rw [Real.cos_sq']
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    ((by fun_prop : Continuous _).intervalIntegrable _ _), integral_sin_int_mul_sq hk]
  simp
  ring

/-- The sine system indexed by its positive frequencies `m + 1`, where the sign-reversed mode of
`TauCeti.integral_sin_int_mul_mul_sin_int_mul` is out of range and the right-hand side is a plain
Kronecker delta: `∫₀^π sin ((m+1) θ) sin ((n+1) θ) dθ = (π / 2) · δ_{mn}`. -/
theorem integral_sin_succ_mul_sin_succ (m n : ℕ) :
    ∫ θ in (0 : ℝ)..Real.pi,
        Real.sin (((m : ℝ) + 1) * θ) * Real.sin (((n : ℝ) + 1) * θ)
      = if m = n then Real.pi / 2 else 0 := by
  have h := integral_sin_int_mul_mul_sin_int_mul (m + 1) (n + 1)
  push_cast at h
  rw [h, ite_eq_right (by omega : ¬((m : ℤ) + 1 = -((n : ℤ) + 1))), sub_zero]
  exact if_congr (by omega) rfl rfl

/-- **The sine system, normalized.** With the `2/π` normalization the family
`√(2/π) · sin ((m+1) ·)` is orthonormal on `[0, π]`:
`(2/π) ∫₀^π sin ((m+1) θ) sin ((n+1) θ) dθ = δ_{mn}`.

This is the form the character orthonormality of `SU(2)` reduces to, and
`TauCeti.SU2.character_symPower_orthonormal_torusExp`
(`TauCeti/RepresentationTheory/SU2/Weyl/Orthogonality.lean`) is proved by rewriting with it. -/
theorem two_div_pi_mul_integral_sin_succ_mul_sin_succ (m n : ℕ) :
    2 / Real.pi * ∫ θ in (0 : ℝ)..Real.pi,
        Real.sin (((m : ℝ) + 1) * θ) * Real.sin (((n : ℝ) + 1) * θ)
      = if m = n then 1 else 0 := by
  rw [integral_sin_succ_mul_sin_succ]
  split_ifs <;> simp [field]

/-- **Orthogonality of the Dirichlet sine modes of an interval.** For distinct natural numbers `k`
and `l`, the modes `sin (k π (t - a) / (b - a))` and `sin (l π (t - a) / (b - a))`, which vanish at
both ends of `[a, b]`, are orthogonal on it. The substitution `θ = π (t - a) / (b - a)` reduces
this to `TauCeti.integral_sin_int_mul_mul_sin_int_mul` on `[0, π]`. -/
theorem integral_sin_mul_sin_eq_zero_of_ne (a b : ℝ) {k l : ℕ} (hkl : k ≠ l) :
    ∫ t in a..b, Real.sin ((k * Real.pi / (b - a)) * (t - a)) *
      Real.sin ((l * Real.pi / (b - a)) * (t - a)) = 0 := by
  rcases eq_or_ne a b with rfl | hab
  · exact intervalIntegral.integral_same
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hc : Real.pi / (b - a) ≠ 0 := div_ne_zero Real.pi_ne_zero hba
  have h := intervalIntegral.integral_comp_mul_sub
    (fun θ ↦ Real.sin (((k : ℤ) : ℝ) * θ) * Real.sin (((l : ℤ) : ℝ) * θ)) hc
    (Real.pi / (b - a) * a) (a := a) (b := b)
  have hb : Real.pi / (b - a) * b - Real.pi / (b - a) * a = Real.pi := by
    field_simp
  have h1 : (k : ℤ) ≠ l := by exact_mod_cast hkl
  have h2 : (k : ℤ) ≠ -l := by omega
  rw [sub_self, hb, integral_sin_int_mul_mul_sin_int_mul] at h
  simp only [h1, h2, ↓reduceIte, sub_self, smul_zero] at h
  rw [← h]
  congr 1 with t
  push_cast
  ring_nf

end TauCeti
