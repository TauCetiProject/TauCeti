/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Legendre.FirstKind
public import TauCeti.Analysis.SpecialFunctions.SU11.BoostMatrixElement.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Transformations
import TauCeti.Analysis.SpecialFunctions.Legendre.IntegerOrder
import TauCeti.Analysis.SpecialFunctions.SU11.BoostMatrixElement.Hypergeometric

/-!
# The `−sinh²` form of `𝔓^τ_{mn}(cosh t)` and the associated Legendre functions

For `τ ∈ ℂ`, real `n`, `m = n + k` with `k ∈ ℕ`, and real `t`, the matrix element
`𝔓^τ_{mn}(cosh t)` of the boosts of `SU(1,1)` (`TauCeti.SU11.boostMatrixElement`) is
`(τ − m + 1)_k / k! · sinh^k(t/2) cosh^{−(m+n)}(t/2) F(−τ − n, τ − n + 1; k + 1; −sinh²(t/2))`
(Vilenkin–Klimyk, §6.5.3 (1′)), where `(x)_k` is the Pochhammer polynomial (`ascPochhammer`) and
`F = Complex.gaussHypergeometric` is the principal branch of the Gauss function, needed here
because `−sinh²(t/2)` leaves the unit disc for large `|t|`. In the first column, `n = 0`, this is
an associated Legendre function: for an integer `m` and `t ≥ 0`,
`𝔓^τ_{m0}(cosh t) / Γ(τ + 1) = P^{−m}_τ(cosh t) / Γ(τ − m + 1)` (Vilenkin–Klimyk, §6.5.10 (2)),
with Mathlib's reciprocal Gamma function `(Complex.Gamma x)⁻¹`, which is entire and vanishes at
the poles, and `P^μ_ν = Complex.associatedLegendreP ν μ`. When `τ + 1` is not a pole of `Γ` this
is `𝔓^τ_{m0}(cosh t) = Γ(τ + 1) / Γ(τ − m + 1) · P^{−m}_τ(cosh t)`.

## Main results

* `TauCeti.SU11.boostMatrixElement_eq_gaussHypergeometric`: the `−sinh²` form.
* `TauCeti.SU11.boostMatrixElement_mul_inv_Gamma_eq_associatedLegendreP`:
  `𝔓^τ_{m0}(cosh t) / Γ(τ + 1) = P^{−m}_τ(cosh t) / Γ(τ − m + 1)` for `m ∈ ℤ` and `t ≥ 0`.
* `TauCeti.SU11.boostMatrixElement_eq_Gamma_mul_associatedLegendreP`: the same identity solved
  for `𝔓^τ_{m0}(cosh t)` when `τ + 1` is not a pole of `Γ`.

## Implementation notes

The `−sinh²` form is Pfaff's transformation (`Complex.regularizedGaussHypergeometric_pfaff`)
applied to the `tanh²` form `TauCeti.SU11.boostMatrixElement_eq_hypergeometric`: at
`z = −sinh²(t/2)` one has `1 − z = cosh²(t/2)` and `z / (z − 1) = tanh²(t/2)`. For `m ≥ 0` the
Legendre identity compares the `−sinh²` form at `n = 0` with the definition of `P^{−m}_τ`, using
`(1 − cosh t)/2 = −sinh²(t/2)`, `((cosh t + 1)/(cosh t − 1))^{−m/2} = tanh^m(t/2)` for `t ≥ 0`,
and `(τ − m + 1)_m / Γ(τ + 1) = 1 / Γ(τ − m + 1)`; for `m < 0` it follows from the case `−m` by
the sign reversal `𝔓^τ_{−m,0} = 𝔓^τ_{m0}` and the relation between `P^{m}_τ` and `P^{−m}_τ`
(`Complex.associatedLegendreP_neg_nat_order`).

The `−sinh²` form and the Legendre identity for `m ≥ 0` follow
`SFVK/SU11/MatrixElementSpecialFunctions.lean` of B. Braams, `lean-SFVK`
(<https://github.com/bjbraams/lean-SFVK>) (`boostMatrixElement_eq_regularizedGaussHypergeometric`
and `boostMatrixElement_eq_associatedP`).

## References

* N. Ja. Vilenkin, A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §6.5.3 (1′), p. 314, and §6.5.10 (2), p. 326.
-/

public section

noncomputable section

open Complex

namespace TauCeti.SU11

/-- **The `−sinh²` form** (Vilenkin–Klimyk, §6.5.3 (1′)). For `τ ∈ ℂ`, real `n`, `m = n + k` with
`k ∈ ℕ`, and real `t`,
`𝔓^τ_{mn}(cosh t) = (τ − m + 1)_k / k! · sinh^k(t/2) cosh^{−(m+n)}(t/2)
F(−τ − n, τ − n + 1; k + 1; −sinh²(t/2))`, with the Pochhammer polynomial `(x)_k` and the
principal branch `F` of the Gauss function. -/
theorem boostMatrixElement_eq_gaussHypergeometric (τ : ℂ) (n : ℝ) (k : ℕ) (t : ℝ) :
    boostMatrixElement τ (n + k) n t =
      (ascPochhammer ℂ k).eval (τ - (n + k : ℝ) + 1) / (k.factorial : ℂ) *
        (Real.sinh (t / 2) : ℂ) ^ k * (Real.cosh (t / 2) : ℂ) ^ (-((n + k : ℝ) + n : ℂ)) *
        gaussHypergeometric (-τ - n) (τ - n + 1) ((k : ℂ) + 1) (-(Real.sinh (t / 2) : ℂ) ^ 2) := by
  set c : ℂ := (Real.cosh (t / 2) : ℂ) with hc_def
  set s : ℂ := (Real.sinh (t / 2) : ℂ) with hs_def
  have hc : c ≠ 0 := ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
  have hcs : 1 + s ^ 2 = c ^ 2 := by
    have h : 1 + Real.sinh (t / 2) ^ 2 = Real.cosh (t / 2) ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq (t / 2)]
    rw [hc_def, hs_def]
    exact_mod_cast h
  have hr : (Real.tanh (t / 2) : ℂ) = s / c := by rw [Real.tanh_eq_sinh_div_cosh, ofReal_div]
  have hnorm : ‖(Real.tanh (t / 2) : ℂ) ^ 2‖ < 1 := by
    rw [norm_pow, norm_real, Real.norm_eq_abs, sq_abs]
    exact (sq_lt_one_iff_abs_lt_one _).mpr (Real.abs_tanh_lt_one _)
  have hk : ∀ j : ℕ, (k : ℂ) + 1 ≠ -j := ne_neg_natCast_of_re_pos (by norm_cast; positivity)
  -- Pfaff's transformation at `z = -sinh²(t/2)`, where `1 - z = cosh²(t/2)`
  have hp : gaussHypergeometric (-τ - n) (τ - n + 1) ((k : ℂ) + 1) (-s ^ 2) =
      c ^ (τ + n) * c ^ (τ + n) * gaussHypergeometric (-τ - n) (-τ + (n + k : ℝ)) ((k : ℂ) + 1)
        ((Real.tanh (t / 2) : ℂ) ^ 2) := by
    have hz : 1 - -s ^ 2 ∈ slitPlane := by
      rw [sub_neg_eq_add, hcs, hc_def, ← ofReal_pow]
      exact ofReal_mem_slitPlane.mpr (pow_pos (Real.cosh_pos _) 2)
    have harg : -s ^ 2 / (-s ^ 2 - 1) = (Real.tanh (t / 2) : ℂ) ^ 2 := by
      rw [hr, div_pow, ← hcs, ← neg_div_neg_eq, neg_neg, neg_sub, sub_neg_eq_add, add_comm]
    rw [gaussHypergeometric_def, gaussHypergeometric_def,
      regularizedGaussHypergeometric_pfaff _ _ _ hz, sub_neg_eq_add, hcs, harg, sq, hc_def,
      ofReal_mul_cpow (Real.cosh_pos _).le, show -(-τ - (n : ℂ)) = τ + n by ring,
      show (k : ℂ) + 1 - (τ - n + 1) = -τ + (n + k : ℝ) by push_cast; ring]
    ring
  have he : (2 : ℂ) * τ = -((n + k : ℝ) + n : ℂ) + (τ + n) + (τ + n) + k := by push_cast; ring
  rw [boostMatrixElement_eq_hypergeometric, hp, ← gaussHypergeometric_eq_ordinaryHypergeometric _ _
    hk hnorm, hr, div_pow, he, cpow_add _ _ hc, cpow_add _ _ hc, cpow_add _ _ hc, cpow_natCast]
  have hck : c ^ k ≠ 0 := pow_ne_zero _ hc
  field_simp

/-- The first-column identity `𝔓^τ_{j0}(cosh t) / Γ(τ + 1) = P^{−j}_τ(cosh t) / Γ(τ − j + 1)` for a
natural order `j` and `t ≥ 0`. -/
private theorem boostMatrixElement_natCast_mul_inv_Gamma (τ : ℂ) (j : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    boostMatrixElement τ j 0 t * (Gamma (τ + 1))⁻¹ =
      associatedLegendreP τ (-j) (Real.cosh t) * (Gamma (τ - j + 1))⁻¹ := by
  have h := boostMatrixElement_eq_gaussHypergeometric τ 0 j t
  simp only [zero_add, add_zero, ofReal_zero, sub_zero, ofReal_natCast] at h
  have hcosh := Real.cosh_eq_one_add_two_mul_sinh_half_sq t
  have hw : (1 - (Real.cosh t : ℂ)) / 2 = -(Real.sinh (t / 2) : ℂ) ^ 2 := by
    rw [hcosh]
    push_cast
    ring
  -- `((cosh t + 1) / (cosh t - 1))^{-j/2} = tanh^j(t/2)` for `t ≥ 0`
  have hpow : (((Real.cosh t : ℂ) + 1) / ((Real.cosh t : ℂ) - 1)) ^ (-(j : ℂ) / 2) =
      (Real.tanh (t / 2) : ℂ) ^ j := by
    have hq : (Real.cosh t + 1) / (Real.cosh t - 1) = (Real.tanh (t / 2) ^ 2)⁻¹ := by
      rw [Real.tanh_eq_sinh_div_cosh, div_pow, inv_div, hcosh, ← Real.cosh_sq_sub_sinh_sq (t / 2)]
      ring
    rw [← ofReal_one, ← ofReal_add, ← ofReal_sub, ← ofReal_div, hq,
      show -(j : ℂ) / 2 = ((-((j : ℝ) / 2) : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_cpow (inv_nonneg.mpr (sq_nonneg _)), ← ofReal_pow, Real.inv_rpow (sq_nonneg _),
      Real.rpow_neg (sq_nonneg _), inv_inv, ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul (Real.tanh_nonneg_iff.mpr (by positivity)),
      show ((2 : ℕ) : ℝ) * ((j : ℝ) / 2) = j by push_cast; ring, Real.rpow_natCast]
  have hΓ := inv_Gamma_eq_ascPochhammer_mul_inv_Gamma_add (τ - j + 1) j
  rw [show τ - j + 1 + j = τ + 1 by ring] at hΓ
  rw [h, associatedLegendreP_def, hpow, hw, sub_neg_eq_add, add_comm 1 (j : ℂ),
    regularizedGaussHypergeometric_comm, gaussHypergeometric_def, Gamma_nat_eq_factorial, hΓ,
    Real.tanh_eq_sinh_div_cosh, ofReal_div, div_pow, cpow_neg, cpow_natCast]
  have hf : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hc : (Real.cosh (t / 2) : ℂ) ^ j ≠ 0 :=
    pow_ne_zero _ (ofReal_ne_zero.mpr (Real.cosh_pos _).ne')
  field_simp

/-- **Associated Legendre functions** (Vilenkin–Klimyk, §6.5.10 (2)). For `τ ∈ ℂ`, an integer `m`
and `t ≥ 0`, `𝔓^τ_{m0}(cosh t) / Γ(τ + 1) = P^{−m}_τ(cosh t) / Γ(τ − m + 1)`, with the reciprocal
Gamma function, which vanishes at the poles of `Γ`. -/
theorem boostMatrixElement_mul_inv_Gamma_eq_associatedLegendreP (τ : ℂ) (m : ℤ) {t : ℝ}
    (ht : 0 ≤ t) :
    boostMatrixElement τ m 0 t * (Gamma (τ + 1))⁻¹ =
      associatedLegendreP τ (-m) (Real.cosh t) * (Gamma (τ - m + 1))⁻¹ := by
  obtain ⟨j, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · simpa only [Int.cast_natCast] using boostMatrixElement_natCast_mul_inv_Gamma τ j ht
  -- for `m = -j`, the sign reversal `𝔓^τ_{-j,0} = 𝔓^τ_{j0}` and `P^j_τ = (τ - j + 1)_{2j} P^{-j}_τ`
  have hneg := boostMatrixElement_neg_neg τ 0 j t
  simp only [zero_add, neg_zero, Int.cast_natCast] at hneg
  simp only [Int.cast_neg, Int.cast_natCast, neg_neg, sub_neg_eq_add]
  rw [hneg, boostMatrixElement_natCast_mul_inv_Gamma τ j ht, ← associatedLegendreP_neg_nat_order,
    inv_Gamma_eq_ascPochhammer_mul_inv_Gamma_add (τ - j + 1) (2 * j),
    show τ - j + 1 + ↑(2 * j) = τ + j + 1 by push_cast; ring]
  ring

/-- **Associated Legendre functions off the poles** (Vilenkin–Klimyk, §6.5.10 (2)). For `τ ∈ ℂ`
with `τ + 1 ∉ {0, −1, −2, …}`, an integer `m` and `t ≥ 0`,
`𝔓^τ_{m0}(cosh t) = Γ(τ + 1) / Γ(τ − m + 1) · P^{−m}_τ(cosh t)`, with the reciprocal Gamma
function, which vanishes at the poles of `Γ`. -/
theorem boostMatrixElement_eq_Gamma_mul_associatedLegendreP (τ : ℂ) (m : ℤ) {t : ℝ} (ht : 0 ≤ t)
    (hτ : ∀ k : ℕ, τ + 1 ≠ -k) :
    boostMatrixElement τ m 0 t =
      Gamma (τ + 1) * (Gamma (τ - m + 1))⁻¹ * associatedLegendreP τ (-m) (Real.cosh t) := by
  rw [← inv_mul_cancel_right₀ (Gamma_ne_zero hτ) (boostMatrixElement τ m 0 t),
    boostMatrixElement_mul_inv_Gamma_eq_associatedLegendreP τ m ht]
  ring

end TauCeti.SU11
