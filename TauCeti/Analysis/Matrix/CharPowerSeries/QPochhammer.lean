/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.CharPowerSeries.Diagonal
public import TauCeti.RingTheory.QCalculus.Series
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.SpecialFunctions.QPochhammer.Ultrametric

/-!
# The principal-minor series of `diag (ϖ ^ i)` is a q-Pochhammer series

Let `R` be a complete ultrametric normed commutative ring with `‖1‖ = 1` and `ϖ ∈ R` with
`‖ϖ‖ < 1`. The diagonal matrix `diag (1, ϖ, ϖ ^ 2, …)` indexed by `ℕ` has principal-minor series

`det (1 - T diag (ϖ ^ i)) = ∏ i, (1 - ϖ ^ i T) = ∑ n, (-1) ^ n ϖ ^ (n (n - 1) / 2) T ^ n / (ϖ; ϖ)ₙ`,

where `(ϖ; ϖ)ₙ = ∏ j < n, (1 - ϖ ^ (j + 1))` is the finite q-Pochhammer product, a unit of `R`.
The right-hand side is the formal series `TauCeti.qPochhammerSeries ϖ`
(`Matrix.charPowerSeries_diagonal_pow`); its coefficients are the sums of the products
`ϖ ^ (i₁ + ⋯ + iₙ)` over `i₁ < ⋯ < iₙ`, computed by the q-binomial identity.

The infinite product `H = ∏ i, (1 - ϖ ^ i T)` of `Matrix.hasProd_charPowerSeries_diagonal`
satisfies the shift equation `H(T) = (1 - T) H(ϖ T)`: splitting off the factor `i = 0` leaves the
series of `diag (ϖ ^ (i + 1)) = ϖ • diag (ϖ ^ i)`, which is `H(ϖ T)` by
`Matrix.charPowerSeries_smul`. Since every `1 - ϖ ^ (n + 1)` is a unit, the shift equation and
`H(0) = 1` determine the coefficients recursively (`TauCeti.eq_qPochhammerSeries_iff`).

Over a complete ultrametric field `K`, every factor `1 - ϖ ^ (j + 1)` has norm one, so the `n`-th
coefficient has norm `‖ϖ‖ ^ (n (n - 1) / 2)` (`Matrix.norm_charCoeff_diagonal_pow`), the norm of
the dominant minor `ϖ ^ (0 + 1 + ⋯ + (n - 1))`. For `ϖ ≠ 0` and `n ≥ 1` the coefficient
nevertheless differs from `(-1) ^ n` times that minor, because `(ϖ; ϖ)ₙ` is at distance exactly
`‖ϖ‖` from one (`TauCeti.norm_qPochhammer_sub_one`)
(`Matrix.charCoeff_diagonal_pow_ne_neg_one_pow_mul_pow`).

## Main results

* `Matrix.charPowerSeries_diagonal_pow`: the principal-minor series of `diag (ϖ ^ i)` is
  `TauCeti.qPochhammerSeries ϖ`.
* `Matrix.charCoeff_diagonal_pow`, `Matrix.charCoeff_diagonal_pow_eq_div`: its `n`-th coefficient
  is `(-1) ^ n ϖ ^ (n (n - 1) / 2) (ϖ; ϖ)ₙ⁻¹`.
* `Matrix.norm_charCoeff_diagonal_pow`, `Matrix.charCoeff_diagonal_pow_ne_neg_one_pow_mul_pow`:
  over a complete ultrametric field the coefficient has norm `‖ϖ‖ ^ (n (n - 1) / 2)` but is not
  `(-1) ^ n ϖ ^ (n (n - 1) / 2)` when `ϖ ≠ 0` and `n ≥ 1`.

## References

* J.-P. Serre, *Endomorphismes complètement continus des espaces de Banach p-adiques*,
  Publ. Math. IHÉS **12** (1962), 69–85, §5.
* G. Gasper and M. Rahman, *Basic Hypergeometric Series*, 2nd ed., Encyclopedia of Mathematics
  and its Applications 96, Cambridge University Press, 2004, §1.3.
-/

public section

open Filter Topology Polynomial
open PowerSeries (IsEntire)
open scoped PowerSeries

namespace Matrix

section Ring

variable {R : Type*} [NormedCommRing R] [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R]

/-- **Shift equation.** If `‖ϖ‖ < 1`, the principal-minor series `H` of `diag (ϖ ^ i)` satisfies
`H(T) = (1 - T) H(ϖ T)`. -/
private theorem charPowerSeries_diagonal_pow_eq_one_sub_X_mul_rescale {ϖ : R} (hϖ : ‖ϖ‖ < 1) :
    (diagonal fun i : ℕ ↦ ϖ ^ i).charPowerSeries =
      (1 - PowerSeries.X) *
        PowerSeries.rescale ϖ (diagonal fun i : ℕ ↦ ϖ ^ i).charPowerSeries := by
  have hd : Tendsto (fun i : ℕ ↦ ϖ ^ i) cofinite (𝓝 0) := by
    rw [Nat.cofinite_eq_atTop]
    exact tendsto_pow_atTop_nhds_zero_of_norm_lt_one hϖ
  have hd' : Tendsto (fun i : ℕ ↦ ϖ ^ (i + 1)) cofinite (𝓝 0) := by
    rw [Nat.cofinite_eq_atTop] at hd ⊢
    exact hd.comp (tendsto_add_atTop_nat 1)
  -- Splitting off the factor `i = 0` of the infinite product leaves the series of
  -- `diag (ϖ ^ (i + 1))`.
  have hprod := congrArg Subtype.val ((hasProd_charPowerSeries_diagonal hd).unique
    (hasProd_charPowerSeries_diagonal hd').zero_mul)
  -- That series is the series of `ϖ • diag (ϖ ^ i)`, that is `H(ϖ T)`.
  have hsmul : (diagonal fun i : ℕ ↦ ϖ ^ (i + 1)) = ϖ • diagonal fun i : ℕ ↦ ϖ ^ i := by
    rw [← diagonal_smul]
    congr 1
    ext i
    simp [pow_succ']
  simp only [Subring.coe_mul, IsEntire.coe_polynomialHom, hsmul,
    charPowerSeries_smul ϖ fun n ↦ summable_principalMinor (norm_diagonal_apply_le _)
      (tendsto_norm_zero.comp hd) n] at hprod
  simpa using hprod

/-- **The principal-minor series of `diag (ϖ ^ i)`.** If `‖ϖ‖ < 1`, the series
`det (1 - T diag (1, ϖ, ϖ ^ 2, …)) = ∏ i, (1 - ϖ ^ i T)` is the q-Pochhammer series
`∑ n, (-1) ^ n ϖ ^ (n (n - 1) / 2) T ^ n / (ϖ; ϖ)ₙ`. -/
theorem charPowerSeries_diagonal_pow {ϖ : R} (hϖ : ‖ϖ‖ < 1) :
    (diagonal fun i : ℕ ↦ ϖ ^ i).charPowerSeries = TauCeti.qPochhammerSeries ϖ :=
  (TauCeti.eq_qPochhammerSeries_iff fun n ↦ (Units.oneSub (ϖ ^ (n + 1))
    ((norm_pow_le ϖ (n + 1)).trans_lt (pow_lt_one₀ (norm_nonneg ϖ) hϖ n.succ_ne_zero))).isUnit).2
    ⟨charPowerSeries_diagonal_pow_eq_one_sub_X_mul_rescale hϖ, constantCoeff_charPowerSeries _⟩

/-- **The coefficients of the principal-minor series of `diag (ϖ ^ i)`.** If `‖ϖ‖ < 1`, the `n`-th
coefficient is `(-1) ^ n ϖ ^ (n (n - 1) / 2) (ϖ; ϖ)ₙ⁻¹`, where the q-Pochhammer product
`(ϖ; ϖ)ₙ = ∏ j < n, (1 - ϖ ^ (j + 1))` is a unit. -/
theorem charCoeff_diagonal_pow {ϖ : R} (hϖ : ‖ϖ‖ < 1) (n : ℕ) :
    (diagonal fun i : ℕ ↦ ϖ ^ i).charCoeff n =
      (-1) ^ n * ϖ ^ (n * (n - 1) / 2) * Ring.inverse (TauCeti.qPochhammer ϖ ϖ n) := by
  rw [← coeff_charPowerSeries, charPowerSeries_diagonal_pow hϖ, TauCeti.coeff_qPochhammerSeries]

end Ring

section Field

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-- Over a complete ultrametric field, if `‖ϖ‖ < 1` the `n`-th coefficient of the principal-minor
series of `diag (ϖ ^ i)` is `(-1) ^ n ϖ ^ (n (n - 1) / 2) / ∏ j < n, (1 - ϖ ^ (j + 1))`. -/
theorem charCoeff_diagonal_pow_eq_div {ϖ : K} (hϖ : ‖ϖ‖ < 1) (n : ℕ) :
    (diagonal fun i : ℕ ↦ ϖ ^ i).charCoeff n =
      (-1) ^ n * ϖ ^ (n * (n - 1) / 2) / ∏ j ∈ Finset.range n, (1 - ϖ ^ (j + 1)) := by
  rw [charCoeff_diagonal_pow hϖ, Ring.inverse_eq_inv', div_eq_mul_inv, TauCeti.qPochhammer_def]
  simp only [pow_succ']

/-- Over a complete ultrametric field, if `‖ϖ‖ < 1` the `n`-th coefficient of the principal-minor
series of `diag (ϖ ^ i)` has norm `‖ϖ‖ ^ (n (n - 1) / 2)`. -/
theorem norm_charCoeff_diagonal_pow {ϖ : K} (hϖ : ‖ϖ‖ < 1) (n : ℕ) :
    ‖(diagonal fun i : ℕ ↦ ϖ ^ i).charCoeff n‖ = ‖ϖ‖ ^ (n * (n - 1) / 2) := by
  rw [charCoeff_diagonal_pow hϖ, Ring.inverse_eq_inv', norm_mul, norm_mul, norm_inv,
    TauCeti.norm_qPochhammer_of_norm_lt_one hϖ hϖ.le, norm_pow, norm_pow, norm_neg, norm_one]
  simp

/-- Over a complete ultrametric field, if `ϖ ≠ 0`, `‖ϖ‖ < 1` and `n ≥ 1`, the `n`-th coefficient of
the principal-minor series of `diag (ϖ ^ i)` is not `(-1) ^ n ϖ ^ (n (n - 1) / 2)`, the value
`(-1) ^ n` times the dominant principal minor of size `n`, although the two have the same norm. -/
theorem charCoeff_diagonal_pow_ne_neg_one_pow_mul_pow {ϖ : K} (hϖ₀ : ϖ ≠ 0) (hϖ : ‖ϖ‖ < 1)
    {n : ℕ} (hn : n ≠ 0) :
    (diagonal fun i : ℕ ↦ ϖ ^ i).charCoeff n ≠ (-1) ^ n * ϖ ^ (n * (n - 1) / 2) := by
  have hq : TauCeti.qPochhammer ϖ ϖ n ≠ 1 := fun h ↦ hϖ₀ <| norm_eq_zero.1 <| by
    simpa [h] using (TauCeti.norm_qPochhammer_sub_one hϖ.le hϖ hn).symm
  rw [charCoeff_diagonal_pow hϖ, Ring.inverse_eq_inv']
  intro h
  refine hq (inv_eq_one.1 (mul_left_cancel₀ ?_ (h.trans (mul_one _).symm)))
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) (pow_ne_zero _ hϖ₀)

end Field

end Matrix
