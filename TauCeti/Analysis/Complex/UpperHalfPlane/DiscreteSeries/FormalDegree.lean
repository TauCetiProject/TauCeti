/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.DiscreteSeries.Irreducible
public import TauCeti.Analysis.Complex.UpperHalfPlane.DiscreteSeries.SquareIntegrable
import TauCeti.Analysis.Complex.UpperHalfPlane.Bergman.LowestWeight
import TauCeti.Analysis.Complex.UpperHalfPlane.Bergman.Nonzero
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
# The kernel vector of `i` and the formal degree of the holomorphic discrete series

Let `K_i ∈ A²_n` be the reproducing kernel vector of the point `i` in the weighted Bergman space
`A²_n` of `y ^ (n - 2) dx dy` (`TauCeti.discreteSeriesKernelI`), so that `⟪K_i, u⟫ = u(i)`. It
spans the lowest `K`-type of the weight-`n` action `π_n` of `SL(2, ℝ)`
(`TauCeti.holomorphicDiscreteSeries_rotation_discreteSeriesKernelI`), so it is a multiple of
`(z + i) ^ (-n)`:

`K_i(z) = K(i, i) (2 i) ^ n (z + i) ^ (-n)`

(`TauCeti.representative_discreteSeriesKernelI`). Since `K(i, i) = ‖K_i‖ ^ 2`, comparing with the
square norm `‖(z + i) ^ (-n)‖ ^ 2 = π / ((n - 1) 4 ^ (n - 1))`
(`TauCeti.lintegral_enorm_add_I_pow_inv_sq_upperHalfPlaneWeightedMeasure_natCast_sub_two`) gives,
for `n ≥ 2`,

`K(i, i) = ‖K_i‖ ^ 2 = (n - 1) / (4 π)`

(`TauCeti.norm_discreteSeriesKernelI_sq`, `TauCeti.representative_discreteSeriesKernelI_I`).

For the Haar measure on `SL(2, ℝ)` normalized as in `Matrix.SpecialLinearGroup.instMeasureSpaceSL2R`
(hyperbolic area on `ℍ` and mass one on the stabilizer of `i`), the coefficients against `K_i`
satisfy `∫ |⟪K_i, π_n(g) u⟫|² dg = ‖u‖²` (`TauCeti.lintegral_enorm_inner_discreteSeriesKernelI_sq`
and `TauCeti.eLpNorm_inner_discreteSeriesKernelI`). With the value of `‖K_i‖ ^ 2` this is the
orthogonality relation

`∫ |⟪K_i, π_n(g) u⟫|² dg = ‖K_i‖ ^ 2 ‖u‖ ^ 2 / d_n`, `d_n = (n - 1) / (4 π)`

(`TauCeti.lintegral_enorm_inner_discreteSeriesKernelI_sq_eq_div`), the formal degree `d_n` of the
holomorphic discrete series of weight `n` for this Haar measure, evaluated on the vector `K_i`.
Schur orthogonality for general coefficients `⟪v, π_n(·) u⟫` is not proved here.

## Main results

* `TauCeti.representative_discreteSeriesKernelI`: `K_i(z) = K(i, i) (2 i) ^ n (z + i) ^ (-n)`.
* `TauCeti.discreteSeriesKernelI_ne_zero`: `K_i ≠ 0` for `n ≥ 2`.
* `TauCeti.norm_discreteSeriesKernelI_sq`: `‖K_i‖ ^ 2 = (n - 1) / (4 π)` for `n ≥ 2`.
* `TauCeti.representative_discreteSeriesKernelI_I`: `K(i, i) = (n - 1) / (4 π)` for `n ≥ 2`.
* `TauCeti.lintegral_enorm_inner_discreteSeriesKernelI_sq_eq_div`:
  `∫ |⟪K_i, π_n(g) u⟫|² dg = ‖K_i‖ ^ 2 ‖u‖ ^ 2 / ((n - 1) / (4 π))` for `n ≥ 2`.

## References

* Goodman–de la Harpe–Jones, *Coxeter Graphs and Towers of Algebras*, §3.3, pp. 142–148
  (the holomorphic discrete series of `PSL₂(ℝ)` and its formal degree).
-/

public noncomputable section

open MeasureTheory Complex Matrix.SpecialLinearGroup
open scoped ENNReal Real InnerProductSpace MatrixGroups

namespace TauCeti

variable {n : ℕ}

/-- `K_i` is a multiple of `(z + i) ^ (-n)`, in the form `K_i(z) (z + i) ^ n = K(i, i) (2 i) ^ n`,
by the lowest `K`-type. -/
theorem representative_discreteSeriesKernelI_mul_add_I_pow {z : ℂ} (hz : 0 < z.im) :
    WeightedBergmanSpace.representative (discreteSeriesKernelI n) z * (z + I) ^ n =
      WeightedBergmanSpace.representative (discreteSeriesKernelI n) I * (2 * I) ^ n :=
  representative_mul_add_I_pow_eq_of_forall_rotation _
    holomorphicDiscreteSeries_rotation_discreteSeriesKernelI hz

/-- **The kernel vector of `i`**: `K_i(z) = K(i, i) (2 i) ^ n (z + i) ^ (-n)` on the upper
half-plane. -/
theorem representative_discreteSeriesKernelI {z : ℂ} (hz : 0 < z.im) :
    WeightedBergmanSpace.representative (discreteSeriesKernelI n) z =
      WeightedBergmanSpace.representative (discreteSeriesKernelI n) I * (2 * I) ^ n *
        ((z + I) ^ n)⁻¹ := by
  rw [← representative_discreteSeriesKernelI_mul_add_I_pow hz,
    mul_inv_cancel_right₀ (pow_ne_zero n (add_I_ne_zero_of_im_nonneg hz.le))]

/-- The value of `K_i` at `i` is its square norm: `K(i, i) = ‖K_i‖ ^ 2`. -/
theorem representative_discreteSeriesKernelI_I_eq_norm_sq :
    WeightedBergmanSpace.representative (discreteSeriesKernelI n) I =
      ((‖discreteSeriesKernelI n‖ ^ 2 : ℝ) : ℂ) := by
  rw [← inner_discreteSeriesKernelI, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- `K_i ≠ 0` for `n ≥ 2`, since `A²_n ≠ 0` and every vector orthogonal to the orbit of `K_i`
vanishes. -/
theorem discreteSeriesKernelI_ne_zero (hn : 2 ≤ n) : discreteSeriesKernelI n ≠ 0 := by
  intro h
  obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).1
    (weightedBergmanSpace_upperHalfPlaneWeightedMeasure_natCast_sub_two_ne_bot ℂ hn)
  have : (⟨u, hu⟩ : discreteSeriesSpace n) = 0 :=
    eq_zero_of_forall_inner_discreteSeriesKernelI fun g ↦ by rw [h, inner_zero_left]
  exact hu0 (congrArg Subtype.val this)

/-- The square norm of an element of `A²_n` as the integral of its representative. -/
private theorem lintegral_enorm_representative_sq (u : discreteSeriesSpace n) :
    ∫⁻ z, ‖WeightedBergmanSpace.representative u z‖ₑ ^ 2
        ∂upperHalfPlaneWeightedMeasure ((n : ℝ) - 2) = ENNReal.ofReal (‖u‖ ^ 2) := by
  have h := WeightedBergmanSpace.eLpNorm_representative u
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    (aestronglyMeasurable_upperHalfPlaneWeightedMeasure
      (WeightedBergmanSpace.differentiableOn_representative_upperHalfPlane u).continuousOn)] at h
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at h
  rw [ENNReal.ofReal_pow (norm_nonneg u), ← h, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- **The square norm of the kernel vector of `i`**: `‖K_i‖ ^ 2 = (n - 1) / (4 π)` for `n ≥ 2`. -/
theorem norm_discreteSeriesKernelI_sq (hn : 2 ≤ n) :
    ‖discreteSeriesKernelI n‖ ^ 2 = (n - 1) / (4 * π) := by
  set N := ‖discreteSeriesKernelI n‖ with hN
  set c := WeightedBergmanSpace.representative (discreteSeriesKernelI n) I * (2 * I) ^ n with hc
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hN0 : N ≠ 0 := norm_ne_zero_iff.2 (discreteSeriesKernelI_ne_zero hn)
  -- integrate `|K_i|² = |c|² |z + i| ^ (-2 n)`
  have hint : ∫⁻ z, ‖WeightedBergmanSpace.representative (discreteSeriesKernelI n) z‖ₑ ^ 2
      ∂upperHalfPlaneWeightedMeasure ((n : ℝ) - 2) =
        ‖c‖ₑ ^ 2 * ENNReal.ofReal (π / ((n - 1) * 4 ^ (n - 1))) := by
    rw [← lintegral_enorm_add_I_pow_inv_sq_upperHalfPlaneWeightedMeasure_natCast_sub_two hn,
      ← lintegral_const_mul' _ _ (by simp)]
    refine lintegral_congr_ae ?_
    filter_upwards [IsBergmanMeasure.ae_mem (U := upperHalfPlaneOpens)
      (μ := upperHalfPlaneWeightedMeasure ((n : ℝ) - 2))] with z hz
    rw [representative_discreteSeriesKernelI (mem_upperHalfPlaneOpens.1 hz), eNorm_mul, mul_pow]
  rw [lintegral_enorm_representative_sq, ← hN, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_mul (by positivity)] at hint
  have hcN : ‖c‖ = N ^ 2 * 2 ^ n := by
    rw [hc, representative_discreteSeriesKernelI_I_eq_norm_sq, norm_mul, norm_pow, norm_mul,
      norm_real, Real.norm_of_nonneg (by positivity), Complex.norm_two, Complex.norm_I, mul_one]
  have h := (ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)).1 hint
  rw [hcN] at h
  have h4 : (4 : ℝ) ^ n = 4 * 4 ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
  have h2 : ((2 : ℝ) ^ n) ^ 2 = 4 ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [mul_pow, h2, h4] at h
  field_simp at h
  rw [h]
  field_simp

/-- **The value of the reproducing kernel at `(i, i)`**: `K(i, i) = (n - 1) / (4 π)` for
`n ≥ 2`. -/
theorem representative_discreteSeriesKernelI_I (hn : 2 ≤ n) :
    WeightedBergmanSpace.representative (discreteSeriesKernelI n) I = ((n - 1) / (4 * π) : ℝ) := by
  rw [representative_discreteSeriesKernelI_I_eq_norm_sq, norm_discreteSeriesKernelI_sq hn]

/-- **The formal degree of the holomorphic discrete series, on the vector `K_i`**: for `n ≥ 2` and
the Haar measure of `SL(2, ℝ)` normalized by the hyperbolic area of `ℍ` and mass one on the
stabilizer of `i`,
`∫ |⟪K_i, π_n(g) u⟫|² dg = ‖K_i‖ ^ 2 ‖u‖ ^ 2 / d_n` with `d_n = (n - 1) / (4 π)`. -/
theorem lintegral_enorm_inner_discreteSeriesKernelI_sq_eq_div (hn : 2 ≤ n)
    (u : discreteSeriesSpace n) :
    ∫⁻ g : SL(2, ℝ), ‖⟪discreteSeriesKernelI n, holomorphicDiscreteSeries n g u⟫_ℂ‖ₑ ^ 2 =
      ENNReal.ofReal (‖discreteSeriesKernelI n‖ ^ 2 * ‖u‖ ^ 2 / ((n - 1) / (4 * π))) := by
  have hn1 : (0 : ℝ) < n - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [lintegral_enorm_inner_discreteSeriesKernelI_sq, lintegral_enorm_representative_sq,
    norm_discreteSeriesKernelI_sq hn]
  congr 1
  field_simp

end TauCeti
