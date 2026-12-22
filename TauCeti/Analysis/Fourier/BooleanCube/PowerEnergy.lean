/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.BooleanCube.Influence

/-!
# Square energy on the Boolean cube

For a real function `f` on the uniform Boolean cube, the Dirichlet energy of `f²` is
at most `4 / 3` times the average of `f³ Lf`, where `L` is the sum of the half-differences
across coordinate edges. The estimate does not require `f` to be nonnegative.

Together with a spectral gap of two for `f²` and the pointwise inequality `Lf ≤ f`,
this bounds the fourth moment of a nonnegative `f` by three times its squared second
moment. These are the energy and spectral conditions used for sharp fourth-moment
comparisons of norms of Rademacher sums.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Notes to §6.2, pp. 48–49.
-/

public section

open Finset
open scoped BigOperators

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Integration by parts along one coordinate edge of the uniform Boolean cube.
The directional half-difference can be applied to both factors in the pairing. -/
theorem expect_mul_half_sub_eq_expect_half_sub_mul (i : ι)
    (f g : (ι → ZMod 2) → ℝ) :
    (𝔼 x, f x * ((g x - g (x + Pi.single i 1)) / 2)) =
      𝔼 x, ((f x - f (x + Pi.single i 1)) / 2) *
        ((g x - g (x + Pi.single i 1)) / 2) := by
  rw [expect_mul_eq_sum_walshCoeff, expect_mul_eq_sum_walshCoeff]
  simp_rw [div_eq_inv_mul, ← smul_eq_mul (2 : ℝ)⁻¹,
    walshCoeff_half_smul_sub_add_single]
  exact sum_congr rfl fun S _ ↦ by split_ifs <;> simp

/-- The coordinate energy of the square of a real function is controlled by its cubic
pairing with the directional half-difference. No sign assumption on the function is needed. -/
theorem three_mul_influence_sq_le (i : ι) (f : (ι → ZMod 2) → ℝ) :
    3 * influence i (fun x ↦ f x ^ 2) ≤
      4 * 𝔼 x, f x ^ 3 * ((f x - f (x + Pi.single i 1)) / 2) := by
  rw [influence_def, expect_mul_half_sub_eq_expect_half_sub_mul,
    mul_expect, mul_expect]
  apply expect_le_expect
  intro x _
  nlinarith only [sq_nonneg ((f x - f (x + Pi.single i 1)) ^ 2)]

/-- The Dirichlet energy of `f²` is at most `4 / 3` times the pairing of `f³` with the
cube Laplacian of `f`, written as a sum of directional half-differences. -/
theorem three_mul_totalInfluence_sq_le (f : (ι → ZMod 2) → ℝ) :
    3 * totalInfluence (fun x ↦ f x ^ 2) ≤
      4 * 𝔼 x, f x ^ 3 * ∑ i, (f x - f (x + Pi.single i 1)) / 2 := by
  calc
    _ = ∑ i, 3 * influence i (fun x ↦ f x ^ 2) := by
      rw [totalInfluence_def, mul_sum]
    _ ≤ ∑ i, 4 * 𝔼 x, f x ^ 3 * ((f x - f (x + Pi.single i 1)) / 2) :=
      sum_le_sum fun i _ ↦ three_mul_influence_sq_le i f
    _ = _ := by
      simp_rw [mul_expect, ← expect_sum_comm, ← mul_sum]

/-- A nonnegative cube function whose square has no degree-one Walsh coefficients and
whose cube Laplacian is at most itself has fourth moment at most three times the square
of its second moment. Constants and an empty coordinate set are allowed. -/
theorem expect_pow_four_le_three_mul_sq_expect_sq {f : (ι → ZMod 2) → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hgap : ∀ i, walshCoeff (fun x ↦ f x ^ 2) {i} = 0)
    (hL : ∀ x, ∑ i, (f x - f (x + Pi.single i 1)) / 2 ≤ f x) :
    (𝔼 x, f x ^ 4) ≤ 3 * (𝔼 x, f x ^ 2) ^ 2 := by
  have hP : 2 * variance (fun x ↦ f x ^ 2) ≤
      totalInfluence (fun x ↦ f x ^ 2) := by
    apply mul_variance_le_totalInfluence 2
    intro S hpos hlt
    obtain ⟨i, rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
    exact hgap i
  have hE := three_mul_totalInfluence_sq_le f
  have hbound :
      (𝔼 x, f x ^ 3 * ∑ i, (f x - f (x + Pi.single i 1)) / 2) ≤
        𝔼 x, f x ^ 4 := by
    apply expect_le_expect
    intro x _
    calc
      _ ≤ f x ^ 3 * f x := mul_le_mul_of_nonneg_left (hL x) (pow_nonneg (hf x) _)
      _ = _ := by ring
  rw [variance_eq_expect_sq_sub_sq] at hP
  norm_num only [← pow_mul] at hP
  linarith

end TauCeti
