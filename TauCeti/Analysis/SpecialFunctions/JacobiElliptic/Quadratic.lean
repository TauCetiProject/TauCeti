/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Neville
public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Modulus
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Product
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.RiemannFormula

/-!
# The quadratic relations of the Jacobian elliptic functions

With `k = thetaModulus τ` and `k′ = thetaComplModulus τ`, Neville's theta functions satisfy
(DLMF 22.6.1, Whittaker–Watson §22.11)

  `θ_s² + θ_c² = θ_n²`,  `θ_d² + k² θ_s² = θ_n²`,  `θ_d² − k² θ_c² = k′² θ_n²`,

and hence, where `θ_n(u|τ) ≠ 0`,

  `sn² + cn² = 1`,  `dn² + k² sn² = 1`,  `dn² − k² cn² = k′²`.

They are the quadratic relations of the theta functions at `ζ = u/θ₃²(0|τ)`, divided by theta
constants, with Jacobi's derivative formula `θ₁′(0|τ) = θ₂(0|τ) θ₃(0|τ) θ₄(0|τ)` for the
normalization of `θ_s`. The identity `k² + k′² = 1` is
`TauCeti.thetaModulus_sq_add_thetaComplModulus_sq`.

The proof follows `jacobi_sq_sum` in `DLMF/JacobiElliptic/ElementaryIdentities.lean` of
lean-DLMF (https://github.com/bjbraams/lean-DLMF), rewritten for Tau Ceti's Neville thetas.

## Main results

* `TauCeti.nevilleTheta_sq_add_sq`: the three quadratic relations of the Neville thetas.
* `TauCeti.jacobiSnTau_sq_add_jacobiCnTau_sq`: `sn² + cn² = 1`.
* `TauCeti.jacobiDnTau_sq_add_thetaModulus_sq_mul_jacobiSnTau_sq`: `dn² + k² sn² = 1`.
* `TauCeti.jacobiDnTau_sq_sub_thetaModulus_sq_mul_jacobiCnTau_sq`: `dn² − k² cn² = k′²`.

## References

* E. T. Whittaker, G. N. Watson, *A Course of Modern Analysis*, 4th ed., §22.11.
* D. F. Lawden, *Elliptic Functions and Applications*, (2.1.9)–(2.1.11).
* NIST *Digital Library of Mathematical Functions*, 22.6.1.
-/

public section

open Complex

namespace TauCeti

/-- **The quadratic relations of Neville's theta functions** (DLMF 22.6.1): with
`k = thetaModulus τ` and `k′ = thetaComplModulus τ`, `θ_s² + θ_c² = θ_n²`,
`θ_d² + k² θ_s² = θ_n²` and `θ_d² − k² θ_c² = k′² θ_n²`. -/
theorem nevilleTheta_sq_add_sq {τ : ℂ} (hτ : 0 < τ.im) (u : ℂ) :
    nevilleTheta .s τ u ^ 2 + nevilleTheta .c τ u ^ 2 = nevilleTheta .n τ u ^ 2 ∧
      nevilleTheta .d τ u ^ 2 + thetaModulus τ ^ 2 * nevilleTheta .s τ u ^ 2 =
        nevilleTheta .n τ u ^ 2 ∧
      nevilleTheta .d τ u ^ 2 - thetaModulus τ ^ 2 * nevilleTheta .c τ u ^ 2 =
        thetaComplModulus τ ^ 2 * nevilleTheta .n τ u ^ 2 := by
  have h2 := jacobiThetaTwo_zero_ne_zero hτ
  have h3 := jacobiThetaThree_zero_ne_zero hτ
  have h4 := jacobiThetaFour_zero_ne_zero hτ
  set ζ := u / jacobiThetaThree 0 τ ^ 2
  rw [nevilleTheta_s, nevilleTheta_c, nevilleTheta_d, nevilleTheta_n, thetaModulus_def,
    thetaComplModulus_def, deriv_jacobiThetaOne_zero]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp
  · linear_combination jacobiThetaTwo_sq_mul_jacobiThetaFour_zero_sq ζ τ
  · linear_combination jacobiThetaThree_sq_mul_jacobiThetaFour_zero_sq ζ τ
  · linear_combination -jacobiThetaFour_sq_mul_jacobiThetaFour_zero_sq ζ τ

/-- `θ_n(u|τ) ≠ 0` forces `0 < τ.im`, since every Neville theta is `0` for `τ.im ≤ 0`. -/
private theorem im_pos_of_nevilleTheta_n_ne_zero {τ u : ℂ} (hu : nevilleTheta .n τ u ≠ 0) :
    0 < τ.im :=
  lt_of_not_ge fun hτ => hu (nevilleTheta_undef .n hτ u)

/-- `sn²(u|τ) + cn²(u|τ) = 1` where `θ_n(u|τ) ≠ 0` (DLMF 22.6.1). -/
theorem jacobiSnTau_sq_add_jacobiCnTau_sq {τ u : ℂ} (hu : nevilleTheta .n τ u ≠ 0) :
    jacobiSnTau τ u ^ 2 + jacobiCnTau τ u ^ 2 = 1 := by
  have h := (nevilleTheta_sq_add_sq (im_pos_of_nevilleTheta_n_ne_zero hu) u).1
  simp only [jacobiGlaisherTau_def]
  field_simp
  linear_combination h

/-- `dn²(u|τ) + k² sn²(u|τ) = 1` where `θ_n(u|τ) ≠ 0`, with `k = thetaModulus τ`
(DLMF 22.6.1). -/
theorem jacobiDnTau_sq_add_thetaModulus_sq_mul_jacobiSnTau_sq {τ u : ℂ}
    (hu : nevilleTheta .n τ u ≠ 0) :
    jacobiDnTau τ u ^ 2 + thetaModulus τ ^ 2 * jacobiSnTau τ u ^ 2 = 1 := by
  have h := (nevilleTheta_sq_add_sq (im_pos_of_nevilleTheta_n_ne_zero hu) u).2.1
  simp only [jacobiGlaisherTau_def]
  field_simp
  linear_combination h

/-- `dn²(u|τ) − k² cn²(u|τ) = k′²` where `θ_n(u|τ) ≠ 0`, with `k = thetaModulus τ` and
`k′ = thetaComplModulus τ` (DLMF 22.6.1). -/
theorem jacobiDnTau_sq_sub_thetaModulus_sq_mul_jacobiCnTau_sq {τ u : ℂ}
    (hu : nevilleTheta .n τ u ≠ 0) :
    jacobiDnTau τ u ^ 2 - thetaModulus τ ^ 2 * jacobiCnTau τ u ^ 2 = thetaComplModulus τ ^ 2 := by
  have h := (nevilleTheta_sq_add_sq (im_pos_of_nevilleTheta_n_ne_zero hu) u).2.2
  simp only [jacobiGlaisherTau_def]
  field_simp
  linear_combination h

end TauCeti
