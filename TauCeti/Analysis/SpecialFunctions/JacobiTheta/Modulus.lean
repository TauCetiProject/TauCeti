/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Basic
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Product
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.RiemannFormula

/-!
# The modulus and the complementary modulus of the theta functions

The modulus and the complementary modulus attached to `τ` are the quotients of theta constants

  `k = θ₂²(0|τ)/θ₃²(0|τ)`,  `k′ = θ₄²(0|τ)/θ₃²(0|τ)`

(DLMF 20.9.1, 22.2.2). For `0 < τ.im` they satisfy `k² + k′² = 1`, by Jacobi's quartic identity
`θ₃⁴(0|τ) = θ₂⁴(0|τ) + θ₄⁴(0|τ)`. For `τ.im ≤ 0` both are `0`.

## Main definitions

* `TauCeti.thetaModulus τ`: the modulus `k`.
* `TauCeti.thetaComplModulus τ`: the complementary modulus `k′`.

## Main results

* `TauCeti.thetaModulus_sq_add_thetaComplModulus_sq`: `k² + k′² = 1`.
* `TauCeti.thetaModulus_ne_zero`, `TauCeti.thetaComplModulus_ne_zero`: `k ≠ 0` and `k′ ≠ 0` for
  `0 < τ.im`.

## References

* E. T. Whittaker, G. N. Watson, *A Course of Modern Analysis*, 4th ed., §21.61.
* D. F. Lawden, *Elliptic Functions and Applications*, (2.1.7).
* NIST *Digital Library of Mathematical Functions*, 20.9.1, 22.2.2.
-/

public section

open Complex

namespace TauCeti

/-- The modulus `k = θ₂²(0|τ)/θ₃²(0|τ)` attached to `τ`. It is `0` for `τ.im ≤ 0`. -/
noncomputable def thetaModulus (τ : ℂ) : ℂ := jacobiThetaTwo 0 τ ^ 2 / jacobiThetaThree 0 τ ^ 2

/-- The complementary modulus `k′ = θ₄²(0|τ)/θ₃²(0|τ)` attached to `τ`. It is `0` for
`τ.im ≤ 0`. -/
noncomputable def thetaComplModulus (τ : ℂ) : ℂ :=
  jacobiThetaFour 0 τ ^ 2 / jacobiThetaThree 0 τ ^ 2

/-- The defining formula of the modulus `k`. -/
theorem thetaModulus_def (τ : ℂ) :
    thetaModulus τ = jacobiThetaTwo 0 τ ^ 2 / jacobiThetaThree 0 τ ^ 2 := (rfl)

/-- The defining formula of the complementary modulus `k′`. -/
theorem thetaComplModulus_def (τ : ℂ) :
    thetaComplModulus τ = jacobiThetaFour 0 τ ^ 2 / jacobiThetaThree 0 τ ^ 2 := (rfl)

/-- The modulus `k` is `0` for `τ.im ≤ 0`. -/
theorem thetaModulus_undef {τ : ℂ} (hτ : τ.im ≤ 0) : thetaModulus τ = 0 := by
  simp [thetaModulus_def, jacobiThetaTwo_undef _ hτ]

/-- The complementary modulus `k′` is `0` for `τ.im ≤ 0`. -/
theorem thetaComplModulus_undef {τ : ℂ} (hτ : τ.im ≤ 0) : thetaComplModulus τ = 0 := by
  simp [thetaComplModulus_def, jacobiThetaFour_undef _ hτ]

/-- The modulus `k` does not vanish for `0 < τ.im`. -/
theorem thetaModulus_ne_zero {τ : ℂ} (hτ : 0 < τ.im) : thetaModulus τ ≠ 0 := by
  simp [thetaModulus_def, jacobiThetaTwo_zero_ne_zero hτ, jacobiThetaThree_zero_ne_zero hτ]

/-- The complementary modulus `k′` does not vanish for `0 < τ.im`. -/
theorem thetaComplModulus_ne_zero {τ : ℂ} (hτ : 0 < τ.im) : thetaComplModulus τ ≠ 0 := by
  simp [thetaComplModulus_def, jacobiThetaFour_zero_ne_zero hτ, jacobiThetaThree_zero_ne_zero hτ]

/-- `k² + k′² = 1` (DLMF 20.9.1), from Jacobi's quartic identity
`θ₃⁴(0|τ) = θ₂⁴(0|τ) + θ₄⁴(0|τ)`. -/
@[simp]
theorem thetaModulus_sq_add_thetaComplModulus_sq {τ : ℂ} (hτ : 0 < τ.im) :
    thetaModulus τ ^ 2 + thetaComplModulus τ ^ 2 = 1 := by
  have h3 := jacobiThetaThree_zero_ne_zero hτ
  rw [thetaModulus_def, thetaComplModulus_def]
  field_simp
  linear_combination -(jacobiThetaThree_zero_pow_four τ)

end TauCeti
