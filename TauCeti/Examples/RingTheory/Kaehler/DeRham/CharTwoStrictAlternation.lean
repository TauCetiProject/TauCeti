/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Mathlib.RingTheory.Kaehler.Basic

/-!
# Strict alternation vs. square-zero differentials in characteristic `2`

Over `B = 𝔽₂[x]`, the polynomial ring `B[t] = 𝔽₂[x, t]` with `|t| = 1` and differential
`d(f) = (∂_x f) · t` (`d(x) = t`, `d(t) = 0`) is commutative (hence graded commutative in
characteristic `2`) and satisfies `d² = 0`, yet `t² ≠ 0`. Thus no ring homomorphism from the
exterior algebra `Ω•_{B/𝔽₂}` can send `dx` to `t`, showing that strict alternation `ω ∧ ω = 0`
for odd forms is an independent axiom in characteristic `2`.

## Main results

* `diff_diff`: `d (d f) = 0` for every `f : 𝔽₂[x, t]`.
* `varT_sq_ne_zero`: `t² ≠ 0` in `𝔽₂[x, t]`.
* `not_exists_ringHom`: no ring homomorphism `Ω•_{𝔽₂[x]/𝔽₂} →+* 𝔽₂[x, t]` sends `dx ↦ t`.
-/

public section
open scoped KaehlerDifferential
namespace TauCeti.Examples.CharTwoStrictAlternation
open MvPolynomial

/-- The graded-commutative polynomial algebra `𝔽₂[x, t]`. -/
abbrev PolyRing := MvPolynomial (Fin 2) (ZMod 2)
/-- The variable `x` in `𝔽₂[x, t]`. -/
noncomputable abbrev varX : PolyRing := X (0 : Fin 2)
/-- The degree-`1` variable `t` in `𝔽₂[x, t]`. -/
noncomputable abbrev varT : PolyRing := X (1 : Fin 2)

/-- The `𝔽₂`-linear differential `d(f) = (∂_x f) · t` on `𝔽₂[x, t]`, sending `x ↦ t` and
`t ↦ 0`. -/
noncomputable def diff : PolyRing →ₗ[ZMod 2] PolyRing :=
  LinearMap.mulRight (ZMod 2) varT ∘ₗ (pderiv (R := ZMod 2) (0 : Fin 2)).toLinearMap

/-- `d(x) = t`. -/
theorem diff_varX : diff varX = varT := by simp [diff, varX, varT]

/-- `d(t) = 0`. -/
theorem diff_varT : diff varT = 0 := by simp [diff, varT]

/-- In characteristic `2`, the second partial derivative `∂_x²` vanishes identically on `𝔽₂[x, t]`.
-/
theorem pderiv_pderiv (f : PolyRing) :
    pderiv (R := ZMod 2) (0 : Fin 2) (pderiv (R := ZMod 2) (0 : Fin 2) f) = 0 := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    by_cases hi : i = 0
    · subst hi
      simp only [Derivation.leibniz, pderiv_X_self, smul_eq_mul, mul_one, map_add,
        hp, mul_zero, zero_add]
      have h2 : (2 : PolyRing) = 0 := by
        rw [← map_ofNat (C (σ := Fin 2) (R := ZMod 2)) 2, (by decide : (2 : ZMod 2) = 0), map_zero]
      rw [← two_mul, h2, zero_mul]
    · simp [Derivation.leibniz, pderiv_X_of_ne hi, hp]

/-- The differential `d(f) = (∂_x f) · t` satisfies `d² = 0`. -/
theorem diff_diff (f : PolyRing) : diff (diff f) = 0 := by
  simp only [diff, LinearMap.comp_apply, LinearMap.mulRight_apply, Derivation.coeFn_coe,
    Derivation.leibniz, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul, mul_zero,
    zero_add, pderiv_pderiv, zero_mul]

/-- The square `t²` is nonzero in `𝔽₂[x, t]`. -/
theorem varT_sq_ne_zero : varT ^ 2 ≠ 0 := pow_ne_zero 2 (X_ne_zero (1 : Fin 2))

/-- No ring homomorphism from `Ω•_{𝔽₂[x]/𝔽₂}` to `𝔽₂[x, t]` sends `dx` to `t`, because `(dx)² = 0`
in `ExteriorAlgebra` while `t² ≠ 0`. -/
theorem not_exists_ringHom :
    ¬∃ φ : ExteriorAlgebra (Polynomial (ZMod 2)) Ω[Polynomial (ZMod 2)⁄ZMod 2] →+* PolyRing,
      φ (ExteriorAlgebra.ι (Polynomial (ZMod 2))
        (KaehlerDifferential.D (ZMod 2) (Polynomial (ZMod 2)) Polynomial.X)) = varT := by
  rintro ⟨φ, hφ⟩
  have h0 : φ (ExteriorAlgebra.ι (Polynomial (ZMod 2))
      (KaehlerDifferential.D (ZMod 2) (Polynomial (ZMod 2)) Polynomial.X) ^ 2) = 0 := by
    rw [sq, ExteriorAlgebra.ι_sq_zero, map_zero]
  rw [map_pow, hφ] at h0
  exact varT_sq_ne_zero h0

end TauCeti.Examples.CharTwoStrictAlternation
