/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.LinearAlgebra.Determinant
import TauCeti.Algebra.Polynomial.Laurent.Basic
import TauCeti.Algebra.QuantumTorus.RayAction
import TauCeti.FieldTheory.RatFunc.Basic
import TauCeti.LinearAlgebra.BilinearMap.Multilinear

/-!
# Checks for based quantum tori and quantum ray automorphisms

With the determinant pairing on `ℤ × ℤ`: `[z^{e₁}, z^{e₂}] = (q - q⁻¹) z^{e₁+e₂}`, and evaluation
`q ↦ 1` on `k[q, q⁻¹]` kills commutators. Over `ℚ(q)` with `G = Ψ_q`, conjugation gives
`z^p + z^{p+n}` for `β(n, p) = 1` and `z^p + (q + q⁻¹) z^{p+n} + z^{p+2n}` for `β(n, p) = 2`;
no ring homomorphism `k(q) → k` sends `q` to `1`.
-/

namespace TauCeti.QuantumTorusChecks

open TauCeti.QuantumTorus LaurentPolynomial

/-- The determinant pairing on `ℤ × ℤ`, the bilinear map of the determinant of the standard
basis. -/
private noncomputable def detPairing : LinearMap.BilinForm ℤ (ℤ × ℤ) :=
  (Module.Basis.finTwoProd ℤ).det.toMultilinearMap.toBilinMap

private theorem detPairing_isAlt : detPairing.IsAlt :=
  AlternatingMap.isAlt_toBilinMap _

private theorem detPairing_apply (a b : ℤ × ℤ) : detPairing a b = a.1 * b.2 - b.1 * a.2 := by
  simp [detPairing, Module.Basis.det_apply, Matrix.det_fin_two, Module.Basis.toMatrix_apply,
    Module.Basis.coe_finTwoProd_repr]

-- `z^{e₁} z^{e₂} = q z^{e₁+e₂}`, `z^{e₂} z^{e₁} = q⁻¹ z^{e₁+e₂}`, and their commutator.
example {R : Type*} [CommRing R] (q : Rˣ) :
    let e₁ : ℤ × ℤ := (1, 0)
    let e₂ : ℤ × ℤ := (0, 1)
    monomial q detPairing e₁ * monomial q detPairing e₂ =
      (q : R) • monomial q detPairing (e₁ + e₂) ∧
    monomial q detPairing e₂ * monomial q detPairing e₁ =
      ((q⁻¹ : Rˣ) : R) • monomial q detPairing (e₁ + e₂) ∧
    monomial q detPairing e₁ * monomial q detPairing e₂ -
      monomial q detPairing e₂ * monomial q detPairing e₁ =
      ((q : R) - ((q⁻¹ : Rˣ) : R)) • monomial q detPairing (e₁ + e₂) := by
  intro e₁ e₂
  have h12 : detPairing e₁ e₂ = 1 := by simp [detPairing_apply, e₁, e₂]
  have h21 : detPairing e₂ e₁ = -1 := by simp [detPairing_apply, e₁, e₂]
  exact ⟨by simp [h12], by simp [h21, add_comm],
    by simpa [h12] using monomial_mul_sub_mul_monomial (u := q) detPairing_isAlt e₁ e₂⟩

-- Evaluation `q ↦ 1` on `k[q, q⁻¹]` lands in the untwisted algebra where commutators vanish.
example {k : Type*} [CommRing k] (a b : ℤ × ℤ) :
    let ev : k[T;T⁻¹] →+* k := (laurentEval (1 : kˣ)).toRingHom
    have hev : ev ((genericUnit k : k[T;T⁻¹]ˣ) : k[T;T⁻¹]) = ((1 : kˣ) : k) := by
      simp [ev, genericUnit_val]
    mapRingHom detPairing ev hev
        (monomial (genericUnit k) detPairing a * monomial (genericUnit k) detPairing b -
          monomial (genericUnit k) detPairing b * monomial (genericUnit k) detPairing a) = 0 := by
  intro ev hev
  rw [monomial_mul_sub_mul_monomial (u := genericUnit k) detPairing_isAlt a b, mapRingHom_smul,
    map_sub]
  have hunit : Units.map (ev : k[T;T⁻¹] →* k) (genericUnit k) = 1 := Units.ext hev
  have hz (n : ℤ) : ev (((genericUnit k ^ n : (k[T;T⁻¹])ˣ) : k[T;T⁻¹])) = 1 := by
    calc
      ev (((genericUnit k ^ n : (k[T;T⁻¹])ˣ) : k[T;T⁻¹])) =
          ((Units.map (ev : k[T;T⁻¹] →* k) (genericUnit k ^ n) : kˣ) : k) := rfl
      _ = 1 := by rw [map_zpow, hunit, one_zpow, Units.val_one]
  rw [hz, hz, sub_self, zero_smul]

/-- In `ℚ(q)`, `q^j - q^{-j}` is a unit for every `j > 0`. -/
public theorem isUnit_ratFunc_q_pow_sub_inv (j : ℕ) (hj : 0 < j) :
    IsUnit (((Units.mk0 RatFunc.X RatFunc.X_ne_zero ^ (j : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
      ((Units.mk0 RatFunc.X RatFunc.X_ne_zero ^ (-(j : ℤ)) : (RatFunc ℚ)ˣ) : RatFunc ℚ)) := by
  simpa only [Units.val_zpow_eq_zpow_val, Units.val_mk0] using
    TauCeti.RatFunc.isUnit_X_zpow_sub_X_zpow_neg (K := ℚ) hj

-- With `β n p = 1` and `G = Ψ_q`, the coefficients `1, 1, 0, 0, …` give `θ(z^p) = z^p + z^{p+n}`.
example (j : ℕ) (hj : 2 ≤ j) :
    let q : (RatFunc ℚ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
    let G := PowerSeries.quantumDilog q isUnit_ratFunc_q_pow_sub_inv
    PowerSeries.coeff 0 (quantumRayMultiplier q 1 G) = 1 ∧
    ((q ^ (-(1 : ℤ)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) *
        PowerSeries.coeff 1 (quantumRayMultiplier q 1 G) = 1 ∧
    PowerSeries.coeff j (quantumRayMultiplier q 1 G) = 0 := by
  intro q G
  have hmul : quantumRayMultiplier q 1 G = 1 + PowerSeries.C (q : RatFunc ℚ) * PowerSeries.X := by
    simpa [Finset.prod_range_one] using
      quantumRayMultiplier_quantumDilog_nat q isUnit_ratFunc_q_pow_sub_inv 1
  exact ⟨by simp [hmul], by simp [hmul],
    by simp [hmul, PowerSeries.coeff_X, show j ≠ 0 by omega, show j ≠ 1 by omega]⟩

-- With `β n (2 • p) = 2`, `θ(z^{2p}) = z^{2p} + (q + q⁻¹) z^{2p+n} + z^{2p+2n}`.
example (j : ℕ) (hj : 3 ≤ j) :
    let q : (RatFunc ℚ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
    let G := PowerSeries.quantumDilog q isUnit_ratFunc_q_pow_sub_inv
    PowerSeries.coeff 0 (quantumRayMultiplier q 2 G) = 1 ∧
    ((q ^ (-(2 : ℤ)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) *
        PowerSeries.coeff 1 (quantumRayMultiplier q 2 G) =
      (q : RatFunc ℚ) + ((q⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) ∧
    ((q ^ (-(4 : ℤ)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) *
        PowerSeries.coeff 2 (quantumRayMultiplier q 2 G) = 1 ∧
    PowerSeries.coeff j (quantumRayMultiplier q 2 G) = 0 := by
  intro q G
  have hmul : quantumRayMultiplier q 2 G =
      (1 + PowerSeries.C (q : RatFunc ℚ) * PowerSeries.X) *
        (1 + PowerSeries.C ((q ^ (3 : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) * PowerSeries.X) := by
    simpa [Finset.prod_range_succ, Finset.prod_range_one] using
      quantumRayMultiplier_quantumDilog_nat q isUnit_ratFunc_q_pow_sub_inv 2
  -- The cross term `(q T) (q³ T) = q⁴ T²`.
  have hcross : PowerSeries.C (q : RatFunc ℚ) * PowerSeries.X *
      (PowerSeries.C ((q ^ (3 : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) * PowerSeries.X) =
      PowerSeries.C ((q ^ (4 : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) * PowerSeries.X ^ 2 := by
    rw [mul_mul_mul_comm, ← map_mul, ← sq, ← Units.val_mul, ← zpow_one_add]
    norm_num
  have hexp : quantumRayMultiplier q 2 G =
      1 + PowerSeries.C ((q : RatFunc ℚ) + ((q ^ (3 : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ)) *
          PowerSeries.X ^ 1 +
        PowerSeries.C ((q ^ (4 : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) * PowerSeries.X ^ 2 := by
    rw [hmul, add_mul, mul_add, mul_add, one_mul, mul_one, hcross, map_add, pow_one]
    ring
  refine ⟨by simp [hexp], ?_, ?_, ?_⟩ <;>
    simp only [hexp, LinearMap.map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul_X_pow]
  · norm_num
    field_simp [q.ne_zero]
    ring
  · norm_num
  · simp only [show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega, ↓reduceIte,
      add_zero]

-- Unlike `k[q, q⁻¹]`, no ring homomorphism `k(q) →+* k` sends `q` to `1`.
example {k : Type*} [Field k] : ¬ ∃ f : RatFunc k →+* k, f RatFunc.X = 1 := by
  rintro ⟨f, hf⟩
  have hu : IsUnit (RatFunc.X - 1 : RatFunc k) :=
    isUnit_iff_ne_zero.mpr (by simpa using TauCeti.RatFunc.X_sub_C_ne_zero (1 : k))
  exact (hu.map f).ne_zero (by rw [map_sub, map_one, hf, sub_self])

end TauCeti.QuantumTorusChecks
