/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Shifted Euler operators on multivariate polynomials

For `α c : R` and a variable `xᵢ`, the shifted Euler operator `c + α xᵢ ∂ᵢ` multiplies the
monomial `xᵃ` by `c + α aᵢ`. These operators commute, so for `c : σ → R` and finitely many
variables their product `∏ᵢ (cᵢ + α xᵢ ∂ᵢ)` is well defined; it multiplies `xᵃ` by
`∏ᵢ (cᵢ + α aᵢ)`.

## Main definitions

* `MvPolynomial.shiftedEuler α c i`: the operator `c + α xᵢ ∂ᵢ`.
* `MvPolynomial.shiftedEulerProd α c`: the product `∏ᵢ (cᵢ + α xᵢ ∂ᵢ)` of commuting operators.

## Main results

* `MvPolynomial.coeff_shiftedEuler`, `MvPolynomial.coeff_shiftedEulerProd`: the action on
  coefficients.
* `MvPolynomial.rename_shiftedEulerProd`: permuting the variables permutes the constants `cᵢ`.
* `MvPolynomial.shiftedEulerProd_isHomogeneous`: the product preserves the degree.
-/

public section

namespace MvPolynomial

open Finset


variable {R σ : Type*} [CommSemiring R]

/-- The shifted Euler operator `c + α xᵢ ∂ᵢ`, which multiplies a monomial `xᵃ` by `c + α aᵢ`. -/
noncomputable def shiftedEuler (α c : R) (i : σ) : Module.End R (MvPolynomial σ R) :=
  c • LinearMap.id + α • (LinearMap.mulLeft R (X i) ∘ₗ (pderiv i).toLinearMap)

/-- The value of the shifted Euler operator. -/
theorem shiftedEuler_apply (α c : R) (i : σ) (f : MvPolynomial σ R) :
    shiftedEuler α c i f = c • f + α • (X i * pderiv i f) := (rfl)

/-- The shifted Euler operator `c + α xᵢ ∂ᵢ` multiplies the coefficient of `xᵃ` by `c + α aᵢ`. -/
@[simp]
theorem coeff_shiftedEuler (α c : R) (i : σ) (f : MvPolynomial σ R) (a : σ →₀ ℕ) :
    (shiftedEuler α c i f).coeff a = (c + α * a i) * f.coeff a := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial d r =>
    rw [shiftedEuler_apply, X_mul_pderiv_monomial, smul_monomial, smul_monomial, smul_monomial,
      ← map_add, coeff_monomial, coeff_monomial]
    split_ifs with h
    · rw [h, smul_eq_mul, smul_eq_mul, nsmul_eq_mul]
      ring
    · rw [mul_zero]
  | add p q hp hq => simp [hp, hq, mul_add]

/-- The shifted Euler operator `c + α xᵢ ∂ᵢ` multiplies the monomial `xᵃ` by `c + α aᵢ`. -/
@[simp]
theorem shiftedEuler_monomial (α c : R) (i : σ) (a : σ →₀ ℕ) (r : R) :
    shiftedEuler α c i (monomial a r) = monomial a ((c + α * a i) * r) := by
  classical
  ext b
  rw [coeff_shiftedEuler, coeff_monomial, coeff_monomial]
  split_ifs with h
  · rw [h]
  · rw [mul_zero]

/-- Shifted Euler operators commute. -/
theorem commute_shiftedEuler (α β c d : R) (i j : σ) :
    Commute (shiftedEuler α c i) (shiftedEuler β d j) :=
  LinearMap.ext fun f ↦ MvPolynomial.ext _ _ fun a ↦ by
    simp only [mul_apply_eq_comp, coeff_shiftedEuler]
    ring

variable [Fintype σ]

/-- The product `∏ᵢ (cᵢ + α xᵢ ∂ᵢ)` of the commuting shifted Euler operators in the variables `xᵢ`,
which multiplies a monomial `xᵃ` by `∏ᵢ (cᵢ + α aᵢ)`. -/
noncomputable def shiftedEulerProd (α : R) (c : σ → R) : Module.End R (MvPolynomial σ R) :=
  univ.noncommProd (fun i ↦ shiftedEuler α (c i) i) fun i _ j _ _ ↦
    commute_shiftedEuler α α (c i) (c j) i j

/-- Unfolding `shiftedEulerProd`. -/
theorem shiftedEulerProd_def (α : R) (c : σ → R) :
    shiftedEulerProd α c = univ.noncommProd (fun i ↦ shiftedEuler α (c i) i) fun i _ j _ _ ↦
      commute_shiftedEuler α α (c i) (c j) i j := (rfl)

/-- The operator `∏ᵢ (cᵢ + α xᵢ ∂ᵢ)` multiplies the coefficient of `xᵃ` by `∏ᵢ (cᵢ + α aᵢ)`. -/
@[simp]
theorem coeff_shiftedEulerProd (α : R) (c : σ → R) (f : MvPolynomial σ R) (a : σ →₀ ℕ) :
    (shiftedEulerProd α c f).coeff a = (∏ i, (c i + α * a i)) * f.coeff a := by
  classical
  rw [shiftedEulerProd_def]
  generalize_proofs comm
  generalize (univ : Finset σ) = s at comm
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [noncommProd_insert_of_notMem _ _ _ _ hi, mul_apply_eq_comp, coeff_shiftedEuler, ih,
      prod_insert hi, mul_assoc]

/-- The operator `∏ᵢ (cᵢ + α xᵢ ∂ᵢ)` multiplies the monomial `xᵃ` by `∏ᵢ (cᵢ + α aᵢ)`. -/
@[simp]
theorem shiftedEulerProd_monomial (α : R) (c : σ → R) (a : σ →₀ ℕ) (r : R) :
    shiftedEulerProd α c (monomial a r) = monomial a ((∏ i, (c i + α * a i)) * r) := by
  classical
  ext b
  rw [coeff_shiftedEulerProd, coeff_monomial, coeff_monomial]
  split_ifs with h
  · rw [h]
  · rw [mul_zero]

/-- Permuting the variables along `w` carries `∏ᵢ (cᵢ + α xᵢ ∂ᵢ)` to the operator with the constants
`c` permuted along `w`. -/
theorem rename_shiftedEulerProd (α : R) (c : σ → R) (w : Equiv.Perm σ) (f : MvPolynomial σ R) :
    rename w (shiftedEulerProd α c f) = shiftedEulerProd α (c ∘ ⇑w⁻¹) (rename w f) := by
  induction f using MvPolynomial.induction_on' with
  | monomial a r =>
    rw [shiftedEulerProd_monomial, rename_monomial, rename_monomial, shiftedEulerProd_monomial,
      ← Equiv.prod_comp w⁻¹]
    simp [Finsupp.mapDomain_equiv_apply, Equiv.Perm.inv_def]
  | add p q hp hq => simp only [map_add, hp, hq]

/-- The operator `∏ᵢ (cᵢ + α xᵢ ∂ᵢ)` commutes with a change of the coefficients. -/
theorem map_shiftedEulerProd {S : Type*} [CommSemiring S] (φ : R →+* S) (α : R) (c : σ → R)
    (f : MvPolynomial σ R) :
    map φ (shiftedEulerProd α c f) = shiftedEulerProd (φ α) (φ ∘ c) (map φ f) := by
  ext a
  simp [coeff_map]

/-- The operator `∏ᵢ (cᵢ + α xᵢ ∂ᵢ)` preserves homogeneity and the degree. -/
theorem shiftedEulerProd_isHomogeneous (α : R) (c : σ → R) {f : MvPolynomial σ R} {n : ℕ}
    (hf : f.IsHomogeneous n) : (shiftedEulerProd α c f).IsHomogeneous n := fun a ha ↦
  hf (right_ne_zero_of_mul (coeff_shiftedEulerProd α c f a ▸ ha))

end MvPolynomial
