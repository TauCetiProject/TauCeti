/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.Algebra.MvPolynomial.PolynomialOperator
import TauCeti.RingTheory.MvPolynomial.PolynomialOperator

/-!
# Shifted Euler operators on multivariate polynomials

For `α c : R` and a variable `xᵢ`, the shifted Euler operator `c + α xᵢ ∂ᵢ` multiplies the
monomial `xᵃ` by `c + α aᵢ`; its derivative part is the operator `TauCeti.polynomialOperator R i i`.
These operators commute, so for `c : σ → R` and a finite set `s` of variables their product
`∏_{i ∈ s} (cᵢ + α xᵢ ∂ᵢ)` is well defined; it multiplies `xᵃ` by `∏_{i ∈ s} (cᵢ + α aᵢ)`.

## Main definitions

* `TauCeti.shiftedEuler α c i`: the operator `c + α xᵢ ∂ᵢ`.
* `TauCeti.shiftedEulerProd s α c`: the product `∏_{i ∈ s} (cᵢ + α xᵢ ∂ᵢ)` of commuting operators.

## Main results

* `TauCeti.coeff_shiftedEuler`, `TauCeti.coeff_shiftedEulerProd`: the action on coefficients.
* `TauCeti.rename_shiftedEulerProd`: permuting the variables permutes the set `s` and the
  constants `cᵢ`.
* `MvPolynomial.IsHomogeneous.shiftedEulerProd`: the product maps homogeneous polynomials of
  degree `n` to homogeneous polynomials of degree `n`.
-/

public section

open MvPolynomial Finset

namespace TauCeti

variable {R σ : Type*} [CommSemiring R]

/-- The shifted Euler operator `c + α xᵢ ∂ᵢ`, which multiplies a monomial `xᵃ` by `c + α aᵢ`. -/
noncomputable def shiftedEuler (α c : R) (i : σ) : Module.End R (MvPolynomial σ R) :=
  c • LinearMap.id + α • (polynomialOperator R i i).toLinearMap

/-- The value of the shifted Euler operator. -/
theorem shiftedEuler_apply (α c : R) (i : σ) (f : MvPolynomial σ R) :
    shiftedEuler α c i f = c • f + α • (X i * pderiv i f) := by
  simp [shiftedEuler, polynomialOperator_apply]

/-- The shifted Euler operator `c + α xᵢ ∂ᵢ` multiplies the monomial `xᵃ` by `c + α aᵢ`. -/
@[simp]
theorem shiftedEuler_monomial (α c : R) (i : σ) (a : σ →₀ ℕ) (r : R) :
    shiftedEuler α c i (monomial a r) = monomial a ((c + α * a i) * r) := by
  simp only [shiftedEuler, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    Derivation.coeFn_coe, polynomialOperator_self_monomial, smul_monomial, ← map_add,
    smul_eq_mul, nsmul_eq_mul]
  congr 1
  ring

/-- The shifted Euler operator `c + α xᵢ ∂ᵢ` multiplies the coefficient of `xᵃ` by `c + α aᵢ`. -/
@[simp]
theorem coeff_shiftedEuler (α c : R) (i : σ) (f : MvPolynomial σ R) (a : σ →₀ ℕ) :
    (shiftedEuler α c i f).coeff a = (c + α * a i) * f.coeff a := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial d r =>
    rw [shiftedEuler_monomial, coeff_monomial, coeff_monomial]
    split_ifs with h
    · rw [h]
    · rw [mul_zero]
  | add p q hp hq => simp [hp, hq, mul_add]

/-- Shifted Euler operators commute. -/
theorem commute_shiftedEuler (α β c d : R) (i j : σ) :
    Commute (shiftedEuler α c i) (shiftedEuler β d j) :=
  LinearMap.ext fun f ↦ MvPolynomial.ext _ _ fun a ↦ by
    simp only [mul_apply_eq_comp, coeff_shiftedEuler]
    ring

/-- The product `∏_{i ∈ s} (cᵢ + α xᵢ ∂ᵢ)` of the commuting shifted Euler operators in the
variables `xᵢ` with `i ∈ s`, which multiplies a monomial `xᵃ` by `∏_{i ∈ s} (cᵢ + α aᵢ)`. -/
noncomputable def shiftedEulerProd (s : Finset σ) (α : R) (c : σ → R) :
    Module.End R (MvPolynomial σ R) :=
  s.noncommProd (fun i ↦ shiftedEuler α (c i) i) fun i _ j _ _ ↦
    commute_shiftedEuler α α (c i) (c j) i j

/-- Unfolding `shiftedEulerProd`. -/
theorem shiftedEulerProd_def (s : Finset σ) (α : R) (c : σ → R) :
    shiftedEulerProd s α c = s.noncommProd (fun i ↦ shiftedEuler α (c i) i) fun i _ j _ _ ↦
      commute_shiftedEuler α α (c i) (c j) i j := (rfl)

/-- The operator `∏_{i ∈ s} (cᵢ + α xᵢ ∂ᵢ)` multiplies the coefficient of `xᵃ` by
`∏_{i ∈ s} (cᵢ + α aᵢ)`. -/
@[simp]
theorem coeff_shiftedEulerProd (s : Finset σ) (α : R) (c : σ → R) (f : MvPolynomial σ R)
    (a : σ →₀ ℕ) :
    (shiftedEulerProd s α c f).coeff a = (∏ i ∈ s, (c i + α * a i)) * f.coeff a := by
  classical
  rw [shiftedEulerProd_def]
  generalize_proofs comm
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [noncommProd_insert_of_notMem _ _ _ _ hi, mul_apply_eq_comp, coeff_shiftedEuler, ih,
      prod_insert hi, mul_assoc]

/-- The operator `∏_{i ∈ s} (cᵢ + α xᵢ ∂ᵢ)` multiplies the monomial `xᵃ` by
`∏_{i ∈ s} (cᵢ + α aᵢ)`. -/
@[simp]
theorem shiftedEulerProd_monomial (s : Finset σ) (α : R) (c : σ → R) (a : σ →₀ ℕ) (r : R) :
    shiftedEulerProd s α c (monomial a r) = monomial a ((∏ i ∈ s, (c i + α * a i)) * r) := by
  classical
  ext b
  rw [coeff_shiftedEulerProd, coeff_monomial, coeff_monomial]
  split_ifs with h
  · rw [h]
  · rw [mul_zero]

/-- Permuting the variables along `w` carries `∏_{i ∈ s} (cᵢ + α xᵢ ∂ᵢ)` to the operator over
`w '' s` with the constants `c` permuted along `w`. -/
@[simp]
theorem rename_shiftedEulerProd (s : Finset σ) (α : R) (c : σ → R) (w : Equiv.Perm σ)
    (f : MvPolynomial σ R) :
    rename w (shiftedEulerProd s α c f) =
      shiftedEulerProd (s.map w.toEmbedding) α (c ∘ ⇑w⁻¹) (rename w f) := by
  induction f using MvPolynomial.induction_on' with
  | monomial a r =>
    rw [shiftedEulerProd_monomial, rename_monomial, rename_monomial, shiftedEulerProd_monomial,
      prod_map]
    simp [Finsupp.mapDomain_equiv_apply, Equiv.Perm.inv_def]
  | add p q hp hq => simp only [map_add, hp, hq]

/-- The operator `∏_{i ∈ s} (cᵢ + α xᵢ ∂ᵢ)` commutes with a change of the coefficients. -/
@[simp]
theorem map_shiftedEulerProd {S : Type*} [CommSemiring S] (φ : R →+* S) (s : Finset σ) (α : R)
    (c : σ → R) (f : MvPolynomial σ R) :
    map φ (shiftedEulerProd s α c f) = shiftedEulerProd s (φ α) (φ ∘ c) (map φ f) := by
  ext a
  simp [coeff_map]

end TauCeti

/-- The operator `∏_{i ∈ s} (cᵢ + α xᵢ ∂ᵢ)` maps homogeneous polynomials of degree `n` to
homogeneous polynomials of degree `n`. -/
theorem MvPolynomial.IsHomogeneous.shiftedEulerProd {R σ : Type*} [CommSemiring R]
    {f : MvPolynomial σ R} {n : ℕ} (hf : f.IsHomogeneous n) (s : Finset σ) (α : R) (c : σ → R) :
    (TauCeti.shiftedEulerProd s α c f).IsHomogeneous n := fun a ha ↦
  hf (right_ne_zero_of_mul (TauCeti.coeff_shiftedEulerProd s α c f a ▸ ha))
