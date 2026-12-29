/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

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
* `TauCeti.shiftedEulerProd α c s`: the product `∏_{i ∈ s} (cᵢ + α xᵢ ∂ᵢ)` of commuting operators.

## Main results

* `TauCeti.coeff_shiftedEuler`, `TauCeti.coeff_shiftedEulerProd`: the action on coefficients.
* `TauCeti.shiftedEulerProd_empty`, `TauCeti.shiftedEulerProd_singleton`,
  `TauCeti.shiftedEulerProd_insert`: the product over the empty set, a singleton and an insertion.
* `TauCeti.rename_shiftedEulerProd`: renaming the variables along an equivalence transports the
  set `s` and the constants `cᵢ`.
* `RingHom.map_shiftedEulerProd`: the product commutes with a change of the coefficients.
* `MvPolynomial.IsHomogeneous.shiftedEulerProd`: the product maps homogeneous polynomials of
  degree `n` to homogeneous polynomials of degree `n`.
* `MvPolynomial.sum_X_mul_pderiv_eq_zero_iff`: over a semiring with torsion-free additive monoid,
  the Euler operator `∑_{i ∈ s} xᵢ ∂ᵢ` annihilates exactly the polynomials not involving the
  variables of `s`.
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
noncomputable def shiftedEulerProd (α : R) (c : σ → R) (s : Finset σ) :
    Module.End R (MvPolynomial σ R) :=
  s.noncommProd (fun i ↦ shiftedEuler α (c i) i) fun i _ j _ _ ↦
    commute_shiftedEuler α α (c i) (c j) i j

/-- Unfolding `shiftedEulerProd`. -/
theorem shiftedEulerProd_def (α : R) (c : σ → R) (s : Finset σ) :
    shiftedEulerProd α c s = s.noncommProd (fun i ↦ shiftedEuler α (c i) i) fun i _ j _ _ ↦
      commute_shiftedEuler α α (c i) (c j) i j := (rfl)

/-- The empty product of shifted Euler operators is the identity. -/
@[simp]
theorem shiftedEulerProd_empty (α : R) (c : σ → R) : shiftedEulerProd α c ∅ = 1 :=
  noncommProd_empty _ _

/-- The product of shifted Euler operators over `{i}` is `cᵢ + α xᵢ ∂ᵢ`. -/
@[simp]
theorem shiftedEulerProd_singleton (α : R) (c : σ → R) (i : σ) :
    shiftedEulerProd α c {i} = shiftedEuler α (c i) i :=
  noncommProd_singleton _ _

/-- Adding a fresh variable `xᵢ` to the product composes it with `cᵢ + α xᵢ ∂ᵢ`. -/
@[simp]
theorem shiftedEulerProd_insert [DecidableEq σ] (α : R) (c : σ → R) {s : Finset σ} {i : σ}
    (hi : i ∉ s) :
    shiftedEulerProd α c (insert i s) = shiftedEuler α (c i) i * shiftedEulerProd α c s :=
  noncommProd_insert_of_notMem _ _ _ _ hi

/-- The operator `∏_{i ∈ s} (cᵢ + α xᵢ ∂ᵢ)` multiplies the coefficient of `xᵃ` by
`∏_{i ∈ s} (cᵢ + α aᵢ)`. -/
@[simp]
theorem coeff_shiftedEulerProd (α : R) (c : σ → R) (s : Finset σ) (f : MvPolynomial σ R)
    (a : σ →₀ ℕ) :
    (shiftedEulerProd α c s f).coeff a = (∏ i ∈ s, (c i + α * a i)) * f.coeff a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [shiftedEulerProd_insert α c hi, mul_apply_eq_comp, coeff_shiftedEuler, ih,
      prod_insert hi, mul_assoc]

/-- The operator `∏_{i ∈ s} (cᵢ + α xᵢ ∂ᵢ)` multiplies the monomial `xᵃ` by
`∏_{i ∈ s} (cᵢ + α aᵢ)`. -/
@[simp]
theorem shiftedEulerProd_monomial (α : R) (c : σ → R) (s : Finset σ) (a : σ →₀ ℕ) (r : R) :
    shiftedEulerProd α c s (monomial a r) = monomial a ((∏ i ∈ s, (c i + α * a i)) * r) := by
  classical
  ext b
  rw [coeff_shiftedEulerProd, coeff_monomial, coeff_monomial]
  split_ifs with h
  · rw [h]
  · rw [mul_zero]

/-- Renaming the variables along `w : σ ≃ τ` carries `∏_{i ∈ s} (cᵢ + α xᵢ ∂ᵢ)` to the operator
over `w '' s` with the constants `c` transported along `w`. -/
@[simp]
theorem rename_shiftedEulerProd {τ : Type*} (α : R) (c : σ → R) (s : Finset σ) (w : σ ≃ τ)
    (f : MvPolynomial σ R) :
    rename w (shiftedEulerProd α c s f) =
      shiftedEulerProd α (c ∘ w.symm) (s.map w.toEmbedding) (rename w f) := by
  induction f using MvPolynomial.induction_on' with
  | monomial a r =>
    rw [shiftedEulerProd_monomial, rename_monomial, rename_monomial, shiftedEulerProd_monomial,
      prod_map]
    simp [Finsupp.mapDomain_equiv_apply]
  | add p q hp hq => simp only [map_add, hp, hq]

end TauCeti

/-- The operator `∏_{i ∈ s} (cᵢ + α xᵢ ∂ᵢ)` commutes with a change of the coefficients. -/
@[simp]
theorem RingHom.map_shiftedEulerProd {R S σ : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (α : R) (c : σ → R) (s : Finset σ) (f : MvPolynomial σ R) :
    map φ (TauCeti.shiftedEulerProd α c s f) =
      TauCeti.shiftedEulerProd (φ α) (φ ∘ c) s (map φ f) := by
  ext a
  simp [coeff_map]

/-- The operator `∏_{i ∈ s} (cᵢ + α xᵢ ∂ᵢ)` maps homogeneous polynomials of degree `n` to
homogeneous polynomials of degree `n`. -/
theorem MvPolynomial.IsHomogeneous.shiftedEulerProd {R σ : Type*} [CommSemiring R]
    {f : MvPolynomial σ R} {n : ℕ} (hf : f.IsHomogeneous n) (α : R) (c : σ → R) (s : Finset σ) :
    (TauCeti.shiftedEulerProd α c s f).IsHomogeneous n := fun a ha ↦
  hf (right_ne_zero_of_mul (TauCeti.coeff_shiftedEulerProd α c s f a ▸ ha))

/-- Over a semiring with torsion-free additive monoid (`HasUniqueDiv`), the Euler operator
`∑_{i ∈ s} xᵢ ∂ᵢ` of a finite set `s` of variables annihilates exactly the polynomials that do
not involve the variables of `s`: it multiplies the coefficient of `xᵃ` by `∑_{i ∈ s} aᵢ`. -/
theorem MvPolynomial.sum_X_mul_pderiv_eq_zero_iff {R σ : Type*} [CommSemiring R] [HasUniqueDiv R]
    {s : Finset σ} {p : MvPolynomial σ R} :
    ∑ i ∈ s, X i * pderiv i p = 0 ↔ ∀ i ∈ s, pderiv i p = 0 := by
  refine ⟨fun h i hi ↦ pderiv_eq_zero_of_notMem_vars fun hmem ↦ ?_,
    fun h ↦ Finset.sum_eq_zero fun i hi ↦ by rw [h i hi, mul_zero]⟩
  obtain ⟨m, hm, hmi⟩ := (mem_vars_iff_mem_support i).mp hmem
  have hcoeff (j : σ) : (X j * pderiv j p).coeff m = m j • p.coeff m := by
    simpa [TauCeti.shiftedEuler_apply] using TauCeti.coeff_shiftedEuler 1 0 j p m
  have hsum : (∑ j ∈ s, m j) • p.coeff m = 0 := by
    simpa [coeff_sum, hcoeff, Finset.sum_smul] using
      congrArg (fun q : MvPolynomial σ R ↦ q.coeff m) h
  have hzero : ∑ j ∈ s, m j = 0 := by
    by_contra hne
    exact mem_support_iff.mp hm ((nsmul_eq_zero_iff_right hne).mp hsum)
  exact Finsupp.mem_support_iff.mp hmi (Finset.sum_eq_zero_iff.mp hzero i hi)
