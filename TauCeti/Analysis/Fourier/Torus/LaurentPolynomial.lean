/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Algebra.MonoidAlgebra.CharEval.TorusCharacter
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Laurent polynomials on the compact torus

A Laurent polynomial `P ∈ ℂ[ℤ^ι]` in finitely many variables is a function on the compact torus
`(S¹)^ι`: its value at `x` is `∑ γ, P_γ ∏ a, x_a ^ γ_a`. This file defines the evaluation
`TauCeti.torusEval x`, a homomorphism of algebras, and proves that

* a Laurent polynomial is determined by its values on the torus;
* the Laurent polynomials are uniformly dense in the continuous functions on the torus;
* permuting the variables of `P` permutes its exponents, so that `P` is symmetric or antisymmetric
  as a function if and only if its coefficients are.

## Main definitions and results

* `TauCeti.torusEval`: evaluation of a Laurent polynomial at a point of the compact torus.
* `TauCeti.eq_of_torusEval_eq`: a Laurent polynomial is determined by its values on the torus.
* `TauCeti.denseRange_torusEval`: Laurent polynomials are uniformly dense in `C((S¹)^ι, ℂ)`.
* `TauCeti.forall_torusEval_comp_eq_mul_iff`: symmetry of the values is symmetry of the
  coefficients.

## Provenance

Adapted from `New.Orbital.torusEval`, `New.Orbital.eq_of_torusEval_eq`,
`New.Orbital.denseRange_torusEval` and `New.Orbital.torusEval_comp_eq_mul_iff` in
`src/Lib/DiscreteSeries/Character/WeylCharacterFormula.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC; descended from https://github.com/lsernau/grh-lean). There the first
result uses the orthogonality of the characters in `L²`; here it is the linear independence of
characters.
-/

public section

open Finset

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- Evaluation of a Laurent polynomial, an element of `ℂ[ℤ^ι]`, at the point `x` of the compact
torus `(S¹)^ι`: the homomorphism of algebras that sends the monomial of exponent `γ` to
`∏ a, x_a ^ γ_a`. -/
noncomputable def torusEval (x : ι → Circle) : AddMonoidAlgebra ℂ (ι → ℤ) →ₐ[ℂ] ℂ :=
  (Pi.basisFun ℤ ι).addMonoidAlgebraLift fun a ↦ Circle.toUnits (x a)

@[simp]
theorem torusEval_single (x : ι → Circle) (γ : ι → ℤ) (c : ℂ) :
    torusEval x (.single γ c) = c * ∏ a, (x a : ℂ) ^ γ a := by
  rw [← mul_one c, ← smul_eq_mul, ← AddMonoidAlgebra.smul_single, map_smul, torusEval,
    Module.Basis.addMonoidAlgebraLift_basisFun_single, torusCharacter_def]
  simp

/-- The variable `x_a` takes the value `x a` at the point `x`. -/
theorem torusEval_single_single [DecidableEq ι] (x : ι → Circle) (a : ι) :
    torusEval x (.single (Pi.single a 1) 1) = x a := by
  rw [torusEval_single, one_mul, prod_eq_single a (fun b _ hb ↦ by simp [hb]) (by simp)]
  simp

/-- The value of a Laurent polynomial `P` at `x` is `∑ γ, P_γ ∏ a, x_a ^ γ_a`. -/
theorem torusEval_apply (x : ι → Circle) (P : AddMonoidAlgebra ℂ (ι → ℤ)) :
    torusEval x P = P.coeff.sum fun γ c ↦ c * ∏ a, (x a : ℂ) ^ γ a := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single P]
  simp only [Finsupp.sum, map_sum, torusEval_single]

/-- A Laurent polynomial is a continuous function on the torus. -/
@[fun_prop]
theorem continuous_torusEval (P : AddMonoidAlgebra ℂ (ι → ℤ)) :
    Continuous fun x : ι → Circle ↦ torusEval x P := by
  simp only [torusEval_apply, Finsupp.sum, ← Circle.coe_zpow]
  fun_prop

/-- The monomial of exponent `γ` as a character of the torus. -/
private noncomputable def monomialHom (γ : ι → ℤ) : (ι → Circle) →* ℂ where
  toFun x := ∏ a, (x a : ℂ) ^ γ a
  map_one' := by simp
  map_mul' x y := by simp [mul_zpow, prod_mul_distrib]

private theorem monomialHom_injective : Function.Injective (monomialHom (ι := ι)) := by
  classical
  intro γ γ' h
  ext a
  -- Compare the values at the point with the entry `exp i`, not a root of unity, at `a`.
  have h1 := DFunLike.congr_fun h (Pi.mulSingle a (Circle.exp 1))
  have hval (δ : ι → ℤ) : monomialHom δ (Pi.mulSingle a (Circle.exp 1)) =
      ((Circle.exp (δ a) : Circle) : ℂ) := by
    change ∏ b, ((Pi.mulSingle a (Circle.exp 1) : ι → Circle) b : ℂ) ^ δ b = _
    rw [prod_eq_single a (fun b _ hb ↦ by simp [hb]) (by simp), Pi.mulSingle_eq_same,
      ← Circle.coe_zpow, ← Circle.exp_zsmul]
    simp
  rw [hval, hval, Circle.coe_inj, Circle.exp_eq_exp] at h1
  obtain ⟨m, hm⟩ := h1
  by_contra hne
  have hm0 : (m : ℝ) ≠ 0 := by
    rintro h0
    rw [h0, zero_mul, add_zero] at hm
    exact hne (by exact_mod_cast hm)
  refine irrational_pi.ne_rat (((γ a - γ' a : ℤ) : ℚ) / ((m * 2 : ℤ) : ℚ)) ?_
  push_cast
  field_simp
  linarith

/-- **A Laurent polynomial is determined by its values on the compact torus.** -/
theorem eq_of_torusEval_eq {P Q : AddMonoidAlgebra ℂ (ι → ℤ)}
    (h : ∀ x : ι → Circle, torusEval x P = torusEval x Q) : P = Q := by
  -- The monomials are distinct characters of the torus, hence linearly independent.
  have h_indep := (linearIndependent_monoidHom (ι → Circle) ℂ).comp _ monomialHom_injective
  refine AddMonoidAlgebra.coeff_injective (h_indep (funext fun x ↦ ?_))
  have hval (R : AddMonoidAlgebra ℂ (ι → ℤ)) :
      Finsupp.linearCombination ℂ
        ((fun f : (ι → Circle) →* ℂ ↦ (f : (ι → Circle) → ℂ)) ∘ monomialHom) R.coeff x =
        torusEval x R := by
    simp [torusEval_apply, Finsupp.linearCombination_apply, Finsupp.sum, monomialHom]
  rw [hval, hval, h]

/-- **Weierstrass approximation on the torus**: the Laurent polynomials are uniformly dense in the
continuous functions on the compact torus. -/
theorem denseRange_torusEval :
    DenseRange fun P : AddMonoidAlgebra ℂ (ι → ℤ) ↦
      (⟨fun x ↦ torusEval x P, continuous_torusEval P⟩ : C(ι → Circle, ℂ)) := by
  -- Transport the density of the span of the Fourier monomials along `(ℝ/ℤ)^ι ≃ (S¹)^ι`.
  let φ : UnitAddTorus ι ≃ₜ (ι → Circle) :=
    .piCongrRight fun _ ↦ AddCircle.homeomorphCircle one_ne_zero
  let Φ : C(UnitAddTorus ι, ℂ) ≃ₜ C(ι → Circle, ℂ) := φ.arrowCongr (.refl ℂ)
  refine (Φ.isDenseEmbedding.dense_image.2
    fun _ ↦ UnitAddTorus.span_mFourier_closure_eq_top.ge ⟨⟩).mono ?_
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hf
  refine ⟨⟨c⟩, ContinuousMap.ext fun x ↦ ?_⟩
  obtain ⟨t, rfl⟩ := φ.surjective x
  have h_apply (g : C(UnitAddTorus ι, ℂ)) : Φ g (φ t) = g t := by simp [Φ, Homeomorph.arrowCongr]
  rw [h_apply]
  simp [φ, AddCircle.homeomorphCircle_apply, torusEval_apply, Finsupp.sum, UnitAddTorus.mFourier,
    AddCircle.toCircle_zsmul]

/-- Permuting the coordinates of the point permutes the exponents of the Laurent polynomial. -/
theorem torusEval_comp_perm (w : Equiv.Perm ι) (x : ι → Circle) (P : AddMonoidAlgebra ℂ (ι → ℤ)) :
    torusEval (x ∘ w) P = torusEval x ⟨P.coeff.equivMapDomain (w.arrowCongr (.refl ℤ))⟩ := by
  have h_monomial (γ : ι → ℤ) :
      ∏ a, (x (w a) : ℂ) ^ γ a = ∏ a, (x a : ℂ) ^ γ (w.symm a) :=
    Fintype.prod_equiv w _ _ (by simp)
  simp [torusEval_apply, h_monomial]

/-- Permuting the variables by `w` multiplies the values of `P` on the torus by `c` if and only if
permuting the exponents by `w` multiplies the coefficients of `P` by `c`. For `c = 1` this
characterizes the symmetric Laurent polynomials, and for `c = sgn w` the antisymmetric ones. -/
theorem forall_torusEval_comp_eq_mul_iff (w : Equiv.Perm ι) (P : AddMonoidAlgebra ℂ (ι → ℤ))
    (c : ℂ) :
    (∀ x : ι → Circle, torusEval (x ∘ w) P = c * torusEval x P) ↔
      ∀ γ : ι → ℤ, P.coeff (γ ∘ w) = c * P.coeff γ := by
  let P' : AddMonoidAlgebra ℂ (ι → ℤ) := ⟨P.coeff.equivMapDomain (w.arrowCongr (.refl ℤ))⟩
  have h_coeff (γ : ι → ℤ) : P'.coeff γ = P.coeff (γ ∘ w) := rfl
  calc (∀ x : ι → Circle, torusEval (x ∘ w) P = c * torusEval x P)
    _ ↔ ∀ x : ι → Circle, torusEval x P' = torusEval x (c • P) := by simp [torusEval_comp_perm, P']
    _ ↔ P' = c • P := ⟨eq_of_torusEval_eq, fun h _ ↦ by rw [h]⟩
    _ ↔ ∀ γ : ι → ℤ, P.coeff (γ ∘ w) = c * P.coeff γ := by
      simp [← AddMonoidAlgebra.coeff_inj, Finsupp.ext_iff, h_coeff]

end TauCeti
