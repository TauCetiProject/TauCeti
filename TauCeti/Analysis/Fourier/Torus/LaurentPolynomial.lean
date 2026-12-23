/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Algebra.MonoidAlgebra.CharEval.TorusCharacter
public import TauCeti.Analysis.Fourier.Torus.FiniteCharacter
public import TauCeti.Topology.Circle.AddCircle
import Mathlib.Analysis.Fourier.AddCircleMulti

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
* `TauCeti.torusEval_unitAddTorusEquivPiCircle`: at the point of `(S¹)^ι` given by `t ∈ (ℝ/ℤ)^ι`,
  `TauCeti.torusEval` is the Fourier series `Module.Basis.torusEval` at `t`.
* `TauCeti.eq_of_torusEval_eq`: a Laurent polynomial is determined by its values on the torus.
* `TauCeti.denseRange_torusEval`: Laurent polynomials are uniformly dense in `C((S¹)^ι, ℂ)`.
* `Equiv.Perm.forall_torusEval_comp_eq_mul_iff`: symmetry of the values is symmetry of the
  coefficients.

Both the first and the second result come from the Fourier series of Laurent polynomials on
`(ℝ/ℤ)^ι` (`Module.Basis.torusEval`), along the isomorphism
`TauCeti.unitAddTorusEquivPiCircle` of `(ℝ/ℤ)^ι` with `(S¹)^ι`.

## Provenance

Adapted from `New.Orbital.torusEval`, `New.Orbital.eq_of_torusEval_eq`,
`New.Orbital.denseRange_torusEval` and `New.Orbital.torusEval_comp_eq_mul_iff` in
`src/Lib/DiscreteSeries/Character/WeylCharacterFormula.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC; descended from https://github.com/lsernau/grh-lean). There the first
result uses the orthogonality of the characters in `L²`; here it is the injectivity of the Fourier
series, `Module.Basis.torusEval_injective`.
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

/-- The variable `x_a` takes the value `x a` at the point `x`. The priority is high so that `simp`
uses this lemma rather than `TauCeti.torusEval_single`. -/
@[simp high]
theorem torusEval_single_single [DecidableEq ι] (x : ι → Circle) (a : ι) :
    torusEval x (.single (Pi.single a 1) 1) = x a := by
  rw [torusEval, ← Pi.basisFun_apply ℤ ι a, Module.Basis.addMonoidAlgebraLift_single_basis,
    Circle.toUnits_apply, Units.val_mk0]

/-- The value of a Laurent polynomial `P` at `x` is `∑ γ, P_γ ∏ a, x_a ^ γ_a`. -/
theorem torusEval_apply (x : ι → Circle) (P : AddMonoidAlgebra ℂ (ι → ℤ)) :
    torusEval x P = P.coeff.sum fun γ c ↦ c * ∏ a, (x a : ℂ) ^ γ a := by
  simp only [torusEval, Module.Basis.addMonoidAlgebraLift_basisFun_apply, torusCharacter_def,
    Units.coe_prod, Units.val_zpow_eq_zpow_val, Circle.toUnits_apply, Units.val_mk0]

/-- At the point of `(S¹)^ι` given by `t ∈ (ℝ/ℤ)^ι` through `TauCeti.unitAddTorusEquivPiCircle`,
a Laurent polynomial takes the value at `t` of its Fourier series `Module.Basis.torusEval`. -/
theorem torusEval_unitAddTorusEquivPiCircle (P : AddMonoidAlgebra ℂ (ι → ℤ))
    (t : UnitAddTorus ι) :
    torusEval (unitAddTorusEquivPiCircle t).toMul P = (Pi.basisFun ℤ ι).torusEval P t := by
  simp [torusEval_apply, Module.Basis.torusEval_apply, Finsupp.sum, UnitAddTorus.mFourier,
    AddCircle.toCircle_zsmul]

end TauCeti

namespace AddMonoidAlgebra

open TauCeti

variable {ι : Type*} [Fintype ι]

/-- A Laurent polynomial is a continuous function on the torus. -/
@[fun_prop]
theorem continuous_torusEval (P : AddMonoidAlgebra ℂ (ι → ℤ)) :
    Continuous fun x : ι → Circle ↦ torusEval x P := by
  simp only [torusEval_apply, Finsupp.sum, ← Circle.coe_zpow]
  fun_prop

end AddMonoidAlgebra

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- **A Laurent polynomial is determined by its values on the compact torus.** -/
theorem eq_of_torusEval_eq {P Q : AddMonoidAlgebra ℂ (ι → ℤ)}
    (h : ∀ x : ι → Circle, torusEval x P = torusEval x Q) : P = Q :=
  -- Its values are those of its Fourier series, which determines it.
  Module.Basis.torusEval_injective (Pi.basisFun ℤ ι) (algebraMap ℂ ℂ).injective <|
    ContinuousMap.ext fun t ↦ by
      rw [← torusEval_unitAddTorusEquivPiCircle, ← torusEval_unitAddTorusEquivPiCircle, h]

/-- **Weierstrass approximation on the torus**: the Laurent polynomials are uniformly dense in the
continuous functions on the compact torus. -/
theorem denseRange_torusEval :
    DenseRange fun P : AddMonoidAlgebra ℂ (ι → ℤ) ↦
      (⟨fun x ↦ torusEval x P, P.continuous_torusEval⟩ : C(ι → Circle, ℂ)) := by
  -- Transport the density of the span of the Fourier monomials along `(ℝ/ℤ)^ι ≃ (S¹)^ι`.
  let e : UnitAddTorus ι ≃ₜ (ι → Circle) :=
    unitAddTorusEquivPiCircle.toHomeomorph.trans
      ⟨Additive.toMul, continuous_toMul, continuous_ofMul⟩
  have he (t : UnitAddTorus ι) : e t = (unitAddTorusEquivPiCircle t).toMul := rfl
  let Φ : C(UnitAddTorus ι, ℂ) ≃ₜ C(ι → Circle, ℂ) := e.arrowCongr (.refl ℂ)
  refine (Φ.isDenseEmbedding.dense_image.2
    fun _ ↦ UnitAddTorus.span_mFourier_closure_eq_top.ge ⟨⟩).mono ?_
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hf
  refine ⟨⟨c⟩, ContinuousMap.ext fun x ↦ ?_⟩
  obtain ⟨t, rfl⟩ := e.surjective x
  have h_apply (g : C(UnitAddTorus ι, ℂ)) : Φ g (e t) = g t := by
    simp [Φ, Homeomorph.arrowCongr]
  have h_repr (γ : ι → ℤ) : ⇑((Pi.basisFun ℤ ι).repr γ) = γ :=
    funext fun a ↦ by simp
  rw [h_apply, he]
  simp [torusEval_unitAddTorusEquivPiCircle, Module.Basis.torusEval_apply, Finsupp.sum, h_repr]

end TauCeti

namespace Equiv.Perm

open TauCeti

variable {ι : Type*} [Fintype ι]

/-- Permuting the coordinates of the point by `w` permutes the exponents of the Laurent polynomial
by `w`. -/
theorem torusEval_comp_perm (w : Equiv.Perm ι) (x : ι → Circle) (P : AddMonoidAlgebra ℂ (ι → ℤ)) :
    torusEval (x ∘ w) P =
      torusEval x (AddMonoidAlgebra.mapDomainLinearEquiv ℂ ℂ (w.arrowCongr (.refl ℤ)) P) := by
  have h_monomial (γ : ι → ℤ) :
      ∏ a, (x (w a) : ℂ) ^ γ a = ∏ a, (x a : ℂ) ^ γ (w.symm a) :=
    Fintype.prod_equiv w _ _ (by simp)
  simp [torusEval_apply, AddMonoidAlgebra.coeff_mapDomainLinearEquiv, h_monomial]

/-- Permuting the variables by `w` multiplies the values of `P` on the torus by `c` if and only if
permuting the exponents by `w` multiplies the coefficients of `P` by `c`. For `c = 1` this
characterizes the symmetric Laurent polynomials, and for `c = sgn w` the antisymmetric ones. -/
theorem forall_torusEval_comp_eq_mul_iff (w : Equiv.Perm ι) (P : AddMonoidAlgebra ℂ (ι → ℤ))
    (c : ℂ) :
    (∀ x : ι → Circle, torusEval (x ∘ w) P = c * torusEval x P) ↔
      ∀ γ : ι → ℤ, P.coeff (γ ∘ w) = c * P.coeff γ := by
  let P' := AddMonoidAlgebra.mapDomainLinearEquiv ℂ ℂ (w.arrowCongr (.refl ℤ)) P
  -- The coefficient of `P'` at `γ` is that of `P` at `(w.arrowCongr 1).symm γ = γ ∘ w`.
  have h_coeff (γ : ι → ℤ) : P'.coeff γ = P.coeff (γ ∘ w) := by
    simp only [P', AddMonoidAlgebra.coeff_mapDomainLinearEquiv, Finsupp.equivMapDomain_apply,
      Equiv.arrowCongr_symm]
    -- `w.symm.arrowCongr 1` precomposes with `w.symm.symm = w`.
    have h_arrow : w.symm.arrowCongr (Equiv.refl ℤ).symm γ = γ ∘ w :=
      funext fun a ↦ by simp only [Equiv.arrowCongr_apply, Equiv.symm_symm, Equiv.refl_apply,
        Equiv.refl_symm, Function.comp_apply]
    rw [h_arrow]
  calc (∀ x : ι → Circle, torusEval (x ∘ w) P = c * torusEval x P)
    _ ↔ ∀ x : ι → Circle, torusEval x P' = torusEval x (c • P) := by
      simp [w.torusEval_comp_perm, P']
    _ ↔ P' = c • P := ⟨eq_of_torusEval_eq, fun h _ ↦ by rw [h]⟩
    _ ↔ ∀ γ : ι → ℤ, P.coeff (γ ∘ w) = c * P.coeff γ := by
      simp [← AddMonoidAlgebra.coeff_inj, Finsupp.ext_iff, h_coeff]

end Equiv.Perm
