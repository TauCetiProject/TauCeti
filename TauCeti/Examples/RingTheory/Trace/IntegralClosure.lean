/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Smooth.Flat
import TauCeti.RingTheory.Trace.IntegralClosure

/-!
# Traces of integral closures and radicals: the étale case and sharpness

For a finite algebra `S` over an integrally closed domain `R`, étale after inverting `f ≠ 0`, the
trace of `S[f⁻¹]` over `R[f⁻¹]` maps `S` into `R`, the integral closure of `I S` into `I` for `I`
integrally closed, and the radical of `I S` into `I` for `I` radical.

The hypotheses on `R` and `I` cannot be dropped: already for the trivial algebra, whose trace is the
identity, the three conclusions say that `R` is integrally closed, that `I` is integrally closed and
that `I` is radical. For example `x y` is integral over `(x², y²)` in `ℤ[x, y]` but does not lie in
it.
-/

open Algebra

section Etale

variable {R S : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [CommRing S] [Algebra R S]
  [Module.Finite R S] {f : R} (hf : f ≠ 0) (A B : Type*) [CommRing A] [CommRing B] [Algebra R A]
  [IsLocalization.Away f A] [Algebra S B] [IsLocalization.Away (algebraMap R S f) B]
  [Algebra A B] [Algebra R B] [IsScalarTower R A B] [IsScalarTower R S B] [Module.Finite A B]
  [Module.Projective A B]

-- `[Module.Projective A B]` above holds when `S[f⁻¹]` is finite étale over `R[f⁻¹]`.
example {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [Module.Finite A B] [Etale A B] :
    Module.Projective A B :=
  have : Module.FinitePresentation A B := .of_finite_of_finitePresentation A B
  Module.Flat.projective_of_finitePresentation

include hf

-- The trace of `S[f⁻¹]` over `R[f⁻¹]` maps `S` into `R`.
example (x : S) : ∃ r : R, algebraMap R A r = projectiveTrace A B (algebraMap S B x) :=
  exists_algebraMap_eq_projectiveTrace (powers_le_nonZeroDivisors_of_noZeroDivisors hf)
    ((Algebra.IsIntegral.isIntegral x).map (IsScalarTower.toAlgHom R S B))

-- It maps the integral closure of `I S` into `I` if `I` is integrally closed.
example {I : Ideal R} (hI : I.integralClosure = I) {x : S}
    (hx : x ∈ (I.map (algebraMap R S)).integralClosure) :
    ∃ r ∈ I, algebraMap R A r = projectiveTrace A B (algebraMap S B x) := by
  simpa only [hI, IsScalarTower.coe_toAlgHom'] using
    exists_mem_integralClosure_algebraMap_eq_projectiveTrace
      (powers_le_nonZeroDivisors_of_noZeroDivisors hf) (A := A) (IsScalarTower.toAlgHom R S B) hx

-- It maps the radical of `I S` into `I` if `I` is radical, also when `S` ramifies along `I`.
example {I : Ideal R} (hI : I.IsRadical) {x : S} (hx : x ∈ (I.map (algebraMap R S)).radical) :
    ∃ r ∈ I, algebraMap R A r = projectiveTrace A B (algebraMap S B x) := by
  simpa only [hI.radical, IsScalarTower.coe_toAlgHom'] using
    exists_mem_radical_algebraMap_eq_projectiveTrace
      (powers_le_nonZeroDivisors_of_noZeroDivisors hf) (A := A) (IsScalarTower.toAlgHom R S B) hx

end Etale

section Sharpness

variable {R : Type*} [CommRing R]

-- If the trace of the trivial algebra `K` maps the normalization of `R` into `R`, then `R` is
-- integrally closed.
example [IsDomain R] (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (h : ∀ x : integralClosure R K, ∃ r : R, algebraMap R K r = trace K K (x : K)) :
    IsIntegrallyClosed R :=
  (isIntegrallyClosed_iff K).mpr fun {x} hx ↦ by simpa using h ⟨x, hx⟩

-- If the trace of the trivial algebra `R` maps the integral closure of `I` into `I`, then `I` is
-- integrally closed.
example {I : Ideal R} (h : ∀ x ∈ I.integralClosure, trace R R x ∈ I) : I.integralClosure = I :=
  le_antisymm (fun x hx ↦ by simpa using h x hx) I.le_integralClosure

-- If the trace of the trivial algebra `R` maps the radical of `I` into `I`, then `I` is radical.
example {I : Ideal R} (h : ∀ x ∈ I.radical, trace R R x ∈ I) : I.IsRadical :=
  fun x hx ↦ by simpa using h x hx

open MvPolynomial in
-- `x y` is integral over `(x², y²)`, by the equation `T² - x² y² = 0`.
example : (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) ∈
    (Ideal.span {X 0 ^ 2, X 1 ^ 2} : Ideal (MvPolynomial (Fin 2) ℤ)).integralClosure := by
  refine Ideal.mem_integralClosure_iff.mpr (Ideal.isIntegralElem_iff.mpr
    ⟨.X ^ 2 - .C (X 0 ^ 2 * X 1 ^ 2), Polynomial.monic_X_pow_sub_C _ two_ne_zero, fun i ↦ ?_,
      by simp [mul_pow]⟩)
  rw [Polynomial.natDegree_X_pow_sub_C]
  match i with
  | 0 =>
    have h (j : Fin 2) : (X j ^ 2 : MvPolynomial (Fin 2) ℤ) ∈
        Ideal.span {X 0 ^ 2, X 1 ^ 2} := Ideal.subset_span (by fin_cases j <;> simp)
    simpa [pow_two (Ideal.span _), -map_mul, -map_pow] using neg_mem (Ideal.mul_mem_mul (h 0) (h 1))
  | 1 => simp [Polynomial.coeff_X_pow, -map_mul, -map_pow]
  | i + 2 => simp

open MvPolynomial in
-- `x y` does not lie in `(x², y²)`, so this ideal is not integrally closed.
example : (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) ∉
    (Ideal.span {X 0 ^ 2, X 1 ^ 2} : Ideal (MvPolynomial (Fin 2) ℤ)) := by
  have h : ({X 0 ^ 2, X 1 ^ 2} : Set (MvPolynomial (Fin 2) ℤ)) =
      (fun s ↦ monomial s 1) '' {Finsupp.single 0 2, Finsupp.single 1 2} := by
    simp [X_pow_eq_monomial]
  have hxy : (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) =
      monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
    simp [X]
  rw [h, hxy, mem_ideal_span_monomial_image]
  intro H
  obtain ⟨s, hs, hle⟩ := H (Finsupp.single 0 1 + Finsupp.single 1 1) (by simp [support_monomial])
  rcases hs with rfl | rfl
  · simpa using hle 0
  · simpa using hle 1

end Sharpness
