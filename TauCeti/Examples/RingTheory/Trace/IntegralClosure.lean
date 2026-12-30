/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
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
it, by `X_mul_X_mem_integralClosure_span_sq` and `X_mul_X_notMem_span_sq` in the namespace
`TauCeti.IntegralClosureSquares.MvPolynomial`, from
`TauCeti.Examples.RingTheory.Ideal.IntegralClosure`.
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

end Sharpness
