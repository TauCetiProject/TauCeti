/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import TauCeti.LinearAlgebra.LinearMap.ScalarTower
public import TauCeti.LinearAlgebra.Pi.FunLeftAlgebraMap

/-!
# Functions modulo constants

The quotient of a function module by the constant functions preserves coordinate differences. It is
functorial: a map `φ : τ → σ` and an `R`-algebra `S` induce the map
`TauCeti.QuotientByConstants.map S φ` from functions on `σ` with values in `R` to functions on `τ`
with values in `S`, modulo constants.
-/

public section

open Submodule

namespace TauCeti

/-- The module of functions on `ι` modulo the constant functions. -/
abbrev QuotientByConstants (R ι : Type*) [Ring R] :=
  (ι → R) ⧸ R ∙ (1 : ι → R)

/-- Two representatives of the same class modulo constants have the same coordinate
differences. -/
theorem sub_eq_sub_of_quotientByConstants_mk_eq {R ι : Type*} [Ring R] {v w : ι → R}
    (h : (Submodule.Quotient.mk v : QuotientByConstants R ι) = Submodule.Quotient.mk w)
    (i j : ι) : v i - v j = w i - w j := by
  obtain ⟨a, ha⟩ := mem_span_singleton.mp ((Submodule.Quotient.eq _).mp h)
  have hi := congrFun ha i
  have hj := congrFun ha j
  simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Pi.sub_apply] at hi hj
  exact sub_eq_sub_iff_sub_eq_sub.mp (hi.symm.trans hj)

namespace QuotientByConstants

variable {R : Type*} [CommRing R] (S : Type*) [Ring S] [Algebra R S] {σ τ υ : Type*}

/-- The map of functions modulo constants induced by precomposition with `φ : τ → σ`, with
coefficients extended from `R` to the `R`-algebra `S`. -/
protected def map (φ : τ → σ) : QuotientByConstants R σ →ₗ[R] QuotientByConstants S τ :=
  (LinearMap.funLeftAlgebraMap S φ).mapQOfTower fun v hv ↦ by
    obtain ⟨a, rfl⟩ := mem_span_singleton.mp hv
    rw [map_smul, LinearMap.funLeftAlgebraMap_one]
    exact smul_of_tower_mem _ a (mem_span_singleton_self _)

/-- The induced map sends the class of `v` to the class of `v ∘ φ`. -/
@[simp]
theorem map_mk (φ : τ → σ) (v : σ → R) :
    QuotientByConstants.map (R := R) S φ (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (LinearMap.funLeftAlgebraMap S φ v) := by
  simp [QuotientByConstants.map]

/-- The identity of the index type and of the coefficients induces the identity. -/
@[simp]
theorem map_id : QuotientByConstants.map R (id : σ → σ) =
    (LinearMap.id : QuotientByConstants R σ →ₗ[R] QuotientByConstants R σ) := by
  refine LinearMap.ext fun q ↦ ?_
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  simp

/-- The induced maps compose, contravariantly in the index types and covariantly along a tower
`R → S → T` of coefficient rings. -/
theorem map_comp {S : Type*} [CommRing S] [Algebra R S] (T : Type*) [Ring T] [Algebra R T]
    [Algebra S T] [IsScalarTower R S T] (φ : τ → σ) (ψ : υ → τ) :
    (QuotientByConstants.map T ψ).restrictScalars R ∘ₗ QuotientByConstants.map S φ =
      QuotientByConstants.map (R := R) T (φ ∘ ψ) := by
  refine LinearMap.ext fun q ↦ ?_
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  simp [← LinearMap.funLeftAlgebraMap_comp (S := S) T φ ψ]

end QuotientByConstants

end TauCeti
