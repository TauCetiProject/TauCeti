/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.LinearAlgebra.Quotient.Basic
public import TauCeti.LinearAlgebra.LinearMap.ScalarTower
public import TauCeti.LinearAlgebra.Pi.FunLeft.Single

/-!
# Functions modulo constants

The quotient of a function module by the constant functions preserves coordinate differences.
Precomposition with a map `f : ι → κ` fixes the constants, so it induces a linear map
`TauCeti.QuotientByConstants.funLeft R f` from `R^κ` modulo constants to `R^ι` modulo constants,
contravariantly functorial in `f`. An `R`-algebra `S` induces the change of coefficients
`TauCeti.QuotientByConstants.coeffMap R S ι` from `R^ι` modulo constants to `S^ι` modulo constants.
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

/-- Precomposition with `f` preserves the constants. -/
theorem span_one_le_comap_funLeft (R : Type*) [Semiring R] {ι κ : Type*} (f : ι → κ) :
    R ∙ (1 : κ → R) ≤ (R ∙ (1 : ι → R)).comap (LinearMap.funLeft R R f) := by
  rw [span_singleton_le_iff_mem, mem_comap, LinearMap.funLeft_one]
  exact mem_span_singleton_self _

variable (R : Type*) [Ring R] {ι κ υ : Type*}

/-- The map `R^κ ⧸ R ∙ (1, …, 1) → R^ι ⧸ R ∙ (1, …, 1)` induced by precomposition with
`f : ι → κ`. -/
def funLeft (f : ι → κ) : QuotientByConstants R κ →ₗ[R] QuotientByConstants R ι :=
  mapQ _ _ (LinearMap.funLeft R R f) (span_one_le_comap_funLeft R f)

/-- The induced map sends the class of `v` to the class of `v ∘ f`. -/
@[simp]
theorem funLeft_mk (f : ι → κ) (v : κ → R) :
    funLeft R f (Submodule.Quotient.mk v) =
      (Submodule.Quotient.mk (v ∘ f) : QuotientByConstants R ι) :=
  mapQ_apply _ _ _ v

/-- The induced map is compatible with the projections onto the quotients. -/
theorem funLeft_comp_mkQ (f : ι → κ) :
    funLeft R f ∘ₗ (R ∙ (1 : κ → R)).mkQ = (R ∙ (1 : ι → R)).mkQ ∘ₗ LinearMap.funLeft R R f :=
  mapQ_mkQ _ _ _

/-- The identity of `ι` induces the identity. -/
@[simp]
theorem funLeft_id : funLeft R (id : ι → ι) = LinearMap.id :=
  linearMap_qext _ (LinearMap.ext fun v ↦ funLeft_mk R id v)

/-- The induced maps are contravariant: `(f ∘ g)^* = g^* ∘ f^*`. -/
theorem funLeft_comp (f : ι → κ) (g : υ → ι) :
    funLeft R (f ∘ g) = funLeft R g ∘ₗ funLeft R f :=
  linearMap_qext _ (LinearMap.ext fun v ↦ by simp [Function.comp_assoc])

/-! ### Change of coefficients -/

section CoeffMap

variable (R S T ι : Type*) [CommRing R]

/-- The map `R^ι ⧸ R ∙ (1, …, 1) → S^ι ⧸ S ∙ (1, …, 1)` induced by the structure map of an
`R`-algebra `S`. -/
def coeffMap [Ring S] [Algebra R S] : QuotientByConstants R ι →ₗ[R] QuotientByConstants S ι :=
  ((Algebra.linearMap R S).compLeft ι).mapQOfTower fun v hv ↦ by
    obtain ⟨a, rfl⟩ := mem_span_singleton.mp hv
    exact mem_span_singleton.mpr ⟨algebraMap R S a, by ext i; simp⟩

/-- The change of coefficients sends the class of `v` to the class of `algebraMap R S ∘ v`. -/
@[simp]
theorem coeffMap_mk [Ring S] [Algebra R S] (v : ι → R) :
    coeffMap R S ι (Submodule.Quotient.mk v) = Submodule.Quotient.mk (algebraMap R S ∘ v) :=
  LinearMap.mapQOfTower_mk _ _ v

/-- Unchanged coefficients induce the identity. -/
@[simp]
theorem coeffMap_self : coeffMap R R ι = LinearMap.id :=
  linearMap_qext _ (LinearMap.ext fun v ↦ coeffMap_mk R R ι v)

variable {R ι}

/-- The changes of coefficients compose along a tower `R → S → T`. -/
@[simp]
theorem coeffMap_coeffMap [CommRing S] [Algebra R S] [Ring T] [Algebra R T] [Algebra S T]
    [IsScalarTower R S T] (q : QuotientByConstants R ι) :
    coeffMap S T ι (coeffMap R S ι q) = coeffMap R T ι q := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  simp only [coeffMap_mk, ← Function.comp_assoc, ← RingHom.coe_comp,
    ← IsScalarTower.algebraMap_eq]

/-- The change of coefficients commutes with the maps induced by precomposition. -/
theorem coeffMap_funLeft [Ring S] [Algebra R S] {κ : Type*} (f : ι → κ)
    (q : QuotientByConstants R κ) :
    coeffMap R S ι (funLeft R f q) = funLeft S f (coeffMap R S κ q) := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  simp only [coeffMap_mk, funLeft_mk, Function.comp_assoc]

end CoeffMap

end QuotientByConstants

end TauCeti
