/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.BaseChange
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Ideal

/-!
# The ideal exponent of an algebraic Hecke character

For an algebraic Hecke character `χ`, the exponent of its monomial on principal ray
ideals is the **negative** of the integer infinity type on the identity component.
We extract this exponent as `χ.idealInfinityType hχ`. The characterization by agreement
at infinity is valid even in the presence of real signs. The exponent is unchanged by
finite-order twists and pulls back under the norm by restriction of embeddings.

Over a totally imaginary field,
`idealCharacter_apply_toPrincipalIdeal_eq_embeddingCharacter_idealInfinityType`
evaluates the ideal character on every generator congruent to one modulo the finite
conductor. This uses `idealCharacter_apply_toPrincipalIdeal_eq_embeddingCharacter_inv`
and the uniqueness of algebraic infinity types on the identity component.

## References

* G. Kings and J. Sprang, *Eisenstein–Kronecker classes, integrality of critical values of
  Hecke L-functions and p-adic interpolation*, arXiv:1912.03657v4, §§1.1 and 4.1.
-/

public section
noncomputable section

open NumberField
open scoped NumberField

namespace TauCeti.GlobalNumberFields.HeckeCharacter

variable {K : Type*} [Field K] [NumberField K]

/-- The exponent of an algebraic Hecke character in the ideal convention. Its negative
is the integer exponent of the archimedean character on the identity component. -/
def idealInfinityType (χ : HeckeCharacter K) (hχ : χ.IsAlgebraic) : AlgebraicInfinityType K :=
  -(isAlgebraic_iff_exists_agreesOnIdentityComponent.mp hχ).choose

variable {χ ψ : HeckeCharacter K}

/-- The archimedean and ideal exponents have opposite signs. -/
theorem agreesOnIdentityComponent_neg_idealInfinityType (hχ : χ.IsAlgebraic) :
    χ.infinityType.AgreesOnIdentityComponent
      (AlgebraicInfinityType.toContinuous (-χ.idealInfinityType hχ)) := by
  rw [idealInfinityType, neg_neg]
  exact (isAlgebraic_iff_exists_agreesOnIdentityComponent.mp hχ).choose_spec

/-- The ideal exponent is uniquely determined by agreement on the identity component,
even at real places where the sign parity need not match. -/
theorem idealInfinityType_eq_iff (hχ : χ.IsAlgebraic) {μ : AlgebraicInfinityType K} :
    χ.idealInfinityType hχ = μ ↔
      χ.infinityType.AgreesOnIdentityComponent (AlgebraicInfinityType.toContinuous (-μ)) := by
  have h := agreesOnIdentityComponent_neg_idealInfinityType hχ
  refine ⟨fun he ↦ he ▸ h, fun hμ ↦ ?_⟩
  exact neg_injective (AlgebraicInfinityType.agreesOnIdentityComponent_toContinuous_iff.mp
    (h.symm.trans hμ))

/-- The ideal exponent of a product is the sum of the ideal exponents. -/
@[simp]
theorem idealInfinityType_mul (hχ : χ.IsAlgebraic) (hψ : ψ.IsAlgebraic) :
    (χ * ψ).idealInfinityType (hχ.mul hψ) = χ.idealInfinityType hχ + ψ.idealInfinityType hψ := by
  rw [idealInfinityType_eq_iff, infinityType_mul, neg_add, map_add]
  obtain ⟨a, b, c⟩ := (ContinuousInfinityType.agreesOnIdentityComponent_iff _ _).mp
    (agreesOnIdentityComponent_neg_idealInfinityType hχ)
  obtain ⟨d, e, f⟩ := (ContinuousInfinityType.agreesOnIdentityComponent_iff _ _).mp
    (agreesOnIdentityComponent_neg_idealInfinityType hψ)
  simp only [ContinuousInfinityType.agreesOnIdentityComponent_iff,
    ContinuousInfinityType.add_realExponent, ContinuousInfinityType.add_complexExponent,
    ContinuousInfinityType.add_complexAngularFrequency, a, b, c, d, e, f, and_self]

/-- Inverting a character negates its ideal exponent. -/
@[simp]
theorem idealInfinityType_inv (hχ : χ.IsAlgebraic) :
    χ⁻¹.idealInfinityType hχ.inv = -χ.idealInfinityType hχ := by
  rw [idealInfinityType_eq_iff, infinityType_inv, map_neg]
  obtain ⟨a, b, c⟩ := (ContinuousInfinityType.agreesOnIdentityComponent_iff _ _).mp
    (agreesOnIdentityComponent_neg_idealInfinityType hχ)
  simp only [ContinuousInfinityType.agreesOnIdentityComponent_iff,
    ContinuousInfinityType.neg_realExponent, ContinuousInfinityType.neg_complexExponent,
    ContinuousInfinityType.neg_complexAngularFrequency, a, b, c, and_self]

/-- A finite-order twist contributes no ideal exponent. -/
@[simp]
theorem idealInfinityType_of_isFiniteOrder (hχ : χ.IsFiniteOrder) :
    χ.idealInfinityType (isAlgebraic_of_isFiniteOrder hχ) = 0 := by
  obtain ⟨ε, hε⟩ := exists_finiteOrderInfinityType hχ
  rw [idealInfinityType_eq_iff, hε, neg_zero, map_zero,
    ContinuousInfinityType.agreesOnIdentityComponent_iff_exists_finiteOrderInfinityType]
  exact ⟨ε, (zero_add _).symm⟩

/-- Pullback along the idele norm pulls the ideal exponent back along restriction of
complex embeddings. -/
@[simp]
theorem idealInfinityType_baseChange {L : Type*} [Field L] [NumberField L] [Algebra K L]
    (hχ : χ.IsAlgebraic) :
    (baseChange L χ).idealInfinityType hχ.baseChange =
      AlgebraicInfinityType.baseChange L (χ.idealInfinityType hχ) := by
  have h := agreesOnIdentityComponent_neg_idealInfinityType hχ
  rw [ContinuousInfinityType.agreesOnIdentityComponent_iff_exists_finiteOrderInfinityType] at h
  obtain ⟨ε, he⟩ := h
  rw [idealInfinityType_eq_iff, infinityType_baseChange, he,
    ContinuousInfinityType.agreesOnIdentityComponent_iff_exists_finiteOrderInfinityType]
  refine ⟨ε.baseChange L, ?_⟩
  rw [map_add, ← map_neg, AlgebraicInfinityType.toContinuous_baseChange,
    FiniteOrderInfinityType.toContinuous_baseChange]

/-- Over a totally imaginary field, the ideal character at a principal ray ideal is the
monomial of the ideal exponent, without any real positivity condition. -/
theorem idealCharacter_apply_toPrincipalIdeal_eq_embeddingCharacter_idealInfinityType
    [IsTotallyComplex K] (hχ : χ.IsAlgebraic) (x : Kˣ)
    (hx : IsCongrOne (Modulus.ofIdeal χ.finiteConductor χ.finiteConductor_ne_bot) x) :
    χ.idealCharacter ⟨toPrincipalIdeal (𝓞 K) K x, hx.toPrincipalIdeal_mem_idealsPrimeTo⟩ =
      (χ.idealInfinityType hχ).embeddingCharacter x := by
  rw [χ.idealCharacter_apply_toPrincipalIdeal_eq_embeddingCharacter_inv _
    (agreesOnIdentityComponent_neg_idealInfinityType hχ) x hx
    (fun w ↦ (not_isReal_of_isTotallyComplex _ w.property).elim)]
  simp

end TauCeti.GlobalNumberFields.HeckeCharacter
