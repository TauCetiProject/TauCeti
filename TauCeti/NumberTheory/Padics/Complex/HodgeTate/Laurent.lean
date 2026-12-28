/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.PeriodRing.Laurent
public import TauCeti.NumberTheory.Padics.Complex.TateTwist
import TauCeti.NumberTheory.Padics.Complex.FixedPoints

/-!
# The Laurent presentation of the Hodge–Tate period ring

After choosing a Tate generator, the Hodge–Tate period ring is the Laurent polynomial
ring over `ℂ_[p]`, with the degree `n` term transforming by the twist `ℂ_p(n)`.
We use the covariant convention of Brinon–Conrad, *CMI Summer School Notes on p-adic
Hodge Theory*, Definition 2.4.7 and Example 5.1.2.

For a finite extension `K` of `ℚ_[p]`, `PadicComplex.isRegularPeriodRing_laurent` proves
Fontaine regularity using Tate's vanishing theorem and Ax–Sen–Tate. Its projections
`fixedPoints_eq_range_algebraMap` and `fixedPoints_fractionRing_eq_range_algebraMap`
compute the invariants of the ring and of its fraction field, respectively.

Use `let A := LaurentPolynomial.characterAction (tateCharacter K) (smul_tateCharacter K)`
and install its projections as in the documentation of the character action. For the
invariant calculations use `let _ := smulCommClass_laurent K` and extend the action
to a fraction field with `IsFractionRing.mulSemiringAction`.
-/

public section

open LaurentPolynomial TauCeti

namespace PadicComplex

variable {p : ℕ} [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))

/-- The cyclotomic character with values in the units of `ℂ_[p]`. -/
noncomputable def tateCharacter : (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) →* ℂ_[p]ˣ :=
  MonoidHom.toHomUnits {
    toFun := fun g => twist 1 g.toRingEquiv
    map_one' := twist_algEquiv_one 1
    map_mul' := twist_algEquiv_mul 1 }

/-- The Tate character acts by the weight-one Tate scalar. -/
@[simp] theorem tateCharacter_apply (g : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) :
    (tateCharacter K g : ℂ_[p]) = twist 1 g.toRingEquiv := by
  rfl

/-- The Tate character takes values fixed by the Galois action. -/
theorem smul_tateCharacter (g h : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) :
    g • (tateCharacter K h : ℂ_[p]) = (tateCharacter K h : ℂ_[p]) := by
  rw [tateCharacter_apply, smul_twist]

/-- Galois acts linearly over the base field on the Laurent presentation. -/
theorem smulCommClass_laurent :
    letI := (characterAction (tateCharacter K) (smul_tateCharacter K)).toSMul
    SMulCommClass (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) K ℂ_[p][T;T⁻¹] := by
  -- The subtype algebra map from K is the composite of the inclusion in the
  -- algebraic closure and the completion map, as in the fixed-point theorem below.
  exact characterAction_smulCommClass _ _ K fun g a => algEquiv_smul_coe_intermediateField g a

/-- The Hodge–Tate period ring is regular, with invariant field `K` and lines over
any field acting on the Laurent ring, in particular `ℚ_[p]`. -/
theorem isRegularPeriodRing_laurent [FiniteDimensional ℚ_[p] K]
    (F : Type*) [Field F] [Algebra F ℂ_[p][T;T⁻¹]] :
    letI := characterAction (tateCharacter K) (smul_tateCharacter K)
    IsRegularPeriodRing F K (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) ℂ_[p][T;T⁻¹] := by
  apply IsRegularPeriodRing.of_characterAction
  · exact (fixedPoints_algEquiv_eq_range K).subset
  · intro n hn a ha
    apply eq_zero_of_forall_cyclotomicCharacter_zpow_mul_smul_eq (K := K) hn
    intro g
    have hpow : (tateCharacter K g : ℂ_[p]) ^ n = twist n g.toRingEquiv := by
      rw [tateCharacter_apply, ← twist_zsmul, smul_eq_mul, mul_one]
    simpa only [hpow, twist_def] using ha g

end PadicComplex
