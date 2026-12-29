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

For a finite extension `K` of `ℚ_[p]`, `IntermediateField.isRegularPeriodRing_laurent` proves
Fontaine regularity using Tate's vanishing theorem and Ax–Sen–Tate. Its projections
`fixedPoints_eq_range_algebraMap` and `fixedPoints_fractionRing_eq_range_algebraMap`
compute the invariants of the ring and of its fraction field, respectively.

Use `let A := (tateCharacter (p := p) K).laurentCharacterAction (smul_tateCharacter (p := p) K)`
and install its projections as in the documentation of the character action. For the
invariant calculations use `let _ := smulCommClass_laurent (p := p) K` and extend the action
to a fraction field with `IsFractionRing.mulSemiringAction`.
-/

public section

open LaurentPolynomial TauCeti

namespace PadicComplex

variable {p : ℕ} [Fact p.Prime]

/-- Galois acts linearly over the base field on the Laurent presentation. The tower uses
the scalar action of the supplied algebra `A` on the completion. -/
theorem smulCommClass_laurent (K : Type*) [Field K] [Algebra ℚ_[p] K]
    [Algebra K (PadicAlgCl p)] [IsScalarTower ℚ_[p] K (PadicAlgCl p)]
    [A : Algebra K ℂ_[p]] [@IsScalarTower K (PadicAlgCl p) ℂ_[p] _ _ A.toSMul] :
    letI :=
      ((tateCharacter (p := p) K).laurentCharacterAction (smul_tateCharacter (p := p) K)).toSMul
    SMulCommClass (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) K ℂ_[p][T;T⁻¹] := by
  apply MonoidHom.laurentCharacterAction_smulCommClass
  intro g a
  rw [IsScalarTower.algebraMap_apply K (PadicAlgCl p) ℂ_[p]]
  exact (UniformSpace.Completion.algEquiv_smul_coe g _).trans (congrArg _ (g.commutes a))

end PadicComplex

open PadicComplex

namespace IntermediateField

variable {p : ℕ} [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))

/-- The Hodge–Tate period ring is regular, with invariant field `K` and lines over
any field acting on the Laurent ring, in particular `ℚ_[p]`. -/
theorem isRegularPeriodRing_laurent [FiniteDimensional ℚ_[p] K]
    (F : Type*) [Field F] [Algebra F ℂ_[p][T;T⁻¹]] :
    letI := (tateCharacter (p := p) K).laurentCharacterAction (smul_tateCharacter (p := p) K)
    IsRegularPeriodRing F K (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) ℂ_[p][T;T⁻¹] := by
  apply IsRegularPeriodRing.of_characterAction
  · exact (fixedPoints_algEquiv_eq_range K).subset
  · intro n hn a ha
    apply eq_zero_of_forall_cyclotomicCharacter_zpow_mul_smul_eq (K := K) hn
    intro g
    have hpow : (tateCharacter (p := p) K g : ℂ_[p]) ^ n = twist n g.toRingEquiv := by
      rw [tateCharacter_apply, ← twist_zsmul, smul_eq_mul, mul_one]
    simpa only [hpow, twist_def] using ha g

end IntermediateField
