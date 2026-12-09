/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Ideal
public import TauCeti.NumberTheory.NumberField.Global.InfinityType.Admissible

/-!
# Critical algebraic Hecke characters

The ideal infinity type of an algebraic Hecke character records the embedding exponents
for its values on principal ray ideals. It is the negative of the algebraic type of the
idelic infinity component, since a principal idele has trivial character value. Over a
totally imaginary field, the ideal infinity type is trivial on the units congruent to one
modulo the finite conductor. A critical character has an ideal type whose negative support
is a CM type, which supplies the selected embeddings for the critical coefficient indices.

## References

* G. Kings and J. Sprang, *Eisenstein–Kronecker classes, integrality of critical values of Hecke
  L-functions and p-adic interpolation*, arXiv:1912.03657v4, §1.1, Definition 1.2.
-/

public section
noncomputable section

open NumberField FractionalIdeal
open scoped NumberField

namespace TauCeti.GlobalNumberFields.HeckeCharacter

variable {K : Type*} [Field K] [NumberField K] {χ : HeckeCharacter K}

/-- The ideal-side algebraic infinity type of `χ`, whose negative gives the embedding
exponents at infinity on the idelic side. -/
def IsAlgebraic.idealInfinityType (hχ : χ.IsAlgebraic) : AlgebraicInfinityType K :=
  -(isAlgebraic_iff_exists_agreesOnIdentityComponent.mp hχ).choose

/-- The negative of the ideal infinity type gives the infinity component on the identity
component of the archimedean units. -/
theorem IsAlgebraic.agreesOnIdentityComponent_neg_idealInfinityType (hχ : χ.IsAlgebraic) :
    χ.infinityType.AgreesOnIdentityComponent
      (AlgebraicInfinityType.toContinuous (-hχ.idealInfinityType)) := by
  simpa only [IsAlgebraic.idealInfinityType, neg_neg] using
    (isAlgebraic_iff_exists_agreesOnIdentityComponent.mp hχ).choose_spec

/-- Agreement on the identity component characterizes the ideal infinity type uniquely. -/
theorem IsAlgebraic.idealInfinityType_eq_iff (hχ : χ.IsAlgebraic) {μ : AlgebraicInfinityType K} :
    hχ.idealInfinityType = μ ↔
      χ.infinityType.AgreesOnIdentityComponent (AlgebraicInfinityType.toContinuous (-μ)) := by
  refine ⟨fun h ↦ h ▸ hχ.agreesOnIdentityComponent_neg_idealInfinityType, fun h ↦ ?_⟩
  exact neg_injective (AlgebraicInfinityType.agreesOnIdentityComponent_toContinuous_iff.mp
    (hχ.agreesOnIdentityComponent_neg_idealInfinityType.symm.trans h))

/-- Over a totally imaginary field the ideal character on a principal ray ideal is the
embedding monomial of the ideal infinity type. -/
theorem IsAlgebraic.idealCharacter_apply_toPrincipalIdeal [IsTotallyComplex K]
    (hχ : χ.IsAlgebraic) (x : Kˣ)
    (hx : IsCongrOne ⟨χ.finiteConductor, χ.finiteConductor_ne_bot, ∅⟩ x) :
    χ.idealCharacter ⟨toPrincipalIdeal (𝓞 K) K x, hx.toPrincipalIdeal_mem_idealsPrimeTo⟩ =
      hχ.idealInfinityType.embeddingCharacter x := by
  rw [χ.idealCharacter_apply_toPrincipalIdeal_eq_embeddingCharacter_inv _
    hχ.agreesOnIdentityComponent_neg_idealInfinityType x hx
    (fun w _ ↦ (InfinitePlace.not_isReal_iff_isComplex.mpr
      (IsTotallyComplex.isComplex w.val) w.property).elim)]
  simp

/-- The ideal infinity type over a totally imaginary field is admissible for the units
congruent to one modulo the finite conductor. -/
theorem IsAlgebraic.idealInfinityType_mem_heckeTypes [IsTotallyComplex K] (hχ : χ.IsAlgebraic) :
    hχ.idealInfinityType ∈ AlgebraicInfinityType.heckeTypes
      (unitsCongruenceSubgroup (Modulus.ofIdeal χ.finiteConductor χ.finiteConductor_ne_bot)) := by
  rw [AlgebraicInfinityType.mem_heckeTypes]
  intro u hu
  have hcongr : IsCongrOne ⟨χ.finiteConductor, χ.finiteConductor_ne_bot, ∅⟩
      (Units.map (algebraMap (𝓞 K) K).toMonoidHom u) := mem_unitsCongruenceSubgroup.mp hu
  rw [← hχ.idealCharacter_apply_toPrincipalIdeal _ hcongr]
  have hideal : toPrincipalIdeal (𝓞 K) K (Units.map (algebraMap (𝓞 K) K).toMonoidHom u) = 1 :=
    (toPrincipalIdeal_eq_one_iff _).mpr ⟨u, rfl⟩
  have hsub : (⟨_, hcongr.toPrincipalIdeal_mem_idealsPrimeTo⟩ :
      idealsPrimeTo ⟨χ.finiteConductor, χ.finiteConductor_ne_bot, ∅⟩) = 1 :=
    Subtype.ext hideal
  rw [hsub, map_one]

/-- An algebraic Hecke character is critical when the negative support of its ideal infinity
type is a CM type. -/
def IsCritical (χ : HeckeCharacter K) : Prop :=
  ∃ hχ : χ.IsAlgebraic, hχ.idealInfinityType.IsCritical

/-- Every critical Hecke character is algebraic. -/
theorem IsCritical.isAlgebraic (hχ : χ.IsCritical) : χ.IsAlgebraic :=
  hχ.choose

/-- For a given algebraic Hecke character, criticality is tested on its ideal infinity type. -/
theorem IsAlgebraic.isCritical_iff (hχ : χ.IsAlgebraic) :
    χ.IsCritical ↔ hχ.idealInfinityType.IsCritical :=
  ⟨fun h ↦ h.choose_spec, fun h ↦ ⟨hχ, h⟩⟩

/-- The CM type of a critical Hecke character consists of the embeddings where its ideal
infinity type is negative. -/
def IsCritical.cmType (hχ : χ.IsCritical) : CMType K :=
  hχ.isAlgebraic.idealInfinityType.criticalCMType hχ.choose_spec

/-- Membership in the CM type of a critical Hecke character is given by the ideal exponent. -/
@[simp]
theorem IsCritical.mem_cmType (hχ : χ.IsCritical) {σ : K →+* ℂ} :
    σ ∈ hχ.cmType ↔ hχ.isAlgebraic.idealInfinityType σ < 0 :=
  AlgebraicInfinityType.mem_criticalCMType _

/-- Criticality of an algebraic Hecke character is exactly membership of its ideal type
in the critical set for the conductor's unit subgroup. -/
theorem IsAlgebraic.isCritical_iff_mem_criticalTypes (hχ : χ.IsAlgebraic) :
    χ.IsCritical ↔ hχ.idealInfinityType ∈ AlgebraicInfinityType.criticalTypes
      (unitsCongruenceSubgroup (Modulus.ofIdeal χ.finiteConductor χ.finiteConductor_ne_bot)) := by
  rw [hχ.isCritical_iff, AlgebraicInfinityType.mem_criticalTypes]
  refine ⟨fun h ↦ ⟨?_, h⟩, And.right⟩
  let : IsTotallyComplex K := CMType.nonempty_iff_isTotallyComplex.mp
    ⟨hχ.idealInfinityType.criticalCMType h⟩
  exact hχ.idealInfinityType_mem_heckeTypes

end TauCeti.GlobalNumberFields.HeckeCharacter
