/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Exponent
public import TauCeti.NumberTheory.NumberField.Global.InfinityType.Admissible

import TauCeti.RingTheory.FractionalIdeal.Operations

/-!
# Critical Hecke characters

An algebraic Hecke character `χ` is critical when the negative support of its **ideal**
exponent is a CM type. The exponent is automatically trivial on the units congruent to
one modulo the finite conductor. This gives the precise group of units for forming
orbit sums with the critical indices of `χ`.

We identify the CM type of a critical character, show that it is induced from the
maximal CM subfield, and compute the character on principal ray ideals as the quotient
of the two monomials with indices `β` and `α`. Finite-order twists preserve criticality
even though they can change the conductor.

## References

* G. Kings and J. Sprang, *Eisenstein–Kronecker classes, integrality of critical values of
  Hecke L-functions and p-adic interpolation*, arXiv:1912.03657v4, §§1.1 and 4.1.
-/

public section

open NumberField TauCeti.NumberField
open scoped NumberField

namespace TauCeti.GlobalNumberFields.HeckeCharacter

open AlgebraicInfinityType

variable {K : Type*} [Field K] [NumberField K] {χ ψ : HeckeCharacter K}

/-- The ideal exponent is trivial on the units congruent to one modulo the finite
conductor of an algebraic Hecke character over a totally imaginary field. -/
theorem idealInfinityType_mem_admissibleTypes [IsTotallyComplex K] (hχ : χ.IsAlgebraic) :
    χ.idealInfinityType hχ ∈ admissibleTypes
      (unitsCongruenceSubgroup (Modulus.ofIdeal χ.finiteConductor χ.finiteConductor_ne_bot)) := by
  refine mem_admissibleTypes_iff.mpr fun u hu ↦ ?_
  rw [← idealCharacter_apply_toPrincipalIdeal_eq_embeddingCharacter_idealInfinityType hχ _
    (mem_unitsCongruenceSubgroup.mp hu)]
  exact (congrArg χ.idealCharacter (Subtype.ext
    ((FractionalIdeal.toPrincipalIdeal_eq_one_iff _).mpr ⟨u, rfl⟩))).trans (map_one _)

/-- A Hecke character is critical if it is algebraic and its ideal exponent has a CM
type as negative support. -/
def IsCritical (χ : HeckeCharacter K) : Prop :=
  ∃ hχ : χ.IsAlgebraic, (χ.idealInfinityType hχ).IsCritical

theorem isCritical_def :
    χ.IsCritical ↔ ∃ hχ : χ.IsAlgebraic, (χ.idealInfinityType hχ).IsCritical :=
  Iff.rfl

theorem IsCritical.isAlgebraic (h : χ.IsCritical) : χ.IsAlgebraic :=
  h.choose

/-- Criticality of an algebraic character is detected by the signs of its ideal exponent. -/
theorem isCritical_iff (hχ : χ.IsAlgebraic) :
    χ.IsCritical ↔ (χ.idealInfinityType hχ).IsCritical :=
  ⟨fun h ↦ h.choose_spec, fun hc ↦ ⟨hχ, hc⟩⟩

/-- The CM type of a critical character, selected by negative ideal exponents. -/
noncomputable def criticalCMType (χ : HeckeCharacter K) (h : χ.IsCritical) : CMType K :=
  (χ.idealInfinityType h.isAlgebraic).criticalCMType ((isCritical_iff h.isAlgebraic).mp h)

/-- Membership in the CM type uses the ideal exponent, with the opposite sign to
the idelic exponent. -/
@[simp]
theorem mem_criticalCMType (h : χ.IsCritical) {σ : K →+* ℂ} :
    σ ∈ χ.criticalCMType h ↔ χ.idealInfinityType h.isAlgebraic σ < 0 :=
  AlgebraicInfinityType.mem_criticalCMType _

/-- The value, dual and derivative indices for a critical character can be read off
from the ideal exponent on its own CM type. -/
theorem IsCritical.idealInfinityType_isCriticalFor (h : χ.IsCritical) :
    (χ.idealInfinityType h.isAlgebraic).IsCriticalFor (χ.criticalCMType h) :=
  isCriticalFor_criticalCMType ((isCritical_iff h.isAlgebraic).mp h)

/-- Criticality is equivalent to membership in Crit for the conductor unit subgroup.
The sign condition already forces the absence of real places. -/
theorem isCritical_iff_mem_criticalTypes (hχ : χ.IsAlgebraic) :
    χ.IsCritical ↔ χ.idealInfinityType hχ ∈ criticalTypes
      (unitsCongruenceSubgroup (Modulus.ofIdeal χ.finiteConductor χ.finiteConductor_ne_bot)) := by
  rw [isCritical_iff hχ, mem_criticalTypes_iff]
  refine ⟨fun hc ↦ ⟨?_, hc⟩, And.right⟩
  have : IsTotallyComplex K :=
    CMType.nonempty_iff_isTotallyComplex.mp ⟨(χ.idealInfinityType hχ).criticalCMType hc⟩
  exact idealInfinityType_mem_admissibleTypes hχ

/-- The ideal exponent belongs to the fibre for precisely the character's CM type. -/
theorem idealInfinityType_mem_criticalTypesFor_iff (h : χ.IsCritical) {Φ : CMType K} :
    χ.idealInfinityType h.isAlgebraic ∈ criticalTypesFor
      (unitsCongruenceSubgroup (Modulus.ofIdeal χ.finiteConductor χ.finiteConductor_ne_bot)) Φ ↔
        Φ = χ.criticalCMType h := by
  have ha := (isCritical_iff_mem_criticalTypes h.isAlgebraic).mp h
  rw [mem_criticalTypesFor_iff, and_iff_right (mem_criticalTypes_iff.mp ha).1]
  exact isCriticalFor_iff_eq_criticalCMType ((isCritical_iff h.isAlgebraic).mp h)

/-- The CM type of a critical Hecke character is induced from the maximal CM subfield. -/
theorem IsCritical.exists_induced_eq_criticalCMType (h : χ.IsCritical) :
    ∃ Φ₀ : CMType (maximalRealOrCMSubfield K),
      Φ₀.induced (algebraMap _ K) = χ.criticalCMType h :=
  (criticalTypesFor_nonempty_iff (Γ := unitsCongruenceSubgroup
    (Modulus.ofIdeal χ.finiteConductor χ.finiteConductor_ne_bot))).mp
      ⟨_, (idealInfinityType_mem_criticalTypesFor_iff h).mpr rfl⟩

/-- At a generator congruent to one modulo the conductor, the ideal character is
`x^(β - α)` in the critical indices for `Φ`. -/
theorem coe_idealCharacter_apply_toPrincipalIdeal_of_isCriticalFor (hχ : χ.IsAlgebraic)
    {Φ : CMType K} [Fintype Φ] [Fintype ↥(star Φ)]
    (hc : (χ.idealInfinityType hχ).IsCriticalFor Φ) (x : Kˣ)
    (hx : IsCongrOne (Modulus.ofIdeal χ.finiteConductor χ.finiteConductor_ne_bot) x) :
    (χ.idealCharacter ⟨toPrincipalIdeal (𝓞 K) K x, hx.toPrincipalIdeal_mem_idealsPrimeTo⟩ : ℂ) =
      (∏ σ : ↥(star Φ), (σ : K →+* ℂ) x ^ (χ.idealInfinityType hχ).dualIndex Φ σ) /
        ∏ σ : Φ, (σ : K →+* ℂ) x ^ (χ.idealInfinityType hχ).valueIndex Φ σ := by
  have : IsTotallyComplex K := CMType.nonempty_iff_isTotallyComplex.mp ⟨Φ⟩
  rw [idealCharacter_apply_toPrincipalIdeal_eq_embeddingCharacter_idealInfinityType hχ x hx,
    hc.coe_embeddingCharacter_apply]

/-- Twisting by a finite-order character preserves and reflects criticality. -/
@[simp]
theorem isCritical_mul_iff_of_isFiniteOrder (hψ : ψ.IsFiniteOrder) :
    (χ * ψ).IsCritical ↔ χ.IsCritical := by
  have ha := isAlgebraic_of_isFiniteOrder hψ
  by_cases hχ : χ.IsAlgebraic
  · rw [isCritical_iff (hχ.mul ha), isCritical_iff hχ, idealInfinityType_mul hχ ha,
      idealInfinityType_of_isFiniteOrder hψ, add_zero]
  · exact iff_of_false (fun h ↦ hχ (ha.mul_iff_left.mp h.isAlgebraic))
      (fun h ↦ hχ h.isAlgebraic)

end TauCeti.GlobalNumberFields.HeckeCharacter
