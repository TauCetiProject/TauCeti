/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.FiniteTateIntegral
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.ExtendByOneUnits
public import TauCeti.NumberTheory.ThetaLift.StandardData.Frame
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.PiIntegers

/-!
# The line factor shifted by the conjugate of a finite idele

Let `S` be a finite set of finite places of a CM field `E` containing no place together with its
conjugate, `ν` a character of the norm-one ideles, `χ` its integral character on
`𝒪_S = ∏_{v ∈ S} 𝒪_v`, and `c` a family `ϖ` of units of the completions at `S` extended by `1`
off `S`. At a finite idele `a`, the line factor `λ_fin` of `ν` at `a · conj c` is `0` unless `a`
is integral outside `S ∪ conj S`, and then it is `χ(a_S)⁻¹ χ(ϖ (conj a)_S)`, each factor read as
`0` off the units of `𝒪_S`. This turns the character values of the terms along a line on the plane
datum into line factors.

## Main results

* `TauCeti.GlobalNumberFields.HeckeCharacter.lineFiniteFactor_mul_star_extendByOneUnits`: the line
  factor at `a · conj c`.
* `IsDedekindDomain.FiniteAdeleRing.invExtend_piIntegers_zero`: for nonempty `S`, the inverse of a
  character of `𝒪_S`, extended by zero, vanishes at `0`.

## References

Adapted from the shift of `New.Exchange.exists_lineValue_eq` in
`src/Lib/SiegelWeil/Tower/LargeSideConstantTerm.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsDedekindDomain.FiniteAdeleRing
  NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

/-- For nonempty `S`, the inverse of a character of `∏_{v ∈ S} 𝒪_v`, extended by zero, vanishes
at `0`: the ring `∏_{v ∈ S} 𝒪_v` is not the zero ring. -/
theorem IsDedekindDomain.FiniteAdeleRing.invExtend_piIntegers_zero {E : Type} [Field E]
    [NumberField E] {S : Finset (HeightOneSpectrum (𝓞 E))} (hS : S.Nonempty)
    (χ : MulChar (piIntegers E (S : Set (HeightOneSpectrum (𝓞 E)))) ℂ) :
    (piIntegers E (S : Set (HeightOneSpectrum (𝓞 E)))).invExtend χ 0 = 0 := by
  obtain ⟨w, hw⟩ := hS
  have : Nontrivial (piIntegers E (S : Set (HeightOneSpectrum (𝓞 E)))) :=
    ⟨0, 1, fun h01 ↦ by simpa using congrFun (congrArg Subtype.val h01) ⟨w, hw⟩⟩
  rw [Subring.invExtend_of_mem _ _ (zero_mem _), (Subring.mk_eq_zero _ (zero_mem _)).2 rfl,
    MulChar.map_zero, _root_.inv_zero]

namespace TauCeti.GlobalNumberFields.HeckeCharacter

variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {S : Finset (HeightOneSpectrum (𝓞 E))} (ν : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle)
  {ϖ : (∀ v : (S : Set (HeightOneSpectrum (𝓞 E))), v.val.adicCompletion E)ˣ}

open scoped Classical in
/-- **The line factor shifted by a conjugate.** Let `S` contain no place together with its
conjugate and `c` be `ϖ` extended by `1` off `S`. At a finite idele `a`, the line factor of
`a · conj c` is `0` unless `a` is integral outside `S ∪ conj S`, and then it is
`χ(a_S)⁻¹ χ(ϖ (conj a)_S)` for the integral character `χ` of `ν` at `S`, read as `0` unless `a_S`
and `ϖ (conj a)_S` are units of `∏_{v ∈ S} 𝒪_v`. -/
theorem lineFiniteFactor_mul_star_extendByOneUnits (hS : ∀ v ∈ S, v.conjPlace ∉ S)
    (a : (𝔸ᶠ[E])ˣ) :
    lineFiniteFactor S ν (a * star (extendByOneUnits S.finite_toSet ϖ)) =
      (if (a : 𝔸ᶠ[E]) ∈ sIntegralAdeles (𝓞 E) E (conjClosure S) then 1 else 0) *
        ((piIntegers E (S : Set (HeightOneSpectrum (𝓞 E)))).invExtend
            (semilocalIntegerCharacter S.finite_toSet ν)
            (restrictAt E (S : Set (HeightOneSpectrum (𝓞 E))) a) *
          if hu : (ϖ : ∀ v : (S : Set (HeightOneSpectrum (𝓞 E))), v.val.adicCompletion E) *
                restrictAt E (S : Set (HeightOneSpectrum (𝓞 E))) (star (a : 𝔸ᶠ[E])) ∈
                piIntegers E (S : Set (HeightOneSpectrum (𝓞 E))) then
            semilocalIntegerCharacter S.finite_toSet ν ⟨_, hu⟩ else 0) := by
  obtain ⟨hrb, hrsb⟩ := restrictAt_mul_star_extendByOneUnits (ϖ := ϖ) hS (a : 𝔸ᶠ[E])
  have hb := isIntegralWithUnitsOn_mul_star_extendByOneUnits_iff (ϖ := ϖ) hS a
  set χ := semilocalIntegerCharacter S.finite_toSet ν
  set P₁ := (a : 𝔸ᶠ[E]) ∈ sIntegralAdeles (𝓞 E) E (conjClosure S)
  set P₂ := ∀ v : (S : Set (HeightOneSpectrum (𝓞 E))), Valued.v ((a : 𝔸ᶠ[E]) v.val) = 1
  set P₃ := ∀ v : (S : Set (HeightOneSpectrum (𝓞 E))),
    Valued.v ((ϖ : ∀ v : (S : Set (HeightOneSpectrum (𝓞 E))), v.val.adicCompletion E) v *
      (star (a : 𝔸ᶠ[E])) v.val) = 1
  by_cases hP : P₁ ∧ P₂ ∧ P₃
  · obtain ⟨h₁, h₂, h₃⟩ := hP
    have hra : restrictAt E (S : Set (HeightOneSpectrum (𝓞 E))) (a : 𝔸ᶠ[E]) ∈ piIntegers E _ :=
      mem_piIntegers.2 fun v ↦ by rw [mem_adicCompletionIntegers, restrictAt_apply, h₂ v]
    have hrs : (ϖ : ∀ v : (S : Set (HeightOneSpectrum (𝓞 E))), v.val.adicCompletion E) *
        restrictAt E (S : Set (HeightOneSpectrum (𝓞 E))) (star (a : 𝔸ᶠ[E])) ∈ piIntegers E _ :=
      mem_piIntegers.2 fun v ↦ by
        rw [mem_adicCompletionIntegers, Pi.mul_apply, restrictAt_apply, h₃ v]
    have hua : IsUnit (⟨_, hra⟩ : piIntegers E _) := isUnit_piIntegers_iff.2 fun v ↦ by
      dsimp only
      rw [restrictAt_apply]
      exact h₂ v
    have hus : IsUnit (⟨_, hrs⟩ : piIntegers E _) := isUnit_piIntegers_iff.2 fun v ↦ by
      dsimp only
      rw [Pi.mul_apply, restrictAt_apply]
      exact h₃ v
    rw [lineFiniteFactor_of_isIntegralWithUnitsOn (hb.2 ⟨h₁, h₂, h₃⟩), ite_eq_left h₁, one_mul,
      Subring.invExtend_of_mem _ _ hra, dite_eq_left hrs, Units.val_mul, Units.coe_star, hrb, hrsb]
    simp only [χ, semilocalIntegerCharacter_def, MulChar.domRestrict_apply, ite_eq_left hua,
      ite_eq_left hus]
    rw [div_eq_inv_mul]
  · rw [lineFiniteFactor_of_not_isIntegralWithUnitsOn (mt hb.1 hP)]
    by_cases h₁ : P₁
    · rw [ite_eq_left h₁, one_mul]
      by_cases h₂ : P₂
      · have h₃ : ¬P₃ := fun h₃ ↦ hP ⟨h₁, h₂, h₃⟩
        rw [dite_eq_right_iff.2 fun hu ↦ ?_, mul_zero]
        refine χ.map_nonunit fun hu' ↦ h₃ fun v ↦ ?_
        have := isUnit_piIntegers_iff.1 hu' v
        dsimp only at this
        rwa [Pi.mul_apply, restrictAt_apply] at this
      · rw [show (piIntegers E (S : Set (HeightOneSpectrum (𝓞 E)))).invExtend χ
            (restrictAt E (S : Set (HeightOneSpectrum (𝓞 E))) (a : 𝔸ᶠ[E])) = 0 from ?_, zero_mul]
        by_contra hne
        obtain ⟨u, hu, hunit⟩ := (Subring.invExtend_ne_zero_iff _ _).1 hne
        refine h₂ fun v ↦ ?_
        have := isUnit_piIntegers_iff.1 hunit v
        rwa [hu, restrictAt_apply] at this
    · rw [ite_eq_right h₁, zero_mul]

end TauCeti.GlobalNumberFields.HeckeCharacter
