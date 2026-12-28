/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
public import TauCeti.NumberTheory.NumberField.CMField.CompletionsAt
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ClassGroup

/-!
# Conjugates of finite ideles extended by one

Let `E` be a CM field, `S` a finite set of finite places of `E` containing no place together with
its conjugate, and `c` a family `ϖ` of units of the completions at the places of `S`, extended by
`1` off `S`. The conjugate `conj c` is `1` at every place whose conjugate is not in `S`, so
multiplying by it changes only the components at the conjugates of the places of `S`. In
particular a finite idele `a · conj c` is integral outside `S ∪ conj S` with unit components on
`S ∪ conj S` exactly when `a` is integral outside `S ∪ conj S` and both `a_S` and `ϖ (conj a)_S`
have valuation `1`.

## Main results

* `TauCeti.GlobalNumberFields.star_extendByOneUnits_apply_of_conjPlace_notMem`: `conj c` is `1` at
  a place whose conjugate is not in `S`.
* `TauCeti.GlobalNumberFields.restrictAt_mul_star_extendByOneUnits`: the components at `S` of
  `a · conj c` and of its conjugate.
* `TauCeti.GlobalNumberFields.isIntegralWithUnitsOn_mul_star_extendByOneUnits_iff`: when
  `a · conj c` is integral with unit components on `S ∪ conj S`.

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

namespace TauCeti.GlobalNumberFields

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {S : Finset (HeightOneSpectrum (𝓞 E))}
  {ϖ : (∀ v : (S : Set (HeightOneSpectrum (𝓞 E))), v.val.adicCompletion E)ˣ}

/-- If `c` is `ϖ` extended by `1` off `S`, then `conj c` is `1` at every place whose conjugate is
not in `S`. -/
theorem star_extendByOneUnits_apply_of_conjPlace_notMem {w : HeightOneSpectrum (𝓞 E)}
    (hw : w.conjPlace ∉ S) :
    (star (extendByOneUnits S.finite_toSet ϖ : 𝔸ᶠ[E])) w = 1 := by
  rw [star_apply_eq_adicCompletionCongr (valuation_complexConj w),
    extendByOneUnits_apply_of_notMem _ _ (Finset.mem_coe.not.2 hw), map_one]

/-- If `S` contains no place together with its conjugate and `c` is `ϖ` extended by `1` off `S`,
the components at `S` of `a · conj c` are those of `a`, and those of `conj (a · conj c)` are
`ϖ (conj a)_S`. -/
theorem restrictAt_mul_star_extendByOneUnits (hS : ∀ v ∈ S, v.conjPlace ∉ S) (a : 𝔸ᶠ[E]) :
    restrictAt E (S : Set (HeightOneSpectrum (𝓞 E)))
        (a * star (extendByOneUnits S.finite_toSet ϖ : 𝔸ᶠ[E])) =
        restrictAt E (S : Set (HeightOneSpectrum (𝓞 E))) a ∧
      restrictAt E (S : Set (HeightOneSpectrum (𝓞 E)))
          (star (a * star (extendByOneUnits S.finite_toSet ϖ : 𝔸ᶠ[E]))) =
        (ϖ : ∀ v : (S : Set (HeightOneSpectrum (𝓞 E))), v.val.adicCompletion E) *
          restrictAt E (S : Set (HeightOneSpectrum (𝓞 E))) (star a) :=
  ⟨funext fun v ↦ by
    rw [restrictAt_apply, restrictAt_apply, FiniteAdeleRing.mul_apply,
      star_extendByOneUnits_apply_of_conjPlace_notMem (hS _ v.property), mul_one],
  funext fun v ↦ by
    rw [star_mul, star_star, restrictAt_apply, Pi.mul_apply, restrictAt_apply,
      FiniteAdeleRing.mul_apply, extendByOneUnits_apply_of_mem _ _ v.property, mul_comm]⟩

/-- Let `S` contain no place together with its conjugate and `c` be `ϖ` extended by `1` off `S`.
Then `a · conj c` is integral outside `S ∪ conj S` with unit components on `S ∪ conj S` exactly
when `a` is integral outside `S ∪ conj S` and the components at the places of `S` of `a` and of
`ϖ (conj a)` have valuation `1`. -/
theorem isIntegralWithUnitsOn_mul_star_extendByOneUnits_iff (hS : ∀ v ∈ S, v.conjPlace ∉ S)
    (a : (𝔸ᶠ[E])ˣ) :
    IsIntegralWithUnitsOn (conjClosure S) (a * star (extendByOneUnits S.finite_toSet ϖ)) ↔
      (a : 𝔸ᶠ[E]) ∈ sIntegralAdeles (𝓞 E) E (conjClosure S) ∧
        (∀ v : (S : Set (HeightOneSpectrum (𝓞 E))), Valued.v ((a : 𝔸ᶠ[E]) v.val) = 1) ∧
        ∀ v : (S : Set (HeightOneSpectrum (𝓞 E))),
          Valued.v ((ϖ : ∀ v : (S : Set (HeightOneSpectrum (𝓞 E))), v.val.adicCompletion E) v *
            (star (a : 𝔸ᶠ[E])) v.val) = 1 := by
  have hsc (w : HeightOneSpectrum (𝓞 E)) (hw : w.conjPlace ∉ S) :=
    star_extendByOneUnits_apply_of_conjPlace_notMem (ϖ := ϖ) hw
  -- at the conjugate of a place `v` of `S`, `conj c` has the valuation of `ϖ_v`
  have hvsc (v : (S : Set (HeightOneSpectrum (𝓞 E)))) :
      Valued.v ((star (extendByOneUnits S.finite_toSet ϖ : 𝔸ᶠ[E])) v.val.conjPlace) =
        Valued.v ((ϖ : ∀ v : (S : Set (HeightOneSpectrum (𝓞 E))), v.val.adicCompletion E) v) := by
    rw [valued_star_apply, conjPlace_conjPlace, extendByOneUnits_apply_of_mem _ _ v.property]
  rw [isIntegralWithUnitsOn_iff, Units.val_mul, Units.coe_star]
  refine and_congr ?_ ⟨fun h ↦ ⟨fun v ↦ ?_, fun v ↦ ?_⟩, fun h w hw ↦ ?_⟩
  · rw [mem_sIntegralAdeles, mem_sIntegralAdeles]
    refine forall₂_congr fun w hw ↦ ?_
    rw [FiniteAdeleRing.mul_apply, hsc w fun h ↦ hw (Or.inr h), mul_one]
  · have := h v.val (Or.inl v.property)
    rwa [FiniteAdeleRing.mul_apply, map_mul, hsc _ (hS _ v.property), map_one, mul_one] at this
  · have := h v.val.conjPlace
      (Or.inr (by rw [Set.mem_preimage, conjPlace_conjPlace]; exact v.property))
    rw [FiniteAdeleRing.mul_apply, map_mul, hvsc v] at this
    rw [map_mul, valued_star_apply, mul_comm, this]
  · rcases hw with hw | hw
    · rw [FiniteAdeleRing.mul_apply, map_mul, hsc _ (hS _ hw), map_one, mul_one]
      exact h.1 ⟨w, hw⟩
    · have hv := hvsc ⟨_, hw⟩
      have h₂ := h.2 ⟨_, hw⟩
      dsimp only at hv h₂
      rw [conjPlace_conjPlace] at hv
      rw [map_mul, valued_star_apply, conjPlace_conjPlace] at h₂
      rw [FiniteAdeleRing.mul_apply, map_mul, hv, mul_comm, h₂]

end TauCeti.GlobalNumberFields
