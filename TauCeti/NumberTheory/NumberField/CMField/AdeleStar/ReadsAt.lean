/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ReadsAt

/-!
# Reading the places of a CM field and their conjugates

Let `E` be a CM field and let `π : 𝔸_f → F` read a set `A` of finite places of `E`
(`TauCeti.ReadsAt O A π`). Since the conjugation of `𝔸_f` swaps the components at `v` and at its
conjugate place, `π (star z)` reads the components of `z` at the conjugates of the places of `A`.
So integrality of a finite adele splits into three parts: away from `A ∪ conj A`, read by
`π ∘ star`, and read by `π`.

## Main results

* `TauCeti.ReadsAt.comp_star`: if `π` reads `A`, then `π ∘ conj` reads `conj⁻¹ A`.
* `TauCeti.ReadsAt.mem_integralAdeles_iff`: a finite adele `z` is integral exactly when it is
  integral outside `A ∪ conj A`, and `π (star z)` and `π z` lie in `O`.

## References

Ported from `New.Exchange.ReadsAt.mem_Ô_iff` in `src/Lib/Weil/MixedModel/Slices.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). `TauCeti.ReadsAt.comp_star` is adapted from
`New.Exchange.ReadsAt.star` in `src/Lib/ClassField/HeckeCharacter/SplitTameCharacters.lean` of the
same repository.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

namespace ReadsAt

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {F : Type*} [Ring F]
  [TopologicalSpace F] {O : Subring F} {A : Set (HeightOneSpectrum (𝓞 E))} {π : 𝔸ᶠ[E] →+* F}

/-- If `π` reads `A`, then `x ↦ π (conj x)` reads the conjugate places `conj⁻¹ A`. -/
theorem comp_star (h : ReadsAt O A π) :
    ReadsAt O (conjPlace ⁻¹' A) (π.comp (starRingEnd 𝔸ᶠ[E])) where
  mem_iff x := by
    rw [RingHom.comp_apply, starRingEnd_apply, h.mem_iff, ← IsCMField.star_mem_integralAdeles_iff,
      star_mul, star_star, star_indicatorOne, mul_comm]
  continuous := h.continuous.comp continuous_star
  exists_section := ⟨(starAddEquiv (R := 𝔸ᶠ[E])).toAddMonoidHom.comp h.lift,
    continuous_star.comp h.continuous_lift,
    fun y ↦ by simp [starRingEnd_apply],
    fun x ↦ by simp [starRingEnd_apply, mul_comm]⟩

/-- **Integrality read in three parts**: a finite adele `z` is integral exactly when it is integral
at every place outside `A ∪ conj A`, and `π (star z)` and `π z` lie in `O`. -/
theorem mem_integralAdeles_iff (h : ReadsAt O A π) (z : 𝔸ᶠ[E]) :
    z ∈ integralAdeles (𝓞 E) E ↔
      (∀ v ∈ (A ∪ conjPlace ⁻¹' A)ᶜ, z v ∈ v.adicCompletionIntegers E) ∧ π (star z) ∈ O ∧
        π z ∈ O := by
  have h_star : π (star z) ∈ O ↔ ∀ v ∈ conjPlace ⁻¹' A, z v ∈ v.adicCompletionIntegers E :=
    (h.comp_star.mem_iff z).trans (indicatorOne_mul_mem_integralAdeles_iff _ _)
  rw [h_star, h.mem_iff, indicatorOne_mul_mem_integralAdeles_iff, mem_integralAdeles]
  refine ⟨fun hz ↦ ⟨fun v _ ↦ hz v, fun v _ ↦ hz v, fun v _ ↦ hz v⟩, ?_⟩
  rintro ⟨h_off, h_conj, h_on⟩ v
  by_cases hv : v ∈ A ∪ conjPlace ⁻¹' A
  · exact hv.elim (h_on v) (h_conj v)
  · exact h_off v hv

end ReadsAt

end TauCeti
