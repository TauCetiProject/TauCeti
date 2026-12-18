/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.ContinuationAtOne
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.Basic
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.BaseChange
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.InfinityType

/-!
# Analytic continuation and nonvanishing for CM norm-one base changes

Let `E` be a CM field and `χ` an automorphic character of its norm-one torus `U(1)` of nonzero
weight `e : InfinitePlace E → ℤ`. Its base change `ψ = ofNormOne χ hχ : y ↦ χ(y / conj y)` is a
unitary Hecke character (`TauCeti.GlobalNumberFields.HeckeCharacter.shift_ofNormOne`) whose complex
angular frequency at each infinite place `w` is `2 * e w`, so `ψ ^ 2` is nontrivial on the
norm-one idele class subgroup `C_E¹`. Consequently, for every finite set `S` of finite places and
every choice of uniformizers `ϖ`, the partial Euler product `L^S(s, ψ)` continues holomorphically
at `s = 1` and does not vanish at `s = 1` or on the half-line `[1, ∞)`.

## Main results

* `TauCeti.GlobalNumberFields.HeckeCharacter.shift_ofNormOne`: the base change of an automorphic
  character of `U(1)` is unitary (`shift = 0`).
* `TauCeti.GlobalNumberFields.HeckeCharacter.exists_analyticAt_one_primeEulerProduct_ofNormOne`:
  analytic continuation and nonvanishing at `s = 1` and on `[1, ∞)` for the partial Euler product
  of the base change of a nonzero-weight character of `U(1)`.

## Provenance

Corresponds to the base-change continuation and nonvanishing consequence of
`New.AutChar.HasWeight.baseChange_isHeckeOfType` and `New.IsHeckeOfType.eulerProd_ne_zero` in
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at commit `72fead102f` (Apache 2.0,
Copyright 2026 Anthropic, PBC), files `src/Lib/ClassField/Avatar/HeckeBaseChange.lean` and
`src/Lib/ClassField/HeckeL/ContinuationAtOne.lean`.
-/

public section
noncomputable section

open Complex IsDedekindDomain NumberField NumberField.InfinitePlace NumberField.IsCMField Topology

namespace TauCeti.GlobalNumberFields.HeckeCharacter

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

/-- **The base change of an automorphic character of `U(1)` is unitary**, so its shift vanishes. -/
@[simp]
theorem shift_ofNormOne {χ : normOneIdeles (maximalRealSubfield E) E →ₜ* ℂˣ}
    (hχ : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → χ x = 1) :
    (ofNormOne χ hχ).shift = 0 := by
  refine (shift_eq_zero_iff _).mpr fun c ↦ QuotientGroup.induction_on c fun y ↦ ?_
  rw [ofNormOne_apply_mk]
  exact norm_val_apply_normOneAutomorphicCharacters
    ⟨χ, mem_normOneAutomorphicCharacters_iff.mpr hχ⟩ (ideleDivConj y)

/-- **Analytic continuation and nonvanishing at `s = 1` for a CM norm-one base change.** If `χ` is
an automorphic character of the norm-one torus of a CM field `E` of nonzero weight `e ≠ 0`, then
for every finite set `S` of finite places and every choice of uniformizers `ϖ`, the partial Euler
product `L^S(s, ofNormOne χ hχ)` continues holomorphically at `s = 1` and does not vanish at
`s = 1` or at any real `s ≥ 1`. -/
theorem exists_analyticAt_one_primeEulerProduct_ofNormOne
    {χ : normOneIdeles (maximalRealSubfield E) E →ₜ* ℂˣ}
    (hχ : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → χ x = 1)
    {e : InfinitePlace E → ℤ}
    (he : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      IdeleGroup.toFiniteIdele (𝓞 E) E x.val = 1 →
      (χ x : ℂ) = ∏ w, Completion.extensionEmbedding w (w.ideleInfiniteCoord x.val : w.Completion) ^
        e w)
    (hne : e ≠ 0)
    {ϖ : ∀ v : HeightOneSpectrum (𝓞 E), (v.adicCompletion E)ˣ}
    (hϖ : ∀ v, Valued.v (ϖ v : v.adicCompletion E) = WithZero.exp (-1))
    {S : Set (HeightOneSpectrum (𝓞 E))} (hS : S.Finite) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F 1 ∧ F 1 ≠ 0 ∧
      (∀ᶠ s in 𝓝 (1 : ℂ), 1 < s.re →
        F s = TauCeti.primeEulerProduct
          (Sᶜ.indicator fun v ↦ ((ofNormOne χ hχ).finiteComponent v (ϖ v) : ℂ)) s) ∧
      (∀ s : ℝ, 1 < s →
        F s = TauCeti.primeEulerProduct
          (Sᶜ.indicator fun v ↦ ((ofNormOne χ hχ).finiteComponent v (ϖ v) : ℂ)) s) ∧
      (∀ s : ℝ, 1 ≤ s → F s ≠ 0) := by
  obtain ⟨w, hw⟩ : ∃ w : InfinitePlace E, e w ≠ 0 := Function.ne_iff.mp hne
  have hfreq : (ofNormOne χ hχ).infinityType.complexAngularFrequency
      ⟨w, IsTotallyComplex.isComplex w⟩ ≠ 0 := by
    rw [infinityType_ofNormOne hχ he]
    exact mul_ne_zero two_ne_zero hw
  have hsq : ∃ c : IdeleClassGroup.normOne E, ofNormOne χ hχ c ^ 2 ≠ 1 :=
    exists_apply_pow_normOne_ne_one_of_complexAngularFrequency_ne_zero _ hfreq two_ne_zero
  exact exists_analyticAt_one_primeEulerProduct_ne_zero (shift_ofNormOne hχ) hsq hϖ hS

end TauCeti.GlobalNumberFields.HeckeCharacter
