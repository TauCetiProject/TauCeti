/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.BaseChange
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.Weight
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.Conductor
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.InfinityType

/-!
# The base change of a character with a weight at the infinite ideles

Let `E` be a CM field with a CM type `Φ` and `ν` an automorphic character of the norm-one torus
that is the weight character of `μ` on the norm-one ideles with trivial finite part. This file
evaluates the base change `x ↦ ν(x / conj x)` of `ν`
(`TauCeti.GlobalNumberFields.HeckeCharacter.ofNormOneHom`) at an idele `x` with trivial finite
part, in the coordinates `x_w` of `Φ`: it is `∏_w (x_w / |x_w|)^{2 μ_w}`.

## Main results

* `TauCeti.CMType.coe_ofNormOneHom_mk_ofInfiniteIdele`: the base change of a character of weight
  `μ` at an infinite idele.

## References

In `src/Lib/SiegelWeil/Tower/LargeSideConstantTerm.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean), this product is the angular factor of the cone
kernel `New.Exchange.coneKernel`.
-/

public section

open NumberField TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing

namespace TauCeti.CMType

variable {E : Type} [Field E] [NumberField E] [IsCMField E] (Φ : CMType E)

/-- **The base change of a character of weight `μ` at an infinite idele**: for `ν` trivial on
the principal norm-one ideles and equal to the weight character of `μ` on the norm-one ideles with
trivial finite part, the base change `ν(x / conj x)` at an idele `x` with trivial finite part is
`∏_w (Φ_w(x_w) / |Φ_w(x_w)|)^{2 μ_w}`. -/
theorem coe_ofNormOneHom_mk_ofInfiniteIdele {μ : InfinitePlace E → ℤ}
    {ν : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle}
    (h : ∀ u : normOneIdeles (maximalRealSubfield E) E,
      IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1 → ν u = Φ.normOneWeightCharacter μ u)
    (hprin : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → ν x = 1)
    (x : (InfiniteAdeleRing E)ˣ) :
    ((ofNormOneHom (circleNormOneAutomorphicCharacter ν hprin)
        (QuotientGroup.mk (IdeleGroup.ofInfiniteIdele (𝓞 E) E x)) : ℂˣ) : ℂ) =
      ∏ w, (Φ.infiniteAdeleToComplex w x / ‖Φ.infiniteAdeleToComplex w x‖) ^ (2 * μ w) := by
  rw [ofNormOneHom_apply, ofNormOne_apply_mk_of_toFiniteIdele_eq_one _
    (coe_circleNormOneAutomorphicCharacter_apply_of_toFiniteIdele_eq_one h hprin) _
    (IdeleGroup.toFiniteIdele_ofInfiniteIdele (𝓞 E) E x)]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  simp only [InfinitePlace.coe_ideleInfiniteCoord, IdeleGroup.coe_ofInfiniteIdele,
    infiniteAdeleToComplex_apply, Φ.completionEmbedding_def, weightToDefault_apply]
  split_ifs
  · rfl
  · -- at a place outside `Φ`, conjugation inverts the unit `z / |z|`
    set z := InfinitePlace.Completion.extensionEmbedding w ((x : InfiniteAdeleRing E) w)
    have hxw : (x : InfiniteAdeleRing E) w ≠ 0 := fun h ↦ by
      simpa [h] using congrArg (· w) x.mul_inv
    have hz : z ≠ 0 := (map_ne_zero _).2 hxw
    have hu : ‖z / (‖z‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.2 hz)]
    have key : starRingEnd ℂ z / (‖starRingEnd ℂ z‖ : ℂ) = (z / (‖z‖ : ℂ))⁻¹ := by
      rw [Complex.inv_eq_conj hu, map_div₀, Complex.conj_ofReal, Complex.norm_conj]
    rw [RingHom.comp_apply, key, inv_zpow, mul_neg, zpow_neg]

end TauCeti.CMType
