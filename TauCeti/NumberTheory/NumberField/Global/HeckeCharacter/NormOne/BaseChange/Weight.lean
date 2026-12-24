/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.BaseChange
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.Weight
import TauCeti.NumberTheory.NumberField.Global.Ideles.CM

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
  have hdiv : (ideleDivConj (IdeleGroup.ofInfiniteIdele (𝓞 E) E x)).val =
      IdeleGroup.ofInfiniteIdele (𝓞 E) E (x / star x) := by
    rw [coe_ideleDivConj_apply, ← ofInfiniteIdele_star, ← map_div]
  rw [ofNormOneHom_apply_mk, coe_circleNormOneAutomorphicCharacter_apply,
    h _ (by rw [hdiv, IdeleGroup.toFiniteIdele_ofInfiniteIdele]),
    coe_normOneWeightCharacter_apply]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  have hc := InfinitePlace.extensionEmbedding_ideleInfiniteCoord_ideleDivConj w
    (IdeleGroup.ofInfiniteIdele (𝓞 E) E x)
  rw [zpow_mul, zpow_ofNat, infiniteAdeleToComplex_apply]
  congr 1
  simp only [InfinitePlace.coe_ideleInfiniteCoord, IdeleGroup.coe_ofInfiniteIdele] at hc ⊢
  rw [Φ.completionEmbedding_def]
  split_ifs
  · exact hc
  · rw [RingHom.comp_apply, RingHom.comp_apply, hc, map_pow, map_div₀, Complex.conj_ofReal,
      RCLike.norm_conj]

end TauCeti.CMType
