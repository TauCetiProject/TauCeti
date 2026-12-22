/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.PartialLValue
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.Conductor

/-!
# Partial L-values of characters with a weight through a CM type

Let `E` be a CM field with a CM type `Φ`, and let `ν` be a character of the norm-one ideles that is
trivial on the principal ones and is the weight character of `e ≠ 0` through `Φ` on the norm-one
ideles with trivial finite part. Read through the default embeddings of the infinite places, the
exponents of `ν` there are those of `e` up to sign (`TauCeti.CMType.weightToDefault`), so they are
not all zero. Hence the partial L-values of `ν` do not vanish at real `z ≥ 1`, and the products
`L_*(S, ν, e)` and the one-step factors are positive. A character with a weight and a tame part
(`TauCeti.CMType.HasWeightTamePart`) satisfies the hypothesis by
`TauCeti.CMType.HasWeightTamePart.apply_of_toFiniteIdele_eq_one`.

## Main results

* `TauCeti.CMType.normOnePartialLValue_ne_zero`: the partial L-values are not zero.
* `TauCeti.CMType.normOnePartialLValueProd_pos`, `TauCeti.CMType.normOnePartialLValueProdInt_pos`,
  `TauCeti.CMType.normOnePartialLSharp_pos`: the products made from them are positive.

## References

Adapted from `New.Exchange.SplitTameChar.L_ne_zero`, `New.Exchange.lSharp_pos`,
`New.Exchange.lValueProd_pos` and `New.Exchange.lValueProdInt_pos` in
`src/Lib/SiegelWeil/Tower/FiniteTateIntegral.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). There the character is split tame and the
removed places are the ramified ones; here only the values on the ideles with trivial finite part
are used, the weight only has to be nonzero, and any finite set of places is removed.
-/

public section

open IsDedekindDomain NumberField NumberField.InfinitePlace
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter

namespace TauCeti.CMType

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E}
  {e : InfinitePlace E → ℤ} {ν : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle}
  (hw : ∀ x : normOneIdeles (maximalRealSubfield E) E,
    IdeleGroup.toFiniteIdele (𝓞 E) E x.val = 1 → ν x = Φ.normOneWeightCharacter e x)
  (he : e ≠ 0)
  (hν : ∀ x : normOneIdeles (maximalRealSubfield E) E,
    x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → ν x = 1)
  {ϖ : ∀ v : HeightOneSpectrum (𝓞 E), (v.adicCompletion E)ˣ}
  (hϖ : ∀ v, Valued.v (ϖ v : v.adicCompletion E) = WithZero.exp (-1))
  {S : Set (HeightOneSpectrum (𝓞 E))} (hS : S.Finite)

include hw he hϖ hS

/-- For a character `ν` trivial on the principal norm-one ideles that is the weight character of
`e ≠ 0` on the norm-one ideles with trivial finite part, uniformizers `ϖ` and a finite set `S` of
places, the partial L-value `L^S(z, ν)` is not zero, in particular at every real `z ≥ 1`. -/
theorem normOnePartialLValue_ne_zero (z : ℝ) :
    normOnePartialLValue (circleNormOneAutomorphicCharacter ν hν) ϖ S z ≠ 0 :=
  HeckeCharacter.normOnePartialLValue_ne_zero
    (coe_circleNormOneAutomorphicCharacter_of_toFiniteIdele_eq_one hw hν)
    ((map_ne_zero_iff _ Φ.weightToDefault.injective).2 he) hϖ hS z

/-- For a character `ν` trivial on the principal norm-one ideles that is the weight character of
`e ≠ 0` on the norm-one ideles with trivial finite part, uniformizers `ϖ` and a finite set `S` of
places, `L_*(S, ν, k) > 0` for every `k ∈ ℕ`. -/
theorem normOnePartialLValueProd_pos (k : ℕ) :
    0 < normOnePartialLValueProd (circleNormOneAutomorphicCharacter ν hν) ϖ S k :=
  HeckeCharacter.normOnePartialLValueProd_pos
    (coe_circleNormOneAutomorphicCharacter_of_toFiniteIdele_eq_one hw hν)
    ((map_ne_zero_iff _ Φ.weightToDefault.injective).2 he) hϖ hS k

/-- For a character `ν` trivial on the principal norm-one ideles that is the weight character of
`e ≠ 0` on the norm-one ideles with trivial finite part, uniformizers `ϖ` and a finite set `S` of
places, `L_*(S, ν, k) > 0` for every integer `k`. -/
theorem normOnePartialLValueProdInt_pos (k : ℤ) :
    0 < normOnePartialLValueProdInt (circleNormOneAutomorphicCharacter ν hν) ϖ S k :=
  HeckeCharacter.normOnePartialLValueProdInt_pos
    (coe_circleNormOneAutomorphicCharacter_of_toFiniteIdele_eq_one hw hν)
    ((map_ne_zero_iff _ Φ.weightToDefault.injective).2 he) hϖ hS k

/-- For a character `ν` trivial on the principal norm-one ideles that is the weight character of
`e ≠ 0` on the norm-one ideles with trivial finite part, uniformizers `ϖ` and a finite set `S` of
places, the one-step factor `L♯(S, ν, z)` is positive for every real `z`, in particular for
`z ≥ 1`. -/
theorem normOnePartialLSharp_pos (z : ℝ) :
    0 < normOnePartialLSharp (circleNormOneAutomorphicCharacter ν hν) ϖ S z :=
  HeckeCharacter.normOnePartialLSharp_pos
    (coe_circleNormOneAutomorphicCharacter_of_toFiniteIdele_eq_one hw hν)
    ((map_ne_zero_iff _ Φ.weightToDefault.injective).2 he) hϖ hS z

end TauCeti.CMType
