/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.PartialLValue
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.Weight

/-!
# Partial L-values of characters with a weight and a tame part

Let `E` be a CM field with a CM type `Φ`, and let `ν` be a character of the norm-one ideles that is
trivial on the principal ones and has a weight `e ≠ 0` and a tame part in the sense of
`TauCeti.CMType.HasWeightTamePart`. On the norm-one ideles with trivial finite part, `ν` is a
product of powers of the coordinates, read through the embeddings of `Φ`. Read through the default
embeddings of the infinite places, the exponents are those of `e` up to sign
(`TauCeti.CMType.weightToDefault`), so they are not all zero. Hence the partial L-values of `ν` do
not vanish at real `z ≥ 1`, and the products `L_*(S, ν, e)` and the one-step factors are positive.

## Main results

* `TauCeti.CMType.HasWeightTamePart.coe_circleNormOneAutomorphicCharacter_of_toFiniteIdele_eq_one`:
  the values of `ν` on the norm-one ideles with trivial finite part, through the default embeddings.
* `TauCeti.CMType.HasWeightTamePart.normOnePartialLValue_ne_zero`,
  `TauCeti.CMType.HasWeightTamePart.normOnePartialLValueProd_pos`,
  `TauCeti.CMType.HasWeightTamePart.normOnePartialLValueProdInt_pos`,
  `TauCeti.CMType.HasWeightTamePart.normOnePartialLSharp_pos`: the partial L-values are not zero,
  and the products made from them are positive.

## References

Adapted from `New.Exchange.SplitTameChar.L_ne_zero`, `New.Exchange.lSharp_pos`,
`New.Exchange.lValueProd_pos` and `New.Exchange.lValueProdInt_pos` in
`src/Lib/SiegelWeil/Tower/FiniteTateIntegral.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). There the character is split tame and the
removed places are the ramified ones; here the weight only has to be nonzero, and any finite set of
places is removed.
-/

public section

open IsDedekindDomain NumberField NumberField.InfinitePlace
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter

namespace TauCeti.CMType.HasWeightTamePart

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E}
  {Q : Finset (HeightOneSpectrum (𝓞 E))} {e : InfinitePlace E → ℤ}
  {ψ : (v : Q) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle}
  {ν : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle}

/-- On a norm-one idele `x` with trivial finite part, a character of weight `e` that is trivial on
the principal norm-one ideles, read as an automorphic character of `U(1)`, is the product over the
infinite places `w` of the powers of the coordinates of `x`, read through the default embeddings,
with exponent `e w` if the default embedding of `w` is in `Φ` and `-e w` if not. -/
theorem coe_circleNormOneAutomorphicCharacter_of_toFiniteIdele_eq_one
    (h : Φ.HasWeightTamePart e ψ ν)
    (hν : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → ν x = 1)
    (x : normOneIdeles (maximalRealSubfield E) E)
    (hx : IdeleGroup.toFiniteIdele (𝓞 E) E x.val = 1) :
    ((circleNormOneAutomorphicCharacter ν hν).val x : ℂ) =
      ∏ w, Completion.extensionEmbedding w
        (w.ideleInfiniteCoord x.val : w.Completion) ^ Φ.weightToDefault e w := by
  rw [coe_circleNormOneAutomorphicCharacter_apply, h.apply_of_toFiniteIdele_eq_one x hx,
    normOneWeightCharacter_def, GlobalNumberFields.normOneWeightCharacter_apply]
  exact (map_prod Circle.coeHom _ _).trans (Finset.prod_congr rfl fun w _ ↦
    (Circle.coe_zpow _ _).trans (congrArg (· ^ _) (coe_normOneCircleCoord w x)))

variable (h : Φ.HasWeightTamePart e ψ ν) (he : e ≠ 0)
  (hν : ∀ x : normOneIdeles (maximalRealSubfield E) E,
    x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → ν x = 1)
  {ϖ : ∀ v : HeightOneSpectrum (𝓞 E), (v.adicCompletion E)ˣ}
  (hϖ : ∀ v, Valued.v (ϖ v : v.adicCompletion E) = WithZero.exp (-1))
  {S : Set (HeightOneSpectrum (𝓞 E))} (hS : S.Finite)

include h he hϖ hS

/-- For a character `ν` of weight `e ≠ 0` with a tame part, trivial on the principal norm-one
ideles, uniformizers `ϖ` and a finite set `S` of places, the partial L-value `L^S(z, ν)` is not
zero, in particular at every real `z ≥ 1`. -/
theorem normOnePartialLValue_ne_zero (z : ℝ) :
    normOnePartialLValue (circleNormOneAutomorphicCharacter ν hν) ϖ S z ≠ 0 :=
  HeckeCharacter.normOnePartialLValue_ne_zero
    (h.coe_circleNormOneAutomorphicCharacter_of_toFiniteIdele_eq_one hν)
    ((map_ne_zero_iff _ Φ.weightToDefault.injective).2 he) hϖ hS z

/-- For a character `ν` of weight `e ≠ 0` with a tame part, trivial on the principal norm-one
ideles, uniformizers `ϖ` and a finite set `S` of places, `L_*(S, ν, k) > 0` for every `k ∈ ℕ`. -/
theorem normOnePartialLValueProd_pos (k : ℕ) :
    0 < normOnePartialLValueProd (circleNormOneAutomorphicCharacter ν hν) ϖ S k :=
  HeckeCharacter.normOnePartialLValueProd_pos
    (h.coe_circleNormOneAutomorphicCharacter_of_toFiniteIdele_eq_one hν)
    ((map_ne_zero_iff _ Φ.weightToDefault.injective).2 he) hϖ hS k

/-- For a character `ν` of weight `e ≠ 0` with a tame part, trivial on the principal norm-one
ideles, uniformizers `ϖ` and a finite set `S` of places, `L_*(S, ν, k) > 0` for every integer
`k`. -/
theorem normOnePartialLValueProdInt_pos (k : ℤ) :
    0 < normOnePartialLValueProdInt (circleNormOneAutomorphicCharacter ν hν) ϖ S k :=
  HeckeCharacter.normOnePartialLValueProdInt_pos
    (h.coe_circleNormOneAutomorphicCharacter_of_toFiniteIdele_eq_one hν)
    ((map_ne_zero_iff _ Φ.weightToDefault.injective).2 he) hϖ hS k

/-- For a character `ν` of weight `e ≠ 0` with a tame part, trivial on the principal norm-one
ideles, uniformizers `ϖ` and a finite set `S` of places, the one-step factor `L♯(S, ν, z)` is
positive for every real `z`, in particular for `z ≥ 1`. -/
theorem normOnePartialLSharp_pos (z : ℝ) :
    0 < normOnePartialLSharp (circleNormOneAutomorphicCharacter ν hν) ϖ S z :=
  HeckeCharacter.normOnePartialLSharp_pos
    (h.coe_circleNormOneAutomorphicCharacter_of_toFiniteIdele_eq_one hν)
    ((map_ne_zero_iff _ Φ.weightToDefault.injective).2 he) hϖ hS z

end TauCeti.CMType.HasWeightTamePart
