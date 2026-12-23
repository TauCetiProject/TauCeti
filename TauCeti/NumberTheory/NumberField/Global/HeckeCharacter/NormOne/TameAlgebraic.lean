/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.Restriction

/-!
# Tame algebraic characters of the norm-one torus

Let `E` be a CM field with a CM type `Φ`. An automorphic character `a` of the norm-one torus
`U(1)` of `E` is **tame algebraic** (`TauCeti.CMType.IsTameAlgebraic`) if it is the automorphic
character of a circle-valued character of the norm-one ideles that has a weight `e` and a tame
part on a finite set of places, in the sense of `TauCeti.CMType.HasWeightTamePart`.

## Main results

* `TauCeti.CMType.HasWeightTamePart.isTameAlgebraic`: a circle-valued character with a weight
  and a tame part, trivial on the principal norm-one ideles, gives a tame algebraic character.
* `TauCeti.CMType.isTameAlgebraic_one`, `TauCeti.CMType.IsTameAlgebraic.mul`,
  `TauCeti.CMType.IsTameAlgebraic.inv`, `TauCeti.CMType.IsTameAlgebraic.pow` and
  `TauCeti.CMType.IsTameAlgebraic.zpow`: the tame algebraic characters form a subgroup.
* `TauCeti.CMType.IsTameAlgebraic.exists_weight`: a tame algebraic character is the weight
  character of some `e` on the norm-one ideles with trivial finite part.
* `TauCeti.CMType.isTameAlgebraic_normOneAutomorphicRestriction`: the restriction to `U(1)` of
  a Hecke character splitting for `Φ` is tame algebraic.

## Attribution

The notion is the hypothesis on the characters of the kernels in
`New.Rows.IsModKernelScale` in `src/New/UpperBound/Kernels/DefiniteKernelSize.lean`, and the closure
properties are used in `src/New/OneLift/ComparisonOperator/FirstFactors.lean`, of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0;
descended from https://github.com/lsernau/grh-lean). There the characters are given by their
weight and tame part directly; here they are automorphic characters of `U(1)`.
-/

@[expose] public section

open IsDedekindDomain NumberField
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter

namespace TauCeti.CMType

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

local notation "U" => MonoidHom.ker
  (ContinuousMonoidHom.toMonoidHom (ideleNormMap (maximalRealSubfield E) E))

/-- An automorphic character `a` of `U(1)` is **tame algebraic** for the CM type `Φ` if it is the
automorphic character of a circle-valued character `χ` of the norm-one ideles, trivial on the
principal ones, with a weight `e` and a tame part `ψ` on a finite set `Q` of places. -/
def IsTameAlgebraic (Φ : CMType E) (a : normOneAutomorphicCharacters E) : Prop :=
  ∃ (Q : Finset (HeightOneSpectrum (𝓞 E))) (e : InfinitePlace E → ℤ)
    (ψ : (v : Q) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle)
    (χ : U →ₜ* Circle)
    (hχ : ∀ x : U, x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → χ x = 1),
    Φ.HasWeightTamePart e ψ χ ∧ circleNormOneAutomorphicCharacter χ hχ = a

variable {Φ : CMType E}

/-- A circle-valued character with a weight and a tame part, trivial on the principal norm-one
ideles, gives a tame algebraic character. -/
theorem HasWeightTamePart.isTameAlgebraic {Q : Finset (HeightOneSpectrum (𝓞 E))}
    {e : InfinitePlace E → ℤ}
    {ψ : (v : Q) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle}
    {χ : U →ₜ* Circle} (h : Φ.HasWeightTamePart e ψ χ)
    (hχ : ∀ x : U, x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → χ x = 1) :
    Φ.IsTameAlgebraic (circleNormOneAutomorphicCharacter χ hχ) :=
  ⟨Q, e, ψ, χ, hχ, h, rfl⟩

/-- The trivial character is tame algebraic. -/
theorem isTameAlgebraic_one : Φ.IsTameAlgebraic 1 := by
  refine ⟨∅, 0, 1, 1, fun _ _ ↦ rfl, hasWeightTamePart_one, ?_⟩
  exact Subtype.ext (ContinuousMonoidHom.ext fun x ↦ Units.ext (by simp))

namespace IsTameAlgebraic

variable {a b : normOneAutomorphicCharacters E}

/-- Products of tame algebraic characters are tame algebraic. -/
theorem mul (ha : Φ.IsTameAlgebraic a) (hb : Φ.IsTameAlgebraic b) :
    Φ.IsTameAlgebraic (a * b) := by
  obtain ⟨Q, e, ψ, χ, hχ, h, rfl⟩ := ha
  obtain ⟨Q', e', ψ', χ', hχ', h', rfl⟩ := hb
  refine ⟨_, _, _, χ * χ', fun x hx ↦ by simp [hχ x hx, hχ' x hx], h.mul_union h', ?_⟩
  exact Subtype.ext (ContinuousMonoidHom.ext fun x ↦ Units.ext (by simp))

/-- Inverses of tame algebraic characters are tame algebraic. -/
theorem inv (ha : Φ.IsTameAlgebraic a) : Φ.IsTameAlgebraic a⁻¹ := by
  obtain ⟨Q, e, ψ, χ, hχ, h, rfl⟩ := ha
  refine ⟨Q, _, _, χ⁻¹, fun x hx ↦ by simp [hχ x hx], h.inv, ?_⟩
  exact Subtype.ext (ContinuousMonoidHom.ext fun x ↦ Units.ext (by simp))

/-- Powers of tame algebraic characters are tame algebraic. -/
theorem pow (ha : Φ.IsTameAlgebraic a) (n : ℕ) : Φ.IsTameAlgebraic (a ^ n) := by
  induction n with
  | zero => simpa using isTameAlgebraic_one
  | succ n ih => simpa [pow_succ] using ih.mul ha

/-- Integer powers of tame algebraic characters are tame algebraic. -/
theorem zpow (ha : Φ.IsTameAlgebraic a) (n : ℤ) : Φ.IsTameAlgebraic (a ^ n) := by
  cases n with
  | ofNat n => simpa using ha.pow n
  | negSucc n => simpa using (ha.pow (n + 1)).inv

/-- **The weight of a tame algebraic character.** A tame algebraic character is the weight
character of some `e` on the norm-one ideles with trivial finite part. -/
theorem exists_weight (ha : Φ.IsTameAlgebraic a) :
    ∃ e : InfinitePlace E → ℤ, ∀ u : U, IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1 →
      (a.val u : ℂ) = Φ.normOneWeightCharacter e u := by
  obtain ⟨Q, e, ψ, χ, hχ, h, rfl⟩ := ha
  exact ⟨e, fun u hu ↦ by
    rw [coe_circleNormOneAutomorphicCharacter_apply, h.apply_of_toFiniteIdele_eq_one u hu]⟩

end IsTameAlgebraic

/-- The restriction to `U(1)` of a Hecke character splitting for `Φ` is tame algebraic. -/
theorem isTameAlgebraic_normOneAutomorphicRestriction {υ : HeckeCharacter E}
    (hυ : υ.IsSplitting Φ) : Φ.IsTameAlgebraic (normOneAutomorphicRestriction υ) := by
  refine ⟨∅, 1, 1, υ.normOneRestriction, υ.normOneRestriction_apply_of_mem_principalSubgroup,
    hυ.hasWeightTamePart_normOneRestriction, ?_⟩
  exact Subtype.ext (ContinuousMonoidHom.ext fun x ↦
    (circleNormOneAutomorphicCharacter_apply _ _ x).trans
      (normOneAutomorphicRestriction_apply_eq_toUnits υ x).symm)

end TauCeti.CMType
