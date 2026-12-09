/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.Weight
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.QuotientResidue
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic

/-!
# Characters of the CM norm-one torus tame for a modulus

Let `E` be a CM field with CM type `Φ`, and `U` the ideles of `E` of norm one to the maximal real
subfield. For an ideal `𝔪` of `𝓞_E`, a character `ν : U → S¹` is *tame for `𝔪`* with weight `d`
and character `χ` of `(𝓞_E ⧸ 𝔪)ˣ` if `𝔪 ≠ 𝓞_E` and `ν` has weight `d` and a tame part `ψ` on the
primes dividing `𝔪`, nontrivial at each of them, with `χ(x) = ∏_{v ∣ 𝔪} ψ_v(x mod v)`. The inverse
of `ν` is then tame for `𝔪` with weight `-d` and character `χ⁻¹`, and multiplying `ν` by a
character of weight `d'` with trivial tame part keeps it tame for `𝔪`, with weight `d + d'` and the
same character `χ`.

## Main definitions

* `TauCeti.CMType.IsTameFor`: `ν` is tame for `𝔪` with weight `d` and character `χ`.

## Main results

* `TauCeti.CMType.isTameFor_iff`: the defining conditions of `IsTameFor`.
* `TauCeti.CMType.IsTameFor.inv`, `TauCeti.CMType.IsTameFor.mul`: closure under inverses and under
  products with characters of trivial tame part.

## References

* Ported from `New.Exchange.IsTameFor`, `New.Exchange.IsTameFor.inv` and
  `New.Exchange.IsTameFor.mul` in `src/Lib/ClassField/HeckeCharacter/TameModulus.lean` of
  [leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis)
  at `bc0e48a9c6` (Apache 2.0), which descends from lsernau/grh-lean.
-/

public section

open NumberField IsDedekindDomain
open TauCeti.GlobalNumberFields

namespace TauCeti.CMType

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E}

local notation "U" => MonoidHom.ker
  (ContinuousMonoidHom.toMonoidHom (ideleNormMap (maximalRealSubfield E) E))

/-- The character `ν` of the norm-one ideles is **tame for `𝔪`** with weight `d` and character `χ`
of `(𝓞_E ⧸ 𝔪)ˣ`: `𝔪 ≠ 𝓞_E`, and `ν` has weight `d` and a tame part `ψ` on the set `Q` of primes
dividing `𝔪`, with `ψ_v ≠ 1` for every `v ∈ Q`, such that `χ(x) = ∏_{v ∈ Q} ψ_v(x mod v)`. -/
def IsTameFor (Φ : CMType E) (𝔪 : Ideal (𝓞 E)) (ν : U →ₜ* Circle) (d : InfinitePlace E → ℤ)
    (χ : (𝓞 E ⧸ 𝔪)ˣ →* Circle) : Prop :=
  𝔪 ≠ ⊤ ∧ ∃ (Q : Finset (HeightOneSpectrum (𝓞 E))) (hQ : ∀ v, v ∈ Q ↔ 𝔪 ≤ v.asIdeal)
    (ψ : (v : Q) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle),
    Φ.HasWeightTamePart d ψ ν ∧ (∀ v, ψ v ≠ 1) ∧
      χ = tamePartCharacter 𝔪 (fun v hv ↦ (hQ v).1 hv) ψ

variable {𝔪 : Ideal (𝓞 E)}
  {ν : MonoidHom.ker (ContinuousMonoidHom.toMonoidHom (ideleNormMap (maximalRealSubfield E) E)) →ₜ*
    Circle} {d : InfinitePlace E → ℤ}
  {χ : (𝓞 E ⧸ 𝔪)ˣ →* Circle}

/-- `ν` is tame for `𝔪` with weight `d` and character `χ` exactly when `𝔪 ≠ 𝓞_E` and there is a
tame part `ψ` of `ν` of weight `d` on the set `Q` of primes dividing `𝔪`, nontrivial at each of
them, with `χ = tamePartCharacter 𝔪 _ ψ`. -/
theorem isTameFor_iff : Φ.IsTameFor 𝔪 ν d χ ↔
    𝔪 ≠ ⊤ ∧ ∃ (Q : Finset (HeightOneSpectrum (𝓞 E))) (hQ : ∀ v, v ∈ Q ↔ 𝔪 ≤ v.asIdeal)
      (ψ : (v : Q) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle),
      Φ.HasWeightTamePart d ψ ν ∧ (∀ v, ψ v ≠ 1) ∧
        χ = tamePartCharacter 𝔪 (fun v hv ↦ (hQ v).1 hv) ψ :=
  Iff.rfl

namespace IsTameFor

/-- If some character is tame for `𝔪`, then `𝔪 ≠ 0`. -/
theorem ne_bot (h : Φ.IsTameFor 𝔪 ν d χ) : 𝔪 ≠ ⊥ := by
  rintro rfl
  obtain ⟨-, Q, hQ, -⟩ := isTameFor_iff.1 h
  exact Set.infinite_univ (Q.finite_toSet.subset fun v _ ↦ (hQ v).2 bot_le)

/-- If `ν` is tame for `𝔪` with weight `d` and character `χ`, then `ν⁻¹` is tame for `𝔪` with
weight `-d` and character `χ⁻¹`. -/
theorem inv (h : Φ.IsTameFor 𝔪 ν d χ) : Φ.IsTameFor 𝔪 ν⁻¹ (-d) χ⁻¹ := by
  obtain ⟨h𝔪, Q, hQ, ψ, hν, hψ, rfl⟩ := isTameFor_iff.1 h
  refine isTameFor_iff.2 ⟨h𝔪, Q, hQ, ψ⁻¹, hν.inv, fun v ↦ inv_ne_one.2 (hψ v), ?_⟩
  ext x
  simp [tamePartCharacter_apply]

/-- If `ν` is tame for `𝔪` with weight `d` and character `χ`, and `ν'` has weight `d'` and trivial
tame part, then `ν ν'` is tame for `𝔪` with weight `d + d'` and character `χ`. -/
theorem mul (h : Φ.IsTameFor 𝔪 ν d χ) {ν' : U →ₜ* Circle} {d' : InfinitePlace E → ℤ}
    (h' : Φ.HasWeightTamePart (Q := ∅) d' 1 ν') : Φ.IsTameFor 𝔪 (ν * ν') (d + d') χ := by
  obtain ⟨h𝔪, Q, hQ, ψ, hν, hψ, rfl⟩ := isTameFor_iff.1 h
  refine isTameFor_iff.2 ⟨h𝔪, Q, hQ, ψ, ?_, hψ, rfl⟩
  simpa using hν.mul (ψ' := 1) (hasWeightTamePart_iff.2 fun x hx ↦ by simpa using h'.apply x hx)

end IsTameFor

end TauCeti.CMType
