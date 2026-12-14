/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.Weight
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
public import TauCeti.RingTheory.DedekindDomain.Ideal.Squarefree
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic

/-!
# Characters of the CM norm-one torus tame for a modulus

For a Dedekind domain `R`, an ideal `𝔪` of `R` and characters `ψ_v` of the residue units at the
places `v` of a finite set `Q` of places dividing `𝔪`, the product `x ↦ ∏_{v ∈ Q} ψ_v(x mod v)` is
a character of `(R ⧸ 𝔪)ˣ`.

Let `E` be a CM field with CM type `Φ`, and `U` the ideles of `E` of norm one to the maximal real
subfield. For an ideal `𝔪` of `𝓞_E`, a character `ν : U → S¹` is *tame for `𝔪`* with weight `d`
and character `χ` of `(𝓞_E ⧸ 𝔪)ˣ` if `𝔪 ≠ 𝓞_E` and `ν` has weight `d` and a tame part `ψ` on the
primes dividing `𝔪`, nontrivial at each of them, with `χ(x) = ∏_{v ∣ 𝔪} ψ_v(x mod v)`. The inverse
of `ν` is then tame for `𝔪` with weight `-d` and character `χ⁻¹`, and multiplying `ν` by a
character of weight `d'` with trivial tame part keeps it tame for `𝔪`, with weight `d + d'` and the
same character `χ`.

## Main definitions

* `TauCeti.tamePartCharacter`: the character `x ↦ ∏_{v ∈ Q} ψ_v(x mod v)` of `(R ⧸ 𝔪)ˣ`.
* `TauCeti.CMType.IsTameFor`: `ν` is tame for `𝔪` with weight `d` and character `χ`.

## Main results

* `TauCeti.CMType.isTameFor_iff`: the defining conditions of `IsTameFor`.
* `TauCeti.CMType.HasWeightTamePart.isTameFor`: a tame part on the primes dividing `𝔪`,
  nontrivial at each of them, makes the character tame for `𝔪`.
* `TauCeti.CMType.HasWeightTamePart.isTameFor_prod_asIdeal`: a nontrivial tame part on a nonempty
  finite set `S` of places makes the character tame for `∏_{v ∈ S} v`.
* `TauCeti.CMType.IsTameFor.inv`, `TauCeti.CMType.IsTameFor.mul`: closure under inverses and under
  products with characters of trivial tame part.

## References

* Ported from `New.Modulus.charOfTamePart`, `New.Exchange.IsTameFor`, `New.Exchange.IsTameFor.inv`
  and `New.Exchange.IsTameFor.mul` in `src/Lib/ClassField/HeckeCharacter/TameModulus.lean` of
  [leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis)
  at `bc0e48a9c6` (Apache 2.0), which descends from lsernau/grh-lean.
-/

public section

open NumberField IsDedekindDomain
open TauCeti.GlobalNumberFields

namespace TauCeti

section TamePartCharacter

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- The character `x ↦ ∏_{v ∈ Q} ψ_v(x mod v)` of `(R ⧸ 𝔪)ˣ`, for characters `ψ_v` of the units of
the residue fields of the completions at the places `v ∈ Q`, all of which divide `𝔪`. -/
noncomputable def tamePartCharacter {M : Type*} [CommMonoid M] (𝔪 : Ideal R)
    {Q : Finset (HeightOneSpectrum R)} (hQ : ∀ v ∈ Q, 𝔪 ≤ v.asIdeal)
    (ψ : (v : Q) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers K))ˣ →* M) :
    (R ⧸ 𝔪)ˣ →* M :=
  ∏ v : Q, (ψ v).comp (Units.map (v.val.quotientResidue K (hQ v v.property)).toMonoidHom)

/-- The value of `tamePartCharacter 𝔪 hQ ψ` at `x` is the product over `v ∈ Q` of `ψ_v` at the
residue of `x` at `v`. -/
@[simp]
theorem tamePartCharacter_apply {M : Type*} [CommMonoid M] (𝔪 : Ideal R)
    {Q : Finset (HeightOneSpectrum R)} (hQ : ∀ v ∈ Q, 𝔪 ≤ v.asIdeal)
    (ψ : (v : Q) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers K))ˣ →* M)
    (x : (R ⧸ 𝔪)ˣ) :
    tamePartCharacter 𝔪 hQ ψ x =
      ∏ v : Q, ψ v (Units.map (v.val.quotientResidue K (hQ v v.property)).toMonoidHom x) := by
  simp [tamePartCharacter, MonoidHom.finsetProd_apply]

end TamePartCharacter

namespace CMType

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

/-- A character with weight `d` and a tame part `ψ` on the set `Q` of primes dividing a proper
ideal `𝔪`, nontrivial at each of them, is tame for `𝔪` with weight `d` and the character
`tamePartCharacter 𝔪 _ ψ` of `(𝓞_E ⧸ 𝔪)ˣ`. -/
theorem HasWeightTamePart.isTameFor {Q : Finset (HeightOneSpectrum (𝓞 E))}
    {ψ : (v : Q) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle}
    (h : Φ.HasWeightTamePart d ψ ν) (hψ : ∀ v, ψ v ≠ 1) (hQ : ∀ v, v ∈ Q ↔ 𝔪 ≤ v.asIdeal)
    (h𝔪 : 𝔪 ≠ ⊤) : Φ.IsTameFor 𝔪 ν d (tamePartCharacter 𝔪 (fun v hv ↦ (hQ v).1 hv) ψ) :=
  isTameFor_iff.2 ⟨h𝔪, Q, hQ, ψ, h, hψ, rfl⟩

/-- A character with a tame part `ψ` on a nonempty finite set `S` of places, nontrivial at each of
them, is tame for the modulus `∏_{v ∈ S} v`, with the character `x ↦ ∏_{v ∈ S} ψ_v(x mod v)`: the
primes dividing `∏_{v ∈ S} v` are the places of `S`. -/
theorem HasWeightTamePart.isTameFor_prod_asIdeal {S : Finset (HeightOneSpectrum (𝓞 E))}
    {ψ : (v : S) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle}
    (h : Φ.HasWeightTamePart d ψ ν) (hψ : ∀ v, ψ v ≠ 1) (hS : S.Nonempty) :
    Φ.IsTameFor (∏ v ∈ S, v.asIdeal) ν d
      (tamePartCharacter _ (fun _ hv ↦ HeightOneSpectrum.prod_asIdeal_le_asIdeal_iff.2 hv) ψ) := by
  obtain ⟨v, hv⟩ := hS
  exact h.isTameFor hψ (fun _ ↦ HeightOneSpectrum.prod_asIdeal_le_asIdeal_iff.symm) fun htop ↦
    v.isPrime.ne_top (top_le_iff.1 (htop ▸ HeightOneSpectrum.prod_asIdeal_le_asIdeal_iff.2 hv))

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
  simp

/-- If `ν` is tame for `𝔪` with weight `d` and character `χ`, and `ν'` has weight `d'` and trivial
tame part, then `ν ν'` is tame for `𝔪` with weight `d + d'` and character `χ`. -/
theorem mul (h : Φ.IsTameFor 𝔪 ν d χ) {ν' : U →ₜ* Circle} {d' : InfinitePlace E → ℤ}
    (h' : Φ.HasWeightTamePart (Q := ∅) d' 1 ν') : Φ.IsTameFor 𝔪 (ν * ν') (d + d') χ := by
  obtain ⟨h𝔪, Q, hQ, ψ, hν, hψ, rfl⟩ := isTameFor_iff.1 h
  refine isTameFor_iff.2 ⟨h𝔪, Q, hQ, ψ, ?_, hψ, rfl⟩
  simpa using hν.mul (ψ' := 1) (hasWeightTamePart_iff.2 fun x hx ↦ by simpa using h'.apply x hx)

end IsTameFor

end CMType

end TauCeti
