/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.FinitePlace
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.TameModulus
public import TauCeti.RingTheory.DedekindDomain.Ideal.Squarefree

/-!
# Split tame characters of the CM norm-one torus

Let `E` be a CM field with CM type `Φ`, and `U` the ideles of `E` of norm one to the maximal real
subfield. A character `ν : U → S¹` trivial on the principal norm-one ideles, that is a character of
`[U(1)]`, is *split tame* of weight `e` with tame part `ψ` on a finite set `S` of finite places
(`TauCeti.CMType.IsSplitTame`) if `ν` has weight `e` and tame part `ψ` on `S`, every `ψ_v` is
nontrivial, `S` is nonempty and contains no place together with its conjugate, and every
component of `e` is positive. So `ν` is tame at the places of `S` and unramified off `S`, and the
places of `S` are split (`TauCeti.CMType.IsSplitTame.conjPlace_ne`).

A split tame character is tame for the modulus `∏_{v ∈ S} v`, with the character
`x ↦ ∏_{v ∈ S} ψ_v(x mod v)` of `(𝓞_E ⧸ ∏_{v ∈ S} v)ˣ` (`TauCeti.CMType.IsSplitTame.isTameFor`).

## Main definitions

* `TauCeti.CMType.IsSplitTame`: `ν` is split tame of weight `e` with tame part `ψ`.

## Main results

* `TauCeti.CMType.IsSplitTame.conjPlace_ne`: the places of `S` are split.
* `TauCeti.CMType.IsSplitTame.isTameFor`: a split tame character is tame for `∏_{v ∈ S} v`.

## References

* Adapted from `New.Exchange.SplitTameChar` in
  `src/Lib/ClassField/HeckeCharacter/SplitTameCharacters.lean` of
  [leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis)
  at `bc0e48a9c6` (Apache 2.0), which descends from lsernau/grh-lean. There the character and its
  tame part are bundled in a structure, with the tame part defined at every finite place and
  nontrivial exactly on `S`; here the tame part is indexed by `S`, as in
  `TauCeti.CMType.HasWeightTamePart`, and the notion is a predicate.
-/

public section

open NumberField IsDedekindDomain
open TauCeti.GlobalNumberFields

namespace TauCeti.CMType

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E}
  {e : InfinitePlace E → ℤ} {S : Finset (HeightOneSpectrum (𝓞 E))}

local notation "U" => MonoidHom.ker
  (ContinuousMonoidHom.toMonoidHom (ideleNormMap (maximalRealSubfield E) E))

variable (Φ e) in
/-- `ν` is **split tame** of weight `e` with tame part `ψ` on the finite set `S` of finite places:
`ν` is trivial on the principal norm-one ideles, has weight `e` and tame part `ψ` on `S`, every
`ψ_v` is nontrivial, `S` is nonempty and contains no place together with its conjugate, and every
component of `e` is positive. -/
structure IsSplitTame
    (ψ : (v : S) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle)
    (ν : U →ₜ* Circle) : Prop where
  /-- `ν` is trivial on the principal norm-one ideles. -/
  apply_principal (x : U) (hx : x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E) : ν x = 1
  /-- `ν` has weight `e` and tame part `ψ` on `S`. -/
  hasWeightTamePart : Φ.HasWeightTamePart e ψ ν
  /-- Every residue character `ψ_v`, `v ∈ S`, is nontrivial. -/
  ne_one (v : S) : ψ v ≠ 1
  /-- At least one place is ramified. -/
  nonempty : S.Nonempty
  /-- No place of `S` has its conjugate in `S`. -/
  conjPlace_notMem : ∀ v ∈ S, v.conjPlace ∉ S
  /-- Every component of the weight is positive. -/
  weight_pos (τ : InfinitePlace E) : 0 < e τ

namespace IsSplitTame

variable {ψ : (v : S) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle}
  {ν : MonoidHom.ker (ContinuousMonoidHom.toMonoidHom (ideleNormMap (maximalRealSubfield E) E)) →ₜ*
    Circle}

/-- The places at which a split tame character is ramified are split: each differs from its
conjugate. -/
theorem conjPlace_ne (h : Φ.IsSplitTame e ψ ν) {v : HeightOneSpectrum (𝓞 E)} (hv : v ∈ S) :
    v.conjPlace ≠ v :=
  fun heq ↦ h.conjPlace_notMem v hv (by rwa [heq])

/-- A split tame character with tame part `ψ` on `S` is tame for the modulus `∏_{v ∈ S} v`, with
the character `x ↦ ∏_{v ∈ S} ψ_v(x mod v)`: the primes dividing `∏_{v ∈ S} v` are the places of
`S`. -/
theorem isTameFor (h : Φ.IsSplitTame e ψ ν) :
    Φ.IsTameFor (∏ v ∈ S, v.asIdeal) ν e (tamePartCharacter _
      (fun _ hv ↦ Ideal.dvd_iff_le.1 (HeightOneSpectrum.asIdeal_dvd_prod_asIdeal_iff.2 hv)) ψ) := by
  have hQ (v : HeightOneSpectrum (𝓞 E)) : v ∈ S ↔ ∏ w ∈ S, w.asIdeal ≤ v.asIdeal :=
    HeightOneSpectrum.asIdeal_dvd_prod_asIdeal_iff.symm.trans Ideal.dvd_iff_le
  obtain ⟨v, hv⟩ := h.nonempty
  exact h.hasWeightTamePart.isTameFor h.ne_one hQ
    fun htop ↦ v.isPrime.ne_top (top_le_iff.1 (htop ▸ (hQ v).1 hv))

end IsSplitTame

end TauCeti.CMType
