/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BrauerCharacter.Recognition
public import TauCeti.RepresentationTheory.CoeffTwist.Charpoly
import TauCeti.LinearAlgebra.Eigenspace.DiagonalBasis
import TauCeti.LinearAlgebra.Matrix.Charpoly.Frobenius

/-!
# Galois stability of modular representations

Let `k` be a field of characteristic `p` containing a primitive `m`-th root of unity, `G` a finite
group in which the order of every `p`-regular element divides `m`, and `σ` a ring automorphism of
`k` fixing the `m`-th roots of unity (for instance an element of `Gal(k / 𝔽_p(ζ_m))`). For a
finite-dimensional representation `ρ` of `G` over `k`, the `σ`-twist `ρ^σ`
(`Representation.coeffTwist`) has the same Brauer character as `ρ`: at a `p`-regular `g`, `ρ(g)` is
diagonal with `m`-th roots of unity on the diagonal, which `σ` fixes. By recognition, `ρ^σ` and `ρ`
have the same composition factors, and if `ρ` is semisimple (in particular, simple) then
`ρ^σ ≅ ρ`: every semisimple representation is `σ`-stable. This feeds the proof that finite fields
with enough roots of unity are splitting fields
(`TauCeti.finrank_end_eq_one_of_finite_of_hasEnoughRootsOfUnity`).

The characteristic polynomial of `ρ^σ(g)` is that of `ρ(g)` with `σ` applied to its coefficients
(`Representation.charpoly_coeffTwist_apply`). At a `p`-regular `g` those coefficients are fixed by
`σ`; at an arbitrary `g`, the characteristic polynomial of `ρ(g)` is determined by that of its
`p`-regular power `ρ(g) ^ (p ^ a)` (`LinearMap.charpoly_eq_of_charpoly_pow_char_pow_eq`).

## Main results

* `Representation.charpoly_coeffTwist_apply_eq_of_orderOf_dvd`: at an element of order dividing
  `m`, `ρ^σ(g)` and `ρ(g)` have the same characteristic polynomial.
* `Representation.charpoly_coeffTwist_apply_eq`: in characteristic `p`, the same holds at every
  element of `G`.
* `Representation.brauerCharacter_coeffTwist`: `ρ^σ` and `ρ` have the same Brauer character.
* `Representation.nonempty_equiv_semisimplification_coeffTwist`: `ρ^σ` and `ρ` have the same
  composition factors with multiplicity.
* `Representation.nonempty_equiv_coeffTwist_of_isSemisimpleRepresentation`: a semisimple `ρ` is
  `σ`-stable, `ρ^σ ≅ ρ`.

## References

* P. Webb, *A Course in Finite Group Representation Theory*, Cambridge University Press (2016),
  Theorem 10.2.2, p. 176, for recognition by Brauer characters.
-/

public section

open Module Polynomial

namespace Representation

open TauCeti

variable {k L G V : Type*} [Field k] [CommRing L] {m : ℕ} [NeZero m] [Group G]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  {σ : k ≃+* k} {ρ : Representation k G V}

/-- **The twist by an automorphism fixing the `m`-th roots of unity keeps the characteristic
polynomial at an element of order dividing `m`.** If `k` contains a primitive `m`-th root of unity,
`σ` fixes the `m`-th roots of unity and `orderOf g ∣ m`, then `ρ^σ(g)` and `ρ(g)` have the same
characteristic polynomial. -/
theorem charpoly_coeffTwist_apply_eq_of_orderOf_dvd [HasEnoughRootsOfUnity k m]
    (hσ : ∀ ζ : k, ζ ^ m = 1 → σ ζ = ζ) {g : G} (hgm : orderOf g ∣ m) :
    (ρ.coeffTwist σ g).charpoly = (ρ g).charpoly := by
  obtain ⟨b, d, hb, hd⟩ := exists_basis_apply_eq_smul (ρ := ρ) hgm
  rw [charpoly_coeffTwist_apply, LinearMap.charpoly_eq_prod_of_apply_eq_smul b hb,
    Polynomial.map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [hσ _ (hd i)]

/-- **The twist by an automorphism fixing the `m`-th roots of unity keeps every characteristic
polynomial.** Let `k` be a field of characteristic `p` containing a primitive `m`-th root of unity,
and `G` a finite group in which the order of every `p`-regular element divides `m`. If `σ` fixes
the `m`-th roots of unity, then `ρ^σ(g)` and `ρ(g)` have the same characteristic polynomial at
every `g`. -/
theorem charpoly_coeffTwist_apply_eq (p : ℕ) [Finite G] [Fact p.Prime] [CharP k p]
    [HasEnoughRootsOfUnity k m] (hdvd : ∀ g : G, p.Coprime (orderOf g) → orderOf g ∣ m)
    (hσ : ∀ ζ : k, ζ ^ m = 1 → σ ζ = ζ) (g : G) :
    (ρ.coeffTwist σ g).charpoly = (ρ g).charpoly := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨a, n, hpn, hn⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (orderOf_pos_iff.2 (isOfFinOrder_of_finite g)).ne' p hp.one_lt.ne'
  -- `g ^ (p ^ a)` is `p`-regular, of order `n`.
  have hs : orderOf (g ^ p ^ a) = n := by
    rw [orderOf_pow_of_dvd (pow_ne_zero _ hp.ne_zero) (hn ▸ dvd_mul_right _ _), hn,
      Nat.mul_div_cancel_left _ (pow_pos hp.pos _)]
  have hcop : p.Coprime (orderOf (g ^ p ^ a)) := hs ▸ (Nat.Prime.coprime_iff_not_dvd hp).2 hpn
  refine LinearMap.charpoly_eq_of_charpoly_pow_char_pow_eq p (k := a) ?_
  rw [← map_pow, ← map_pow]
  exact charpoly_coeffTwist_apply_eq_of_orderOf_dvd hσ (hdvd _ hcop)

/-- **The twist by an automorphism fixing the `m`-th roots of unity keeps the Brauer character.**
If `k` contains a primitive `m`-th root of unity, the order of every `p`-regular element of `G`
divides `m`, and `σ` fixes the `m`-th roots of unity, then `ρ^σ` and `ρ` have the same Brauer
character. -/
theorem brauerCharacter_coeffTwist (p : ℕ) (τ : rootsOfUnity m k ≃* rootsOfUnity m L)
    [HasEnoughRootsOfUnity k m] (hdvd : ∀ g : G, p.Coprime (orderOf g) → orderOf g ∣ m)
    (hσ : ∀ ζ : k, ζ ^ m = 1 → σ ζ = ζ) :
    (ρ.coeffTwist σ).brauerCharacter p τ = ρ.brauerCharacter p τ := by
  ext g
  by_cases hg : p.Coprime (orderOf g)
  · rw [brauerCharacter_of_coprime p τ _ hg, brauerCharacter_of_coprime p τ _ hg,
      charpoly_coeffTwist_apply_eq_of_orderOf_dvd hσ (hdvd g hg)]
  · rw [brauerCharacter_of_not_coprime p τ _ hg, brauerCharacter_of_not_coprime p τ _ hg]

/-- **Twisting keeps the composition factors.** Let `k` be a field of characteristic `p` containing
a primitive `m`-th root of unity, and `G` a finite group in which the order of every `p`-regular
element divides `m`. If `σ` fixes the `m`-th roots of unity, then `ρ^σ` and `ρ` have the same
composition factors with multiplicity, that is, equivalent semisimplifications. -/
theorem nonempty_equiv_semisimplification_coeffTwist (p : ℕ) [Finite G] [Fact p.Prime]
    [CharP k p] [HasEnoughRootsOfUnity k m]
    (hdvd : ∀ g : G, p.Coprime (orderOf g) → orderOf g ∣ m) (hσ : ∀ ζ : k, ζ ^ m = 1 → σ ζ = ζ) :
    Nonempty ((ρ.coeffTwist σ).semisimplification.Equiv ρ.semisimplification) :=
  (nonempty_equiv_semisimplification_iff_charpoly_eq _ _).2
    (charpoly_coeffTwist_apply_eq p hdvd hσ)

/-- **Galois stability of semisimple representations.** Let `k` be a field of characteristic `p`
containing a primitive `m`-th root of unity, and `G` a finite group in which the order of every
`p`-regular element divides `m`. If `σ` fixes the `m`-th roots of unity, then every semisimple (in
particular, every simple) finite-dimensional representation `ρ` of `G` over `k` is `σ`-stable:
`ρ^σ ≅ ρ`. -/
theorem nonempty_equiv_coeffTwist_of_isSemisimpleRepresentation (p : ℕ) [Finite G]
    [Fact p.Prime] [CharP k p] [HasEnoughRootsOfUnity k m]
    (hdvd : ∀ g : G, p.Coprime (orderOf g) → orderOf g ∣ m) (hσ : ∀ ζ : k, ζ ^ m = 1 → σ ζ = ζ)
    [ρ.IsSemisimpleRepresentation] : Nonempty ((ρ.coeffTwist σ).Equiv ρ) :=
  have : (ρ.coeffTwist σ).IsSemisimpleRepresentation :=
    isSemisimpleRepresentation_coeffTwist_iff.2 ‹_›
  nonempty_equiv_of_charpoly_eq_of_isSemisimpleRepresentation _ _
    (charpoly_coeffTwist_apply_eq p hdvd hσ)

end Representation
