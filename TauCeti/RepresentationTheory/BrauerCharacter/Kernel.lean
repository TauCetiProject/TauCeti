/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Torsion
public import TauCeti.RepresentationTheory.BrauerCharacter.Basic
import TauCeti.GroupTheory.OrderOfElement.PPart
import TauCeti.RepresentationTheory.Basic
import TauCeti.RepresentationTheory.BrauerCharacter.Recognition
import TauCeti.RepresentationTheory.Unipotent.Semisimple

/-!
# The kernel of a Brauer character

Let `ρ` be a finite-dimensional representation of a group `G` in characteristic `p`, with Brauer
character `φ`. This file reads from `φ` which subgroups `N` of `G` act trivially: if `N` is torsion
and the restriction of `ρ` to `N` is semisimple, they are those with `φ n = φ 1` for every
`p`-regular `n ∈ N`. The `p`-singular elements of `N` give no condition, because if the `p`-regular
elements of `N` act trivially, then `N` acts through elements of `p`-power order, hence trivially.

The hypothesis `hdvd` is the usual one: `m` is a multiple of the order of every `p`-regular element
considered, so that the `m`-th roots of unity contain all eigenvalues.

## Main results

* `Representation.apply_eq_one_of_forall_brauerCharacter_pow_eq`: a `p`-regular `g` acts trivially
  if the Brauer character is constant on the powers of `g`.
* `Representation.le_ker_iff_forall_brauerCharacter_eq`: a torsion subgroup with semisimple
  restriction, for instance a finite normal subgroup if the representation is irreducible, acts
  trivially exactly when it lies in the kernel of the Brauer character.

## References

* J. M. Martínez, *Modular representation theory of finite groups*, course notes, Firenze 2024,
  Theorem 1.14, p. 6, and §8.1, p. 51.
-/

public section

open Module Polynomial TauCeti

namespace Representation

variable {k L G V : Type*} [Field k] {m : ℕ} [NeZero m] [Group G]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [Field L] [CharZero L] [HasEnoughRootsOfUnity k m] (p : ℕ)
  (τ : rootsOfUnity m k ≃* rootsOfUnity m L) (ρ : Representation k G V)

/-- **A `p`-regular element in the kernel of a Brauer character acts trivially**: if the Brauer
character takes the value `φ 1` at all powers of `g`, then `ρ g = 1`. -/
theorem apply_eq_one_of_forall_brauerCharacter_pow_eq {g : G} (hg : p.Coprime (orderOf g))
    (hgm : orderOf g ∣ m) (h : ∀ j, ρ.brauerCharacter p τ (g ^ j) = ρ.brauerCharacter p τ 1) :
    ρ g = 1 := by
  -- The characteristic polynomial of `ρ g` is that of the identity, and `ρ g` is diagonalisable.
  have hchar : (ρ g).charpoly = (X - 1) ^ finrank k V := by
    rw [charpoly_eq_of_forall_brauerCharacter_pow_eq p τ (σ := trivial k G V) hg hgm fun j ↦ ?_]
    · exact LinearMap.charpoly_one
    · rw [h, brauerCharacter_one, brauerCharacter_trivial p τ
        (hg.coprime_dvd_right (orderOf_pow_dvd j))]
  obtain ⟨b, d, hb, -⟩ := exists_basis_apply_eq_smul (ρ := ρ) hgm
  refine b.ext fun i ↦ ?_
  have hroot : (ρ g).charpoly.IsRoot (d i) :=
    (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).1 <|
      Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.2 (hb i), b.ne_zero i⟩
  rw [hchar, IsRoot.def, eval_pow, eval_sub, eval_X, eval_one] at hroot
  rw [hb, sub_eq_zero.1 (eq_zero_of_pow_eq_zero hroot), one_smul, one_apply_eq_self]

variable [Fact p.Prime] [CharP k p]

/-- **The kernel of a Brauer character.** Let `N` be a torsion subgroup, for instance a finite one,
such that the restriction of `ρ` to `N` is semisimple, for instance because `ρ` is irreducible and
`N` is normal. Then `N` acts trivially exactly when the Brauer character takes the value `φ 1` at
every `p`-regular element of `N`. -/
theorem le_ker_iff_forall_brauerCharacter_eq {N : Subgroup G} (hN : IsMulTorsion N)
    [hss : IsSemisimpleRepresentation (ρ.comp N.subtype)]
    (hdvd : ∀ n ∈ N, p.Coprime (orderOf n) → orderOf n ∣ m) :
    N ≤ ρ.ker ↔ ∀ n ∈ N, p.Coprime (orderOf n) →
      ρ.brauerCharacter p τ n = ρ.brauerCharacter p τ 1 := by
  refine ⟨fun h n hn hpn ↦ ?_, fun h ↦ ?_⟩
  · rw [brauerCharacter_of_apply_eq_one p τ ρ hpn (MonoidHom.mem_ker.1 (h hn)),
      brauerCharacter_one]
  -- The `p`-regular elements of `N` act trivially, so every element of `N` acts with `p`-power
  -- order. The restriction to `N` is semisimple, so it is trivial.
  have hreg (n : G) (hn : n ∈ N) (hpn : p.Coprime (orderOf n)) : ρ n = 1 :=
    ρ.apply_eq_one_of_forall_brauerCharacter_pow_eq p τ hpn (hdvd n hn hpn) fun j ↦
      h _ (pow_mem hn j) (hpn.coprime_dvd_right (orderOf_pow_dvd j))
  have hpow (n : N) : ∃ a : ℕ, (ρ.comp N.subtype) n ^ p ^ a = 1 := by
    have hfin : IsOfFinOrder (n : G) := N.subtype.isOfFinOrder (hN n)
    refine ⟨(orderOf (n : G)).factorization p, ?_⟩
    rw [MonoidHom.comp_apply, Subgroup.subtype_apply, ← map_pow, ← pFreePart_pow_ordProj_orderOf,
      map_pow, hreg _ ?_ (coprime_orderOf_pFreePart Fact.out hfin).symm, one_pow]
    exact Subgroup.zpowers_le.2 n.property (pFreePart_mem_zpowers p _)
  have : ExpChar k p := .prime Fact.out
  exact (Representation.comp_subtype_eq_trivial_iff ρ N).1
    (hss.eq_trivial_of_forall_pow_expChar_pow_eq_one hpow)

end Representation
