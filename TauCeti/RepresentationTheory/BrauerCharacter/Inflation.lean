/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BrauerCharacter.Basic
import TauCeti.GroupTheory.OrderOfElement.PPart
import TauCeti.RepresentationTheory.Basic
import TauCeti.RepresentationTheory.BrauerCharacter.Recognition
import TauCeti.RepresentationTheory.Induction.Clifford.Basic
import TauCeti.RepresentationTheory.Quotient
import TauCeti.RepresentationTheory.Unipotent.Semisimple

/-!
# Inflation of Brauer characters

Let `f : G →* H` be a surjective homomorphism of groups with finite kernel `N`, for instance the
quotient map of a normal subgroup. The Brauer character of the inflation `ρ.comp f` of a
representation `ρ` of `H` is `φ ∘ f` on the `p`-regular elements, where `φ` is the Brauer character
of `ρ` (`Representation.brauerCharacter_comp`). This file identifies the Brauer characters of the
irreducible representations that arise in this way: they are those with `N` in their kernel, that
is, with `φ n = φ 1` for every `p`-regular `n ∈ N`. The `p`-singular elements of `N` give no
condition, because a normal subgroup whose `p`-regular elements act trivially on an irreducible
representation acts through `p`-power orders, hence trivially.

The hypothesis `hdvd` is the usual one: `m` is a multiple of the order of every `p`-regular element
considered, so that the `m`-th roots of unity contain all eigenvalues.

## Main results

* `Representation.apply_eq_one_of_forall_brauerCharacter_pow_eq`: a `p`-regular `g` acts trivially
  if the Brauer character is constant on the powers of `g`.
* `Representation.le_ker_iff_forall_brauerCharacter_eq`: a finite subgroup with semisimple
  restriction, for instance a finite normal subgroup if the representation is irreducible, acts
  trivially exactly when it lies in the kernel of the Brauer character.
* `Representation.exists_comp_eq_iff_forall_brauerCharacter_eq`: the irreducible representations
  inflated along `f`, read from their Brauer characters.
* `Representation.brauerCharacter_comp_eq_iff`: inflation is injective on Brauer characters.

## References

* J. M. Martínez, *Modular representation theory of finite groups*, course notes, Firenze 2024,
  Theorem 1.14, p. 6, and §8.1, p. 51.
-/

public section

open Module Polynomial TauCeti

namespace Representation

variable {k L G H V W : Type*} [Field k] {m : ℕ} [NeZero m] [Group G] [Group H]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup W] [Module k W] [FiniteDimensional k W]

section Kernel

variable [Field L] [CharZero L] [HasEnoughRootsOfUnity k m] (p : ℕ)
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

/-- **The kernel of a Brauer character.** Let `N` be a finite subgroup such that the restriction of
`ρ` to `N` is semisimple, for instance because `ρ` is irreducible and `N` is normal. Then `N` acts
trivially exactly when the Brauer character takes the value `φ 1` at every `p`-regular element
of `N`. -/
theorem le_ker_iff_forall_brauerCharacter_eq {N : Subgroup G} [Finite N]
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
    have hfin : IsOfFinOrder (n : G) := N.subtype.isOfFinOrder (isOfFinOrder_of_finite n)
    refine ⟨(orderOf (n : G)).factorization p, ?_⟩
    rw [MonoidHom.comp_apply, Subgroup.subtype_apply, ← map_pow, ← pFreePart_pow_ordProj_orderOf,
      map_pow, hreg _ ?_ (coprime_orderOf_pFreePart Fact.out hfin).symm, one_pow]
    exact Subgroup.zpowers_le.2 n.property (pFreePart_mem_zpowers p _)
  have : ExpChar k p := .prime Fact.out
  exact (Representation.comp_subtype_eq_trivial_iff ρ N).1
    (hss.eq_trivial_of_forall_pow_expChar_pow_eq_one hpow)

/-- **The irreducible Brauer characters inflated from a quotient.** Let `f : G →* H` be a surjection
with finite kernel. An irreducible representation `ρ` of `G` is the inflation of an irreducible
representation of `H` exactly when its Brauer character has the kernel of `f` in its kernel. -/
theorem exists_comp_eq_iff_forall_brauerCharacter_eq [ρ.IsIrreducible] {f : G →* H}
    (hf : Function.Surjective f) [Finite f.ker]
    (hdvd : ∀ n ∈ f.ker, p.Coprime (orderOf n) → orderOf n ∣ m) :
    (∃ σ : Representation k H V, σ.IsIrreducible ∧ σ.comp f = ρ) ↔
      ∀ n ∈ f.ker, p.Coprime (orderOf n) →
        ρ.brauerCharacter p τ n = ρ.brauerCharacter p τ 1 := by
  have := ρ.isSemisimpleRepresentation_comp_subtype_of_isIrreducible (N := f.ker)
  rw [← ρ.le_ker_iff_forall_brauerCharacter_eq p τ hdvd, ← ρ.exists_comp_eq_iff_ker_le hf]
  refine exists_congr fun σ ↦ and_iff_right_of_imp fun h ↦ ?_
  rwa [← f.isIrreducible_comp_surjective_iff hf, h]

end Kernel

/-- **Inflation is injective on Brauer characters**: for a surjection `f : G →* H` with finite
kernel, two representations of `H` have the same Brauer character exactly when their inflations do.
Indeed every `p`-regular element of `H` is the image of a `p`-regular element of `G`. -/
theorem brauerCharacter_comp_eq_iff [CommRing L] {p : ℕ} (hp : p.Prime)
    (τ : rootsOfUnity m k ≃* rootsOfUnity m L) {f : G →* H} (hf : Function.Surjective f)
    [Finite f.ker] (ρ : Representation k H V) (σ : Representation k H W) :
    brauerCharacter p τ (ρ.comp f) = brauerCharacter p τ (σ.comp f) ↔
      ρ.brauerCharacter p τ = σ.brauerCharacter p τ := by
  refine ⟨fun h ↦ funext fun y ↦ ?_, fun h ↦ funext fun g ↦ ?_⟩
  · by_cases hy : p.Coprime (orderOf y)
    · obtain ⟨g, rfl⟩ := hf y
      -- `g` has finite order, since `f g` has and the kernel is finite.
      have hy0 : orderOf (f g) ≠ 0 := fun h0 ↦ hp.ne_one ((Nat.coprime_zero_right p).1 (h0 ▸ hy))
      have hfin : IsOfFinOrder g := .of_pow (f.ker.subtype.isOfFinOrder <| isOfFinOrder_of_finite
        ⟨g ^ orderOf (f g), by rw [MonoidHom.mem_ker, map_pow, pow_orderOf_eq_one]⟩) hy0
      have hg := (coprime_orderOf_pFreePart hp hfin).symm
      have hfg : f (pFreePart p g) = f g := by
        rw [map_pFreePart f hfin]
        exact (eq_pFreePart hp (Commute.one_right _) (mul_one _)
          ((hp.coprime_iff_not_dvd).1 hy) (k := 0) (by simp)).symm
      rw [← hfg, ← brauerCharacter_comp p τ ρ f hg, ← brauerCharacter_comp p τ σ f hg, h]
    · rw [brauerCharacter_of_not_coprime p τ ρ hy, brauerCharacter_of_not_coprime p τ σ hy]
  · by_cases hg : p.Coprime (orderOf g)
    · rw [brauerCharacter_comp p τ ρ f hg, brauerCharacter_comp p τ σ f hg, h]
    · rw [brauerCharacter_of_not_coprime p τ _ hg, brauerCharacter_of_not_coprime p τ _ hg]

end Representation
