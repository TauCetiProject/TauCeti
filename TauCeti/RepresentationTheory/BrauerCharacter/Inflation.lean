/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Torsion
public import TauCeti.RepresentationTheory.BrauerCharacter.Basic
import TauCeti.GroupTheory.OrderOfElement.PPart
import TauCeti.RepresentationTheory.BrauerCharacter.Kernel
import TauCeti.RepresentationTheory.Induction.Clifford.Basic
import TauCeti.RepresentationTheory.Quotient

/-!
# Inflation of Brauer characters

Let `f : G →* H` be a surjective homomorphism of groups with torsion kernel `N`, for instance the
quotient map of a finite normal subgroup. The Brauer character of the inflation `ρ.comp f` of a
representation `ρ` of `H` is `φ ∘ f` on the `p`-regular elements, where `φ` is the Brauer character
of `ρ` (`Representation.brauerCharacter_comp`). This file identifies the Brauer characters of the
irreducible representations that arise in this way: they are those with `N` in their kernel, that
is, with `φ n = φ 1` for every `p`-regular `n ∈ N`
(`Representation.le_ker_iff_forall_brauerCharacter_eq`).

The hypothesis `hdvd` is the usual one: `m` is a multiple of the order of every `p`-regular element
considered, so that the `m`-th roots of unity contain all eigenvalues.

## Main results

* `Representation.exists_comp_eq_iff_forall_brauerCharacter_eq`: the irreducible representations
  inflated along `f`, read from their Brauer characters.
* `Representation.brauerCharacter_comp_eq_iff`: inflation is injective on Brauer characters.

## References

* J. M. Martínez, *Modular representation theory of finite groups*, course notes, Firenze 2024,
  Theorem 1.14, p. 6, and §8.1, p. 51.
-/

public section

open TauCeti

namespace Representation

variable {k L G H V W : Type*} [Field k] {m : ℕ} [NeZero m] [Group G] [Group H]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup W] [Module k W] [FiniteDimensional k W]

/-- **The irreducible Brauer characters inflated from a quotient.** Let `f : G →* H` be a surjection
with torsion kernel. An irreducible representation `ρ` of `G` is the inflation of an irreducible
representation of `H` exactly when its Brauer character has the kernel of `f` in its kernel. -/
theorem exists_comp_eq_iff_forall_brauerCharacter_eq [Field L] [CharZero L]
    [HasEnoughRootsOfUnity k m] (p : ℕ) [Fact p.Prime] [CharP k p]
    (τ : rootsOfUnity m k ≃* rootsOfUnity m L) (ρ : Representation k G V) [ρ.IsIrreducible]
    {f : G →* H} (hf : Function.Surjective f) (hker : IsMulTorsion f.ker)
    (hdvd : ∀ n ∈ f.ker, p.Coprime (orderOf n) → orderOf n ∣ m) :
    (∃ σ : Representation k H V, σ.IsIrreducible ∧ σ.comp f = ρ) ↔
      ∀ n ∈ f.ker, p.Coprime (orderOf n) →
        ρ.brauerCharacter p τ n = ρ.brauerCharacter p τ 1 := by
  have := ρ.isSemisimpleRepresentation_comp_subtype_of_isIrreducible (N := f.ker)
  rw [← ρ.le_ker_iff_forall_brauerCharacter_eq p τ hker hdvd, ← ρ.exists_comp_eq_iff_ker_le hf]
  refine exists_congr fun σ ↦ and_iff_right_of_imp fun h ↦ ?_
  rwa [← f.isIrreducible_comp_surjective_iff hf, h]

/-- **Inflation is injective on Brauer characters**: for a surjection `f : G →* H` with torsion
kernel, two representations of `H` have the same Brauer character exactly when their inflations do.
Indeed every `p`-regular element of `H` is the image of a `p`-regular element of `G`. -/
theorem brauerCharacter_comp_eq_iff [CommRing L] {p : ℕ} (hp : p.Prime)
    (τ : rootsOfUnity m k ≃* rootsOfUnity m L) {f : G →* H} (hf : Function.Surjective f)
    (hker : IsMulTorsion f.ker) (ρ : Representation k H V) (σ : Representation k H W) :
    brauerCharacter p τ (ρ.comp f) = brauerCharacter p τ (σ.comp f) ↔
      ρ.brauerCharacter p τ = σ.brauerCharacter p τ := by
  refine ⟨fun h ↦ funext fun y ↦ ?_, fun h ↦ funext fun g ↦ ?_⟩
  · by_cases hy : p.Coprime (orderOf y)
    · obtain ⟨g, rfl⟩ := hf y
      -- `g` has finite order, since `f g` has and the kernel is torsion.
      have hy0 : orderOf (f g) ≠ 0 := fun h0 ↦ hp.ne_one ((Nat.coprime_zero_right p).1 (h0 ▸ hy))
      have hfin : IsOfFinOrder g := .of_pow (f.ker.subtype.isOfFinOrder <| hker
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
