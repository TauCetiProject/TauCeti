/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.NumberTheory.Padics.GeneralLinearGroup.Iwahori.Character
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
public import TauCeti.RepresentationTheory.Smooth.Basic
public import TauCeti.Topology.Algebra.Group.SmoothCharacter
import Mathlib.NumberTheory.Padics.ProperSpace
import TauCeti.NumberTheory.Padics.PrimitiveRootModEq
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RepresentationTheory.Irreducible.PairwiseCommute
import TauCeti.RepresentationTheory.Smooth.Character
import TauCeti.RepresentationTheory.Smooth.ProP
import TauCeti.Topology.Algebra.Group.Profinite.ProP.Iwahori
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Iwahori
import TauCeti.Topology.Algebra.Ring.Compact

/-!
# The irreducible smooth representations of the Iwahori subgroup in characteristic `ℓ`

Let `ℓ` be a prime, `k` a field of characteristic `ℓ` and `U₀(ℓ)` the Iwahori subgroup of
`GL₂(ℤ_ℓ)`. This file proves that the Iwahori characters
`χ_{m₁,m₂} : !![a, b; c, d] ↦ r(a) ^ m₁ * r(d) ^ m₂` (`TauCeti.iwahoriCharacter`) are all the
irreducible smooth representations of `U₀(ℓ)` over `k` (BCDT, §1.3). No assumption that `k` is
algebraically closed is needed: the pro-`ℓ` Iwahori subgroup acts trivially on an irreducible smooth
representation, which therefore factors through `(𝔽_ℓ^×)²`, a group of exponent `ℓ - 1`, and `k`
contains the `(ℓ - 1)`-st roots of unity.

Consequently every nonzero smooth representation of `U₀(ℓ)` over `k`, for instance the restriction
of a smooth representation of `GL₂(ℤ_ℓ)` or `GL₂(ℚ_ℓ)`, contains an eigenvector.

## Main results

* `TauCeti.isSmoothCharacter_iwahoriCharacter`: Iwahori characters are smooth.
* `Representation.IsIrreducible.exists_nonempty_equiv_ofLinearCharacter_iwahoriCharacter`: every
  irreducible smooth representation of `U₀(ℓ)` in characteristic `ℓ` is an Iwahori character.
* `Representation.exists_ne_zero_forall_apply_eq_iwahoriCharacter_smul`: every nonzero smooth
  representation of `U₀(ℓ)` in characteristic `ℓ` has an eigenvector.

## References

* C. Breuil, B. Conrad, F. Diamond and R. Taylor, *On the modularity of elliptic curves over `ℚ`:
  wild 3-adic exercises*, J. Amer. Math. Soc. 14 (2001), §1.3, p. 854.
-/

public section

open Matrix IsLocalRing

namespace TauCeti

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type*} [Field k] [CharP k ℓ]

/-- **Iwahori characters are smooth**: they are trivial on the pro-`ℓ` Iwahori subgroup, which is
open. -/
theorem isSmoothCharacter_iwahoriCharacter (m₁ m₂ : ℤ) :
    IsSmoothCharacter (iwahoriCharacter ℓ k m₁ m₂) :=
  isSmoothCharacter_iff.mpr <|
    Subgroup.isOpen_mono (H₁ := (iwahoriOne (Fin 2) ℤ_[ℓ]).subgroupOf (iwahori (Fin 2) ℤ_[ℓ]))
      (fun _ hg ↦ iwahoriCharacter_apply_of_mem_iwahoriOne (Subgroup.mem_subgroupOf.mp hg))
      ((isOpen_iwahoriOne (isOpen_maximalIdeal ℤ_[ℓ])).preimage continuous_subtypeVal)

/-- The one-dimensional representation of `U₀(ℓ)` given by an Iwahori character is smooth. -/
instance isSmooth_ofLinearCharacter_iwahoriCharacter (m₁ m₂ : ℤ) :
    (Representation.ofLinearCharacter (iwahoriCharacter ℓ k m₁ m₂)).IsSmooth :=
  isSmooth_ofLinearCharacter_iff.mpr (isSmoothCharacter_iwahoriCharacter m₁ m₂)

/-- The pro-`ℓ` Iwahori subgroup acts trivially on the irreducible smooth representations of
`U₀(ℓ)` in characteristic `ℓ`. -/
private theorem apply_eq_one_of_mem_iwahoriOne {V : Type*} [AddCommGroup V] [Module k V]
    {ρ : Representation k (iwahori (Fin 2) ℤ_[ℓ]) V} [ρ.IsSmooth] (hρ : ρ.IsIrreducible)
    (g : iwahori (Fin 2) ℤ_[ℓ]) (hg : (g : GL (Fin 2) ℤ_[ℓ]) ∈ iwahoriOne (Fin 2) ℤ_[ℓ]) :
    ρ g = 1 := by
  have hopen := isOpen_maximalIdeal ℤ_[ℓ]
  have : CompactSpace ((iwahoriOne (Fin 2) ℤ_[ℓ]).subgroupOf (iwahori (Fin 2) ℤ_[ℓ])) :=
    isCompact_iff_compactSpace.mp <| (Topology.IsInducing.subtypeVal.isCompact_preimage_iff
      (Subtype.range_coe.symm ▸ SetLike.coe_subset_coe.mpr iwahoriOne_le_iwahori)).mpr
        (isCompact_iwahoriOne hopen)
  exact hρ.apply_eq_one_of_isProP _ ((Subgroup.isProP_subgroupOf_iff iwahoriOne_le_iwahori).mpr
    (isProP_iwahoriOne (isAdic_maximalIdeal ℤ_[ℓ]) ℓ)) (Subgroup.mem_subgroupOf.mpr hg)

/-- **The irreducible smooth representations of `U₀(ℓ)` in characteristic `ℓ` are the Iwahori
characters.** Every irreducible smooth representation of the Iwahori subgroup `U₀(ℓ)` of
`GL₂(ℤ_ℓ)` over a field of characteristic `ℓ` is one-dimensional, with `U₀(ℓ)` acting by some
`χ_{m₁,m₂}`. The exponents are unique modulo `ℓ - 1`
(`TauCeti.iwahoriCharacter_eq_iwahoriCharacter_iff`). Conversely, every `χ_{m₁,m₂}` is smooth
(`TauCeti.isSmoothCharacter_iwahoriCharacter`). -/
theorem _root_.Representation.IsIrreducible.exists_nonempty_equiv_ofLinearCharacter_iwahoriCharacter
    {V : Type*} [AddCommGroup V] [Module k V] {ρ : Representation k (iwahori (Fin 2) ℤ_[ℓ]) V}
    [ρ.IsSmooth] (hρ : ρ.IsIrreducible) :
    ∃ m₁ m₂ : ℤ, Nonempty (ρ.Equiv
      (Representation.ofLinearCharacter (iwahoriCharacter ℓ k m₁ m₂))) := by
  have := hρ.nontrivial
  have htriv := apply_eq_one_of_mem_iwahoriOne hρ
  -- `ρ` factors through the finite abelian quotient `(𝔽_ℓ^×)²`, of exponent `ℓ - 1`.
  have hcomm (g h : iwahori (Fin 2) ℤ_[ℓ]) : Commute (ρ g) (ρ h) := by
    rw [commute_iff_eq, ← map_mul, ← map_mul]
    exact apply_eq_of_iwahoriDiag_eq htriv (by rw [map_mul, map_mul, mul_comm])
  have hpow (g : iwahori (Fin 2) ℤ_[ℓ]) : ρ g ^ (ℓ - 1) = 1 := by
    rw [← map_pow, ← map_one ρ]
    refine apply_eq_of_iwahoriDiag_eq htriv (funext fun i ↦ ?_)
    have h := pow_card_eq_one' (x := iwahoriDiag (Fin 2) ℤ_[ℓ] g i)
    rw [Nat.card_units, PadicInt.card_residueField] at h
    rw [map_pow, map_one, Pi.pow_apply, Pi.one_apply, h]
  obtain ⟨u, hu⟩ := PadicInt.exists_unit_isPrimitiveRoot_toZMod ℓ
  have hpos : NeZero (ℓ - 1) := ⟨(Nat.sub_pos_of_lt (Fact.out : ℓ.Prime).one_lt).ne'⟩
  obtain ⟨χ, hχ⟩ := hρ.exists_nonempty_equiv_ofLinearCharacter_of_pow_eq_one
    (fun g h _ ↦ hcomm g h) (hu.map_of_injective (ZMod.castHom dvd_rfl k).injective) hpow
  obtain ⟨m₁, m₂, rfl⟩ := exists_eq_iwahoriCharacter (χ := χ) fun g hg ↦ by
    rw [← MonoidHom.mem_ker, ← Representation.ker_ofLinearCharacter, ← hχ.some.ker_eq]
    exact htriv g hg
  exact ⟨m₁, m₂, hχ⟩

/-- **A nonzero smooth representation of `U₀(ℓ)` in characteristic `ℓ` contains an Iwahori
character**: some nonzero vector is an eigenvector of `U₀(ℓ)` with eigencharacter `χ_{m₁,m₂}`. No
finiteness of the representation is assumed. -/
theorem _root_.Representation.exists_ne_zero_forall_apply_eq_iwahoriCharacter_smul {V : Type*}
    [AddCommGroup V] [Module k V] [Nontrivial V]
    (ρ : Representation k (iwahori (Fin 2) ℤ_[ℓ]) V) [ρ.IsSmooth] :
    ∃ m₁ m₂ : ℤ, ∃ v : V, v ≠ 0 ∧ ∀ g, ρ g v = (iwahoriCharacter ℓ k m₁ m₂ g : k) • v := by
  have : CompactSpace (iwahori (Fin 2) ℤ_[ℓ]) :=
    isCompact_iff_compactSpace.mp (isCompact_iwahori (isOpen_maximalIdeal ℤ_[ℓ]))
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hfin : ρ.IsGFinite v := (ρ.isGFinite_iff v).mpr <| FiniteDimensional.span_of_finite k <| by
    simpa only [← funext (ρ.orbitLocallyConstant_apply v)] using
      (ρ.orbitLocallyConstant v).range_finite
  obtain ⟨σ, -, hσ⟩ := Representation.exists_isIrreducible_subrepresentation_of_isGFinite hfin hv
  obtain ⟨m₁, m₂, h⟩ := hσ.exists_nonempty_equiv_ofLinearCharacter_iwahoriCharacter
  have := hσ.nontrivial
  obtain ⟨w, hw⟩ := exists_ne (0 : σ.toSubmodule)
  refine ⟨m₁, m₂, w, fun h0 ↦ hw (Subtype.ext h0), fun g ↦ ?_⟩
  exact congrArg Subtype.val
    (LinearMap.congr_fun ((hσ.nonempty_equiv_ofLinearCharacter_iff _).mp h g) w)

end TauCeti
