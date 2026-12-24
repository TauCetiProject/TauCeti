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
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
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
* `TauCeti.exists_eq_iwahoriCharacter`: a character of `U₀(ℓ)` with values in `kˣ` which is trivial
  on the pro-`ℓ` Iwahori subgroup is an Iwahori character.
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

/-- A homomorphism out of `U₀(ℓ)` trivial on the pro-`ℓ` Iwahori subgroup factors through the
diagonal modulo `ℓ`. -/
private theorem apply_eq_of_iwahoriDiag_eq {H : Type*} [Monoid H] {f : iwahori (Fin 2) ℤ_[ℓ] →* H}
    (hf : ∀ g : iwahori (Fin 2) ℤ_[ℓ], (g : GL (Fin 2) ℤ_[ℓ]) ∈ iwahoriOne (Fin 2) ℤ_[ℓ] → f g = 1)
    {g h : iwahori (Fin 2) ℤ_[ℓ]}
    (hgh : iwahoriDiag (Fin 2) ℤ_[ℓ] g = iwahoriDiag (Fin 2) ℤ_[ℓ] h) : f g = f h := by
  rw [MonoidHom.eq_iff, ker_iwahoriDiag] at hgh
  exact f.eq_iff.mpr (hf _ (Subgroup.mem_subgroupOf.mp hgh))

/-- A homomorphism out of `U₀(ℓ)` trivial on the pro-`ℓ` Iwahori subgroup only depends on the
diagonal entries modulo `ℓ`. -/
private theorem apply_eq_of_toZMod_eq {H : Type*} [Monoid H] {f : iwahori (Fin 2) ℤ_[ℓ] →* H}
    (hf : ∀ g : iwahori (Fin 2) ℤ_[ℓ], (g : GL (Fin 2) ℤ_[ℓ]) ∈ iwahoriOne (Fin 2) ℤ_[ℓ] → f g = 1)
    {g h : iwahori (Fin 2) ℤ_[ℓ]}
    (hgh : ∀ i, PadicInt.toZMod ((g : GL (Fin 2) ℤ_[ℓ]) i i) =
      PadicInt.toZMod ((h : GL (Fin 2) ℤ_[ℓ]) i i)) : f g = f h := by
  refine apply_eq_of_iwahoriDiag_eq hf (funext fun i ↦ Units.ext ?_)
  simpa [PadicInt.toZMod_eq_residueField_comp_residue] using hgh i

/-- **Every character of `U₀(ℓ)` in characteristic `ℓ` which is trivial on the pro-`ℓ` Iwahori
subgroup is an Iwahori character** `χ_{m₁,m₂}`. -/
theorem exists_eq_iwahoriCharacter {χ : iwahori (Fin 2) ℤ_[ℓ] →* kˣ}
    (hχ : ∀ g : iwahori (Fin 2) ℤ_[ℓ], (g : GL (Fin 2) ℤ_[ℓ]) ∈ iwahoriOne (Fin 2) ℤ_[ℓ] →
      χ g = 1) :
    ∃ m₁ m₂ : ℤ, χ = iwahoriCharacter ℓ k m₁ m₂ := by
  obtain ⟨u, hu⟩ := PadicInt.exists_unit_isPrimitiveRoot_toZMod ℓ
  have hprim := hu.map_of_injective (ZMod.castHom dvd_rfl k).injective
  have hpos : NeZero (ℓ - 1) := ⟨(Nat.sub_pos_of_lt (Fact.out : ℓ.Prime).one_lt).ne'⟩
  let d (t : Fin 2 → ℤ_[ℓ]ˣ) : iwahori (Fin 2) ℤ_[ℓ] :=
    ⟨_, diagGL_mem_upperTriangularCongruenceSubgroup t⟩
  have hdiag (t : Fin 2 → ℤ_[ℓ]ˣ) (r : Fin 2) :
      ((d t : GL (Fin 2) ℤ_[ℓ]) : Matrix (Fin 2) (Fin 2) ℤ_[ℓ]) r r = t r := by simp [d]
  have hd (t t' : Fin 2 → ℤ_[ℓ]ˣ) : d (t * t') = d t * d t' := Subtype.ext (map_mul _ t t')
  have hdpow (t : Fin 2 → ℤ_[ℓ]ˣ) (n : ℕ) : d (t ^ n) = d t ^ n := Subtype.ext (map_pow _ t n)
  clear_value d
  -- The values at `diag(u, 1)` and `diag(1, u)` are `(ℓ - 1)`-st roots of unity.
  have hroot (t : Fin 2 → ℤ_[ℓ]ˣ) (ht : ∀ i, PadicInt.toZMod (t i : ℤ_[ℓ]) ^ (ℓ - 1) = 1) :
      ∃ m : ℕ, ZMod.castHom dvd_rfl k (PadicInt.toZMod (u : ℤ_[ℓ])) ^ m = χ (d t) := by
    obtain ⟨m, -, hm⟩ := hprim.eq_pow_of_pow_eq_one (ξ := (χ (d t) : k)) (by
      have h : χ (d t ^ (ℓ - 1)) = χ 1 := by
        refine apply_eq_of_toZMod_eq hχ fun i ↦ ?_
        rw [← hdpow, hdiag, Pi.pow_apply, Units.val_pow_eq_pow_val, map_pow, ht]
        simp
      rw [← Units.val_pow_eq_pow_val, ← map_pow, h, map_one, Units.val_one])
    exact ⟨m, hm⟩
  obtain ⟨m₁, hm₁⟩ := hroot ![u, 1]
    (Fin.forall_fin_two.mpr ⟨by simpa using hu.pow_eq_one, by simp⟩)
  obtain ⟨m₂, hm₂⟩ := hroot ![1, u]
    (Fin.forall_fin_two.mpr ⟨by simp, by simpa using hu.pow_eq_one⟩)
  refine ⟨m₁, m₂, MonoidHom.ext fun g ↦ Units.ext ?_⟩
  -- Compare `g` with `diag(u, 1) ^ i * diag(1, u) ^ j`, which has the same diagonal modulo `ℓ`.
  have hpow (r : Fin 2) :
      ∃ i < ℓ - 1, PadicInt.toZMod (u : ℤ_[ℓ]) ^ i = PadicInt.toZMod ((g : GL (Fin 2) ℤ_[ℓ]) r r) :=
    hu.eq_pow_of_pow_eq_one <| ZMod.pow_card_sub_one_eq_one <|
      ((isUnit_diag_of_mem_upperTriangularCongruenceSubgroup (ringJacobson_eq_maximalIdeal _).ge
        g.property r).map PadicInt.toZMod).ne_zero
  obtain ⟨i, -, hi⟩ := hpow 0
  obtain ⟨j, -, hj⟩ := hpow 1
  have hg : χ g = χ (d ![u, 1] ^ i * d ![1, u] ^ j) := by
    refine apply_eq_of_toZMod_eq hχ fun r ↦ ?_
    rw [← hdpow, ← hdpow, ← hd, hdiag]
    fin_cases r
    · simpa using hi.symm
    · simpa using hj.symm
  rw [hg, map_mul, map_pow, map_pow, Units.val_mul, Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val, ← hm₁, ← hm₂, coe_iwahoriCharacter_apply, ← hi, ← hj]
  simp only [map_pow, zpow_natCast, ← pow_mul, mul_comm]

/-- The pro-`ℓ` Iwahori subgroup acts trivially on the irreducible smooth representations of
`U₀(ℓ)` in characteristic `ℓ`. -/
private theorem apply_eq_one_of_mem_iwahoriOne {V : Type*} [AddCommGroup V] [Module k V]
    {ρ : Representation k (iwahori (Fin 2) ℤ_[ℓ]) V} [ρ.IsSmooth] (hρ : ρ.IsIrreducible)
    (g : iwahori (Fin 2) ℤ_[ℓ]) (hg : (g : GL (Fin 2) ℤ_[ℓ]) ∈ iwahoriOne (Fin 2) ℤ_[ℓ]) :
    ρ g = 1 := by
  have hopen := isOpen_maximalIdeal ℤ_[ℓ]
  have : CompactSpace (iwahori (Fin 2) ℤ_[ℓ]) :=
    isCompact_iff_compactSpace.mp (isCompact_iwahori hopen)
  have : CompactSpace ((iwahoriOne (Fin 2) ℤ_[ℓ]).subgroupOf (iwahori (Fin 2) ℤ_[ℓ])) :=
    isCompact_iff_compactSpace.mp (Subgroup.isClosed_of_isOpen _
      ((isOpen_iwahoriOne hopen).preimage continuous_subtypeVal)).isCompact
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
  obtain ⟨m₁, m₂, rfl⟩ := exists_eq_iwahoriCharacter (χ := χ) fun g hg ↦ Units.ext <| by
    have h := (hρ.nonempty_equiv_ofLinearCharacter_iff χ).mp hχ g
    rw [htriv g hg] at h
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact smul_left_injective k hv (by simpa using (LinearMap.congr_fun h v).symm)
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
