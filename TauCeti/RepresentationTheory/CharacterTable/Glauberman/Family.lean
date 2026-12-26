/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.Glauberman.Correspondence
import TauCeti.GroupTheory.Solvable.Basic

/-!
# The Glauberman correspondence as the unique compatible family

A finite solvable group `S` acting on a finite group `Γ` with coprime orders gives a bijection
`χ ↦ χ*` from the `S`-invariant irreducible characters of `Γ` onto the irreducible characters of
`C_Γ(S)`, the Glauberman correspondence `TauCeti.glaubermanCorrespondent`. Its construction goes
through a composition series of `S`. This file characterises it without one: taken over all pairs
`(Γ, S)` together, it is the only family of bijections such that

* for a `p`-group `S`, the correspondent of `χ` occurs in `χ|_{C_Γ(S)}` with multiplicity prime
  to `p`;
* for `T` normal in `S`, the correspondent of an `S`-invariant character for `T` is invariant under
  `S ⧸ T`, and the correspondence for `S` is the one for `T` acting on `Γ` followed by the one for
  `S ⧸ T` acting on `C_Γ(T)`.

Uniqueness is by induction on `|S|`: a nontrivial solvable group has a normal subgroup `T` of prime
index, the correspondence for `T` is determined by induction, and the one for `S ⧸ T` by the first
law.

## Main definitions

* `TauCeti.IsGlaubermanFamily π`: bijectivity and the laws above, for a family `π` of maps from the
  functions on `Γ` to the functions on `C_Γ(S)`, one for every action of a group `S` on a group `Γ`
  in fixed universes.

## Main results

* `TauCeti.isGlaubermanFamily_glaubermanCorrespondent` and `TauCeti.exists_isGlaubermanFamily`: the
  Glauberman correspondence satisfies the laws, so a family satisfying them exists.
* `TauCeti.IsGlaubermanFamily.apply_eq_glaubermanCorrespondent` and
  `TauCeti.IsGlaubermanFamily.apply_eq`: every family satisfying the laws is the Glauberman
  correspondence, so any two agree on invariant irreducible characters.
* `TauCeti.IsGlaubermanFamily.exists_sign_mul_apply`: for a cyclic `S`, any such family is read off
  the canonical extension of `χ` to `Γ ⋊ S`, up to one sign.
* `TauCeti.IsGlaubermanFamily.restrict_pairing_ne_zero`: the image of `χ` under any such family is a
  constituent of the restriction of `χ` to `C_Γ(S)`.

## References

* G. Glauberman, *Correspondences of characters for relatively prime operator groups*,
  Canad. J. Math. 20 (1968), 1465–1488, Theorem 4, p. 1478, Corollaries 7–8, p. 1479, and
  Theorem 5 (d), p. 1480.
* G. Navarro, *Character Theory and the McKay Conjecture* (2018), Chapter 2, for the formulation of
  uniqueness.
* B. Späth, C. Vallejo Rodríguez, *Brauer characters and coprime action*, J. Algebra 457 (2016),
  276–311, §1, for the compatibility law.
-/

public section

open SemidirectProduct Subgroup

universe u v w

namespace TauCeti

variable {k : Type w} [Field k]

/-- **The defining laws of the Glauberman correspondence.** The family `π` assigns to every action
of a group `S` on a group `Γ` a map from functions on `Γ` to functions on `C_Γ(S)`. The laws concern
only finite groups of coprime orders with `S` solvable, and only the values of `π Γ S` at
`S`-invariant irreducible characters; elsewhere `π` is unconstrained. -/
structure IsGlaubermanFamily
    (π : ∀ (Γ : Type u) (S : Type v) [Group Γ] [Group S] [MulDistribMulAction S Γ],
      (Γ → k) → FixedPoints.subgroup S Γ → k) : Prop where
  /-- `π Γ S` is a bijection from the `S`-invariant irreducible characters of `Γ` onto the
  irreducible characters of `C_Γ(S)`. -/
  bijOn (Γ : Type u) (S : Type v) [Group Γ] [Group S] [MulDistribMulAction S Γ] [Finite Γ]
    [Finite S] [Group.IsSolvable S] (hcop : (Nat.card Γ).Coprime (Nat.card S)) :
    Set.BijOn (π Γ S) (invariantIrreducibleCharacters k S Γ)
      (irreducibleCharacters k (FixedPoints.subgroup S Γ))
  /-- When `S` is a `p`-group, `π Γ S χ` occurs in the restriction of `χ` to `C_Γ(S)` with
  multiplicity prime to `p`. -/
  exists_restrict_pairing_not_dvd (Γ : Type u) (S : Type v) [Group Γ] [Group S]
    [MulDistribMulAction S Γ] [Finite Γ] [Finite S] {p : ℕ} (hp : p.Prime) (hS : IsPGroup p S)
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) {χ : Γ → k}
    (hχ : χ ∈ invariantIrreducibleCharacters k S Γ) :
    ∃ m : ℕ, ¬ p ∣ m ∧ (Nat.card (FixedPoints.subgroup S Γ) : k)⁻¹ *
      ∑ᶠ t : FixedPoints.subgroup S Γ, χ t * π Γ S χ t⁻¹ = m
  /-- For `T` normal in `S` and an `S`-invariant `χ`, the character `π Γ T χ` of `C_Γ(T)` is
  invariant under `S ⧸ T`. -/
  apply_mem_invariantIrreducibleCharacters (Γ : Type u) (S : Type v) [Group Γ] [Group S]
    [MulDistribMulAction S Γ] [Finite Γ] [Finite S] [Group.IsSolvable S]
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) (T : Subgroup S) [T.Normal] {χ : Γ → k}
    (hχ : χ ∈ invariantIrreducibleCharacters k S Γ) :
    π Γ T χ ∈ invariantIrreducibleCharacters k (S ⧸ T) (FixedPoints.subgroup T Γ)
  /-- For `T` normal in `S`, the map for `S` is the one for `T` acting on `Γ`, followed by the one
  for `S ⧸ T` acting on `C_Γ(T)`, whose fixed subgroup is identified with `C_Γ(S)`. -/
  apply_apply (Γ : Type u) (S : Type v) [Group Γ] [Group S]
    [MulDistribMulAction S Γ] [Finite Γ] [Finite S] [Group.IsSolvable S]
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) (T : Subgroup S) [T.Normal] {χ : Γ → k}
    (hχ : χ ∈ invariantIrreducibleCharacters k S Γ)
    (x : FixedPoints.subgroup (S ⧸ T) (FixedPoints.subgroup T Γ)) :
    π (FixedPoints.subgroup T Γ) (S ⧸ T) (π Γ T χ) x =
      π Γ S χ (FixedPoints.subgroupQuotientEquiv x)

variable [IsAlgClosed k] [CharZero k]

/-- **The Glauberman correspondence is a Glauberman family** (Glauberman 1968, Theorem 4 and
Corollaries 7–8): it satisfies the defining laws, over any algebraically closed field of
characteristic zero. -/
theorem isGlaubermanFamily_glaubermanCorrespondent :
    IsGlaubermanFamily.{u, v} (k := k) fun _ S _ _ _ ↦ glaubermanCorrespondent S where
  bijOn _ _ _ _ _ _ _ _ hcop := glaubermanCorrespondent_bijOn hcop
  exists_restrict_pairing_not_dvd _ _ _ _ _ _ _ _ hp hS hcop _ hχ :=
    have := Fact.mk hp
    exists_restrict_pairing_glaubermanCorrespondent_not_dvd hS hcop hχ
  apply_mem_invariantIrreducibleCharacters _ _ _ _ _ _ _ _ hcop T _ _ hχ :=
    glaubermanCorrespondent_mem_invariantIrreducibleCharacters T hcop hχ
  apply_apply _ _ _ _ _ _ _ _ hcop T _ _ hχ x :=
    glaubermanCorrespondent_glaubermanCorrespondent T hcop hχ x

/-- **A Glauberman family exists** (Glauberman 1968, Theorem 4 and Corollaries 7–8), over any
algebraically closed field of characteristic zero;
`TauCeti.isGlaubermanFamily_glaubermanCorrespondent` gives the witness `χ ↦ χ*`. -/
theorem exists_isGlaubermanFamily :
    ∃ π : ∀ (Γ : Type u) (S : Type v) [Group Γ] [Group S] [MulDistribMulAction S Γ],
      (Γ → k) → FixedPoints.subgroup S Γ → k, IsGlaubermanFamily π :=
  ⟨_, isGlaubermanFamily_glaubermanCorrespondent⟩

namespace IsGlaubermanFamily

variable {π π' : ∀ (Γ : Type u) (S : Type v) [Group Γ] [Group S] [MulDistribMulAction S Γ],
  (Γ → k) → FixedPoints.subgroup S Γ → k}

/-- **Uniqueness for a `p`-group**: every Glauberman family is the Glauberman correspondence on the
`S`-invariant irreducible characters of `Γ`, for `S` a `p`-group of order coprime to `|Γ|`. Here
bijectivity and the multiplicity law determine the family, without the laws for normal subgroups. -/
theorem apply_eq_glaubermanCorrespondent_of_isPGroup (hπ : IsGlaubermanFamily π)
    {Γ : Type u} {S : Type v} [Group Γ] [Group S] [MulDistribMulAction S Γ] [Finite Γ] [Finite S]
    {p : ℕ} (hp : p.Prime) (hS : IsPGroup p S) (hcop : (Nat.card Γ).Coprime (Nat.card S))
    {χ : Γ → k} (hχ : χ ∈ invariantIrreducibleCharacters k S Γ) :
    π Γ S χ = glaubermanCorrespondent S χ := by
  have := Fact.mk hp
  have := hS.isNilpotent
  obtain ⟨m, hpm, hm⟩ := hπ.exists_restrict_pairing_not_dvd Γ S hp hS hcop hχ
  exact (not_dvd_restrict_pairing_iff_eq_glaubermanCorrespondent hS hcop hχ
    ((hπ.bijOn Γ S hcop).mapsTo hχ) hm).1 hpm

/-- **Every Glauberman family is the Glauberman correspondence** on the `S`-invariant irreducible
characters of `Γ`, for `S` solvable of order coprime to `|Γ|`. -/
theorem apply_eq_glaubermanCorrespondent (hπ : IsGlaubermanFamily π) {Γ : Type u} {S : Type v}
    [Group Γ] [Group S] [MulDistribMulAction S Γ] [Finite Γ] [Finite S] [Group.IsSolvable S]
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) {χ : Γ → k}
    (hχ : χ ∈ invariantIrreducibleCharacters k S Γ) :
    π Γ S χ = glaubermanCorrespondent S χ := by
  induction hn : Nat.card S using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    subst hn
    rcases subsingleton_or_nontrivial S with _ | _
    · exact hπ.apply_eq_glaubermanCorrespondent_of_isPGroup Nat.prime_two (.of_card (n := 0)
        (by simp)) hcop hχ
    obtain ⟨T, hT, hprime⟩ := Group.IsSolvable.exists_normal_index_prime S
    -- The families agree for `T` by induction, and for `S ⧸ T` by the case of a `p`-group.
    have hlt : Nat.card T < Nat.card S := by
      rw [← T.card_mul_index]
      exact lt_mul_of_one_lt_right Nat.card_pos hprime.one_lt
    obtain ⟨hχirr, hχinv⟩ := mem_invariantIrreducibleCharacters_iff.1 hχ
    have hχT : χ ∈ invariantIrreducibleCharacters k T Γ :=
      mem_invariantIrreducibleCharacters_iff.2 ⟨hχirr, fun t g ↦ hχinv t g⟩
    have hT := ih _ hlt (hcop.coprime_dvd_right T.card_subgroup_dvd_card) hχT rfl
    have hquot := hπ.apply_eq_glaubermanCorrespondent_of_isPGroup hprime
      (.of_card (n := 1) (by rw [← T.index_eq_card, pow_one]))
      (FixedPoints.coprime_natCard_quotient hcop)
      (glaubermanCorrespondent_mem_invariantIrreducibleCharacters T hcop hχ)
    funext y
    obtain ⟨x, rfl⟩ := (FixedPoints.subgroupQuotientEquiv (H := T)).surjective y
    rw [← hπ.apply_apply Γ S hcop T hχ x, hT, hquot,
      glaubermanCorrespondent_glaubermanCorrespondent T hcop hχ]

/-- **The Glauberman correspondence is unique**: two families satisfying the laws of
`TauCeti.IsGlaubermanFamily` agree on the `S`-invariant irreducible characters of `Γ`, for `S`
solvable of order coprime to `|Γ|`. -/
theorem apply_eq (hπ : IsGlaubermanFamily π) (hπ' : IsGlaubermanFamily π') {Γ : Type u}
    {S : Type v} [Group Γ] [Group S] [MulDistribMulAction S Γ] [Finite Γ] [Finite S]
    [Group.IsSolvable S] (hcop : (Nat.card Γ).Coprime (Nat.card S)) {χ : Γ → k}
    (hχ : χ ∈ invariantIrreducibleCharacters k S Γ) : π Γ S χ = π' Γ S χ :=
  (hπ.apply_eq_glaubermanCorrespondent hcop hχ).trans
    (hπ'.apply_eq_glaubermanCorrespondent hcop hχ).symm

/-- **The cyclic case** (Glauberman 1968, Theorem 3, p. 1472, and Theorem 4 (b), p. 1478): for a
cyclic group `S` and the canonical extension `ψ` to `Γ ⋊ S` of an irreducible character `χ` of `Γ`,
every Glauberman family satisfies `ψ (a t) = ε (π Γ S χ) (t)` for one sign `ε`, all generators `a`
of `S` and all `t ∈ C_Γ(S)`. -/
theorem exists_sign_mul_apply (hπ : IsGlaubermanFamily π) {Γ : Type u} {S : Type v} [Group Γ]
    [Group S] [MulDistribMulAction S Γ] [Finite Γ] [Finite S] [IsCyclic S]
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) {χ : Γ → k} (hχ : χ ∈ irreducibleCharacters k Γ)
    {ψ : Γ ⋊[MulDistribMulAction.toMulAut S Γ] S → k}
    (hψ : IsCanonicalExtension (MulDistribMulAction.toMulAut S Γ) χ ψ) :
    ∃ ε : ℤˣ, ∀ a : S, zpowers a = ⊤ → ∀ t : FixedPoints.subgroup S Γ,
      ψ (inr a * inl (t : Γ)) = ((ε : ℤ) : k) * π Γ S χ t := by
  have hinv : χ ∈ invariantIrreducibleCharacters k S Γ :=
    mem_invariantIrreducibleCharacters_iff.2 ⟨hχ, fun s g ↦ hψ.apply_aut s g⟩
  rw [hπ.apply_eq_glaubermanCorrespondent hcop hinv,
    glaubermanCorrespondent_eq_cyclicCorrespondent hcop hinv]
  exact hψ.exists_sign_mul_cyclicCorrespondent hcop hχ

/-- **Constituents of the restriction** (Glauberman 1968, Theorem 5 (d), p. 1480): for every
Glauberman family `π`, `S` solvable of order coprime to `|Γ|` and an `S`-invariant irreducible
character `χ` of `Γ`, the character `π Γ S χ` occurs in the restriction of `χ` to `C_Γ(S)`. -/
theorem restrict_pairing_ne_zero (hπ : IsGlaubermanFamily π) {Γ : Type u} {S : Type v} [Group Γ]
    [Group S] [MulDistribMulAction S Γ] [Finite Γ] [Finite S] [Group.IsSolvable S]
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) {χ : Γ → k}
    (hχ : χ ∈ invariantIrreducibleCharacters k S Γ) :
    ∑ᶠ t : FixedPoints.subgroup S Γ, χ t * π Γ S χ t⁻¹ ≠ 0 := by
  rw [hπ.apply_eq_glaubermanCorrespondent hcop hχ]
  exact (mem_irreducibleCharactersOver.1
    (mem_irreducibleCharactersOver_glaubermanCorrespondent hcop hχ)).2

end IsGlaubermanFamily

end TauCeti
