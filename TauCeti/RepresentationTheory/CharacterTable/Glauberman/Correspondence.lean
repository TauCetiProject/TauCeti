/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.Glauberman.CompositionSeries
import Mathlib.GroupTheory.Nilpotent
import TauCeti.GroupTheory.Solvable.Basic
import TauCeti.GroupTheory.Solvable.Composition.Series
import TauCeti.RepresentationTheory.CharacterTable.Glauberman.Independence
import TauCeti.RepresentationTheory.CharacterTable.Glauberman.PGroup
import TauCeti.RepresentationTheory.CharacterTable.Glauberman.Transitivity

/-!
# The Glauberman correspondence

Let a finite solvable group `S` act on a finite group `Γ` with coprime orders, and write
`C = C_Γ(S)` for the fixed subgroup and `Irr_S(Γ)` for the `S`-invariant irreducible characters of
`Γ`. Glauberman's composition-series construction `Λ`
(`TauCeti.GroupCompositionSeries.glaubermanLift`) maps `Irr(C)` bijectively onto `Irr_S(Γ)`, and
does not depend on the series. Its inverse is the **Glauberman correspondence** `χ ↦ χ*`.

This file defines the correspondence and characterises it by laws that do not mention any
composition series. A *Glauberman family* assigns to every coprime action a map
`π(Γ, S) : (Γ → k) → (C_Γ(S) → k)` such that, for every finite solvable `S` acting coprimely on a
finite `Γ`:
* `π(Γ, S)` maps `Irr_S(Γ)` bijectively onto `Irr(C_Γ(S))`;
* when `S` is a `p`-group, `π(Γ, S)(χ)` occurs in `χ|_C` with multiplicity prime to `p`;
* for every normal subgroup `T` of `S`, `π(Γ, T)(χ)` is `S ⧸ T`-invariant and
  `π(Γ, S)(χ) = π(C_Γ(T), S ⧸ T)(π(Γ, T)(χ))`, once the fixed points of `S ⧸ T` in `C_Γ(T)` are
  identified with `C_Γ(S)`.

The correspondence `χ ↦ χ*` is a Glauberman family, and every Glauberman family agrees with it on
`Irr_S(Γ)`. So any two Glauberman families (in the same universes) agree on `Irr_S(Γ)` for every
finite solvable `S` acting coprimely on a finite `Γ`; all their other values are unconstrained.
Statements about the Glauberman correspondence can therefore be made for an arbitrary family
satisfying these laws.

## Main definitions

* `TauCeti.glaubermanCorrespondent S χ`: the Glauberman correspondent `χ*`, the irreducible
  character `θ` of `C_Γ(S)` with `Λ(θ) = χ`.
* `TauCeti.IsGlaubermanFamily π`: the laws of a Glauberman family.

## Main results

* `TauCeti.glaubermanCorrespondent_bijOn`: `χ ↦ χ*` is a bijection from `Irr_S(Γ)` onto `Irr(C)`.
* `TauCeti.existsUnique_restrict_pairing_not_dvd` and
  `TauCeti.restrict_pairing_modEq_of_not_dvd`: for a `p`-group `S`, exactly one irreducible
  character of `C` has multiplicity prime to `p` in `χ|_C`, it is `χ*`, and that multiplicity is
  `≡ ±1 (mod p)`.
* `TauCeti.glaubermanCorrespondent_glaubermanCorrespondent`: the correspondence for `S` is the one
  for a normal subgroup `T` followed by the one for `S ⧸ T` acting on `C_Γ(T)`.
* `TauCeti.glaubermanCorrespondent_eq_cyclicCorrespondent`: for cyclic `S` it is the cyclic
  correspondence.
* `TauCeti.isGlaubermanFamily_glaubermanCorrespondent` and `TauCeti.exists_isGlaubermanFamily`:
  the correspondence is a Glauberman family, so a Glauberman family exists.
* `TauCeti.IsGlaubermanFamily.apply_eq_glaubermanCorrespondent` and
  `TauCeti.IsGlaubermanFamily.apply_eq`: every Glauberman family is the correspondence on
  `Irr_S(Γ)`, so two Glauberman families agree there.
* `TauCeti.IsGlaubermanFamily.exists_sign_of_isCyclic`: for cyclic `S`, a generator `a` and the
  canonical extension `ψ` of `χ`, every Glauberman family satisfies `ψ(a t) = ε π(Γ, S)(χ)(t)` for
  a sign `ε`.

## References

* G. Glauberman, *Correspondences of characters for relatively prime operator groups*,
  Canad. J. Math. 20 (1968), 1465–1488, Theorem 4, p. 1478, and Corollaries 7–8, p. 1479.
* B. Späth and C. Vallejo Rodríguez, *Brauer characters and coprime action*, J. Algebra 457
  (2016), 276–311, §1, pp. 278–279, for the compatibility law.
* G. Navarro, *Character Theory and the McKay Conjecture* (2018), Chapter 2, for the
  characterisation by these laws.
* I. M. Isaacs, *Character Theory of Finite Groups*, Chapter 13.
-/

public section

open Subgroup SemidirectProduct

universe u v w

namespace TauCeti

section Correspondent

variable {k Γ S : Type*} [Field k] [Group Γ] [Group S] [MulDistribMulAction S Γ]

variable (S) in
/-- **The Glauberman correspondent** `χ*` of `χ : Γ → k`: an irreducible character `θ` of
`C = C_Γ(S)` whose Glauberman character `Λ(θ)` along some composition series of `S` is `χ`. When
`S` is solvable of order coprime to `|Γ|` and `χ` is an `S`-invariant irreducible character over an
algebraically closed field of characteristic zero, there is exactly one such `θ`, and it does not
depend on the series (Glauberman 1968, Corollary 8, p. 1479;
`TauCeti.GroupCompositionSeries.glaubermanCorrespondent_eq_iff`). Otherwise the value is an
arbitrary such `θ`, or `0` if there is none. -/
noncomputable def glaubermanCorrespondent (χ : Γ → k) : FixedPoints.subgroup S Γ → k :=
  open scoped Classical in
  if h : ∃ θ ∈ irreducibleCharacters k (FixedPoints.subgroup S Γ),
      ∃ s : GroupCompositionSeries S, s.glaubermanLift θ = χ
  then h.choose else 0

variable [IsAlgClosed k] [CharZero k] [Finite Γ]

section Solvable

variable [Group.IsSolvable S]

/-- **The correspondent of `Λ(θ)` is `θ`**: for `S` solvable of order coprime to `|Γ|`, any
composition series of `S` and an irreducible character `θ` of `C_Γ(S)`. -/
theorem GroupCompositionSeries.glaubermanCorrespondent_glaubermanLift
    (s : GroupCompositionSeries S) (hcop : (Nat.card Γ).Coprime (Nat.card S))
    {θ : FixedPoints.subgroup S Γ → k}
    (hθ : θ ∈ irreducibleCharacters k (FixedPoints.subgroup S Γ)) :
    glaubermanCorrespondent S (s.glaubermanLift θ) = θ := by
  have := s.finite
  have hex : ∃ θ' ∈ irreducibleCharacters k (FixedPoints.subgroup S Γ),
      ∃ s' : GroupCompositionSeries S, s'.glaubermanLift θ' = s.glaubermanLift θ :=
    ⟨θ, hθ, s, rfl⟩
  rw [glaubermanCorrespondent, dite_eq_left_of_eq_true (eq_true hex)]
  obtain ⟨hθ', s', h⟩ := hex.choose_spec
  exact s.glaubermanLift_injOn hcop hθ' hθ
    ((s.glaubermanLift_eq_glaubermanLift s' hcop hθ').trans h)

/-- **`Λ(χ*)` is `χ`**: for `S` solvable of order coprime to `|Γ|`, any composition series of `S`
and an `S`-invariant irreducible character `χ` of `Γ`. -/
theorem GroupCompositionSeries.glaubermanLift_glaubermanCorrespondent
    (s : GroupCompositionSeries S) (hcop : (Nat.card Γ).Coprime (Nat.card S)) {χ : Γ → k}
    (hχ : χ ∈ invariantIrreducibleCharacters k S Γ) :
    s.glaubermanLift (glaubermanCorrespondent S χ) = χ := by
  obtain ⟨θ, hθ, rfl⟩ := s.glaubermanLift_surjOn hcop hχ
  rw [s.glaubermanCorrespondent_glaubermanLift hcop hθ]

/-- **Characterisation of the Glauberman correspondent**: for `S` solvable of order coprime to
`|Γ|`, an `S`-invariant irreducible character `χ` of `Γ`, an irreducible character `θ` of `C_Γ(S)`
and any composition series of `S`, `χ* = θ` exactly when `Λ(θ) = χ`. -/
theorem GroupCompositionSeries.glaubermanCorrespondent_eq_iff (s : GroupCompositionSeries S)
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) {χ : Γ → k}
    (hχ : χ ∈ invariantIrreducibleCharacters k S Γ) {θ : FixedPoints.subgroup S Γ → k}
    (hθ : θ ∈ irreducibleCharacters k (FixedPoints.subgroup S Γ)) :
    glaubermanCorrespondent S χ = θ ↔ s.glaubermanLift θ = χ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← h, s.glaubermanLift_glaubermanCorrespondent hcop hχ]
  · rw [← h, s.glaubermanCorrespondent_glaubermanLift hcop hθ]

variable [Finite S]

/-- **The Glauberman correspondence is a bijection** (Glauberman 1968, Corollary 8, p. 1479): for
`S` solvable of order coprime to `|Γ|`, `χ ↦ χ*` maps the `S`-invariant irreducible characters of
`Γ` bijectively onto the irreducible characters of `C_Γ(S)`. -/
theorem glaubermanCorrespondent_bijOn (hcop : (Nat.card Γ).Coprime (Nat.card S)) :
    Set.BijOn (glaubermanCorrespondent (k := k) (Γ := Γ) S)
      (invariantIrreducibleCharacters k S Γ)
      (irreducibleCharacters k (FixedPoints.subgroup S Γ)) :=
  have s := (nonempty_groupCompositionSeries (G := S)).some
  (s.glaubermanLift_bijOn hcop).symm
    ⟨fun _ hχ ↦ s.glaubermanLift_glaubermanCorrespondent hcop hχ,
      fun _ hθ ↦ s.glaubermanCorrespondent_glaubermanLift hcop hθ⟩

/-- **The Glauberman correspondent is an irreducible character** of `C_Γ(S)`, for `S` solvable of
order coprime to `|Γ|` and an `S`-invariant irreducible character `χ` of `Γ`. -/
theorem glaubermanCorrespondent_mem_irreducibleCharacters
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) {χ : Γ → k}
    (hχ : χ ∈ invariantIrreducibleCharacters k S Γ) :
    glaubermanCorrespondent S χ ∈ irreducibleCharacters k (FixedPoints.subgroup S Γ) :=
  (glaubermanCorrespondent_bijOn hcop).mapsTo hχ

/-- **The trivial action**: if `S` is solvable of order coprime to `|Γ|` and acts trivially on
`Γ`, then `χ*` is the restriction of `χ` to `C_Γ(S) = Γ`. -/
theorem glaubermanCorrespondent_apply_of_smul_eq (hcop : (Nat.card Γ).Coprime (Nat.card S))
    (h : ∀ (a : S) (g : Γ), a • g = g) {χ : Γ → k}
    (hχ : χ ∈ invariantIrreducibleCharacters k S Γ) (x : FixedPoints.subgroup S Γ) :
    glaubermanCorrespondent S χ x = χ x := by
  have s := (nonempty_groupCompositionSeries (G := S)).some
  conv_rhs => rw [← s.glaubermanLift_glaubermanCorrespondent hcop hχ]
  exact (s.glaubermanLift_apply_of_smul_eq hcop h
    (glaubermanCorrespondent_mem_irreducibleCharacters hcop hχ) x).symm

/-- Along a normal subgroup `T` of `S`, the correspondent of `χ` for `T` is the Glauberman
character, for `S ⧸ T` acting on `C_Γ(T)`, of `χ*` read on the fixed points of `S ⧸ T`. -/
private theorem glaubermanCorrespondent_subgroup_eq_glaubermanLift
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) (T : Subgroup S) [T.Normal] {χ : Γ → k}
    (hχ : χ ∈ invariantIrreducibleCharacters k S Γ) (q : GroupCompositionSeries (S ⧸ T)) :
    glaubermanCorrespondent T χ =
      q.glaubermanLift (glaubermanCorrespondent S χ ∘ FixedPoints.subgroupQuotientEquiv) := by
  obtain ⟨t⟩ := nonempty_groupCompositionSeries (G := T)
  have s := (nonempty_groupCompositionSeries (G := S)).some
  have hθ := glaubermanCorrespondent_mem_irreducibleCharacters hcop hχ
  have hθ' :=
    (FixedPoints.subgroupQuotientEquiv (H := T) (α := Γ)).comp_mem_irreducibleCharacters_iff.2 hθ
  conv_lhs => rw [← s.glaubermanLift_glaubermanCorrespondent hcop hχ,
    s.glaubermanLift_eq_glaubermanLift_glaubermanLift t q hcop hθ]
  exact t.glaubermanCorrespondent_glaubermanLift (hcop.coprime_dvd_right T.card_subgroup_dvd_card)
    (q.glaubermanLift_mem_irreducibleCharacters (FixedPoints.coprime_natCard_quotient hcop) hθ')

/-- **The correspondent along a normal subgroup is invariant under the quotient** (Glauberman 1968,
Corollary 8, p. 1479): for a normal subgroup `T` of `S`, the correspondent of `χ` for `T` acting on
`Γ` is an `S ⧸ T`-invariant irreducible character of `C_Γ(T)`. -/
theorem glaubermanCorrespondent_mem_invariantIrreducibleCharacters_quotient
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) (T : Subgroup S) [T.Normal] {χ : Γ → k}
    (hχ : χ ∈ invariantIrreducibleCharacters k S Γ) :
    glaubermanCorrespondent T χ ∈
      invariantIrreducibleCharacters k (S ⧸ T) (FixedPoints.subgroup T Γ) := by
  obtain ⟨q⟩ := nonempty_groupCompositionSeries (G := S ⧸ T)
  rw [glaubermanCorrespondent_subgroup_eq_glaubermanLift hcop T hχ q]
  exact q.glaubermanLift_mem_invariantIrreducibleCharacters
    (FixedPoints.coprime_natCard_quotient hcop)
    ((FixedPoints.subgroupQuotientEquiv (H := T) (α := Γ)).comp_mem_irreducibleCharacters_iff.2
      (glaubermanCorrespondent_mem_irreducibleCharacters hcop hχ))

/-- **Transitivity of the Glauberman correspondence** (Glauberman 1968, Theorem 4, p. 1478): for
a normal subgroup `T` of `S`, the correspondent of `χ` for `S` is obtained by first taking its
correspondent for `T` acting on `Γ`, then the correspondent of that for `S ⧸ T` acting on `C_Γ(T)`,
whose fixed subgroup is identified with `C_Γ(S)` by `FixedPoints.subgroupQuotientEquiv`. -/
theorem glaubermanCorrespondent_glaubermanCorrespondent
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) (T : Subgroup S) [T.Normal] {χ : Γ → k}
    (hχ : χ ∈ invariantIrreducibleCharacters k S Γ) :
    glaubermanCorrespondent (S ⧸ T) (glaubermanCorrespondent T χ) =
      glaubermanCorrespondent S χ ∘ FixedPoints.subgroupQuotientEquiv := by
  obtain ⟨q⟩ := nonempty_groupCompositionSeries (G := S ⧸ T)
  rw [glaubermanCorrespondent_subgroup_eq_glaubermanLift hcop T hχ q]
  exact q.glaubermanCorrespondent_glaubermanLift (FixedPoints.coprime_natCard_quotient hcop)
    ((FixedPoints.subgroupQuotientEquiv (H := T) (α := Γ)).comp_mem_irreducibleCharacters_iff.2
      (glaubermanCorrespondent_mem_irreducibleCharacters hcop hχ))

end Solvable

section PGroup

variable [Finite S] {p : ℕ} [Fact p.Prime]

/-- **The correspondent for a `p`-group is the constituent of multiplicity prime to `p`**
(Glauberman 1968, Theorem 4 (a), p. 1478): for a `p`-group `S` of order coprime to `|Γ|`, an
`S`-invariant irreducible character `χ` of `Γ` and an irreducible character `μ` of `C = C_Γ(S)`
whose multiplicity in `χ|_C` is `m`, `m` is prime to `p` exactly when `μ = χ*`. -/
theorem restrict_pairing_not_dvd_iff_eq_glaubermanCorrespondent (hS : IsPGroup p S)
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) {χ : Γ → k}
    (hχ : χ ∈ invariantIrreducibleCharacters k S Γ) {μ : FixedPoints.subgroup S Γ → k}
    (hμ : μ ∈ irreducibleCharacters k (FixedPoints.subgroup S Γ)) {m : ℕ}
    (hm : (Nat.card (FixedPoints.subgroup S Γ) : k)⁻¹ *
      ∑ᶠ t : FixedPoints.subgroup S Γ, χ t * μ t⁻¹ = m) :
    ¬ p ∣ m ↔ μ = glaubermanCorrespondent S χ := by
  have := hS.isNilpotent
  have s := (nonempty_groupCompositionSeries (G := S)).some
  rw [← s.glaubermanLift_glaubermanCorrespondent hcop hχ] at hm
  exact s.glaubermanLift_restrict_pairing_not_dvd_iff hS hcop
    (glaubermanCorrespondent_mem_irreducibleCharacters hcop hχ) hμ hm

/-- **Multiplicities prime to `p` are `≡ ±1 (mod p)`** (Glauberman 1968, Theorem 4 (a), p. 1478):
for a `p`-group `S` of order coprime to `|Γ|` and an `S`-invariant irreducible character `χ` of
`Γ`, every multiplicity `m` prime to `p` of an irreducible character of `C = C_Γ(S)` in `χ|_C` is
congruent to `1` or to `-1` modulo `p`. -/
theorem restrict_pairing_modEq_of_not_dvd (hS : IsPGroup p S)
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) {χ : Γ → k}
    (hχ : χ ∈ invariantIrreducibleCharacters k S Γ) {μ : FixedPoints.subgroup S Γ → k}
    (hμ : μ ∈ irreducibleCharacters k (FixedPoints.subgroup S Γ)) {m : ℕ}
    (hm : (Nat.card (FixedPoints.subgroup S Γ) : k)⁻¹ *
      ∑ᶠ t : FixedPoints.subgroup S Γ, χ t * μ t⁻¹ = m) (hpm : ¬ p ∣ m) :
    (m : ℤ) ≡ 1 [ZMOD p] ∨ (m : ℤ) ≡ -1 [ZMOD p] := by
  have := hS.isNilpotent
  have s := (nonempty_groupCompositionSeries (G := S)).some
  have hμχ := (restrict_pairing_not_dvd_iff_eq_glaubermanCorrespondent hS hcop hχ hμ hm).1 hpm
  rw [← s.glaubermanLift_glaubermanCorrespondent hcop hχ] at hm
  obtain ⟨ε, hε⟩ := s.glaubermanLift_exists_restrict_pairing_eq_sign_add_mul hS hcop
    (glaubermanCorrespondent_mem_irreducibleCharacters hcop hχ)
  obtain ⟨m', n, hm', hn⟩ := hε μ hμ
  have heq : m' = m := Nat.cast_injective (hm'.symm.trans hm)
  simp only [hμχ, ↓reduceIte, heq] at hn
  have hmod : (m : ℤ) ≡ ε [ZMOD p] :=
    Int.modEq_iff_dvd.2 ⟨-n, by rw [hn]; ring⟩
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [Units.val_one] at hmod
    exact Or.inl hmod
  · rw [Units.val_neg, Units.val_one] at hmod
    exact Or.inr hmod

/-- **The `p`-group case** (Glauberman 1968, Theorem 4 (a), p. 1478): for a `p`-group `S` of order
coprime to `|Γ|` and an `S`-invariant irreducible character `χ` of `Γ`, exactly one irreducible
character of `C = C_Γ(S)` occurs in `χ|_C` with multiplicity prime to `p`, namely `χ*`
(`TauCeti.restrict_pairing_not_dvd_iff_eq_glaubermanCorrespondent`), and every multiplicity prime
to `p` of an irreducible character of `C` in `χ|_C` is congruent to `1` or to `-1` modulo `p`
(`TauCeti.restrict_pairing_modEq_of_not_dvd`). -/
theorem existsUnique_restrict_pairing_not_dvd (hS : IsPGroup p S)
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) {χ : Γ → k}
    (hχ : χ ∈ invariantIrreducibleCharacters k S Γ) :
    (∃! μ : FixedPoints.subgroup S Γ → k,
      μ ∈ irreducibleCharacters k (FixedPoints.subgroup S Γ) ∧
      ∃ m : ℕ, ¬ p ∣ m ∧ (Nat.card (FixedPoints.subgroup S Γ) : k)⁻¹ *
        ∑ᶠ t : FixedPoints.subgroup S Γ, χ t * μ t⁻¹ = m) ∧
    ∀ μ ∈ irreducibleCharacters k (FixedPoints.subgroup S Γ), ∀ m : ℕ,
      (Nat.card (FixedPoints.subgroup S Γ) : k)⁻¹ *
        ∑ᶠ t : FixedPoints.subgroup S Γ, χ t * μ t⁻¹ = m →
      ¬ p ∣ m → (m : ℤ) ≡ 1 [ZMOD p] ∨ (m : ℤ) ≡ -1 [ZMOD p] := by
  refine ⟨?_, fun μ hμ m hm hpm ↦ restrict_pairing_modEq_of_not_dvd hS hcop hχ hμ hm hpm⟩
  have := hS.isNilpotent
  have s := (nonempty_groupCompositionSeries (G := S)).some
  rw [← s.glaubermanLift_glaubermanCorrespondent hcop hχ]
  exact s.glaubermanLift_existsUnique_restrict_pairing_not_dvd hS hcop
    (glaubermanCorrespondent_mem_irreducibleCharacters hcop hχ)

end PGroup

section Cyclic

variable [Finite S] [IsCyclic S]

/-- **For a cyclic acting group the Glauberman correspondence is the cyclic correspondence**
(Glauberman 1968, Theorem 4 (b), p. 1478): for `S` cyclic of order coprime to `|Γ|` and an
`S`-invariant irreducible character `χ` of `Γ`, `χ*` is the cyclic correspondent of `χ`. -/
theorem glaubermanCorrespondent_eq_cyclicCorrespondent
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) {χ : Γ → k}
    (hχ : χ ∈ invariantIrreducibleCharacters k S Γ) :
    glaubermanCorrespondent S χ = cyclicCorrespondent S χ := by
  have s := (nonempty_groupCompositionSeries (G := S)).some
  have hθ := glaubermanCorrespondent_mem_irreducibleCharacters hcop hχ
  conv_rhs => rw [← s.glaubermanLift_glaubermanCorrespondent hcop hχ,
    s.glaubermanLift_eq_cyclicCorrespondentInv hcop hθ]
  exact (cyclicCorrespondent_cyclicCorrespondentInv hcop hθ).symm

end Cyclic

end Correspondent

section Family

variable {k : Type w} [Field k]

/-- The laws of a **Glauberman family**. A family `π` assigns to every group `Γ`, every group `S`
and every action of `S` on `Γ` by automorphisms a map from functions on `Γ` to functions on
`C_Γ(S)`. It is a Glauberman family when, for every finite solvable `S` acting on a finite `Γ`
with coprime orders:
* `π Γ S` maps `Irr_S(Γ)` bijectively onto the irreducible characters of `C_Γ(S)`;
* when `S` is a `p`-group, `π Γ S χ` occurs in `χ|_{C_Γ(S)}` with multiplicity prime to `p`;
* for every normal subgroup `T` of `S` and `χ ∈ Irr_S(Γ)`, the character `π Γ T χ` of `C_Γ(T)` is
  invariant under `S ⧸ T`, and `π (C_Γ(T)) (S ⧸ T) (π Γ T χ)` is `π Γ S χ` read through the
  identification `FixedPoints.subgroupQuotientEquiv` of the fixed points of `S ⧸ T` in `C_Γ(T)`
  with `C_Γ(S)`.
Values off `Irr_S(Γ)`, and for nonsolvable or noncoprime pairs, are unconstrained. The Glauberman
correspondence is a Glauberman family (`TauCeti.isGlaubermanFamily_glaubermanCorrespondent`), and
every Glauberman family agrees with it on `Irr_S(Γ)`
(`TauCeti.IsGlaubermanFamily.apply_eq_glaubermanCorrespondent`). -/
structure IsGlaubermanFamily
    (π : ∀ (Γ : Type u) (S : Type v) [Group Γ] [Group S] [MulDistribMulAction S Γ],
      (Γ → k) → FixedPoints.subgroup S Γ → k) : Prop where
  /-- `π Γ S` is a bijection from `Irr_S(Γ)` onto `Irr(C_Γ(S))`. -/
  bijOn {Γ : Type u} {S : Type v} [Group Γ] [Group S] [Finite Γ] [Finite S]
    [MulDistribMulAction S Γ] [Group.IsSolvable S] (hcop : (Nat.card Γ).Coprime (Nat.card S)) :
    Set.BijOn (π Γ S) (invariantIrreducibleCharacters k S Γ)
      (irreducibleCharacters k (FixedPoints.subgroup S Γ))
  /-- For a `p`-group `S`, `π Γ S χ` occurs in `χ|_{C_Γ(S)}` with multiplicity prime to `p`. -/
  exists_restrict_pairing_not_dvd {Γ : Type u} {S : Type v} [Group Γ] [Group S] [Finite Γ]
    [Finite S] [MulDistribMulAction S Γ] {p : ℕ} [Fact p.Prime] (hS : IsPGroup p S)
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) {χ : Γ → k}
    (hχ : χ ∈ invariantIrreducibleCharacters k S Γ) :
    ∃ m : ℕ, ¬ p ∣ m ∧ (Nat.card (FixedPoints.subgroup S Γ) : k)⁻¹ *
      ∑ᶠ t : FixedPoints.subgroup S Γ, χ t * π Γ S χ t⁻¹ = m
  /-- For a normal subgroup `T` of `S`, `π Γ T χ` is an `S ⧸ T`-invariant irreducible character
  of `C_Γ(T)`. -/
  mem_invariantIrreducibleCharacters_quotient {Γ : Type u} {S : Type v} [Group Γ] [Group S]
    [Finite Γ] [Finite S] [MulDistribMulAction S Γ] [Group.IsSolvable S]
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) (T : Subgroup S) [T.Normal] {χ : Γ → k}
    (hχ : χ ∈ invariantIrreducibleCharacters k S Γ) :
    π Γ T χ ∈ invariantIrreducibleCharacters k (S ⧸ T) (FixedPoints.subgroup T Γ)
  /-- For a normal subgroup `T` of `S` and `χ ∈ Irr_S(Γ)`, `π (C_Γ(T)) (S ⧸ T) (π Γ T χ)` is
  `π Γ S χ` read through `FixedPoints.subgroupQuotientEquiv`. -/
  apply_apply_quotient {Γ : Type u} {S : Type v} [Group Γ] [Group S] [Finite Γ] [Finite S]
    [MulDistribMulAction S Γ] [Group.IsSolvable S] (hcop : (Nat.card Γ).Coprime (Nat.card S))
    (T : Subgroup S) [T.Normal] {χ : Γ → k} (hχ : χ ∈ invariantIrreducibleCharacters k S Γ) :
    π (FixedPoints.subgroup T Γ) (S ⧸ T) (π Γ T χ) =
      π Γ S χ ∘ FixedPoints.subgroupQuotientEquiv

variable [IsAlgClosed k] [CharZero k]

/-- **The Glauberman correspondence exists** (Glauberman 1968, Theorem 4, p. 1478, and
Corollaries 7–8, p. 1479): `χ ↦ χ*` is a Glauberman family. -/
theorem isGlaubermanFamily_glaubermanCorrespondent :
    IsGlaubermanFamily fun (_ : Type u) (S : Type v) _ _ _ ↦
      glaubermanCorrespondent (k := k) S where
  bijOn hcop := glaubermanCorrespondent_bijOn hcop
  exists_restrict_pairing_not_dvd hS hcop := by
    intro χ hχ
    obtain ⟨⟨μ, ⟨hμ, m, hpm, hm⟩, -⟩, -⟩ := existsUnique_restrict_pairing_not_dvd hS hcop hχ
    obtain rfl := (restrict_pairing_not_dvd_iff_eq_glaubermanCorrespondent hS hcop hχ hμ hm).1 hpm
    exact ⟨m, hpm, hm⟩
  mem_invariantIrreducibleCharacters_quotient hcop T :=
    glaubermanCorrespondent_mem_invariantIrreducibleCharacters_quotient hcop T
  apply_apply_quotient hcop T := glaubermanCorrespondent_glaubermanCorrespondent hcop T

/-- **A Glauberman family exists** (Glauberman 1968, Theorem 4, p. 1478, and Corollaries 7–8,
p. 1479); `TauCeti.isGlaubermanFamily_glaubermanCorrespondent` gives the witness `χ ↦ χ*`. -/
theorem exists_isGlaubermanFamily :
    ∃ π : ∀ (Γ : Type u) (S : Type v) [Group Γ] [Group S] [MulDistribMulAction S Γ],
      (Γ → k) → FixedPoints.subgroup S Γ → k, IsGlaubermanFamily π :=
  ⟨_, isGlaubermanFamily_glaubermanCorrespondent⟩

variable {π : ∀ (Γ : Type u) (S : Type v) [Group Γ] [Group S] [MulDistribMulAction S Γ],
  (Γ → k) → FixedPoints.subgroup S Γ → k}

/-- A Glauberman family is the Glauberman correspondence on the invariant characters of a
`p`-group: the `p`-group law determines it. -/
theorem IsGlaubermanFamily.apply_eq_glaubermanCorrespondent_of_isPGroup
    (hπ : IsGlaubermanFamily π) {Γ : Type u} {S : Type v} [Group Γ] [Group S] [Finite Γ]
    [Finite S] [MulDistribMulAction S Γ] {p : ℕ} [Fact p.Prime] (hS : IsPGroup p S)
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) {χ : Γ → k}
    (hχ : χ ∈ invariantIrreducibleCharacters k S Γ) :
    π Γ S χ = glaubermanCorrespondent S χ := by
  have := hS.isNilpotent
  obtain ⟨m, hpm, hm⟩ := hπ.exists_restrict_pairing_not_dvd hS hcop hχ
  exact (restrict_pairing_not_dvd_iff_eq_glaubermanCorrespondent hS hcop hχ
    ((hπ.bijOn hcop).mapsTo hχ) hm).1 hpm

/-- **Uniqueness of the Glauberman correspondence** (Navarro 2018, Chapter 2): every Glauberman
family agrees with the Glauberman correspondence `χ ↦ χ*` on the `S`-invariant irreducible
characters, for every finite solvable `S` acting on a finite `Γ` with coprime orders. -/
theorem IsGlaubermanFamily.apply_eq_glaubermanCorrespondent (hπ : IsGlaubermanFamily π)
    {Γ : Type u} {S : Type v} [Group Γ] [Group S] [Finite Γ] [Finite S]
    [MulDistribMulAction S Γ] [Group.IsSolvable S] (hcop : (Nat.card Γ).Coprime (Nat.card S))
    {χ : Γ → k} (hχ : χ ∈ invariantIrreducibleCharacters k S Γ) :
    π Γ S χ = glaubermanCorrespondent S χ := by
  induction hn : Nat.card S using Nat.strong_induction_on generalizing S with
  | _ n ih =>
  subst hn
  rcases subsingleton_or_nontrivial S with hS | hS
  · -- The trivial group is a `2`-group.
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact hπ.apply_eq_glaubermanCorrespondent_of_isPGroup (.of_subsingleton 2 S) hcop hχ
  -- Descend through a normal subgroup `T` of prime index `p`; `S ⧸ T` is a `p`-group.
  obtain ⟨T, hT, hp⟩ := Group.IsSolvable.exists_normal_index_prime S
  have : Fact T.index.Prime := ⟨hp⟩
  have hQ : IsPGroup T.index (S ⧸ T) :=
    IsPGroup.of_card (n := 1) (by rw [pow_one, T.index_eq_card])
  have hlt : Nat.card T < Nat.card S := by
    rw [← T.card_mul_index]
    exact lt_mul_of_one_lt_right Nat.card_pos hp.one_lt
  have hcopT := hcop.coprime_dvd_right T.card_subgroup_dvd_card
  have hχT : χ ∈ invariantIrreducibleCharacters k T Γ :=
    mem_invariantIrreducibleCharacters_iff.2
      ⟨invariantIrreducibleCharacters_subset_irreducibleCharacters hχ,
        fun t g ↦ by
          simpa [Subgroup.smul_def] using (mem_invariantIrreducibleCharacters_iff.1 hχ).2 t g⟩
  have hν := hπ.mem_invariantIrreducibleCharacters_quotient hcop T hχ
  rw [ih _ hlt hcopT hχT rfl] at hν
  have h := hπ.apply_apply_quotient hcop T hχ
  rw [ih _ hlt hcopT hχT rfl, hπ.apply_eq_glaubermanCorrespondent_of_isPGroup hQ
    (FixedPoints.coprime_natCard_quotient hcop) hν,
    glaubermanCorrespondent_glaubermanCorrespondent hcop T hχ] at h
  exact (FixedPoints.subgroupQuotientEquiv.surjective.injective_comp_right h).symm

/-- **The Glauberman correspondence is unique** (Navarro 2018, Chapter 2): two Glauberman families
agree on the `S`-invariant irreducible characters, for every finite solvable `S` acting on a finite
`Γ` with coprime orders. -/
theorem IsGlaubermanFamily.apply_eq
    {π' : ∀ (Γ : Type u) (S : Type v) [Group Γ] [Group S] [MulDistribMulAction S Γ],
      (Γ → k) → FixedPoints.subgroup S Γ → k}
    (hπ : IsGlaubermanFamily π) (hπ' : IsGlaubermanFamily π') {Γ : Type u} {S : Type v}
    [Group Γ] [Group S] [Finite Γ] [Finite S] [MulDistribMulAction S Γ] [Group.IsSolvable S]
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) {χ : Γ → k}
    (hχ : χ ∈ invariantIrreducibleCharacters k S Γ) : π Γ S χ = π' Γ S χ :=
  (hπ.apply_eq_glaubermanCorrespondent hcop hχ).trans
    (hπ'.apply_eq_glaubermanCorrespondent hcop hχ).symm

/-- **The cyclic case** (Glauberman 1968, Theorem 3, p. 1472, and Theorem 4 (b), p. 1478): for a
cyclic group `S` of order coprime to `|Γ|`, an `S`-invariant irreducible character `χ` of `Γ` and
its canonical extension `ψ` to `Γ ⋊ S`, every Glauberman family `π` satisfies
`ψ(a t) = ε · π Γ S χ t` for a sign `ε`, every generator `a` of `S` and every `t ∈ C_Γ(S)`. -/
theorem IsGlaubermanFamily.exists_sign_of_isCyclic (hπ : IsGlaubermanFamily π) {Γ : Type u}
    {S : Type v} [Group Γ] [Group S] [Finite Γ] [Finite S] [MulDistribMulAction S Γ]
    [IsCyclic S] (hcop : (Nat.card Γ).Coprime (Nat.card S)) {χ : Γ → k}
    (hχ : χ ∈ invariantIrreducibleCharacters k S Γ)
    {ψ : Γ ⋊[MulDistribMulAction.toMulAut S Γ] S → k}
    (hψ : IsCanonicalExtension (MulDistribMulAction.toMulAut S Γ) χ ψ) :
    ∃ ε : ℤˣ, ∀ a : S, zpowers a = ⊤ → ∀ t : FixedPoints.subgroup S Γ,
      ψ (inr a * inl (t : Γ)) = ((ε : ℤ) : k) * π Γ S χ t := by
  rw [hπ.apply_eq_glaubermanCorrespondent hcop hχ,
    glaubermanCorrespondent_eq_cyclicCorrespondent hcop hχ]
  exact hψ.exists_sign_mul_cyclicCorrespondent hcop
    (invariantIrreducibleCharacters_subset_irreducibleCharacters hχ)

end Family

end TauCeti
