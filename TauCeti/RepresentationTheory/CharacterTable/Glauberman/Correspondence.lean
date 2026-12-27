/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.Glauberman.CompositionSeries
import Mathlib.GroupTheory.Nilpotent
import TauCeti.Algebra.Group.Subgroup.Map
import TauCeti.GroupTheory.QuotientGroup.KerEquiv
import TauCeti.GroupTheory.Solvable.Composition.Series
import TauCeti.RepresentationTheory.CharacterTable.Glauberman.Constituent
import TauCeti.RepresentationTheory.CharacterTable.Glauberman.Independence
import TauCeti.RepresentationTheory.CharacterTable.Glauberman.PGroup
import TauCeti.RepresentationTheory.CharacterTable.Glauberman.Transitivity

/-!
# The Glauberman correspondence

Let a finite solvable group `S` act on a finite group `Γ` with coprime orders, and write
`C = C_Γ(S)`. Glauberman's construction `Λ` along a composition series of `S`
(`TauCeti.GroupCompositionSeries.glaubermanLift`) is a bijection from the irreducible characters of
`C` onto the `S`-invariant irreducible characters of `Γ`, and does not depend on the series. Its
inverse `χ ↦ χ*` is the **Glauberman correspondence**, `TauCeti.glaubermanCorrespondent`.

This file defines the correspondence and proves its characteristic properties. For a `p`-group `S`,
`χ*` is the only irreducible constituent of `χ|_C` whose multiplicity is prime to `p`, and that
multiplicity is `±1` modulo `p`. For a normal subgroup `T` of `S`, the character `χ*` for `T` is
invariant under `S ⧸ T`, and its correspondent for `S ⧸ T` acting on `C_Γ(T)` is the correspondent
of `χ` for `S`. These two properties determine the correspondence; see
`TauCeti.IsGlaubermanFamily` in `TauCeti.RepresentationTheory.CharacterTable.Glauberman.Family`.

## Main definitions

* `TauCeti.glaubermanCorrespondent S χ`: the Glauberman correspondent `χ*` of `χ`, an irreducible
  character of `C_Γ(S)` when `χ` is an `S`-invariant irreducible character of `Γ`.

## Main results

* `TauCeti.GroupCompositionSeries.glaubermanCorrespondent_eq_iff`: `χ* = θ` exactly when `θ` is
  irreducible and `Λ(θ) = χ`.
* `TauCeti.glaubermanCorrespondent_bijOn`: `χ ↦ χ*` is a bijection from the `S`-invariant
  irreducible characters of `Γ` onto the irreducible characters of `C_Γ(S)`.
* `TauCeti.glaubermanCorrespondent_eq_cyclicCorrespondent` and
  `TauCeti.glaubermanCorrespondent_apply_of_smul_eq`: the cases of a cyclic `S` and of the trivial
  action.
* `TauCeti.mem_irreducibleCharactersOver_glaubermanCorrespondent`: `χ*` is a constituent of `χ|_C`.
* `TauCeti.not_dvd_restrict_pairing_iff_eq_glaubermanCorrespondent` and
  `TauCeti.existsUnique_restrict_pairing_not_dvd`: for a `p`-group `S`, exactly one irreducible
  constituent of `χ|_C` has multiplicity prime to `p`, namely `χ*`, and every multiplicity prime to
  `p` is `±1` modulo `p`.
* `TauCeti.glaubermanCorrespondent_mem_invariantIrreducibleCharacters` and
  `TauCeti.glaubermanCorrespondent_glaubermanCorrespondent`: compatibility with a normal subgroup.
* `TauCeti.glaubermanCorrespondent_comp_mulEquiv_apply`: compatibility with isomorphisms of `Γ`
  equivariant along a surjection of acting groups. So the kernel of the action can be divided out,
  and the correspondence commutes with automorphisms of the action.

## References

* G. Glauberman, *Correspondences of characters for relatively prime operator groups*,
  Canad. J. Math. 20 (1968), 1465–1488, Theorem 4, p. 1478, Corollaries 7–8, p. 1479, and
  Theorem 5 (a), (d), p. 1480.
* I. M. Isaacs, *Character Theory of Finite Groups*, Chapter 13.
-/

public section

open Subgroup

namespace TauCeti

variable {k Γ S : Type*} [Field k] [Group Γ] [Group S] [MulDistribMulAction S Γ]

variable (S) in
/-- **The Glauberman correspondent** `χ*` of `χ : Γ → k`: the irreducible character `θ` of
`C_Γ(S)` with `Λ(θ) = χ`, where `Λ` is Glauberman's construction along a composition series of `S`.
When `S` is finite and solvable of order coprime to `|Γ|` and `χ` is an `S`-invariant irreducible
character of the finite group `Γ` over an algebraically closed field of characteristic zero, there
is exactly one such `θ`, the same for every series
(`TauCeti.GroupCompositionSeries.glaubermanCorrespondent_eq_iff`). Otherwise the value is an
arbitrary such `θ` for some series, or `0` if there is none. -/
noncomputable def glaubermanCorrespondent (χ : Γ → k) : FixedPoints.subgroup S Γ → k :=
  open scoped Classical in
  if h : ∃ θ ∈ irreducibleCharacters k (FixedPoints.subgroup S Γ),
      ∃ s : GroupCompositionSeries S, s.glaubermanLift θ = χ
  then h.choose else 0

variable [IsAlgClosed k] [CharZero k] [Finite Γ] [Group.IsSolvable S] {χ : Γ → k}

namespace GroupCompositionSeries

variable (s : GroupCompositionSeries S)

/-- The Glauberman correspondent of `Λ(θ)` is `θ`, for every composition series of `S`. -/
theorem glaubermanCorrespondent_glaubermanLift (hcop : (Nat.card Γ).Coprime (Nat.card S))
    {θ : FixedPoints.subgroup S Γ → k}
    (hθ : θ ∈ irreducibleCharacters k (FixedPoints.subgroup S Γ)) :
    glaubermanCorrespondent S (s.glaubermanLift θ) = θ := by
  have := s.finite
  have hex : ∃ η ∈ irreducibleCharacters k (FixedPoints.subgroup S Γ),
      ∃ t : GroupCompositionSeries S, t.glaubermanLift η = s.glaubermanLift θ := ⟨θ, hθ, s, rfl⟩
  rw [glaubermanCorrespondent, dite_eq_left_of_eq_true (eq_true hex)]
  obtain ⟨hη, t, ht⟩ := hex.choose_spec
  exact s.glaubermanLift_injOn hcop hη hθ ((s.glaubermanLift_eq_glaubermanLift t hcop hη).trans ht)

/-- An `S`-invariant irreducible character `χ` of `Γ` is `Λ(χ*)`, for every composition series
of `S`. -/
theorem glaubermanLift_glaubermanCorrespondent (hcop : (Nat.card Γ).Coprime (Nat.card S))
    (hχ : χ ∈ invariantIrreducibleCharacters k S Γ) :
    s.glaubermanLift (glaubermanCorrespondent S χ) = χ := by
  obtain ⟨θ, hθ, rfl⟩ := s.glaubermanLift_surjOn hcop hχ
  rw [s.glaubermanCorrespondent_glaubermanLift hcop hθ]

end GroupCompositionSeries

variable [Finite S]

/-- **The Glauberman correspondence is a bijection** (Glauberman 1968, Corollary 8, p. 1479): for
a solvable group `S` acting on `Γ` with coprime orders, `χ ↦ χ*` maps the `S`-invariant irreducible
characters of `Γ` bijectively onto the irreducible characters of `C_Γ(S)`. -/
theorem glaubermanCorrespondent_bijOn (hcop : (Nat.card Γ).Coprime (Nat.card S)) :
    Set.BijOn (glaubermanCorrespondent S) (invariantIrreducibleCharacters k S Γ)
      (irreducibleCharacters k (FixedPoints.subgroup S Γ)) := by
  obtain ⟨s⟩ := nonempty_groupCompositionSeries (G := S)
  exact (s.glaubermanLift_bijOn hcop).symm
    ⟨fun _ hχ ↦ s.glaubermanLift_glaubermanCorrespondent hcop hχ,
      fun _ hθ ↦ s.glaubermanCorrespondent_glaubermanLift hcop hθ⟩

/-- The Glauberman correspondent of an `S`-invariant irreducible character of `Γ` is an irreducible
character of `C_Γ(S)`. -/
theorem glaubermanCorrespondent_mem_irreducibleCharacters
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) (hχ : χ ∈ invariantIrreducibleCharacters k S Γ) :
    glaubermanCorrespondent S χ ∈ irreducibleCharacters k (FixedPoints.subgroup S Γ) :=
  (glaubermanCorrespondent_bijOn hcop).mapsTo hχ

omit [Finite S] in
/-- **Characterisation of the Glauberman correspondent** along any composition series of `S`: for
an `S`-invariant irreducible character `χ`, `χ* = θ` exactly when `θ` is irreducible and
`Λ(θ) = χ`. -/
theorem GroupCompositionSeries.glaubermanCorrespondent_eq_iff (s : GroupCompositionSeries S)
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) (hχ : χ ∈ invariantIrreducibleCharacters k S Γ)
    {θ : FixedPoints.subgroup S Γ → k} :
    glaubermanCorrespondent S χ = θ ↔
      θ ∈ irreducibleCharacters k (FixedPoints.subgroup S Γ) ∧ s.glaubermanLift θ = χ := by
  have := s.finite
  refine ⟨?_, ?_⟩
  · rintro rfl
    exact ⟨glaubermanCorrespondent_mem_irreducibleCharacters hcop hχ,
      s.glaubermanLift_glaubermanCorrespondent hcop hχ⟩
  · rintro ⟨hθ, rfl⟩
    exact s.glaubermanCorrespondent_glaubermanLift hcop hθ

omit [Group.IsSolvable S] in
/-- **The cyclic case** (Glauberman 1968, Theorem 4 (b), p. 1478): for a cyclic group `S`, the
Glauberman correspondent is the cyclic correspondent, read off the canonical extension of `χ` to
`Γ ⋊ S`. -/
theorem glaubermanCorrespondent_eq_cyclicCorrespondent [IsCyclic S]
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) (hχ : χ ∈ invariantIrreducibleCharacters k S Γ) :
    glaubermanCorrespondent S χ = cyclicCorrespondent S χ := by
  have hθ := cyclicCorrespondent_mem_irreducibleCharacters hcop hχ
  obtain ⟨s⟩ := nonempty_groupCompositionSeries (G := S)
  rw [s.glaubermanCorrespondent_eq_iff hcop hχ, s.glaubermanLift_eq_cyclicCorrespondentInv hcop hθ]
  exact ⟨hθ, cyclicCorrespondentInv_cyclicCorrespondent hcop hχ⟩

/-- **The trivial action**: if `S` acts trivially on `Γ`, so that `C_Γ(S) = Γ`, then `χ* = χ`. -/
theorem glaubermanCorrespondent_apply_of_smul_eq (hcop : (Nat.card Γ).Coprime (Nat.card S))
    (h : ∀ (a : S) (g : Γ), a • g = g) (hχ : χ ∈ irreducibleCharacters k Γ)
    (x : FixedPoints.subgroup S Γ) : glaubermanCorrespondent S χ x = χ x := by
  have hχ' : χ ∈ invariantIrreducibleCharacters k S Γ :=
    mem_invariantIrreducibleCharacters_iff.2 ⟨hχ, fun a g ↦ by rw [h]⟩
  obtain ⟨s⟩ := nonempty_groupCompositionSeries (G := S)
  rw [← s.glaubermanLift_apply_of_smul_eq hcop h
    (glaubermanCorrespondent_mem_irreducibleCharacters hcop hχ') x,
    s.glaubermanLift_glaubermanCorrespondent hcop hχ']

/-- **The correspondent is a constituent of the restriction** (Glauberman 1968, Theorem 5 (d),
p. 1480): for `S` solvable of order coprime to `|Γ|` and an `S`-invariant irreducible character `χ`
of `Γ`, the correspondent `χ*` occurs in `χ|_{C_Γ(S)}`, that is, `χ` lies over `χ*`. -/
theorem mem_irreducibleCharactersOver_glaubermanCorrespondent
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) (hχ : χ ∈ invariantIrreducibleCharacters k S Γ) :
    χ ∈ irreducibleCharactersOver k (FixedPoints.subgroup S Γ) (glaubermanCorrespondent S χ) := by
  obtain ⟨s⟩ := nonempty_groupCompositionSeries (G := S)
  have h := s.glaubermanLift_mem_irreducibleCharactersOver hcop
    (glaubermanCorrespondent_mem_irreducibleCharacters hcop hχ)
  rwa [s.glaubermanLift_glaubermanCorrespondent hcop hχ] at h

section PGroup

variable {p : ℕ} [Fact p.Prime]

omit [Group.IsSolvable S] in
open scoped Classical in
/-- **Multiplicities in the restriction to `C_Γ(S)` for a `p`-group `S`** (Glauberman 1968,
Theorem 4 (a), p. 1478): there is a sign `ε` such that `χ*` has multiplicity `ε + p n` in
`χ|_{C_Γ(S)}` and every other irreducible character has multiplicity `p n`, for natural numbers
`n`. -/
theorem exists_restrict_pairing_eq_sign_add_mul (hS : IsPGroup p S)
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) (hχ : χ ∈ invariantIrreducibleCharacters k S Γ) :
    ∃ ε : ℤˣ, ∀ μ ∈ irreducibleCharacters k (FixedPoints.subgroup S Γ), ∃ m n : ℕ,
      (Nat.card (FixedPoints.subgroup S Γ) : k)⁻¹ *
        ∑ᶠ t : FixedPoints.subgroup S Γ, χ t * μ t⁻¹ = m ∧
      (m : ℤ) = (if μ = glaubermanCorrespondent S χ then (ε : ℤ) else 0) + p * n := by
  have := hS.isNilpotent
  obtain ⟨s⟩ := nonempty_groupCompositionSeries (G := S)
  have h := s.glaubermanLift_exists_restrict_pairing_eq_sign_add_mul hS hcop
    (glaubermanCorrespondent_mem_irreducibleCharacters hcop hχ)
  rwa [s.glaubermanLift_glaubermanCorrespondent hcop hχ] at h

omit [Group.IsSolvable S] in
/-- **The Glauberman correspondent for a `p`-group** (Glauberman 1968, Theorem 4 (a), p. 1478): an
irreducible character of `C_Γ(S)` has multiplicity prime to `p` in `χ|_{C_Γ(S)}` exactly when it
is `χ*`. -/
theorem not_dvd_restrict_pairing_iff_eq_glaubermanCorrespondent (hS : IsPGroup p S)
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) (hχ : χ ∈ invariantIrreducibleCharacters k S Γ)
    {μ : FixedPoints.subgroup S Γ → k}
    (hμ : μ ∈ irreducibleCharacters k (FixedPoints.subgroup S Γ)) {m : ℕ}
    (hm : (Nat.card (FixedPoints.subgroup S Γ) : k)⁻¹ *
      ∑ᶠ t : FixedPoints.subgroup S Γ, χ t * μ t⁻¹ = m) :
    ¬ p ∣ m ↔ μ = glaubermanCorrespondent S χ := by
  have := hS.isNilpotent
  obtain ⟨s⟩ := nonempty_groupCompositionSeries (G := S)
  refine s.glaubermanLift_restrict_pairing_not_dvd_iff hS hcop
    (glaubermanCorrespondent_mem_irreducibleCharacters hcop hχ) hμ ?_
  rwa [s.glaubermanLift_glaubermanCorrespondent hcop hχ]

omit [Group.IsSolvable S] in
/-- For a `p`-group `S`, the Glauberman correspondent `χ*` is a constituent of `χ|_{C_Γ(S)}` of
multiplicity prime to `p`. -/
theorem exists_restrict_pairing_glaubermanCorrespondent_not_dvd (hS : IsPGroup p S)
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) (hχ : χ ∈ invariantIrreducibleCharacters k S Γ) :
    ∃ m : ℕ, ¬ p ∣ m ∧ (Nat.card (FixedPoints.subgroup S Γ) : k)⁻¹ *
      ∑ᶠ t : FixedPoints.subgroup S Γ, χ t * glaubermanCorrespondent S χ t⁻¹ = m := by
  have := hS.isNilpotent
  have hmem := glaubermanCorrespondent_mem_irreducibleCharacters hcop hχ
  obtain ⟨ε, hε⟩ := exists_restrict_pairing_eq_sign_add_mul hS hcop hχ
  obtain ⟨m, -, hm, -⟩ := hε _ hmem
  exact ⟨m, (not_dvd_restrict_pairing_iff_eq_glaubermanCorrespondent hS hcop hχ hmem hm).2 rfl, hm⟩

omit [Group.IsSolvable S] in
/-- For a `p`-group `S`, a multiplicity prime to `p` in the restriction of an `S`-invariant
irreducible character of `Γ` to `C_Γ(S)` is `±1` modulo `p` (Glauberman 1968, Theorem 4 (a)). -/
theorem restrict_pairing_modEq_one_or_neg_one (hS : IsPGroup p S)
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) (hχ : χ ∈ invariantIrreducibleCharacters k S Γ)
    {μ : FixedPoints.subgroup S Γ → k}
    (hμ : μ ∈ irreducibleCharacters k (FixedPoints.subgroup S Γ)) {m : ℕ}
    (hm : (Nat.card (FixedPoints.subgroup S Γ) : k)⁻¹ *
      ∑ᶠ t : FixedPoints.subgroup S Γ, χ t * μ t⁻¹ = m) (hpm : ¬ p ∣ m) :
    m ≡ 1 [ZMOD p] ∨ m ≡ -1 [ZMOD p] := by
  obtain ⟨ε, hε⟩ := exists_restrict_pairing_eq_sign_add_mul hS hcop hχ
  obtain ⟨m', n, hm', hn⟩ := hε μ hμ
  obtain rfl : m' = m := Nat.cast_injective (hm'.symm.trans hm)
  have hμχ := (not_dvd_restrict_pairing_iff_eq_glaubermanCorrespondent hS hcop hχ hμ hm).1 hpm
  rw [ite_eq_left hμχ] at hn
  rcases Int.units_eq_one_or ε with rfl | rfl <;> [left; right] <;> simp [hn, Int.ModEq]

omit [Group.IsSolvable S] in
/-- **The `p`-group case** (Glauberman 1968, Theorem 4 (a) with Corollary 8): for a `p`-group `S`
acting on `Γ` with coprime orders and an `S`-invariant irreducible character `χ` of `Γ`, exactly one
irreducible character of `C_Γ(S)` has multiplicity prime to `p` in `χ|_{C_Γ(S)}`, namely `χ*`
(`TauCeti.not_dvd_restrict_pairing_iff_eq_glaubermanCorrespondent`), and every multiplicity prime to
`p` is `±1` modulo `p` (`TauCeti.restrict_pairing_modEq_one_or_neg_one`). -/
theorem existsUnique_restrict_pairing_not_dvd (hS : IsPGroup p S)
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) (hχ : χ ∈ invariantIrreducibleCharacters k S Γ) :
    (∃! μ : FixedPoints.subgroup S Γ → k,
      μ ∈ irreducibleCharacters k (FixedPoints.subgroup S Γ) ∧
      ∃ m : ℕ, ¬ p ∣ m ∧ (Nat.card (FixedPoints.subgroup S Γ) : k)⁻¹ *
        ∑ᶠ t : FixedPoints.subgroup S Γ, χ t * μ t⁻¹ = m) ∧
    ∀ μ ∈ irreducibleCharacters k (FixedPoints.subgroup S Γ), ∀ m : ℕ,
      (Nat.card (FixedPoints.subgroup S Γ) : k)⁻¹ *
        ∑ᶠ t : FixedPoints.subgroup S Γ, χ t * μ t⁻¹ = m →
      ¬ p ∣ m → m ≡ 1 [ZMOD p] ∨ m ≡ -1 [ZMOD p] := by
  refine ⟨?_, fun _ hμ _ ↦ restrict_pairing_modEq_one_or_neg_one hS hcop hχ hμ⟩
  have := hS.isNilpotent
  obtain ⟨s⟩ := nonempty_groupCompositionSeries (G := S)
  have h := s.glaubermanLift_existsUnique_restrict_pairing_not_dvd hS hcop
    (glaubermanCorrespondent_mem_irreducibleCharacters hcop hχ)
  rwa [s.glaubermanLift_glaubermanCorrespondent hcop hχ] at h

end PGroup

section Transitivity

variable (T : Subgroup S) [T.Normal]

/-- The correspondent for a normal subgroup `T`, and its own correspondent for `S ⧸ T`, along the
decomposition `Λ_S = Λ_T ∘ Λ_{S ⧸ T}`. -/
private theorem exists_glaubermanCorrespondent_eq_glaubermanLift
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) (hχ : χ ∈ invariantIrreducibleCharacters k S Γ) :
    ∃ (q : GroupCompositionSeries (S ⧸ T))
      (θ : FixedPoints.subgroup (S ⧸ T) (FixedPoints.subgroup T Γ) → k),
      θ ∈ irreducibleCharacters k _ ∧
      (∀ x, θ x = glaubermanCorrespondent S χ (FixedPoints.subgroupQuotientEquiv x)) ∧
      glaubermanCorrespondent T χ = q.glaubermanLift θ := by
  obtain ⟨s⟩ := nonempty_groupCompositionSeries (G := S)
  obtain ⟨t⟩ := nonempty_groupCompositionSeries (G := T)
  obtain ⟨q⟩ := nonempty_groupCompositionSeries (G := S ⧸ T)
  have hθ := glaubermanCorrespondent_mem_irreducibleCharacters hcop hχ
  have hθ' := (FixedPoints.subgroupQuotientEquiv (H := T)).comp_mem_irreducibleCharacters_iff.2 hθ
  refine ⟨q, _, hθ', fun _ ↦ rfl, ?_⟩
  conv_lhs => rw [← s.glaubermanLift_glaubermanCorrespondent hcop hχ,
    s.glaubermanLift_eq_glaubermanLift_glaubermanLift t q hcop hθ]
  exact t.glaubermanCorrespondent_glaubermanLift
    (hcop.coprime_dvd_right T.card_subgroup_dvd_card)
    (q.glaubermanLift_mem_irreducibleCharacters (FixedPoints.coprime_natCard_quotient hcop) hθ')

/-- **The correspondent for a normal subgroup is invariant under the quotient**: for `T` normal in
`S` and an `S`-invariant irreducible character `χ` of `Γ`, the correspondent of `χ` for `T` is an
`S ⧸ T`-invariant irreducible character of `C_Γ(T)`. -/
theorem glaubermanCorrespondent_mem_invariantIrreducibleCharacters
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) (hχ : χ ∈ invariantIrreducibleCharacters k S Γ) :
    glaubermanCorrespondent T χ ∈
      invariantIrreducibleCharacters k (S ⧸ T) (FixedPoints.subgroup T Γ) := by
  obtain ⟨q, θ, hθ, -, hq⟩ := exists_glaubermanCorrespondent_eq_glaubermanLift T hcop hχ
  exact hq ▸ q.glaubermanLift_mem_invariantIrreducibleCharacters
    (FixedPoints.coprime_natCard_quotient hcop) hθ

/-- **Compatibility of the Glauberman correspondence with a normal subgroup** (Glauberman 1968,
Theorem 4, p. 1478): for `T` normal in `S`, the correspondence for `S` is the one for `T` acting on
`Γ`, followed by the one for `S ⧸ T` acting on `C_Γ(T)`, whose fixed subgroup is identified with
`C_Γ(S)`. -/
theorem glaubermanCorrespondent_glaubermanCorrespondent
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) (hχ : χ ∈ invariantIrreducibleCharacters k S Γ)
    (x : FixedPoints.subgroup (S ⧸ T) (FixedPoints.subgroup T Γ)) :
    glaubermanCorrespondent (S ⧸ T) (glaubermanCorrespondent T χ) x =
      glaubermanCorrespondent S χ (FixedPoints.subgroupQuotientEquiv x) := by
  obtain ⟨q, θ, hθ, hθS, hq⟩ := exists_glaubermanCorrespondent_eq_glaubermanLift T hcop hχ
  rw [hq, q.glaubermanCorrespondent_glaubermanLift (FixedPoints.coprime_natCard_quotient hcop) hθ,
    hθS]

end Transitivity

section Transport

variable {S' Γ' : Type*} [Group S'] [Group Γ'] [MulDistribMulAction S' Γ']

/-- The case of an isomorphism of acting groups in
`TauCeti.glaubermanCorrespondent_comp_mulEquiv_apply`. -/
private theorem glaubermanCorrespondent_comp_mulEquiv_apply_of_mulEquiv
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) {e : S' ≃* S} {f : Γ' ≃* Γ}
    (hf : ∀ (s : S') (g : Γ'), f (s • g) = e s • f g)
    (hχ : χ ∈ invariantIrreducibleCharacters k S Γ) (x : FixedPoints.subgroup S' Γ')
    (y : FixedPoints.subgroup S Γ) (hxy : f x = y) :
    glaubermanCorrespondent S' (χ ∘ f) x = glaubermanCorrespondent S χ y := by
  have : Finite Γ' := .of_equiv Γ f.symm.toEquiv
  have : Finite S' := .of_equiv S e.symm.toEquiv
  have : Group.IsSolvable S' :=
    Group.isSolvable_of_isSolvable_injective (f := e.toMonoidHom) e.injective
  have hcop' : (Nat.card Γ').Coprime (Nat.card S') := by
    rwa [Nat.card_congr f.toEquiv, Nat.card_congr e.toEquiv]
  obtain ⟨s⟩ := nonempty_groupCompositionSeries (G := S)
  obtain ⟨s'⟩ := nonempty_groupCompositionSeries (G := S')
  have hθ := glaubermanCorrespondent_mem_irreducibleCharacters hcop hχ
  let c := Subgroup.congrOfMapEq f
    (FixedPoints.map_subgroup (φ := e.toMonoidHom) e.surjective hf)
  have hc (z : FixedPoints.subgroup S' Γ') (w : FixedPoints.subgroup S Γ) (h : f z = w) :
      c z = w := Subtype.ext ((Subgroup.coe_congrOfMapEq_apply _ _ z).trans h)
  have hlift := s'.glaubermanLift_comp_mulEquiv s hcop hf hθ
    (θ' := glaubermanCorrespondent S χ ∘ c) fun z w h ↦ congrArg _ (hc z w h)
  rw [s.glaubermanLift_glaubermanCorrespondent hcop hχ] at hlift
  rw [← hlift, s'.glaubermanCorrespondent_glaubermanLift hcop'
    (c.comp_mem_irreducibleCharacters_iff.2 hθ), Function.comp_apply, hc x y hxy]

omit [Group.IsSolvable S] [Finite S] in
/-- **The Glauberman correspondence is compatible with equivariant isomorphisms** (Glauberman 1968,
Theorem 5 (a), p. 1480, for automorphisms). Let `e : S' →* S` be a surjection of acting groups and
`f : Γ' ≃* Γ` an isomorphism with `f (s • g) = e s • f g`, so that `f` maps `C_Γ'(S')` onto
`C_Γ(S)`. Then the correspondent of `χ ∘ f` for `S'` is `χ* ∘ f`. For `f = 1` and `e` the quotient
by a subgroup acting trivially, this says that the kernel of the action can be divided out. -/
theorem glaubermanCorrespondent_comp_mulEquiv_apply [Finite S'] [Group.IsSolvable S']
    (hcop : (Nat.card Γ).Coprime (Nat.card S')) {e : S' →* S} (he : Function.Surjective e)
    {f : Γ' ≃* Γ} (hf : ∀ (s : S') (g : Γ'), f (s • g) = e s • f g)
    (hχ : χ ∈ invariantIrreducibleCharacters k S Γ) (x : FixedPoints.subgroup S' Γ')
    (y : FixedPoints.subgroup S Γ) (hxy : f x = y) :
    glaubermanCorrespondent S' (χ ∘ f) x = glaubermanCorrespondent S χ y := by
  have : Finite Γ' := .of_equiv Γ f.symm.toEquiv
  have : Finite S := .of_surjective e he
  have : Group.IsSolvable S := Group.isSolvable_of_surjective he
  obtain ⟨hχirr, hχinv⟩ := mem_invariantIrreducibleCharacters_iff.1 hχ
  have hcop' : (Nat.card Γ').Coprime (Nat.card S') := by rwa [Nat.card_congr f.toEquiv]
  have hχf : χ ∘ f ∈ irreducibleCharacters k Γ' := f.comp_mem_irreducibleCharacters_iff.2 hχirr
  -- The kernel `N` of `e` acts trivially, so `C_Γ'(N) = Γ'` is identified with `Γ` by `f`.
  have hN (n : e.ker) (g : Γ') : n • g = g := f.injective <| by
    rw [Subgroup.smul_def, hf, MonoidHom.mem_ker.1 n.property, one_smul]
  have htop : FixedPoints.subgroup e.ker Γ' = ⊤ :=
    eq_top_iff.2 fun g _ ↦ (FixedPoints.mem_subgroup _ Γ' g).2 fun n ↦ hN n g
  let f' : FixedPoints.subgroup e.ker Γ' ≃* Γ :=
    (MulEquiv.subgroupCongr htop).trans (topEquiv.trans f)
  have hf' (g : FixedPoints.subgroup e.ker Γ') : f' g = f g := by simp [f']
  have hres : glaubermanCorrespondent e.ker (χ ∘ f) = χ ∘ f' := funext fun g ↦ by
    rw [glaubermanCorrespondent_apply_of_smul_eq
      (hcop'.coprime_dvd_right e.ker.card_subgroup_dvd_card) hN hχf, Function.comp_apply,
      Function.comp_apply, hf']
  -- Pass to `S' ⧸ N ≃* S` acting on `C_Γ'(N)`.
  have hquot := glaubermanCorrespondent_glaubermanCorrespondent e.ker hcop' (χ := χ ∘ f)
    (mem_invariantIrreducibleCharacters_iff.2 ⟨hχf, fun s g ↦ by simp [hf, hχinv]⟩)
    (FixedPoints.subgroupQuotientEquiv.symm x)
  rw [MulEquiv.apply_symm_apply, hres] at hquot
  rw [← hquot]
  refine glaubermanCorrespondent_comp_mulEquiv_apply_of_mulEquiv
    (hcop.coprime_dvd_right (Subgroup.card_dvd_of_surjective he))
    (e := QuotientGroup.quotientKerEquivOfSurjective e he) (fun s g ↦ ?_) hχ _ y ?_
  · induction s using QuotientGroup.induction_on with
    | H s =>
      rw [hf', hf', coe_quotient_smul_fixedPoints_subgroup, hf,
        TauCeti.QuotientGroup.quotientKerEquivOfSurjective_apply_mk]
  · rw [hf', FixedPoints.coe_coe_subgroupQuotientEquiv_symm, hxy]

end Transport

end TauCeti
