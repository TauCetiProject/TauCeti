/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.Glauberman.Cyclic.Sign
public import TauCeti.RepresentationTheory.CharacterTable.Glauberman.Invariant

/-!
# Glauberman's cyclic correspondence

Let a finite cyclic group `S` act on a finite group `Γ` with coprime orders and let
`C = FixedPoints.subgroup S Γ`. For an `S`-invariant irreducible character `χ` of `Γ`, with
canonical extension `ψ` to `Γ ⋊ S`, Glauberman's Theorem 3 gives a sign `ε` and an irreducible
character `χ*` of `C` with `ψ (a t) = ε χ*(t)` for every generator `a` of `S` and every `t ∈ C`
(`TauCeti.IsCanonicalExtension.existsUnique_sign_mul_irreducibleCharacter`). This file names
`χ*` as `TauCeti.cyclicCorrespondent S χ` and proves the second half of Glauberman's theorem: the
map `χ ↦ χ*` is a bijection from the `S`-invariant irreducible characters of `Γ` onto the
irreducible characters of `C`. For `SL(2, 3) = Q₈ ⋊ C₃` it sends the trivial character to the
trivial character and the two-dimensional character of `Q₈` to the sign character of `{±1}`.

The map is injective because the canonical extensions of distinct invariant characters are
orthogonal on the generator coset `a C`
(`TauCeti.IsCanonicalExtension.sum_apply_inr_mul_inl_mul_apply_inr_mul_inl_inv_eq_zero`), while
the correspondent of each has norm `1` there. It is surjective because both sets have the same
size: by Brauer's permutation lemma `S` fixes as many irreducible characters as conjugacy classes
of `Γ`, and the classes fixed by `S` are those meeting `C`, one for each class of `C`
(`TauCeti.natCard_invariantIrreducibleCharacters_eq_natCard_irreducibleCharacters_of_isCyclic`).

## Main definitions

* `TauCeti.cyclicCorrespondent S χ`: Glauberman's cyclic correspondent of `χ`, an irreducible
  character of `C` when `S` is cyclic, of order coprime to `|Γ|`, and `χ` is `S`-invariant and
  irreducible.
* `TauCeti.cyclicCorrespondentInv S β`: the inverse correspondence, the `S`-invariant irreducible
  character of `Γ` whose correspondent is the irreducible character `β` of `C`.

## Main results

* `TauCeti.IsCanonicalExtension.exists_sign_mul_cyclicCorrespondent`: `ψ (a t) = ε χ*(t)` for a
  sign `ε`, every generator `a` and every `t ∈ C`.
* `TauCeti.IsCanonicalExtension.cyclicCorrespondent_eq_iff`: `χ*` is the irreducible character
  `β` of `C` with `ψ (a t) = ± β(t)` for one generator `a`.
* `TauCeti.cyclicCorrespondent_bijOn`: `χ ↦ χ*` is a bijection from the `S`-invariant irreducible
  characters of `Γ` onto the irreducible characters of `C`.
* `TauCeti.cyclicCorrespondentInv_bijOn`: the inverse is a bijection in the other direction.

## References

* G. Glauberman, *Correspondences of characters for relatively prime operator groups*,
  Canad. J. Math. 20 (1968), 1465–1488, Theorem 3, p. 1472.
* I. M. Isaacs, *Character Theory of Finite Groups*, Theorem 6.32 and Chapter 13.
-/

public section

open SemidirectProduct Subgroup

namespace TauCeti

variable {k Γ S : Type*} [Field k] [Group Γ] [Group S] [MulDistribMulAction S Γ]

variable (S) in
/-- **Glauberman's cyclic correspondent** `χ*` of `χ : Γ → k`: the irreducible character `β` of
`C = FixedPoints.subgroup S Γ` such that, for a canonical extension `ψ` of `χ` to `Γ ⋊ S` and a
sign `ε`, `ψ (a t) = ε β(t)` for every generator `a` of `S` and every `t ∈ C` (Glauberman 1968,
Theorem 3, p. 1472). When `S` is finite cyclic of order coprime to `|Γ|` and `χ` is an
`S`-invariant irreducible character over an algebraically closed field of characteristic zero,
there is exactly one such `β` (`TauCeti.IsCanonicalExtension.cyclicCorrespondent_eq_iff`);
otherwise the value is an arbitrary such `β`, or `0` if there is none. -/
noncomputable def cyclicCorrespondent (χ : Γ → k) : FixedPoints.subgroup S Γ → k :=
  open scoped Classical in
  if h : ∃ β : FixedPoints.subgroup S Γ → k, β ∈ irreducibleCharacters k _ ∧
      ∃ (ψ : Γ ⋊[MulDistribMulAction.toMulAut S Γ] S → k) (ε : ℤˣ),
        IsCanonicalExtension (MulDistribMulAction.toMulAut S Γ) χ ψ ∧
          ∀ a : S, zpowers a = ⊤ → ∀ t : FixedPoints.subgroup S Γ,
            ψ (inr a * inl (t : Γ)) = ((ε : ℤ) : k) * β t
  then h.choose else 0

variable [IsAlgClosed k] [CharZero k] [Finite Γ] [Finite S] [IsCyclic S] {χ : Γ → k}
  {ψ : Γ ⋊[MulDistribMulAction.toMulAut S Γ] S → k}

/-- The correspondent of `χ` is an irreducible character of `C` satisfying the defining sign
relation with every canonical extension of `χ`. -/
private theorem IsCanonicalExtension.cyclicCorrespondent_spec
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) (hχ : χ ∈ irreducibleCharacters k Γ)
    (hψ : IsCanonicalExtension (MulDistribMulAction.toMulAut S Γ) χ ψ) :
    cyclicCorrespondent S χ ∈ irreducibleCharacters k _ ∧
      ∃ ε : ℤˣ, ∀ a : S, zpowers a = ⊤ → ∀ t : FixedPoints.subgroup S Γ,
        ψ (inr a * inl (t : Γ)) = ((ε : ℤ) : k) * cyclicCorrespondent S χ t := by
  have hex : ∃ β : FixedPoints.subgroup S Γ → k, β ∈ irreducibleCharacters k _ ∧
      ∃ (ψ' : Γ ⋊[MulDistribMulAction.toMulAut S Γ] S → k) (ε : ℤˣ),
        IsCanonicalExtension (MulDistribMulAction.toMulAut S Γ) χ ψ' ∧
          ∀ a : S, zpowers a = ⊤ → ∀ t : FixedPoints.subgroup S Γ,
            ψ' (inr a * inl (t : Γ)) = ((ε : ℤ) : k) * β t := by
    obtain ⟨⟨ε, β⟩, ⟨hβ, h⟩, -⟩ := hψ.existsUnique_sign_mul_irreducibleCharacter hcop hχ
    exact ⟨β, hβ, ψ, ε, hψ, h⟩
  rw [cyclicCorrespondent, dite_eq_left_of_eq_true (eq_true hex)]
  obtain ⟨hβ, ψ', ε, hψ', h⟩ := hex.choose_spec
  -- The canonical extension chosen in the definition is `ψ`.
  obtain rfl := (existsUnique_canonicalExtension hcop hχ hψ.apply_aut).unique hψ' hψ
  exact ⟨hβ, ε, h⟩

/-- **Glauberman's cyclic correspondent is an irreducible character** of `C`, for an `S`-invariant
irreducible character `χ` and `S` cyclic of order coprime to `|Γ|`. -/
theorem cyclicCorrespondent_mem_irreducibleCharacters (hcop : (Nat.card Γ).Coprime (Nat.card S))
    (hχ : χ ∈ invariantIrreducibleCharacters k S Γ) :
    cyclicCorrespondent S χ ∈ irreducibleCharacters k (FixedPoints.subgroup S Γ) := by
  rw [mem_invariantIrreducibleCharacters_iff] at hχ
  obtain ⟨ψ, hψ, -⟩ := existsUnique_canonicalExtension (φ := MulDistribMulAction.toMulAut S Γ)
    hcop hχ.1 fun s g => hχ.2 s g
  exact (hψ.cyclicCorrespondent_spec hcop hχ.1).1

/-- **The sign relation of the cyclic correspondent** (Glauberman 1968, Theorem 3, p. 1472). For
`S` cyclic of order coprime to `|Γ|` and the canonical extension `ψ` of an irreducible character
`χ`, there is a sign `ε` with `ψ (a t) = ε χ*(t)` for every generator `a` of `S` and every
`t ∈ C`. -/
theorem IsCanonicalExtension.exists_sign_mul_cyclicCorrespondent
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) (hχ : χ ∈ irreducibleCharacters k Γ)
    (hψ : IsCanonicalExtension (MulDistribMulAction.toMulAut S Γ) χ ψ) :
    ∃ ε : ℤˣ, ∀ a : S, zpowers a = ⊤ → ∀ t : FixedPoints.subgroup S Γ,
      ψ (inr a * inl (t : Γ)) = ((ε : ℤ) : k) * cyclicCorrespondent S χ t :=
  (hψ.cyclicCorrespondent_spec hcop hχ).2

/-- **Characterisation of the cyclic correspondent.** For `S` cyclic of order coprime to `|Γ|`,
the canonical extension `ψ` of an irreducible character `χ` and a single generator `a` of `S`, the
correspondent `χ*` is the unique irreducible character `β` of `C` with `ψ (a t) = ± β(t)` for all
`t ∈ C`. -/
theorem IsCanonicalExtension.cyclicCorrespondent_eq_iff
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) (hχ : χ ∈ irreducibleCharacters k Γ)
    (hψ : IsCanonicalExtension (MulDistribMulAction.toMulAut S Γ) χ ψ) {a : S}
    (ha : zpowers a = ⊤) {β : FixedPoints.subgroup S Γ → k} :
    cyclicCorrespondent S χ = β ↔ β ∈ irreducibleCharacters k _ ∧
      ∃ ε : ℤˣ, ∀ t : FixedPoints.subgroup S Γ, ψ (inr a * inl (t : Γ)) = ((ε : ℤ) : k) * β t := by
  obtain ⟨hmem, ε₀, h₀⟩ := hψ.cyclicCorrespondent_spec hcop hχ
  refine ⟨?_, fun ⟨hβ, ε, h⟩ => ?_⟩
  · rintro rfl
    exact ⟨hmem, ε₀, h₀ a ha⟩
  -- The pair `(ε, β)` satisfies the relation at every generator, since `ψ (b t) = ψ (a t)` for
  -- any two generators `a` and `b`; Glauberman's uniqueness then identifies it with `(ε₀, χ*)`.
  have hgen : ∀ b : S, zpowers b = ⊤ → ∀ t : FixedPoints.subgroup S Γ,
      ψ (inr b * inl (t : Γ)) = ((ε : ℤ) : k) * β t := fun b hb t => by
    rw [h₀ b hb, ← h₀ a ha, h]
  have huniq := (hψ.existsUnique_sign_mul_irreducibleCharacter hcop hχ).unique
    (y₁ := (ε, β)) (y₂ := (ε₀, cyclicCorrespondent S χ)) ⟨hβ, hgen⟩ ⟨hmem, h₀⟩
  exact (congrArg Prod.snd huniq).symm

/-- **Glauberman's cyclic correspondence is a bijection** (Glauberman 1968, Theorem 3, p. 1472).
For a cyclic group `S` acting on `Γ` with coprime orders, over an algebraically closed field of
characteristic zero, `χ ↦ χ*` maps the `S`-invariant irreducible characters of `Γ` bijectively
onto the irreducible characters of `C = FixedPoints.subgroup S Γ`. -/
theorem cyclicCorrespondent_bijOn (hcop : (Nat.card Γ).Coprime (Nat.card S)) :
    Set.BijOn (cyclicCorrespondent S) (invariantIrreducibleCharacters k S Γ)
      (irreducibleCharacters k (FixedPoints.subgroup S Γ)) := by
  let _ : Fintype (FixedPoints.subgroup S Γ) := Fintype.ofFinite _
  have hmaps : Set.MapsTo (cyclicCorrespondent S) (invariantIrreducibleCharacters k S Γ)
      (irreducibleCharacters k (FixedPoints.subgroup S Γ)) := fun χ hχ =>
    cyclicCorrespondent_mem_irreducibleCharacters hcop hχ
  -- Injectivity: the canonical extensions of distinct characters are orthogonal on `a C`, while a
  -- common correspondent would give them the pairing `± |C| ≠ 0` there.
  have hinj : Set.InjOn (cyclicCorrespondent S) (invariantIrreducibleCharacters k S Γ) := by
    intro χ₁ hχ₁ χ₂ hχ₂ heq
    by_contra hne
    have hnorm := sum_mul_inv_self_of_mem_irreducibleCharacters (hmaps hχ₂)
    rw [mem_invariantIrreducibleCharacters_iff] at hχ₁ hχ₂
    obtain ⟨a, ha⟩ := IsCyclic.exists_generator (α := S)
    have ha' : zpowers a = ⊤ := eq_top_iff.2 fun x _ => ha x
    obtain ⟨ψ₁, hψ₁, -⟩ := existsUnique_canonicalExtension
      (φ := MulDistribMulAction.toMulAut S Γ) hcop hχ₁.1 fun s g => hχ₁.2 s g
    obtain ⟨ψ₂, hψ₂, -⟩ := existsUnique_canonicalExtension
      (φ := MulDistribMulAction.toMulAut S Γ) hcop hχ₂.1 fun s g => hχ₂.2 s g
    obtain ⟨ε₁, h₁⟩ := hψ₁.exists_sign_mul_cyclicCorrespondent hcop hχ₁.1
    obtain ⟨ε₂, h₂⟩ := hψ₂.exists_sign_mul_cyclicCorrespondent hcop hχ₂.1
    have horth := hψ₁.sum_apply_inr_mul_inl_mul_apply_inr_mul_inl_inv_eq_zero hcop hχ₁.1 hχ₂.1
      hne hψ₂ ha'
    simp_rw [← coe_inv, h₁ a ha', h₂ a ha', heq, mul_mul_mul_comm, ← Finset.mul_sum,
      hnorm] at horth
    refine (mul_ne_zero ?_ (Nat.cast_ne_zero.2 Nat.card_pos.ne')) horth
    exact mul_ne_zero (Int.cast_ne_zero.2 (Units.ne_zero ε₁))
      (Int.cast_ne_zero.2 (Units.ne_zero ε₂))
  -- Surjectivity: the image has as many elements as the target, which is finite.
  refine ⟨hmaps, hinj, (Set.eq_of_subset_of_ncard_le hmaps.image_subset ?_).symm.subset⟩
  rw [hinj.ncard_image, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
    natCard_invariantIrreducibleCharacters_eq_natCard_irreducibleCharacters_of_isCyclic hcop]

variable (S) in
/-- **The inverse of Glauberman's cyclic correspondence**, written `Λ^{cyc}` by Glauberman: the
`S`-invariant irreducible character `χ` of `Γ` whose cyclic correspondent is `β`. When `S` is
finite cyclic of order coprime to `|Γ|` and `β` is an irreducible character of
`C = FixedPoints.subgroup S Γ`, over an algebraically closed field of characteristic zero, this
character exists and is unique (`TauCeti.cyclicCorrespondentInv_bijOn`); otherwise the value is
unspecified. -/
noncomputable def cyclicCorrespondentInv (β : FixedPoints.subgroup S Γ → k) : Γ → k :=
  Function.invFunOn (cyclicCorrespondent S) (invariantIrreducibleCharacters k S Γ) β

/-- The inverse of the cyclic correspondence maps the irreducible characters of `C` bijectively
onto the `S`-invariant irreducible characters of `Γ`. -/
theorem cyclicCorrespondentInv_bijOn (hcop : (Nat.card Γ).Coprime (Nat.card S)) :
    Set.BijOn (cyclicCorrespondentInv (k := k) S)
      (irreducibleCharacters k (FixedPoints.subgroup S Γ)) (invariantIrreducibleCharacters k S Γ) :=
  (cyclicCorrespondent_bijOn hcop).symm (cyclicCorrespondent_bijOn hcop).invOn_invFunOn.symm

/-- The inverse of the cyclic correspondence takes values in the `S`-invariant irreducible
characters of `Γ`. -/
theorem cyclicCorrespondentInv_mem_invariantIrreducibleCharacters
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) {β : FixedPoints.subgroup S Γ → k}
    (hβ : β ∈ irreducibleCharacters k (FixedPoints.subgroup S Γ)) :
    cyclicCorrespondentInv S β ∈ invariantIrreducibleCharacters k S Γ :=
  (cyclicCorrespondentInv_bijOn hcop).mapsTo hβ

/-- The cyclic correspondent of `cyclicCorrespondentInv S β` is `β`. -/
theorem cyclicCorrespondent_cyclicCorrespondentInv (hcop : (Nat.card Γ).Coprime (Nat.card S))
    {β : FixedPoints.subgroup S Γ → k}
    (hβ : β ∈ irreducibleCharacters k (FixedPoints.subgroup S Γ)) :
    cyclicCorrespondent S (cyclicCorrespondentInv S β) = β :=
  (cyclicCorrespondent_bijOn hcop).invOn_invFunOn.2 hβ

/-- An `S`-invariant irreducible character is recovered from its cyclic correspondent. -/
theorem cyclicCorrespondentInv_cyclicCorrespondent (hcop : (Nat.card Γ).Coprime (Nat.card S))
    (hχ : χ ∈ invariantIrreducibleCharacters k S Γ) :
    cyclicCorrespondentInv S (cyclicCorrespondent S χ) = χ :=
  (cyclicCorrespondent_bijOn hcop).invOn_invFunOn.1 hχ

end TauCeti
