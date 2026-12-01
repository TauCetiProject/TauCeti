/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.RepresentationTheory.CharacterTable.Glauberman.NormalizedExtension.Quaternion
public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.CharacterTable.Glauberman.CanonicalExtension.Values

/-!
# Checks for Glauberman's canonical extension over `SL(2, 3) = Q₈ ⋊ C₃`

Let `χ₂` be the character of the two-dimensional complex representation
`TauCeti.quaternionGroupTwoRep` of `Q₈ = QuaternionGroup 2`, and let `C₃` act on `Q₈` through the
automorphism `quaternionCycle`, `i ↦ j ↦ k ↦ i`, so that `Q₈ ⋊ C₃ ≅ SL(2, 3)`. These examples
check Glauberman's canonical extension (`TauCeti.existsUnique_canonicalExtension`) and its values
(`TauCeti.canonicalExtension_values`) in this case.

* The canonical extension `ψ` of `χ₂` is the character of the normalized extension of
  `quaternionGroupTwoRep`, the natural representation of `SL(2, 3)` on `ℂ²`: its value at the
  generator `s` of `C₃`, an element of order `3`, is `-1`.
* For a linear character `λ ≠ 1` of `C₃`, the extension `ψ λ` of `χ₂` is afforded by the twist
  `Representation.charTwist` of the natural representation by `λ`, on which `s` acts with
  determinant `λ(s)² ≠ 1`, and it is not canonical.
* The values of `ψ` are rational; it takes the values `2, -2, 0, -1, 1` at `1`, `-1`, `i`, `s`
  and `-s`. For `λ(s) = ω` a primitive cube root of unity, `ψ λ` takes the value `-ω ∉ ℤ` at `s`.
-/

public section

open Complex QuaternionGroup SemidirectProduct

namespace TauCeti.Examples.RepresentationTheory.CanonicalExtensionQuaternion

open InvariantCharacters SU2 NormalizedExtensionQuaternion

/-- `SL(2, 3)` as `Q₈ ⋊ C₃`, with `C₃` acting through `quaternionCycle`. -/
abbrev SL23 : Type := QuaternionGroup 2 ⋊[quaternionCycleGroup.subtype] quaternionCycleGroup

/-- The character `χ₂` of the two-dimensional representation of `Q₈`. -/
noncomputable abbrev χ₂ : QuaternionGroup 2 → ℂ := quaternionGroupTwoRep.character

/-- `χ₂` is an irreducible character of `Q₈`. -/
theorem χ₂_mem_irreducibleCharacters : χ₂ ∈ irreducibleCharacters ℂ (QuaternionGroup 2) :=
  mem_irreducibleCharacters_iff.2 ⟨2, _, isIrreducible_quaternionGroupTwoRep, rfl⟩

/-- `|Q₈| = 8` and `|C₃| = 3` are coprime. -/
theorem coprime_card : (Nat.card (QuaternionGroup 2)).Coprime (Nat.card quaternionCycleGroup) := by
  rw [Nat.card_zpowers, Automorphism.orderOf_quaternionCycle, Nat.card_eq_fintype_card,
    QuaternionGroup.card]
  decide

/-- The character of an extension `ρ'` of `quaternionGroupTwoRep` to `SL(2, 3)` restricts to `χ₂`
on `Q₈`. -/
theorem character_comp_inl (ρ' : Representation ℂ SL23 (Fin 2 → ℂ))
    (h : ∀ g, ρ' (inl g) = quaternionGroupTwoRep g) : ρ'.character ∘ inl = χ₂ := by
  rw [← Representation.character_comp,
    show ρ'.comp inl = quaternionGroupTwoRep from MonoidHom.ext h]

/-- **A normalized extension affords a canonical extension.** If `ρ'` extends
`quaternionGroupTwoRep` to `SL(2, 3)` and `C₃` acts with determinant `1`, the character of `ρ'` is
a canonical extension of `χ₂`. -/
theorem isCanonicalExtension_character (ρ' : Representation ℂ SL23 (Fin 2 → ℂ))
    (h : ∀ g, ρ' (inl g) = quaternionGroupTwoRep g) (hd : ∀ s, (ρ' (inr s)).det = 1) :
    IsCanonicalExtension quaternionCycleGroup.subtype χ₂ ρ'.character := by
  have hc := character_comp_inl ρ' h
  have := Representation.isIrreducible_of_character_comp_mem_irreducibleCharacters ρ' inl
    (hc ▸ χ₂_mem_irreducibleCharacters)
  exact isCanonicalExtension_iff.2 ⟨character_mem_irreducibleCharacters ρ', hc, 2, ρ', rfl, hd⟩

/-- The character of `ρ'` at the generator of `C₃` is `-1`, for an extension `ρ'` of
`quaternionGroupTwoRep` on which the generator acts with determinant `1`. -/
theorem character_inr_cycleGen (ρ' : Representation ℂ SL23 (Fin 2 → ℂ))
    (h : ∀ g, ρ' (inl g) = quaternionGroupTwoRep g) (hd : (ρ' (inr cycleGen)).det = 1) :
    ρ'.character (inr cycleGen) = -1 := by
  rw [Representation.character, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin 2)),
    LinearMap.toMatrix_eq_toMatrix', toMatrix'_inr_cycleGen ρ' h hd,
    coe_binaryTetrahedralOmega_inv, Quaternion.trace_toComplexMatrix]
  norm_num

/-- The character of `ρ'` at `-s = inl (a 2) * inr s`, for the generator `s` of `C₃`, is `1`. -/
theorem character_inl_a_two_mul_inr_cycleGen (ρ' : Representation ℂ SL23 (Fin 2 → ℂ))
    (h : ∀ g, ρ' (inl g) = quaternionGroupTwoRep g) (hd : (ρ' (inr cycleGen)).det = 1) :
    ρ'.character (inl (a 2) * inr cycleGen) = 1 := by
  have hneg : ρ' (inl (a 2) * inr cycleGen) = -ρ' (inr cycleGen) := by
    ext v i
    simp [h, quaternionGroupTwoRep_apply, quaternionGroupTwoMatrix_a_two]
  rw [Representation.character, hneg, map_neg, ← Representation.character,
    character_inr_cycleGen ρ' h hd, neg_neg]

/-- The normalized extension of `quaternionGroupTwoRep` to `SL(2, 3)`. -/
noncomputable def naturalRep : Representation ℂ SL23 (Fin 2 → ℂ) :=
  existsUnique_extension_quaternionCycleGroup.exists.choose

/-- `naturalRep` extends `quaternionGroupTwoRep`. -/
theorem naturalRep_inl (g : QuaternionGroup 2) : naturalRep (inl g) = quaternionGroupTwoRep g :=
  existsUnique_extension_quaternionCycleGroup.exists.choose_spec.1 g

/-- `C₃` acts on `naturalRep` with determinant `1`. -/
theorem det_naturalRep_inr (s : quaternionCycleGroup) : (naturalRep (inr s)).det = 1 :=
  existsUnique_extension_quaternionCycleGroup.exists.choose_spec.2 s

/-- **The canonical extension of `χ₂` is the character of the natural representation** of
`SL(2, 3)`, the normalized extension of `quaternionGroupTwoRep`. -/
theorem isCanonicalExtension_iff_eq {ψ : SL23 → ℂ} :
    IsCanonicalExtension quaternionCycleGroup.subtype χ₂ ψ ↔ ψ = naturalRep.character := by
  have h₀ := isCanonicalExtension_character naturalRep naturalRep_inl det_naturalRep_inr
  refine ⟨fun hψ ↦ ?_, fun hψ ↦ hψ ▸ h₀⟩
  exact (existsUnique_canonicalExtension coprime_card χ₂_mem_irreducibleCharacters
    fun s g ↦ character_quaternionGroupTwoRep_mulAut_apply _ g).unique hψ h₀

/-- **The canonical extension `ψ` of `χ₂` takes the value `-1` at the generator of `C₃`**, an
element of order `3` of `SL(2, 3)`. -/
example {ψ : SL23 → ℂ} (hψ : IsCanonicalExtension quaternionCycleGroup.subtype χ₂ ψ) :
    ψ (inr cycleGen) = -1 := by
  rw [isCanonicalExtension_iff_eq.1 hψ]
  exact character_inr_cycleGen _ naturalRep_inl (det_naturalRep_inr _)

/-! ### The other extensions `ψ λ` -/

/-- **For `λ ≠ 1`, the generator of `C₃` acts on the twist of `naturalRep` by `λ` with
determinant `λ(s)² ≠ 1`.** -/
theorem det_charTwist_naturalRep_inr_cycleGen_ne_one {χ : quaternionCycleGroup →* ℂˣ}
    (hχ : χ ≠ 1) :
    (Representation.charTwist (χ.comp rightHom) naturalRep (inr cycleGen)).det ≠ 1 := by
  rw [Representation.charTwist_apply, LinearMap.det_smul, Module.finrank_fin_fun,
    det_naturalRep_inr, mul_one, MonoidHom.comp_apply, rightHom_inr]
  have hgen : χ cycleGen ≠ 1 := by
    refine fun h1 ↦ hχ (MonoidHom.ext fun s ↦ ?_)
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 s.property
    have hs : s = cycleGen ^ n := Subtype.ext (by simpa using hn.symm)
    rw [hs, map_zpow, h1, one_zpow, MonoidHom.one_apply]
  have h3 : χ cycleGen ^ 3 = 1 := by rw [← map_pow, cycleGen_pow_three, map_one]
  intro h2
  have h2' : χ cycleGen ^ 2 = 1 := Units.ext (by simpa using h2)
  exact hgen (by rw [← h3, pow_succ, h2', one_mul])

/-- **`ψ λ` extends `χ₂` but is not canonical for `λ ≠ 1`**: it is afforded by the twist of
`naturalRep` by `λ`, on which the generator of `C₃` acts with determinant `λ(s)² ≠ 1`. -/
example {χ : quaternionCycleGroup →* ℂˣ} (hχ : χ ≠ 1) :
    (Representation.charTwist (χ.comp rightHom) naturalRep).character ∘ inl = χ₂ ∧
      ¬ IsCanonicalExtension quaternionCycleGroup.subtype χ₂
        (Representation.charTwist (χ.comp rightHom) naturalRep).character :=
  ⟨character_comp_inl _ fun g ↦ by simp [naturalRep_inl],
    fun h ↦ det_charTwist_naturalRep_inr_cycleGen_ne_one hχ (h.det_inr_eq_one _ rfl _)⟩

/-! ### Values -/

/-- **The values of the canonical extension `ψ` of `χ₂` are rational** (Glauberman 1968,
Theorem 2 (b), p. 1470, through `TauCeti.canonicalExtension_values`): `χ₂` takes only the values
`2, -2, 0`, so `ℚ(ψ) = ℚ(χ₂) = ℚ`. -/
example (x : SL23) : ∃ q : ℚ, naturalRep.character x = q := by
  have hψ := isCanonicalExtension_character naturalRep naturalRep_inl det_naturalRep_inr
  have hχ : IntermediateField.adjoin ℚ (Set.range χ₂) = ⊥ := by
    refine le_bot_iff.1 (IntermediateField.adjoin_le_iff.2 ?_)
    rintro _ ⟨g, rfl⟩
    rw [χ₂, character_quaternionGroupTwoRep_apply, trace_quaternionGroupTwoMatrix]
    split_ifs
    · exact ⟨2, by simp⟩
    · exact ⟨-2, by simp⟩
    · exact ⟨0, by simp⟩
  have hx : naturalRep.character x ∈ IntermediateField.adjoin ℚ (Set.range naturalRep.character) :=
    IntermediateField.subset_adjoin _ _ ⟨x, rfl⟩
  rw [((canonicalExtension_values coprime_card χ₂_mem_irreducibleCharacters hψ).1).trans hχ,
    IntermediateField.mem_bot] at hx
  obtain ⟨q, hq⟩ := hx
  exact ⟨q, hq.symm⟩

/-- **Values `2, -2, 0, -1, 1`**: the canonical extension `ψ` of `χ₂` takes these values at `1`,
`-1 = inl (a 2)`, `i = inl (a 1)`, the generator `s` of `C₃` and `-s`. -/
example : naturalRep.character 1 = 2 ∧ naturalRep.character (inl (a 2)) = -2 ∧
    naturalRep.character (inl (a 1)) = 0 ∧ naturalRep.character (inr cycleGen) = -1 ∧
    naturalRep.character (inl (a 2) * inr cycleGen) = 1 := by
  have hinl (g : QuaternionGroup 2) : naturalRep.character (inl g) = χ₂ g :=
    congrFun (character_comp_inl naturalRep naturalRep_inl) g
  refine ⟨?_, ?_, ?_, character_inr_cycleGen _ naturalRep_inl (det_naturalRep_inr _),
    character_inl_a_two_mul_inr_cycleGen _ naturalRep_inl (det_naturalRep_inr _)⟩
  · have h1 := hinl 1
    rw [map_one] at h1
    rw [h1, χ₂, character_quaternionGroupTwoRep_apply, trace_quaternionGroupTwoMatrix]
    simp
  · rw [hinl, χ₂, character_quaternionGroupTwoRep_apply, trace_quaternionGroupTwoMatrix]
    simp [show (a 2 : QuaternionGroup 2) ≠ 1 by decide]
  · rw [hinl, χ₂, character_quaternionGroupTwoRep_apply, trace_quaternionGroupTwoMatrix]
    simp [show (a 1 : QuaternionGroup 2) ≠ 1 by decide,
      show (a 1 : QuaternionGroup 2) ≠ a 2 by decide]

/-- **`ψ λ` is not integer-valued on `C₃`**, unlike the canonical extension
(`TauCeti.IsCanonicalExtension.exists_int_eq_apply_inr`): for `λ(s) = ω` a primitive cube root of
unity, the character `ψ λ` takes the value `-ω ∉ ℤ` at the generator `s` of `C₃`. -/
example {χ : quaternionCycleGroup →* ℂˣ} {ω : ℂ} (hω : IsPrimitiveRoot ω 3)
    (hχ : ((χ cycleGen : ℂˣ) : ℂ) = ω) :
    (Representation.charTwist (χ.comp rightHom) naturalRep).character (inr cycleGen) = -ω ∧
      ∀ z : ℤ, -ω ≠ z := by
  refine ⟨?_, fun z hz ↦ ?_⟩
  · rw [Representation.char_charTwist, MonoidHom.comp_apply, rightHom_inr, hχ,
      character_inr_cycleGen _ naturalRep_inl (det_naturalRep_inr _), mul_neg_one]
  · -- `ω = w` for the integer `w = -z`, with `w³ = 1`, so `w = 1` and `ω = 1`, of order `1`.
    have hωz : ω = ((-z : ℤ) : ℂ) := by push_cast; linear_combination -hz
    have h3 : ((-z) ^ 3 : ℤ) = 1 := by exact_mod_cast hωz ▸ hω.pow_eq_one
    have hfac : (-z - 1) * ((-z) ^ 2 + -z + 1) = 0 := by linear_combination h3
    have hz1 : -z = 1 := by
      rcases mul_eq_zero.1 hfac with h | h
      · linarith
      · nlinarith [sq_nonneg (2 * z - 1)]
    exact hω.ne_one (by norm_num) (by rw [hωz, hz1, Int.cast_one])

end TauCeti.Examples.RepresentationTheory.CanonicalExtensionQuaternion
