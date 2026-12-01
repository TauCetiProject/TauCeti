/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.RepresentationTheory.CharacterTable.Glauberman.NormalizedExtension.Quaternion
public import TauCeti.RepresentationTheory.CharacterTable.Glauberman.CanonicalExtension.Values
public import TauCeti.RepresentationTheory.ScalarCommutator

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
* For a linear character `λ ≠ 1` of `C₃`, the extension `ψ λ` of `χ₂` is afforded by a
  representation on which `s` acts with determinant `λ(s)² ≠ 1`, and it is not canonical.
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

/-- `χ₂` is `2` at `1`, `-2` at `-1 = a 2` and `0` elsewhere. -/
theorem χ₂_apply (g : QuaternionGroup 2) :
    χ₂ g = if g = 1 then 2 else if g = a 2 then -2 else 0 :=
  (character_quaternionGroupTwoRep_apply g).trans (trace_quaternionGroupTwoMatrix g)

/-- `-1 = a 2` is the commutator of `i = a 1` and `j = xa 0` in `Q₈`. -/
theorem a_two_mem_commutator : (a 2 : QuaternionGroup 2) ∈ commutator (QuaternionGroup 2) := by
  have h := Subgroup.commutator_mem_commutator (Subgroup.mem_top (a 1 : QuaternionGroup 2))
    (Subgroup.mem_top (xa 0 : QuaternionGroup 2))
  rw [← commutator_def] at h
  convert h using 1
  decide

/-- **The two-dimensional representation of `Q₈` is irreducible**: `-1 = a 2` is a commutator and
acts by `-1`, a primitive square root of unity. -/
theorem isIrreducible_quaternionGroupTwoRep : quaternionGroupTwoRep.IsIrreducible := by
  refine Representation.isIrreducible_of_mem_commutator a_two_mem_commutator (ζ := -1) ?_ ?_
  · rw [Module.finrank_fin_fun]
    exact IsPrimitiveRoot.neg_one 0 (by norm_num)
  · ext v i
    simp [quaternionGroupTwoRep_apply, quaternionGroupTwoMatrix_a_two]

/-- `χ₂` is an irreducible character of `Q₈`. -/
theorem χ₂_mem_irreducibleCharacters : χ₂ ∈ irreducibleCharacters ℂ (QuaternionGroup 2) :=
  mem_irreducibleCharacters_iff.2 ⟨2, _, isIrreducible_quaternionGroupTwoRep, rfl⟩

/-- `|Q₈| = 8` and `|C₃| = 3` are coprime. -/
theorem coprime_card : (Nat.card (QuaternionGroup 2)).Coprime (Nat.card quaternionCycleGroup) := by
  rw [Nat.card_zpowers, Automorphism.orderOf_quaternionCycle, Nat.card_eq_fintype_card,
    QuaternionGroup.card]
  decide

/-- **A normalized extension affords a canonical extension.** If `ρ'` extends
`quaternionGroupTwoRep` to `SL(2, 3)` and `C₃` acts with determinant `1`, the character of `ρ'` is
a canonical extension of `χ₂`. -/
theorem isCanonicalExtension_character (ρ' : Representation ℂ SL23 (Fin 2 → ℂ))
    (h : ∀ g, ρ' (inl g) = quaternionGroupTwoRep g) (hd : ∀ s, (ρ' (inr s)).det = 1) :
    IsCanonicalExtension quaternionCycleGroup.subtype χ₂ ρ'.character := by
  have hcomp : ρ'.comp inl = quaternionGroupTwoRep := MonoidHom.ext h
  refine isCanonicalExtension_iff.2 ⟨mem_irreducibleCharacters_iff.2 ⟨2, ρ', ?_, rfl⟩, ?_, 2, ρ',
    rfl, hd⟩
  · have : Representation.IsIrreducible (ρ'.comp inl) := hcomp ▸ isIrreducible_quaternionGroupTwoRep
    exact Representation.IsIrreducible.of_comp inl
  · ext g
    simp [Representation.character, h]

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

/-- The twist `x ↦ λ(x.right) ρ'(x)` of a representation `ρ'` of `SL(2, 3)` by a linear character
`λ` of `C₃`. -/
@[expose] noncomputable def twist (ρ' : Representation ℂ SL23 (Fin 2 → ℂ))
    (χ : quaternionCycleGroup →* ℂˣ) : Representation ℂ SL23 (Fin 2 → ℂ) where
  toFun x := ((χ x.right : ℂˣ) : ℂ) • ρ' x
  map_one' := by simp
  map_mul' x y := by
    simp only [SemidirectProduct.mul_right, map_mul, Units.val_mul, Module.End.mul_eq_comp,
      LinearMap.comp_smul, LinearMap.smul_comp, smul_smul, mul_comm]

/-- `twist ρ' χ` acts by `χ(x.right) ρ'(x)`. -/
theorem twist_apply (ρ' : Representation ℂ SL23 (Fin 2 → ℂ)) (χ : quaternionCycleGroup →* ℂˣ)
    (x : SL23) : twist ρ' χ x = ((χ x.right : ℂˣ) : ℂ) • ρ' x :=
  rfl

/-- The twist of an extension of `quaternionGroupTwoRep` is again an extension. -/
theorem twist_inl (ρ' : Representation ℂ SL23 (Fin 2 → ℂ)) (χ : quaternionCycleGroup →* ℂˣ)
    (g : QuaternionGroup 2) : twist ρ' χ (inl g) = ρ' (inl g) := by
  simp [twist_apply]

/-- The twist by `λ` multiplies the determinant on `C₃` by `λ²`. -/
theorem det_twist_inr (ρ' : Representation ℂ SL23 (Fin 2 → ℂ)) (χ : quaternionCycleGroup →* ℂˣ)
    (s : quaternionCycleGroup) :
    (twist ρ' χ (inr s)).det = ((χ s : ℂˣ) : ℂ) ^ 2 * (ρ' (inr s)).det := by
  rw [twist_apply, LinearMap.det_smul, Module.finrank_fin_fun, SemidirectProduct.right_inr]

/-- The character of the twist by `λ` is `ψ λ`. -/
theorem character_twist (ρ' : Representation ℂ SL23 (Fin 2 → ℂ)) (χ : quaternionCycleGroup →* ℂˣ)
    (x : SL23) : (twist ρ' χ).character x = ((χ x.right : ℂˣ) : ℂ) * ρ'.character x := by
  rw [Representation.character, twist_apply, map_smul, smul_eq_mul, Representation.character]

/-- **For `λ ≠ 1`, the generator of `C₃` acts on the twist with determinant `λ(s)² ≠ 1`.** -/
theorem det_twist_naturalRep_inr_cycleGen_ne_one {χ : quaternionCycleGroup →* ℂˣ} (hχ : χ ≠ 1) :
    (twist naturalRep χ (inr cycleGen)).det ≠ 1 := by
  rw [det_twist_inr, det_naturalRep_inr, mul_one]
  have hgen : χ cycleGen ≠ 1 := by
    refine fun h1 ↦ hχ (MonoidHom.ext fun s ↦ ?_)
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 s.property
    have hs : s = cycleGen ^ n := Subtype.ext (by simpa using hn.symm)
    rw [hs, map_zpow, h1, one_zpow, MonoidHom.one_apply]
  have h3 : χ cycleGen ^ 3 = 1 := by
    rw [← map_pow, ← Automorphism.orderOf_quaternionCycle]
    rw [show cycleGen ^ orderOf Automorphism.quaternionCycle = 1 from
      Subtype.ext (pow_orderOf_eq_one _), map_one]
  intro h2
  have h2' : χ cycleGen ^ 2 = 1 := Units.ext (by simpa using h2)
  exact hgen (by rw [← h3, pow_succ, h2', one_mul])

/-- **`ψ λ` extends `χ₂` but is not canonical for `λ ≠ 1`**: its value at the generator of `C₃`
is `-λ(s) ≠ -1`. -/
example {χ : quaternionCycleGroup →* ℂˣ} (hχ : χ ≠ 1) :
    (twist naturalRep χ).character ∘ inl = χ₂ ∧
      ¬ IsCanonicalExtension quaternionCycleGroup.subtype χ₂ (twist naturalRep χ).character := by
  refine ⟨funext fun g ↦ ?_, fun h ↦ ?_⟩
  · simp [Representation.character, twist_inl, naturalRep_inl]
  · have h1 := congrFun (isCanonicalExtension_iff_eq.1 h) (inr cycleGen)
    rw [character_twist, character_inr_cycleGen _ naturalRep_inl (det_naturalRep_inr _),
      SemidirectProduct.right_inr, mul_neg_one, neg_inj] at h1
    refine det_twist_naturalRep_inr_cycleGen_ne_one hχ ?_
    rw [det_twist_inr, det_naturalRep_inr, h1]
    norm_num

/-! ### Values -/

/-- **The values of the canonical extension `ψ` of `χ₂` are rational** (Glauberman 1968,
Theorem 2 (b), p. 1470, through `TauCeti.canonicalExtension_values`): `χ₂` takes only the values
`2, -2, 0`, so `ℚ(ψ) = ℚ(χ₂) = ℚ`. -/
example (x : SL23) : ∃ q : ℚ, naturalRep.character x = q := by
  have hψ := isCanonicalExtension_character naturalRep naturalRep_inl det_naturalRep_inr
  have hχ : IntermediateField.adjoin ℚ (Set.range χ₂) = ⊥ := by
    refine le_bot_iff.1 (IntermediateField.adjoin_le_iff.2 ?_)
    rintro _ ⟨g, rfl⟩
    rw [χ₂_apply]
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
  have hinl (g : QuaternionGroup 2) : naturalRep.character (inl g) = χ₂ g := by
    simp [Representation.character, naturalRep_inl]
  refine ⟨?_, ?_, ?_, character_inr_cycleGen _ naturalRep_inl (det_naturalRep_inr _),
    character_inl_a_two_mul_inr_cycleGen _ naturalRep_inl (det_naturalRep_inr _)⟩
  · have h1 := hinl 1
    rw [map_one] at h1
    rw [h1, χ₂_apply]
    simp
  · rw [hinl, χ₂_apply]
    simp [show (a 2 : QuaternionGroup 2) ≠ 1 by decide]
  · rw [hinl, χ₂_apply]
    simp [show (a 1 : QuaternionGroup 2) ≠ 1 by decide,
      show (a 1 : QuaternionGroup 2) ≠ a 2 by decide]

/-- **`ψ ω` is not integral on `C₃`**: for `λ(s) = ω` a primitive cube root of unity, the
character `ψ λ` takes the value `-ω ∉ ℤ` at the generator `s` of `C₃`. -/
example {χ : quaternionCycleGroup →* ℂˣ} {ω : ℂ} (hω : IsPrimitiveRoot ω 3)
    (hχ : ((χ cycleGen : ℂˣ) : ℂ) = ω) :
    (twist naturalRep χ).character (inr cycleGen) = -ω ∧ ∀ z : ℤ, -ω ≠ z := by
  refine ⟨?_, fun z hz ↦ ?_⟩
  · rw [character_twist, SemidirectProduct.right_inr, hχ,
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
