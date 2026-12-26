/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Character.Charpoly.Basic
public import TauCeti.RepresentationTheory.CharacterTable.Cyclotomic.FieldOfValues
public import TauCeti.RepresentationTheory.CharacterTable.Cyclotomic.PowerTwist
public import TauCeti.RepresentationTheory.CharacterTable.Glauberman.CanonicalExtension.Basic

/-!
# Galois conjugates and values of the canonical extension

Let a finite group `S` act on a finite group `Γ` through `φ`, and let `ψ` be a canonical extension
(`TauCeti.IsCanonicalExtension`) of an irreducible character `χ` of `Γ` to `Γ ⋊[φ] S`, over an
algebraically closed field of characteristic zero.

For `j` coprime to `|Γ ⋊ S|`, the canonical extension of `χ^{(j)} : g ↦ χ(g ^ j)` is
`ψ^{(j)} : x ↦ ψ(x ^ j)` (`TauCeti.IsCanonicalExtension.apply_pow`): `ψ^{(j)}` is irreducible,
extends `χ^{(j)}`, and every representation affording it has determinant `(det ρ(x)) ^ j` at `x`
for a representation `ρ` affording `ψ` (`Representation.det_eq_det_pow_of_character_eq`), so it
is still trivial on `S`.

When `|Γ|` and `|S|` are coprime, this gives the values of `ψ` (Glauberman 1968, Theorem 2 (b),
p. 1470). An automorphism of a cyclotomic field fixing the values of `χ` acts on characters
through a power map `j` fixing `χ`, so by uniqueness of the canonical extension it fixes `ψ`. Hence
`ℚ(ψ) = ℚ(χ)` (`TauCeti.IsCanonicalExtension.adjoin_range_eq`), the fields being read through
`IsPrimitiveRoot.adjoin_range_eq_map_fixedField_cyclotomicPowerStabilizer`. On `S` every power map
fixes `ψ`: by the Chinese remainder theorem a power `j` coprime to `|S|` agrees on `S` with a
power `j'` that is `1` modulo `|Γ|`, and `j'` fixes `χ`. The same holds on a product `s g` with
`g ∈ Γ` fixed by `s`, whose powers are computed coordinatewise: `ψ(s ^ j g) = ψ(s g)` for `j`
coprime to `|S|` (`TauCeti.IsCanonicalExtension.apply_inr_pow_mul_inl`). So `ψ ∘ inr` is a virtual
character of `S` fixed by every power map, and `ψ(s)` is an integer
(`TauCeti.IsCanonicalExtension.exists_int_eq_apply_inr`, through
`TauCeti.exists_int_eq_of_forall_apply_pow_eq`). The Chinese remainder step, which lifts a power
map coprime to `|S|` to a power map of `Γ ⋊ S` fixing `χ`, stands in for Glauberman's Lemma 1
(`ℚ(ζ_m) ⊓ ℚ(ζ_n) = ℚ` for coprime `m`, `n`, `TauCeti.Cyclotomic.complexField_inf_eq_bot`):
integrality only needs the cyclotomic field of order `|S|`, and no intersection of cyclotomic
fields. The two statements together are `TauCeti.canonicalExtension_values`.

## Main results

* `TauCeti.IsCanonicalExtension.apply_pow`: the canonical extension of `χ^{(j)}` is `ψ^{(j)}`.
* `TauCeti.IsCanonicalExtension.apply_pow_eq_self`: power maps fixing `χ` fix `ψ`.
* `TauCeti.IsCanonicalExtension.adjoin_range_eq`: `ℚ(ψ) = ℚ(χ)`.
* `TauCeti.exists_pow_eq_pow_and_pow_eq`: a power map of `Γ ⋊ S` agreeing with prescribed
  power maps on `Γ` and on `S` (Chinese remainder theorem).
* `TauCeti.IsCanonicalExtension.apply_inr_pow_mul_inl`: `ψ(s ^ j g) = ψ(s g)` for `j` coprime to
  `|S|` and `g` fixed by `s`.
* `TauCeti.IsCanonicalExtension.exists_int_eq_apply_inr`: `ψ(s) ∈ ℤ` for `s ∈ S`.
* `TauCeti.canonicalExtension_values`: both, for the canonical extension of
  `TauCeti.existsUnique_canonicalExtension`.

## References

* G. Glauberman, *Correspondences of characters for relatively prime operator groups*,
  Canad. J. Math. 20 (1968), 1465–1488, Theorem 2, p. 1470.
-/

public section

open Module SemidirectProduct IntermediateField

namespace TauCeti

variable {k Γ S : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Group Γ] [Group S] [Finite Γ]
  [Finite S] {φ : S →* MulAut Γ}

/-- **Galois conjugates of the canonical extension.** For `j` coprime to `|Γ ⋊ S|`, if `ψ` is the
canonical extension of `χ`, then `x ↦ ψ (x ^ j)` is the canonical extension of `g ↦ χ (g ^ j)`. -/
theorem IsCanonicalExtension.apply_pow {χ : Γ → k} {ψ : Γ ⋊[φ] S → k}
    (hψ : IsCanonicalExtension φ χ ψ) {j : ℕ} (hj : j.Coprime (Nat.card (Γ ⋊[φ] S))) :
    IsCanonicalExtension φ (fun g => χ (g ^ j)) fun x => ψ (x ^ j) := by
  obtain ⟨hirr, hinl, n, ρ, hρ, hdet⟩ := isCanonicalExtension_iff.1 hψ
  have hirr' := apply_pow_mem_irreducibleCharacters hirr hj
  obtain ⟨m, ρ', -, hρ'⟩ := mem_irreducibleCharacters_iff.1 hirr'
  refine isCanonicalExtension_iff.2 ⟨hirr', ?_, m, ρ', hρ', fun s => ?_⟩
  · funext g
    simpa only [Function.comp_apply, map_pow] using congrFun hinl (g ^ j)
  · rw [Representation.det_eq_det_pow_of_character_eq ρ ρ' fun y _ => by rw [hρ', hρ], hdet,
      one_pow]

/-- **Power maps fixing `χ` fix its canonical extension.** For `|Γ|` and `|S|` coprime and `j`
coprime to `|Γ ⋊ S|`, if `χ (g ^ j) = χ g` for every `g`, then the canonical extension `ψ` of `χ`
satisfies `ψ (x ^ j) = ψ x` for every `x`. -/
theorem IsCanonicalExtension.apply_pow_eq_self (hcop : (Nat.card Γ).Coprime (Nat.card S))
    {χ : Γ → k} (hχ : χ ∈ irreducibleCharacters k Γ) {ψ : Γ ⋊[φ] S → k}
    (hψ : IsCanonicalExtension φ χ ψ) {j : ℕ}
    (hj : j.Coprime (Nat.card (Γ ⋊[φ] S))) (hχj : ∀ g, χ (g ^ j) = χ g) (x : Γ ⋊[φ] S) :
    ψ (x ^ j) = ψ x := by
  have h := hψ.apply_pow hj
  rw [show (fun g => χ (g ^ j)) = χ from funext hχj] at h
  exact congrFun ((existsUnique_canonicalExtension hcop hχ hψ.apply_aut).unique h hψ) x

omit [Finite Γ] [Finite S] in
/-- **Chinese remainder for power maps of `Γ ⋊ S`.** For `|Γ|` and `|S|` coprime, `i` coprime to
`|Γ|` and `j` coprime to `|S|`, there is a power `j'` coprime to `|Γ ⋊ S|` that agrees with `i` on
`Γ` and with `j` on `S`. -/
theorem exists_pow_eq_pow_and_pow_eq (hcop : (Nat.card Γ).Coprime (Nat.card S)) {i j : ℕ}
    (hi : i.Coprime (Nat.card Γ)) (hj : j.Coprime (Nat.card S)) :
    ∃ j' : ℕ, j'.Coprime (Nat.card (Γ ⋊[φ] S)) ∧ (∀ g : Γ, g ^ j' = g ^ i) ∧
      ∀ s : S, s ^ j' = s ^ j := by
  obtain ⟨j', h₁, h₂⟩ := Nat.chineseRemainder hcop i j
  rw [SemidirectProduct.card]
  refine ⟨j', Nat.Coprime.mul_right ?_ ?_, fun g => ?_, fun s => ?_⟩
  · rwa [Nat.Coprime, h₁.gcd_eq]
  · rwa [Nat.Coprime, h₂.gcd_eq]
  · rw [← pow_mod_natCard, h₁, pow_mod_natCard]
  · rw [← pow_mod_natCard, h₂, pow_mod_natCard]

/-- **Power maps of `S` on a commuting coset representative.** For `|Γ|` and `|S|` coprime, `j`
coprime to `|S|` and `g ∈ Γ` fixed by `s`, the canonical extension `ψ` of an `S`-invariant
irreducible character satisfies `ψ (inr (s ^ j) * inl g) = ψ (inr s * inl g)`. -/
theorem IsCanonicalExtension.apply_inr_pow_mul_inl (hcop : (Nat.card Γ).Coprime (Nat.card S))
    {χ : Γ → k} (hχ : χ ∈ irreducibleCharacters k Γ) {ψ : Γ ⋊[φ] S → k}
    (hψ : IsCanonicalExtension φ χ ψ) {j : ℕ} (hj : j.Coprime (Nat.card S)) {s : S} {g : Γ}
    (hg : φ s g = g) : ψ (inr (s ^ j) * inl g) = ψ (inr s * inl g) := by
  obtain ⟨j', hj', hΓ, hS⟩ :=
    exists_pow_eq_pow_and_pow_eq (φ := φ) hcop (Nat.coprime_one_left _) hj
  rw [← hψ.apply_pow_eq_self hcop hχ hj' (fun g => by rw [hΓ, pow_one]) (inr s * inl g),
    inr_mul_inl_pow hg, hS, hΓ, pow_one]

/-- **The field of values of the canonical extension** (Glauberman 1968, Theorem 2 (b), p. 1470).
For `|Γ|` and `|S|` coprime, the canonical extension `ψ` of an `S`-invariant irreducible character
`χ` has the same field of values: `ℚ(ψ) = ℚ(χ)`. -/
theorem IsCanonicalExtension.adjoin_range_eq (hcop : (Nat.card Γ).Coprime (Nat.card S))
    {χ : Γ → k} (hχ : χ ∈ irreducibleCharacters k Γ) {ψ : Γ ⋊[φ] S → k}
    (hψ : IsCanonicalExtension φ χ ψ) :
    adjoin ℚ (Set.range ψ) = adjoin ℚ (Set.range χ) := by
  have : NeZero (Nat.card (Γ ⋊[φ] S)) := ⟨Nat.card_pos.ne'⟩
  obtain ⟨K, ζ, _, hζ⟩ := HasEnoughRootsOfUnity.exists_intermediateField_isCyclotomicExtension ℚ
    (M := k) (Nat.card (Γ ⋊[φ] S))
  have := IsCyclotomicExtension.isGalois {Nat.card (Γ ⋊[φ] S)} ℚ K
  have hΓ : Monoid.exponent Γ ∣ Nat.card (Γ ⋊[φ] S) :=
    (Group.exponent_dvd_nat_card (G := Γ)).trans
      (SemidirectProduct.card (φ := φ) ▸ dvd_mul_right _ _)
  refine le_antisymm ?_ (adjoin.mono _ _ _ ?_)
  · rw [hζ.adjoin_range_eq_map_fixedField_cyclotomicPowerStabilizer
        (Group.exponent_dvd_nat_card (G := Γ ⋊[φ] S))
        (irreducibleCharacters_subset_virtualCharacters (isCanonicalExtension_iff.1 hψ).1),
      hζ.adjoin_range_eq_map_fixedField_cyclotomicPowerStabilizer hΓ
        (irreducibleCharacters_subset_virtualCharacters hχ)]
    exact map_mono _ (IntermediateField.fixedField_le fun σ hσ =>
      (IsPrimitiveRoot.mem_cyclotomicPowerStabilizer_iff _ _ _ _).2 <|
        hψ.apply_pow_eq_self hcop hχ (ZMod.val_coe_unit_coprime _)
          ((IsPrimitiveRoot.mem_cyclotomicPowerStabilizer_iff _ _ _ _).1 hσ))
  · rintro _ ⟨g, rfl⟩
    exact ⟨inl g, congrFun (isCanonicalExtension_iff.1 hψ).2.1 g⟩

/-- **The canonical extension is integer-valued on `S`** (Glauberman 1968, Theorem 2 (b),
p. 1470). For `|Γ|` and `|S|` coprime, the canonical extension `ψ` of an `S`-invariant
irreducible character takes an integer value at every element of `S`. -/
theorem IsCanonicalExtension.exists_int_eq_apply_inr (hcop : (Nat.card Γ).Coprime (Nat.card S))
    {χ : Γ → k} (hχ : χ ∈ irreducibleCharacters k Γ) {ψ : Γ ⋊[φ] S → k}
    (hψ : IsCanonicalExtension φ χ ψ) (s : S) :
    ∃ z : ℤ, ψ (inr s) = z :=
  exists_int_eq_of_forall_apply_pow_eq
    (comp_mem_virtualCharacters _
      (irreducibleCharacters_subset_virtualCharacters (isCanonicalExtension_iff.1 hψ).1))
    (fun j hj t => by
      simpa only [Function.comp_apply, map_one, mul_one] using
        hψ.apply_inr_pow_mul_inl hcop hχ hj (s := t) (map_one _))
    s

/-- **Values of the canonical extension** (Glauberman 1968, Theorem 2 (b), p. 1470). For `|Γ|`
and `|S|` coprime, the canonical extension `ψ` of an `S`-invariant irreducible character `χ` has
the same field of values as `χ`, and its values on `S` are integers. -/
theorem canonicalExtension_values (hcop : (Nat.card Γ).Coprime (Nat.card S)) {χ : Γ → k}
    (hχ : χ ∈ irreducibleCharacters k Γ) {ψ : Γ ⋊[φ] S → k} (hψ : IsCanonicalExtension φ χ ψ) :
    adjoin ℚ (Set.range ψ) = adjoin ℚ (Set.range χ) ∧ ∀ s : S, ∃ z : ℤ, ψ (inr s) = z :=
  ⟨hψ.adjoin_range_eq hcop hχ, hψ.exists_int_eq_apply_inr hcop hχ⟩

end TauCeti
