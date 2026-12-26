/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.Glauberman.Family
import TauCeti.GroupTheory.Solvable.Basic
import TauCeti.RepresentationTheory.CharacterTable.Cyclotomic.FieldOfValues
import TauCeti.RepresentationTheory.CharacterTable.Cyclotomic.PowerTwist
import TauCeti.RepresentationTheory.CharacterTable.Glauberman.CanonicalExtension.Values

/-!
# Galois conjugates and fields of values under the Glauberman correspondence

Let a finite solvable group `S` act on a finite group `Γ` with coprime orders, over an
algebraically closed field `k` of characteristic zero, and write `χ ↦ χ*` for the Glauberman
correspondence (`TauCeti.glaubermanCorrespondent`) from the `S`-invariant irreducible characters
of `Γ` onto the irreducible characters of `C = C_Γ(S)`. For `j` coprime to `|Γ|`, the Galois
conjugate `χ^{(j)} : g ↦ χ(g ^ j)` is again `S`-invariant and irreducible, and the correspondence
commutes with this conjugation: `(χ^{(j)})* = (χ*)^{(j)}`. The fields of values of characters of
`Γ` and of `C` are cut out of a cyclotomic field by the power maps fixing them, and the
correspondence is injective, so `χ` and `χ*` have the same field of values over `ℚ`.

The cyclic case is read off the canonical extension `ψ` of `χ` to `Γ ⋊ S`: a power `j'` that is `j`
modulo `|Γ|` and `1` modulo `|S|` sends `ψ` to the canonical extension of `χ^{(j)}`
(`TauCeti.IsCanonicalExtension.apply_pow`), fixes a generator `a` of `S`, and sends `a t` to
`a (t ^ j)` for `t ∈ C`. The general case follows by induction on `|S|`, through a normal subgroup
of prime index and the compatibility of the correspondence with normal subgroups.

## Main results

* `TauCeti.apply_pow_mem_invariantIrreducibleCharacters`: `χ^{(j)}` is `S`-invariant and
  irreducible.
* `TauCeti.cyclicCorrespondent_apply_pow`: the cyclic correspondence commutes with Galois
  conjugation.
* `TauCeti.glaubermanCorrespondent_apply_pow`: `(χ^{(j)})* = (χ*)^{(j)}` for `j` coprime to `|Γ|`.
* `TauCeti.adjoin_range_glaubermanCorrespondent`: `ℚ(χ*) = ℚ(χ)`.
* `TauCeti.IsGlaubermanFamily.adjoin_range_eq`: the same for every Glauberman family.

## References

* G. Glauberman, *Correspondences of characters for relatively prime operator groups*,
  Canad. J. Math. 20 (1968), 1465–1488, Theorem 5 (b), (c), p. 1480.
-/

public section

open SemidirectProduct Subgroup IntermediateField

universe u v w

namespace TauCeti

section Correspondent

variable {k Γ S : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Group Γ] [Group S]
  [MulDistribMulAction S Γ] [Finite Γ] {χ : Γ → k}

/-- **Galois conjugates of invariant characters are invariant.** For `j` coprime to `|Γ|`, the
function `g ↦ χ (g ^ j)` is an `S`-invariant irreducible character of `Γ` whenever `χ` is. -/
theorem apply_pow_mem_invariantIrreducibleCharacters
    (hχ : χ ∈ invariantIrreducibleCharacters k S Γ) {j : ℕ} (hj : j.Coprime (Nat.card Γ)) :
    (fun g ↦ χ (g ^ j)) ∈ invariantIrreducibleCharacters k S Γ := by
  obtain ⟨hχirr, hχinv⟩ := mem_invariantIrreducibleCharacters_iff.1 hχ
  exact mem_invariantIrreducibleCharacters_iff.2
    ⟨apply_pow_mem_irreducibleCharacters hχirr hj, fun s g ↦ by rw [← smul_pow', hχinv]⟩

variable [Finite S]

/-- **The cyclic correspondence commutes with Galois conjugation** (Glauberman 1968, Theorem 5 (b),
p. 1480, for cyclic `S`). For `S` cyclic of order coprime to `|Γ|`, an `S`-invariant irreducible
character `χ` and `j` coprime to `|Γ|`, the cyclic correspondent of `g ↦ χ (g ^ j)` is
`t ↦ χ* (t ^ j)`. -/
theorem cyclicCorrespondent_apply_pow [IsCyclic S] (hcop : (Nat.card Γ).Coprime (Nat.card S))
    (hχ : χ ∈ invariantIrreducibleCharacters k S Γ) {j : ℕ} (hj : j.Coprime (Nat.card Γ)) :
    cyclicCorrespondent S (fun g ↦ χ (g ^ j)) = fun t ↦ cyclicCorrespondent S χ (t ^ j) := by
  obtain ⟨hχirr, hχinv⟩ := mem_invariantIrreducibleCharacters_iff.1 hχ
  obtain ⟨ψ, hψ, -⟩ := existsUnique_canonicalExtension (φ := MulDistribMulAction.toMulAut S Γ)
    hcop hχirr fun s g ↦ hχinv s g
  -- A power `j'` that is `j` modulo `|Γ|` and `1` modulo `|S|` carries `ψ` to the canonical
  -- extension of `g ↦ χ (g ^ j)`.
  obtain ⟨j', h₁, h₂⟩ := Nat.chineseRemainder hcop j 1
  have hΓ (g : Γ) : g ^ j' = g ^ j := by rw [← pow_mod_natCard, h₁, pow_mod_natCard]
  have hS (s : S) : s ^ j' = s := by rw [← pow_mod_natCard, h₂, pow_mod_natCard, pow_one]
  have hj' : j'.Coprime (Nat.card (Γ ⋊[MulDistribMulAction.toMulAut S Γ] S)) := by
    rw [SemidirectProduct.card]
    refine Nat.Coprime.mul_right ?_ ?_
    · rwa [Nat.Coprime, h₁.gcd_eq]
    · rw [Nat.Coprime, h₂.gcd_eq, Nat.gcd_one_left]
  have hψ' := hψ.apply_pow hj'
  simp only [hΓ] at hψ'
  obtain ⟨a, ha⟩ := IsCyclic.exists_generator (α := S)
  have ha' : zpowers a = ⊤ := eq_top_iff.2 fun x _ ↦ ha x
  obtain ⟨ε, hε⟩ := hψ.exists_sign_mul_cyclicCorrespondent hcop hχirr
  refine (hψ'.cyclicCorrespondent_eq_iff hcop (apply_pow_mem_irreducibleCharacters hχirr hj)
    ha').2 ⟨apply_pow_mem_irreducibleCharacters
      (cyclicCorrespondent_mem_irreducibleCharacters hcop hχ)
      (hj.coprime_dvd_right (FixedPoints.subgroup S Γ).card_subgroup_dvd_card), ε, fun t ↦ ?_⟩
  have ht : MulDistribMulAction.toMulAut S Γ a t = t :=
    (FixedPoints.mem_subgroup S Γ t).1 t.property a
  rw [inr_mul_inl_pow ht, hS, hΓ, ← hε a ha' (t ^ j), SubgroupClass.coe_pow]

variable [Group.IsSolvable S]

/-- **The Glauberman correspondence commutes with Galois conjugation** (Glauberman 1968,
Theorem 5 (b), p. 1480). For `S` solvable of order coprime to `|Γ|`, an `S`-invariant irreducible
character `χ` of `Γ` and `j` coprime to `|Γ|`, the correspondent of `g ↦ χ (g ^ j)` is
`t ↦ χ* (t ^ j)`. -/
theorem glaubermanCorrespondent_apply_pow (hcop : (Nat.card Γ).Coprime (Nat.card S))
    (hχ : χ ∈ invariantIrreducibleCharacters k S Γ) {j : ℕ} (hj : j.Coprime (Nat.card Γ)) :
    glaubermanCorrespondent S (fun g ↦ χ (g ^ j)) =
      fun t ↦ glaubermanCorrespondent S χ (t ^ j) := by
  induction hn : Nat.card S using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    subst hn
    have hχj := apply_pow_mem_invariantIrreducibleCharacters hχ hj
    rcases subsingleton_or_nontrivial S with _ | _
    · -- The trivial group acts trivially, and the correspondence is the identity.
      have h (a : S) (g : Γ) : a • g = g := by rw [Subsingleton.elim a 1, one_smul]
      funext t
      rw [glaubermanCorrespondent_apply_of_smul_eq hcop h
        (invariantIrreducibleCharacters_subset_irreducibleCharacters hχj),
        glaubermanCorrespondent_apply_of_smul_eq hcop h
        (invariantIrreducibleCharacters_subset_irreducibleCharacters hχ), SubgroupClass.coe_pow]
    -- Pass through a normal subgroup `T` of prime index: induction for `T` acting on `Γ`, and the
    -- cyclic case for `S ⧸ T` acting on `C_Γ(T)`.
    obtain ⟨T, hT, hprime⟩ := Group.IsSolvable.exists_normal_index_prime S
    have hlt : Nat.card T < Nat.card S := by
      rw [← T.card_mul_index]
      exact lt_mul_of_one_lt_right Nat.card_pos hprime.one_lt
    obtain ⟨hχirr, hχinv⟩ := mem_invariantIrreducibleCharacters_iff.1 hχ
    have hχT : χ ∈ invariantIrreducibleCharacters k T Γ :=
      mem_invariantIrreducibleCharacters_iff.2 ⟨hχirr, fun t g ↦ hχinv t g⟩
    have hT := ih _ hlt (hcop.coprime_dvd_right T.card_subgroup_dvd_card) hχT rfl
    have : Fact (Nat.card (S ⧸ T)).Prime := ⟨T.index_eq_card ▸ hprime⟩
    have : IsCyclic (S ⧸ T) := isCyclic_of_prime_card rfl
    have hcopq := FixedPoints.coprime_natCard_quotient (H := T) hcop
    have hjT : j.Coprime (Nat.card (FixedPoints.subgroup T Γ)) :=
      hj.coprime_dvd_right (FixedPoints.subgroup T Γ).card_subgroup_dvd_card
    have hθ := glaubermanCorrespondent_mem_invariantIrreducibleCharacters T hcop hχ
    funext y
    obtain ⟨x, rfl⟩ := (FixedPoints.subgroupQuotientEquiv (H := T)).surjective y
    rw [← glaubermanCorrespondent_glaubermanCorrespondent T hcop hχj, hT, ← map_pow,
      ← glaubermanCorrespondent_glaubermanCorrespondent T hcop hχ,
      glaubermanCorrespondent_eq_cyclicCorrespondent hcopq
        (apply_pow_mem_invariantIrreducibleCharacters hθ hjT),
      glaubermanCorrespondent_eq_cyclicCorrespondent hcopq hθ,
      cyclicCorrespondent_apply_pow hcopq hθ hjT]

/-- **The Glauberman correspondent has the same field of values** (Glauberman 1968, Theorem 5 (c),
p. 1480). For `S` solvable of order coprime to `|Γ|` and an `S`-invariant irreducible character `χ`
of `Γ`, the values of `χ*` and of `χ` generate the same subfield of `k`: `ℚ(χ*) = ℚ(χ)`. -/
theorem adjoin_range_glaubermanCorrespondent (hcop : (Nat.card Γ).Coprime (Nat.card S))
    (hχ : χ ∈ invariantIrreducibleCharacters k S Γ) :
    adjoin ℚ (Set.range (glaubermanCorrespondent S χ)) = adjoin ℚ (Set.range χ) := by
  have : NeZero (Nat.card Γ) := ⟨Nat.card_pos.ne'⟩
  obtain ⟨K, ζ, _, hζ⟩ := HasEnoughRootsOfUnity.exists_intermediateField_isCyclotomicExtension ℚ
    (M := k) (Nat.card Γ)
  have := IsCyclotomicExtension.isGalois {Nat.card Γ} ℚ K
  have hθ := glaubermanCorrespondent_mem_irreducibleCharacters hcop hχ
  have hC : Monoid.exponent (FixedPoints.subgroup S Γ) ∣ Nat.card Γ :=
    Group.exponent_dvd_nat_card.trans (FixedPoints.subgroup S Γ).card_subgroup_dvd_card
  -- Both fields are cut out of the `|Γ|`-th cyclotomic field by the power maps fixing the
  -- character, and a power map coprime to `|Γ|` fixes `χ*` exactly when it fixes `χ`.
  have hstab : hζ.cyclotomicPowerStabilizer hC (glaubermanCorrespondent S χ) =
      hζ.cyclotomicPowerStabilizer Group.exponent_dvd_nat_card χ := by
    ext σ
    have hj : (hζ.autToPow ℚ σ : ZMod (Nat.card Γ)).val.Coprime (Nat.card Γ) :=
      ZMod.val_coe_unit_coprime _
    rw [IsPrimitiveRoot.mem_cyclotomicPowerStabilizer_iff,
      IsPrimitiveRoot.mem_cyclotomicPowerStabilizer_iff, ← funext_iff, ← funext_iff,
      ← glaubermanCorrespondent_apply_pow hcop hχ hj]
    exact (glaubermanCorrespondent_bijOn hcop).injOn.eq_iff
      (apply_pow_mem_invariantIrreducibleCharacters hχ hj) hχ
  rw [hζ.adjoin_range_eq_map_fixedField_cyclotomicPowerStabilizer hC
      (irreducibleCharacters_subset_virtualCharacters hθ), hstab,
    hζ.adjoin_range_eq_map_fixedField_cyclotomicPowerStabilizer Group.exponent_dvd_nat_card
      (irreducibleCharacters_subset_virtualCharacters
        (invariantIrreducibleCharacters_subset_irreducibleCharacters hχ))]

end Correspondent

/-- **Every Glauberman family preserves fields of values** (Glauberman 1968, Theorem 5 (c),
p. 1480). For a family `π` satisfying the laws of `TauCeti.IsGlaubermanFamily`, `S` solvable of
order coprime to `|Γ|` and an `S`-invariant irreducible character `χ` of `Γ`, the values of
`π Γ S χ` and of `χ` generate the same subfield of `k`. -/
theorem IsGlaubermanFamily.adjoin_range_eq {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    {π : ∀ (Γ : Type u) (S : Type v) [Group Γ] [Group S] [MulDistribMulAction S Γ],
      (Γ → k) → FixedPoints.subgroup S Γ → k}
    (hπ : IsGlaubermanFamily π) {Γ : Type u} {S : Type v} [Group Γ] [Group S]
    [MulDistribMulAction S Γ] [Finite Γ] [Finite S] [Group.IsSolvable S]
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) {χ : Γ → k}
    (hχ : χ ∈ invariantIrreducibleCharacters k S Γ) :
    adjoin ℚ (Set.range (π Γ S χ)) = adjoin ℚ (Set.range χ) := by
  rw [hπ.apply_eq_glaubermanCorrespondent hcop hχ, adjoin_range_glaubermanCorrespondent hcop hχ]

end TauCeti
