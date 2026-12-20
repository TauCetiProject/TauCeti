/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.Glauberman.CompositionSeries
import TauCeti.RepresentationTheory.CharacterTable.Glauberman.Cyclic.Restriction
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.GroupTheory.Nilpotent
import TauCeti.GroupTheory.Solvable.Composition.Series

/-!
# Restriction of Glauberman lifts for `p`-groups

For a finite `p`-group acting coprimely on a finite group, the character lifted along any
composition series restricts to the original irreducible character, up to sign, modulo `p`
times a genuine character. The representation supplying the remainder may be zero.

The formula is independent of any normality of the series terms in the whole acting group.
It yields a unique irreducible constituent whose multiplicity is prime to `p`: the input
character. Its multiplicity is congruent to the sign modulo `p`, and every other multiplicity
is divisible by `p`. These statements are used to compare composition-series constructions.

## References

The formal proof is adapted from Tau Ceti PR #61651
(https://github.com/TauCetiProject/TauCeti/pull/61651), by the Tau Ceti contributors.

* G. Glauberman, *Correspondences of characters for relatively prime operator groups*,
  Canad. J. Math. 20 (1968), Theorem 4 (a), p. 1478.
-/

public section

open Subgroup

namespace TauCeti

variable {k Γ S : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Group Γ] [Group S]
  [MulDistribMulAction S Γ] [Finite Γ] {p : ℕ} [Fact p.Prime]

/-- For a cyclic `p`-group factor `T/(U ∩ T)`, a single inverse-correspondence step restricts to
the input character up to sign and `p` times a character of `C_Γ(T)`. -/
theorem glaubermanStep_exists_sub_smul_eq_nsmul_character {U T : Subgroup S} [Finite T]
    [(U.subgroupOf T).Normal] [IsCyclic (T ⧸ U.subgroupOf T)]
    (hA : IsPGroup p (T ⧸ U.subgroupOf T)) (hcop : (Nat.card Γ).Coprime (Nat.card T))
    {μ : Γ → k} (hμ : (fun x : FixedPoints.subgroup T Γ ↦ μ x) ∈
      irreducibleCharacters k (FixedPoints.subgroup T Γ)) :
    ∃ (ε : ℤˣ) (W : FDRep k (FixedPoints.subgroup T Γ)),
      (fun x : FixedPoints.subgroup T Γ ↦ glaubermanStep U T μ x) -
        ((ε : ℤ) : k) • (fun x : FixedPoints.subgroup T Γ ↦ μ x) = p • W.character := by
  let A := T ⧸ U.subgroupOf T
  have hη := Subgroup.restrict_quotientFixedPoints_mem_irreducibleCharacters U T hμ
  have hcop' := FixedPoints.coprime_natCard_quotient (H := U.subgroupOf T) hcop
  have hχ := cyclicCorrespondentInv_mem_invariantIrreducibleCharacters hcop' hη
  obtain ⟨hχirr, hχinv⟩ := mem_invariantIrreducibleCharacters_iff.1 hχ
  obtain ⟨ψ, hψ, -⟩ := existsUnique_canonicalExtension
    (φ := MulDistribMulAction.toMulAut A (FixedPoints.subgroup (U.subgroupOf T) Γ))
    hcop' hχirr hχinv
  obtain ⟨a, ha⟩ := IsCyclic.exists_generator (α := A)
  have ha' : zpowers a = ⊤ := eq_top_iff.2 fun x _ ↦ ha x
  obtain ⟨ε, hε⟩ := hψ.exists_sign_mul_cyclicCorrespondent hcop' hχirr
  obtain ⟨W, hW⟩ := hψ.exists_sub_smul_cyclicCorrespondent_eq_nsmul_character
    hA hcop' hχirr ha' (hε a ha')
  rw [cyclicCorrespondent_cyclicCorrespondentInv hcop' hη] at hW
  let e := FixedPoints.subgroupQuotientEquiv (H := U.subgroupOf T) (α := Γ)
  refine ⟨ε, FDRep.of (W.ρ.comp e.symm.toMonoidHom), ?_⟩
  funext x
  have hx := congrFun hW (e.symm x)
  simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul,
    FDRep.character_of, Representation.character_comp, Function.comp_apply, FDRep.character_ρ,
    MulEquiv.coe_toMonoidHom, ← glaubermanStep_apply_coe, e,
    FixedPoints.coe_coe_subgroupQuotientEquiv_symm] using hx

namespace GroupCompositionSeries

variable [Finite S] (s : GroupCompositionSeries S)

/-- The signed restriction formula at every stage, with a virtual remainder. -/
private theorem glaubermanStage_exists_sub_smul_eq_nsmul_virtualCharacter
    (hS : IsPGroup p S) (hcop : (Nat.card Γ).Coprime (Nat.card S))
    {θ : FixedPoints.subgroup S Γ → k}
    (hθ : θ ∈ irreducibleCharacters k (FixedPoints.subgroup S Γ))
    (i : Fin (s.length + 1)) :
    ∃ (ε : ℤˣ) (f : FixedPoints.subgroup S Γ → k), f ∈ virtualCharacters k _ ∧
      (fun x : FixedPoints.subgroup S Γ ↦ s.glaubermanStage θ i x) -
        ((ε : ℤ) : k) • θ = p • f := by
  have := hS.isNilpotent
  induction i using Fin.reverseInduction with
  | last =>
    exact ⟨1, 0, zero_mem _, by ext x; simp⟩
  | cast i ih =>
    have := s.isCyclic_quotient i
    obtain ⟨ε₁, f₁, hf₁, h₁⟩ := ih
    obtain ⟨ε₀, W, h₀⟩ := glaubermanStep_exists_sub_smul_eq_nsmul_character
      (U := s i.castSucc)
      ((hS.to_subgroup (s i.succ)).to_quotient ((s i.castSucc).subgroupOf (s i.succ)))
      (hcop.coprime_dvd_right (s i.succ).card_subgroup_dvd_card)
      (s.glaubermanStage_mem_irreducibleCharacters hcop hθ i.succ)
    have hfix : FixedPoints.subgroup S Γ ≤ FixedPoints.subgroup (s i.succ) Γ := by
      intro x hx
      exact (FixedPoints.mem_subgroup _ Γ _).2 fun a ↦
        (FixedPoints.mem_subgroup S Γ _).1 hx (a : S)
    let ι := Subgroup.inclusion hfix
    let f₀ := W.character ∘ ι
    have hf₀ : f₀ ∈ virtualCharacters k _ :=
      comp_mem_virtualCharacters ι (character_mem_virtualCharacters W)
    refine ⟨ε₀ * ε₁, f₀ + (ε₀ : ℤ) • f₁,
      add_mem hf₀ (zsmul_mem hf₁ (ε₀ : ℤ)), ?_⟩
    funext x
    have hx₀ := congrFun h₀ (ι x)
    have hx₁ := congrFun h₁ x
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul] at hx₀ hx₁
    simp only [glaubermanStage_castSucc, Pi.sub_apply, Pi.smul_apply,
      Pi.add_apply, smul_eq_mul, nsmul_eq_mul, zsmul_eq_mul,
      Units.val_mul, Int.cast_mul]
    -- The inclusions of fixed subgroups leave the underlying element of `Γ` unchanged.
    have hι : ((ι x : FixedPoints.subgroup (s i.succ) Γ) : Γ) = (x : Γ) :=
      Subgroup.coe_inclusion hfix x
    rw [hι] at hx₀
    simp only [f₀, Function.comp_apply, Pi.mul_apply, Pi.intCast_apply]
    linear_combination hx₀ + ((ε₀ : ℤ) : k) * hx₁

/-- **Glauberman's restriction formula for a `p`-group** (Glauberman 1968, Theorem 4 (a)).
For any composition series of a finite `p`-group acting coprimely, the restriction of its
Glauberman lift differs from a signed copy of the input irreducible character by `p` times
a genuine character. The remainder is allowed to be zero. -/
theorem glaubermanLift_exists_sub_smul_eq_nsmul_character
    (hS : IsPGroup p S) (hcop : (Nat.card Γ).Coprime (Nat.card S))
    {θ : FixedPoints.subgroup S Γ → k}
    (hθ : θ ∈ irreducibleCharacters k (FixedPoints.subgroup S Γ)) :
    ∃ (ε : ℤˣ) (W : FDRep k (FixedPoints.subgroup S Γ)),
      (fun x : FixedPoints.subgroup S Γ ↦ s.glaubermanLift θ x) -
        ((ε : ℤ) : k) • θ = p • W.character := by
  have := hS.isNilpotent
  obtain ⟨ε, f, hf, h⟩ :=
    s.glaubermanStage_exists_sub_smul_eq_nsmul_virtualCharacter hS hcop hθ 0
  rw [glaubermanStage_zero] at h
  obtain ⟨V, hV⟩ := irreducibleCharacters_subset_range
    (s.glaubermanLift_mem_irreducibleCharacters hcop hθ)
  let R := FDRep.of (V.ρ.comp (FixedPoints.subgroup S Γ).subtype)
  have hR : R.character = fun x : FixedPoints.subgroup S Γ ↦ s.glaubermanLift θ x := by
    simp only [R, FDRep.character_of, Representation.character_comp]
    exact congrArg (fun f : Γ → k ↦ f ∘ (FixedPoints.subgroup S Γ).subtype) hV
  obtain ⟨W, hW⟩ := R.exists_character_eq_of_sub_smul_eq_nsmul hθ hf
    (Fact.out : p.Prime).two_le ε (by rw [hR]; exact h)
  exact ⟨ε, W, by rwa [hW]⟩

open scoped Classical in
/-- The multiplicities in the restriction of a `p`-group Glauberman lift are nonnegative
integers. For one common sign, the input character has multiplicity equal to that sign plus
`p` times a nonnegative integer, and every other irreducible has multiplicity divisible by `p`.
This is the coefficient form of Glauberman's restriction formula. -/
theorem glaubermanLift_exists_restrict_pairing_eq_sign_add_mul
    (hS : IsPGroup p S) (hcop : (Nat.card Γ).Coprime (Nat.card S))
    {θ : FixedPoints.subgroup S Γ → k}
    (hθ : θ ∈ irreducibleCharacters k (FixedPoints.subgroup S Γ)) :
    ∃ ε : ℤˣ, ∀ μ ∈ irreducibleCharacters k (FixedPoints.subgroup S Γ),
      ∃ m n : ℕ,
        (Nat.card (FixedPoints.subgroup S Γ) : k)⁻¹ *
          ∑ᶠ t : FixedPoints.subgroup S Γ, s.glaubermanLift θ t * μ t⁻¹ = m ∧
        (m : ℤ) = (if μ = θ then (ε : ℤ) else 0) + p * n := by
  classical
  let C := FixedPoints.subgroup S Γ
  let : Fintype C := Fintype.ofFinite C
  let : Invertible (Nat.card C : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.2 Nat.card_pos.ne')
  obtain ⟨ε, W, hW⟩ := s.glaubermanLift_exists_sub_smul_eq_nsmul_character hS hcop hθ
  have := hS.isNilpotent
  obtain ⟨V, hV⟩ := irreducibleCharacters_subset_range
    (s.glaubermanLift_mem_irreducibleCharacters hcop hθ)
  let R := FDRep.of (V.ρ.comp C.subtype)
  have hR : R.character = fun x : C ↦ s.glaubermanLift θ x := by
    simp only [R, FDRep.character_of, Representation.character_comp]
    exact congrArg (fun f : Γ → k ↦ f ∘ C.subtype) hV
  obtain ⟨i, hi⟩ := exists_irreducibleCharacter_eq k hθ
  have hCF : ClassFunction.ofFDRep R -
      ((ε : ℤ) : k) • ClassFunction.ofCharacter (irreducibleRepresentation k i) =
      (p : k) • ClassFunction.ofFDRep W := by
    apply Subtype.ext
    funext x
    simp only [Submodule.coe_sub, Submodule.coe_smul, Pi.sub_apply, Pi.smul_apply,
      ClassFunction.ofFDRep_apply, coe_ofCharacter_irreducibleRepresentation, hi, hR]
    simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul] using congrFun hW x
  refine ⟨ε, ?_⟩
  intro μ hμ
  obtain ⟨j, rfl⟩ := exists_irreducibleCharacter_eq k hμ
  let m := Module.finrank k (Representation.IntertwiningMap (irreducibleRepresentation k j) R.ρ)
  let n := Module.finrank k (Representation.IntertwiningMap (irreducibleRepresentation k j) W.ρ)
  have hm : ClassFunction.characterPairing (ClassFunction.ofFDRep R)
      (ClassFunction.ofCharacter (irreducibleRepresentation k j)) = (m : k) := by
    rw [ClassFunction.ofFDRep_eq_ofCharacter, ClassFunction.characterPairing_ofCharacter_eq_finrank]
  have hn : ClassFunction.characterPairing (ClassFunction.ofFDRep W)
      (ClassFunction.ofCharacter (irreducibleRepresentation k j)) = (n : k) := by
    rw [ClassFunction.ofFDRep_eq_ofCharacter, ClassFunction.characterPairing_ofCharacter_eq_finrank]
  refine ⟨m, n, ?_, ?_⟩
  · simpa only [ClassFunction.characterPairing_apply, ClassFunction.ofFDRep_apply,
      coe_ofCharacter_irreducibleRepresentation, hR, finsum_eq_sum_of_fintype] using hm
  · have hpair := congrArg (fun f ↦ ClassFunction.characterPairing f
      (ClassFunction.ofCharacter (irreducibleRepresentation k j))) hCF
    simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, hm, hn,
      characterPairing_ofCharacter_irreducibleRepresentation_orthonormal, smul_eq_mul] at hpair
    have hij : (irreducibleCharacter k j = θ) ↔ i = j := by
      rw [← hi, (irreducibleCharacter_injective (k := k)).eq_iff, eq_comm]
    rw [hij]
    split_ifs with h <;> simp_all only [↓reduceIte, mul_one, mul_zero, sub_zero]
    all_goals exact Int.cast_injective (α := k) (by push_cast; linear_combination hpair)

/-- Among the irreducible constituents of the restriction of a `p`-group Glauberman lift,
the input character is exactly the one with multiplicity prime to `p`. -/
theorem glaubermanLift_restrict_pairing_not_dvd_iff
    (hS : IsPGroup p S) (hcop : (Nat.card Γ).Coprime (Nat.card S))
    {θ μ : FixedPoints.subgroup S Γ → k}
    (hθ : θ ∈ irreducibleCharacters k (FixedPoints.subgroup S Γ))
    (hμ : μ ∈ irreducibleCharacters k (FixedPoints.subgroup S Γ)) {m : ℕ}
    (hm : (Nat.card (FixedPoints.subgroup S Γ) : k)⁻¹ *
      ∑ᶠ t : FixedPoints.subgroup S Γ, s.glaubermanLift θ t * μ t⁻¹ = m) :
    ¬ p ∣ m ↔ μ = θ := by
  classical
  obtain ⟨ε, hε⟩ := s.glaubermanLift_exists_restrict_pairing_eq_sign_add_mul hS hcop hθ
  obtain ⟨m', n, hm', hn⟩ := hε μ hμ
  have heq : m' = m := Nat.cast_injective (hm'.symm.trans hm)
  subst m'
  by_cases h : μ = θ
  · simp only [h, ↓reduceIte] at hn
    have hunit : ¬ (p : ℤ) ∣ (ε : ℤ) := by
      have hp1 : ¬ (p : ℤ) ∣ (1 : ℤ) := by
        exact_mod_cast (Fact.out : p.Prime).not_dvd_one
      rcases Int.units_eq_one_or ε with rfl | rfl <;> simpa using hp1
    have hnot : ¬ p ∣ m := by
      intro hd
      apply hunit
      have hd' : (p : ℤ) ∣ (m : ℤ) := Int.natCast_dvd_natCast.2 hd
      have := dvd_sub hd' (dvd_mul_right (p : ℤ) (n : ℤ))
      rwa [hn, add_sub_cancel_right] at this
    exact iff_of_true hnot h
  · simp only [h, ↓reduceIte, zero_add] at hn
    have hd : p ∣ m := Int.natCast_dvd_natCast.1 ⟨n, hn⟩
    simp [hd, h]

/-- The restriction of a `p`-group Glauberman lift has exactly one irreducible constituent
of multiplicity prime to `p`, namely its input character. This does not require the terms of
the composition series to be normal in the whole acting group. -/
theorem glaubermanLift_existsUnique_restrict_pairing_not_dvd
    (hS : IsPGroup p S) (hcop : (Nat.card Γ).Coprime (Nat.card S))
    {θ : FixedPoints.subgroup S Γ → k}
    (hθ : θ ∈ irreducibleCharacters k (FixedPoints.subgroup S Γ)) :
    ∃! μ : FixedPoints.subgroup S Γ → k,
      μ ∈ irreducibleCharacters k (FixedPoints.subgroup S Γ) ∧
      ∃ m : ℕ, ¬ p ∣ m ∧ (Nat.card (FixedPoints.subgroup S Γ) : k)⁻¹ *
        ∑ᶠ t : FixedPoints.subgroup S Γ, s.glaubermanLift θ t * μ t⁻¹ = m := by
  obtain ⟨ε, hε⟩ := s.glaubermanLift_exists_restrict_pairing_eq_sign_add_mul hS hcop hθ
  obtain ⟨m, n, hm, -⟩ := hε θ hθ
  refine ⟨θ, ⟨hθ, m, ?_, hm⟩, ?_⟩
  · exact (s.glaubermanLift_restrict_pairing_not_dvd_iff hS hcop hθ hθ hm).2 rfl
  · rintro μ ⟨hμ, m, hprime, hm⟩
    exact (s.glaubermanLift_restrict_pairing_not_dvd_iff hS hcop hθ hμ hm).1 hprime

end GroupCompositionSeries

end TauCeti
