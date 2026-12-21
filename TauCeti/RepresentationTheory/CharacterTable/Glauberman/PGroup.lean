/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.Glauberman.CompositionSeries
import TauCeti.RepresentationTheory.CharacterTable.Glauberman.Cyclic.Restriction
import TauCeti.RepresentationTheory.CharacterTable.Multiplicity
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

/-- The restriction of a Glauberman lift is afforded by a finite-dimensional representation. -/
private theorem exists_restrict_glaubermanLift_character
    [Group.IsNilpotent S] (hcop : (Nat.card Γ).Coprime (Nat.card S))
    {θ : FixedPoints.subgroup S Γ → k}
    (hθ : θ ∈ irreducibleCharacters k (FixedPoints.subgroup S Γ)) :
    ∃ R : FDRep k (FixedPoints.subgroup S Γ),
      R.character = fun x : FixedPoints.subgroup S Γ ↦ s.glaubermanLift θ x := by
  obtain ⟨V, hV⟩ := irreducibleCharacters_subset_range
    (s.glaubermanLift_mem_irreducibleCharacters hcop hθ)
  refine ⟨(FixedPoints.subgroup S Γ).resFDRep V, ?_⟩
  funext x
  simpa only [Subgroup.resFDRep, FDRep.character_actionRes, Function.comp_apply,
    Subgroup.subtype_apply] using congrFun hV (x : Γ)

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
  obtain ⟨R, hR⟩ := s.exists_restrict_glaubermanLift_character hcop hθ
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
  obtain ⟨ε, W, hW⟩ := s.glaubermanLift_exists_sub_smul_eq_nsmul_character hS hcop hθ
  have := hS.isNilpotent
  obtain ⟨R, hR⟩ := s.exists_restrict_glaubermanLift_character hcop hθ
  refine ⟨ε, ?_⟩
  simpa only [hR] using R.exists_pairing_eq_ite_add_mul W hθ (ε : ℤ) p (by rwa [hR])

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
    have hnot : ¬ p ∣ m := by
      rw [← Int.natCast_dvd_natCast, hn,
        dvd_add_left (dvd_mul_right (p : ℤ) (n : ℤ))]
      exact (Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)).irreducible.not_dvd_unit ε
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
