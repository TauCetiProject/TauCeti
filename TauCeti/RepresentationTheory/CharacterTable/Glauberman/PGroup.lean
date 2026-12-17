/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.Glauberman.CompositionSeries
import TauCeti.RepresentationTheory.CharacterTable.Glauberman.Cyclic.Restriction
import Mathlib.GroupTheory.Nilpotent
import TauCeti.GroupTheory.Solvable.Composition.Series

/-!
# Restriction of Glauberman lifts for `p`-groups

For a finite `p`-group acting coprimely on a finite group, the character lifted along any
composition series restricts to the original irreducible character, up to sign, modulo `p`
times a genuine character. The representation supplying the remainder may be zero.

The formula is independent of any normality of the series terms in the whole acting group.
It is the multiplicity characterization used to compare composition-series constructions.

## References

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
  have he (x : FixedPoints.subgroup T Γ) :
      (((e.symm x : FixedPoints.subgroup A (FixedPoints.subgroup (U.subgroupOf T) Γ)) :
        FixedPoints.subgroup (U.subgroupOf T) Γ) : Γ) = (x : Γ) := by
    simpa only [e, FixedPoints.coe_subgroupQuotientEquiv] using
      congrArg (fun t : FixedPoints.subgroup T Γ ↦ (t : Γ)) (e.apply_symm_apply x)
  funext x
  have hx := congrFun hW (e.symm x)
  simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul,
    FDRep.character_of, Representation.character_comp, Function.comp_apply, FDRep.character_ρ,
    MulEquiv.coe_toMonoidHom, ← glaubermanStep_apply_coe, he] using hx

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

end GroupCompositionSeries

end TauCeti
