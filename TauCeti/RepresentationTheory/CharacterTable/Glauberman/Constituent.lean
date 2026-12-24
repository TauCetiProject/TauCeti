/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.Glauberman.CompositionSeries
import TauCeti.GroupTheory.Solvable.Composition.Series
import TauCeti.RepresentationTheory.CharacterTable.Glauberman.Independence
import TauCeti.RepresentationTheory.CharacterTable.Glauberman.PGroup
import TauCeti.RepresentationTheory.CharacterTable.Multiplicity

/-!
# The Glauberman correspondent is a constituent of the restriction

Let a finite solvable group `S` act on a finite group `Γ` with coprime orders, let `θ` be an
irreducible character of `C = C_Γ(S)` and `Λ(θ)` its Glauberman lift, an irreducible character of
`Γ`. Then `θ` is a constituent of the restriction of `Λ(θ)` to `C`: the restriction is `θ` plus a
character, which may be zero. For one step of the construction, whose factor has prime order `p`,
this is Glauberman's congruence: the multiplicity of the input is `±1` modulo `p`, hence not zero.

If the restriction of `Λ(θ)` to `C` is irreducible it is therefore equal to `θ`. This is so when
`Γ` is commutative.

For `S` of prime order `p`, the correspondent of an invariant irreducible character `χ` is the
only irreducible character of `C` whose multiplicity in the restriction of `χ` is prime to `p`
(`TauCeti.not_dvd_restrict_pairing_iff_eq_cyclicCorrespondent`, stated for cyclic `p`-groups).

## Main results

* `TauCeti.GroupCompositionSeries.exists_restrict_glaubermanStage_eq_add`: every stage of the
  construction restricts on `C` to `θ` plus a character.
* `TauCeti.GroupCompositionSeries.glaubermanLift_mem_irreducibleCharactersOver`: `Λ(θ)` lies
  over `θ`.
* `TauCeti.GroupCompositionSeries.restrict_glaubermanLift_eq_iff`: `Λ(θ)` restricts to `θ` exactly
  when its restriction is irreducible.
* `TauCeti.GroupCompositionSeries.glaubermanLift_apply_of_isMulCommutative`: `Λ(θ)` restricts to
  `θ` when `Γ` is commutative.

## References

* G. Glauberman, *Correspondences of characters for relatively prime operator groups*,
  Canad. J. Math. 20 (1968), Theorem 4 (a), p. 1478, and Theorem 5 (d), p. 1480.
-/

public section

open CategoryTheory.Limits Subgroup

namespace TauCeti

variable {k Γ S : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Group Γ] [Group S]
  [MulDistribMulAction S Γ] [Finite Γ]

/-- For a cyclic `p`-group factor `T ⧸ U`, a step of Glauberman's construction restricts on
`C_Γ(T)` to its input plus a character. -/
private theorem exists_restrict_glaubermanStep_eq_add {p : ℕ} [Fact p.Prime] {U T : Subgroup S}
    [Finite T] [(U.subgroupOf T).Normal] [IsCyclic (T ⧸ U.subgroupOf T)]
    (hp : IsPGroup p (T ⧸ U.subgroupOf T)) (hUT : U ≤ T)
    (hcop : (Nat.card Γ).Coprime (Nat.card T)) {μ : Γ → k}
    (hμ : (fun x : FixedPoints.subgroup T Γ ↦ μ x) ∈
      irreducibleCharacters k (FixedPoints.subgroup T Γ)) :
    ∃ W : FDRep k (FixedPoints.subgroup T Γ),
      (fun x : FixedPoints.subgroup T Γ ↦ glaubermanStep U T μ x) =
        (fun x : FixedPoints.subgroup T Γ ↦ μ x) + W.character := by
  have hle : FixedPoints.subgroup T Γ ≤ FixedPoints.subgroup U Γ :=
    fixedPoints_subgroup_antitone S Γ hUT
  obtain ⟨V, hV⟩ := irreducibleCharacters_subset_range
    (glaubermanStep_mem_irreducibleCharacters hUT hcop hμ)
  let R : FDRep k (FixedPoints.subgroup T Γ) := FDRep.of (V.ρ.comp (inclusion hle))
  have hR : R.character = fun x : FixedPoints.subgroup T Γ ↦ glaubermanStep U T μ x := by
    funext x
    simpa only [R, FDRep.character_of, Representation.character_comp, Function.comp_apply,
      FDRep.character_ρ, coe_inclusion] using congrFun hV (inclusion hle x)
  obtain ⟨ε, W, hW⟩ := glaubermanStep_exists_sub_smul_eq_nsmul_character hp hcop hμ
  rw [← hR] at hW ⊢
  refine (R.finsum_character_mul_inv_ne_zero_iff_exists_eq_add hμ).1 fun h0 ↦ ?_
  -- The multiplicity of `μ` in the step is `ε + p n`, which is not zero.
  obtain ⟨m, n, hm, hmn⟩ := R.exists_pairing_eq_ite_add_mul W hμ (ε : ℤ) p hW _ hμ
  rw [h0, mul_zero, eq_comm, Nat.cast_eq_zero] at hm
  rw [hm, Nat.cast_zero, ite_eq_left rfl] at hmn
  have hdvd : (p : ℤ) ∣ ε := ⟨-n, by linear_combination -hmn⟩
  exact (Fact.out : p.Prime).one_lt.ne' (by
    simpa using Int.isUnit_iff_natAbs_eq.1 (isUnit_of_dvd_unit hdvd ε.isUnit))

/-- **The cyclic correspondent for a `p`-group is the constituent of multiplicity prime to `p`**:
for a cyclic `p`-group `S` acting on `Γ` with coprime orders, an irreducible character `β` of
`C_Γ(S)` occurs in the restriction of an invariant irreducible character `χ` with multiplicity `m`
prime to `p` exactly when `β` is the correspondent of `χ`. -/
theorem not_dvd_restrict_pairing_iff_eq_cyclicCorrespondent {p : ℕ} [Fact p.Prime] [IsCyclic S]
    (hS : IsPGroup p S) (hcop : (Nat.card Γ).Coprime (Nat.card S)) {χ : Γ → k}
    (hχ : χ ∈ invariantIrreducibleCharacters k S Γ) {β : FixedPoints.subgroup S Γ → k}
    (hβ : β ∈ irreducibleCharacters k (FixedPoints.subgroup S Γ)) {m : ℕ}
    (hm : (Nat.card (FixedPoints.subgroup S Γ) : k)⁻¹ *
      ∑ᶠ t : FixedPoints.subgroup S Γ, χ t * β t⁻¹ = m) :
    ¬ p ∣ m ↔ β = cyclicCorrespondent S χ := by
  obtain ⟨a, ha⟩ := isCyclic_iff_exists_zpowers_eq_top.1 ‹IsCyclic S›
  obtain ⟨n, hn⟩ := hS a
  have hfin : IsOfFinOrder a := isOfFinOrder_iff_pow_eq_one.2
    ⟨p ^ n, pow_pos (Fact.out : p.Prime).pos n, hn⟩
  have : Finite S := Set.finite_univ_iff.1 <| by
    rw [← coe_top, ← ha]
    exact finite_zpowers.2 hfin
  obtain ⟨s⟩ := nonempty_groupCompositionSeries (G := S)
  have hθ := cyclicCorrespondent_mem_irreducibleCharacters hcop hχ
  refine s.glaubermanLift_restrict_pairing_not_dvd_iff hS hcop hθ hβ ?_
  rwa [s.glaubermanLift_eq_cyclicCorrespondentInv hcop hθ,
    cyclicCorrespondentInv_cyclicCorrespondent hcop hχ]

namespace GroupCompositionSeries

variable [Group.IsSolvable S] (s : GroupCompositionSeries S)
  {θ : FixedPoints.subgroup S Γ → k}

/-- **Every stage contains `θ`**: along any composition series of a solvable group `S` of order
coprime to `|Γ|`, each stage of Glauberman's construction restricts on `C_Γ(S)` to `θ` plus a
character. -/
theorem exists_restrict_glaubermanStage_eq_add (hcop : (Nat.card Γ).Coprime (Nat.card S))
    (hθ : θ ∈ irreducibleCharacters k (FixedPoints.subgroup S Γ)) (i : Fin (s.length + 1)) :
    ∃ W : FDRep k (FixedPoints.subgroup S Γ),
      (fun x : FixedPoints.subgroup S Γ ↦ s.glaubermanStage θ i x) = θ + W.character := by
  have := s.finite
  induction i using Fin.reverseInduction with
  | last =>
    obtain ⟨W, hW⟩ := exists_character_eq_zero (k := k) (G := FixedPoints.subgroup S Γ)
    exact ⟨W, by ext x; simp [hW]⟩
  | cast i ih =>
    have := s.isCyclic_quotient i
    have hprime := (s.step i).prime_relIndex
    have : Fact ((s i.castSucc).relIndex (s i.succ)).Prime := ⟨hprime⟩
    have hp : IsPGroup ((s i.castSucc).relIndex (s i.succ))
        (s i.succ ⧸ (s i.castSucc).subgroupOf (s i.succ)) :=
      .of_card (n := 1) (by rw [pow_one, relIndex, index_eq_card])
    obtain ⟨W₀, h₀⟩ := ih
    obtain ⟨W₁, h₁⟩ := exists_restrict_glaubermanStep_eq_add hp (s.step i).lt.le
      (hcop.coprime_dvd_right (s i.succ).card_subgroup_dvd_card)
      (s.glaubermanStage_mem_irreducibleCharacters hcop hθ i.succ)
    have hle : FixedPoints.subgroup S Γ ≤ FixedPoints.subgroup (s i.succ) Γ := by
      rw [← FixedPoints.subgroup_top S Γ]
      exact fixedPoints_subgroup_antitone S Γ le_top
    refine ⟨W₀ ⊞ FDRep.of (W₁.ρ.comp (inclusion hle)), ?_⟩
    funext x
    have hx₀ := congrFun h₀ x
    have hx₁ := congrFun h₁ (inclusion hle x)
    simp only [Pi.add_apply, coe_inclusion] at hx₀ hx₁
    simp only [glaubermanStage_castSucc, hx₁, hx₀, FDRep.char_biprod, Pi.add_apply,
      FDRep.character_of, Representation.character_comp, Function.comp_apply, FDRep.character_ρ,
      add_assoc]

/-- **The correspondent is a constituent of the restriction** (Glauberman 1968, Theorem 5 (d)): for
`S` solvable of order coprime to `|Γ|`, the lift `Λ(θ)` lies over `θ`. -/
theorem glaubermanLift_mem_irreducibleCharactersOver (hcop : (Nat.card Γ).Coprime (Nat.card S))
    (hθ : θ ∈ irreducibleCharacters k (FixedPoints.subgroup S Γ)) :
    s.glaubermanLift θ ∈ irreducibleCharactersOver k (FixedPoints.subgroup S Γ) θ := by
  have := s.finite
  have hΛ := s.glaubermanLift_mem_irreducibleCharacters hcop hθ
  refine mem_irreducibleCharactersOver.2 ⟨hΛ, ?_⟩
  obtain ⟨V, hV⟩ := irreducibleCharacters_subset_range hΛ
  let R := FDRep.of (V.ρ.comp (FixedPoints.subgroup S Γ).subtype)
  have hR : R.character = fun x : FixedPoints.subgroup S Γ ↦ s.glaubermanLift θ x := by
    funext x
    simpa only [R, FDRep.character_of, Representation.character_comp, Function.comp_apply,
      FDRep.character_ρ, subtype_apply] using congrFun hV (x : Γ)
  have h := (R.finsum_character_mul_inv_ne_zero_iff_exists_eq_add hθ).2 <| by
    rw [hR, ← glaubermanStage_zero]
    exact s.exists_restrict_glaubermanStage_eq_add hcop hθ 0
  simpa only [hR] using h

/-- **`Λ(θ)` restricts to `θ` exactly when its restriction to `C_Γ(S)` is irreducible.** -/
theorem restrict_glaubermanLift_eq_iff (hcop : (Nat.card Γ).Coprime (Nat.card S))
    (hθ : θ ∈ irreducibleCharacters k (FixedPoints.subgroup S Γ)) :
    (fun x : FixedPoints.subgroup S Γ ↦ s.glaubermanLift θ x) = θ ↔
      (fun x : FixedPoints.subgroup S Γ ↦ s.glaubermanLift θ x) ∈
        irreducibleCharacters k (FixedPoints.subgroup S Γ) := by
  refine ⟨fun h ↦ h.symm ▸ hθ, fun h ↦ ?_⟩
  let : Fintype (FixedPoints.subgroup S Γ) := Fintype.ofFinite _
  by_contra hne
  exact (mem_irreducibleCharactersOver_iff_sum.1
    (s.glaubermanLift_mem_irreducibleCharactersOver hcop hθ)).2
    (sum_mul_inv_eq_zero_of_mem_irreducibleCharacters h hθ hne)

/-- **For commutative `Γ`, the lift `Λ(θ)` restricts to `θ`.** -/
theorem glaubermanLift_apply_of_isMulCommutative [IsMulCommutative Γ]
    (hcop : (Nat.card Γ).Coprime (Nat.card S))
    (hθ : θ ∈ irreducibleCharacters k (FixedPoints.subgroup S Γ))
    (x : FixedPoints.subgroup S Γ) : s.glaubermanLift θ x = θ x := by
  have := s.finite
  -- `Λ(θ)` is a linear character, and so is its restriction.
  obtain ⟨α, hα⟩ := exists_monoidHom_eq_of_mem_irreducibleCharacters_of_isMulCommutative
    (s.glaubermanLift_mem_irreducibleCharacters hcop hθ)
  refine congrFun ((s.restrict_glaubermanLift_eq_iff hcop hθ).2 ?_) x
  rw [hα]
  exact (α.comp (FixedPoints.subgroup S Γ).subtype).coe_mem_irreducibleCharacters

end GroupCompositionSeries

end TauCeti
