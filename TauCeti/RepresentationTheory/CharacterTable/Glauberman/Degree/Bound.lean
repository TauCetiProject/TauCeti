/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.Glauberman.CompositionSeries
import TauCeti.GroupTheory.Solvable.Composition.Series
import TauCeti.RepresentationTheory.CharacterTable.Glauberman.Cyclic.Degree

/-!
# The degree bound for the Glauberman correspondence

Let a finite solvable group `S` act on a finite group `Γ` with coprime orders and put
`C = C_Γ(S)`. For an irreducible character `θ` of `C` with Glauberman lift `Λ(θ)`, the degree
`Λ(θ)(1)` divides `|Γ : C| θ(1)`. As in the cyclic case
(`TauCeti.index_mul_cyclicCorrespondent_one_eq_nat_mul`), divisibility is expressed by a natural
multiplier in the coefficient field.

The construction of `Λ(θ)` descends a composition series of `S`, and each step is an inverse
cyclic correspondence for `S_{i+1} ⧸ S_i` acting on `C_Γ(S_i)`. The cyclic degree bound applies
to each step, and the indices `|C_Γ(S_i) : C_Γ(S_{i+1})|` multiply to `|Γ : C|`.

## Main results

* `TauCeti.relIndex_mul_apply_one_eq_nat_mul_glaubermanStep`: the bound for one step.
* `TauCeti.GroupCompositionSeries.relIndex_mul_apply_one_eq_nat_mul_glaubermanStage`: the bound for
  every stage of the construction.
* `TauCeti.GroupCompositionSeries.index_mul_apply_one_eq_nat_mul_glaubermanLift`: the bound for
  `Λ(θ)`.

## References

* G. Glauberman, *Correspondences of characters for relatively prime operator groups*,
  Canad. J. Math. 20 (1968), Theorem 5 (e), p. 1480.
-/

public section

open Subgroup

namespace TauCeti

variable {k Γ S : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Group Γ] [Group S]
  [MulDistribMulAction S Γ] [Finite Γ]

/-- **The degree bound for one step**: for subgroups `U ≤ T` of `S` with `T ⧸ U` cyclic, the degree
of the step of `μ` divides `|C_Γ(U) : C_Γ(T)| μ(1)`. -/
theorem relIndex_mul_apply_one_eq_nat_mul_glaubermanStep {U T : Subgroup S} [Finite T]
    [(U.subgroupOf T).Normal] [IsCyclic (T ⧸ U.subgroupOf T)] (hUT : U ≤ T)
    (hcop : (Nat.card Γ).Coprime (Nat.card T)) {μ : Γ → k}
    (hμ : (fun x : FixedPoints.subgroup T Γ ↦ μ x) ∈
      irreducibleCharacters k (FixedPoints.subgroup T Γ)) :
    ∃ q : ℕ, ((FixedPoints.subgroup T Γ).relIndex (FixedPoints.subgroup U Γ) : k) * μ 1 =
      q * glaubermanStep U T μ 1 := by
  have hη := restrict_quotientFixedPoints_mem_irreducibleCharacters U T hμ
  have hcop' := FixedPoints.coprime_natCard_quotient (H := U.subgroupOf T) hcop
  obtain ⟨q, hq⟩ := index_mul_cyclicCorrespondent_one_eq_nat_mul hcop'
    (cyclicCorrespondentInv_mem_invariantIrreducibleCharacters hcop' hη)
  rw [cyclicCorrespondent_cyclicCorrespondentInv hcop' hη, ← glaubermanStep_apply_coe] at hq
  -- The index of the fixed points of `T ⧸ U` in `C_Γ(U)` is `|C_Γ(U) : C_Γ(T)|`.
  have hindex := relIndex_map_map_of_injective
    (FixedPoints.subgroup (T ⧸ U.subgroupOf T) (FixedPoints.subgroup (U.subgroupOf T) Γ)) ⊤
    (FixedPoints.subgroup (U.subgroupOf T) Γ).subtype_injective
  rw [FixedPoints.subgroup_quotient_map_subtype, ← MonoidHom.range_eq_map, range_subtype,
    relIndex_top_right] at hindex
  rw [← FixedPoints.subgroup_subgroupOf hUT]
  exact ⟨q, by simpa only [hindex, OneMemClass.coe_one] using hq⟩

namespace GroupCompositionSeries

variable [Group.IsSolvable S] (s : GroupCompositionSeries S)
  {θ : FixedPoints.subgroup S Γ → k}

/-- **The degree bound for every stage**: the degree of the stage at `S_i` of Glauberman's
construction divides `|C_Γ(S_i) : C_Γ(S)| θ(1)`. -/
theorem relIndex_mul_apply_one_eq_nat_mul_glaubermanStage
    (hcop : (Nat.card Γ).Coprime (Nat.card S))
    (hθ : θ ∈ irreducibleCharacters k (FixedPoints.subgroup S Γ)) (i : Fin (s.length + 1)) :
    ∃ q : ℕ, ((FixedPoints.subgroup S Γ).relIndex (FixedPoints.subgroup (s i) Γ) : k) * θ 1 =
      q * s.glaubermanStage θ i 1 := by
  have := s.finite
  induction i using Fin.reverseInduction with
  | last =>
    refine ⟨1, ?_⟩
    have h1 := s.glaubermanStage_last_apply θ 1
    rw [OneMemClass.coe_one] at h1
    rw [s.apply_last, FixedPoints.subgroup_top, relIndex_self, h1]
  | cast i ih =>
    have := s.isCyclic_quotient i
    obtain ⟨q, hq⟩ := ih
    obtain ⟨r, hr⟩ := relIndex_mul_apply_one_eq_nat_mul_glaubermanStep (s.step i).lt.le
      (hcop.coprime_dvd_right (s i.succ).card_subgroup_dvd_card)
      (s.glaubermanStage_mem_irreducibleCharacters hcop hθ i.succ)
    have hle : FixedPoints.subgroup S Γ ≤ FixedPoints.subgroup (s i.succ) Γ := by
      rw [← FixedPoints.subgroup_top S Γ]
      exact fixedPoints_subgroup_antitone S Γ le_top
    refine ⟨q * r, ?_⟩
    rw [glaubermanStage_castSucc, ← relIndex_mul_relIndex _ _ _ hle
      (fixedPoints_subgroup_antitone S Γ (s.step i).lt.le)]
    push_cast
    linear_combination
      ((FixedPoints.subgroup (s i.succ) Γ).relIndex (FixedPoints.subgroup (s i.castSucc) Γ) : k) *
        hq + (q : k) * hr

/-- **The Glauberman degree bound** (Glauberman 1968, Theorem 5 (e), p. 1480): for a finite solvable
group `S` acting on `Γ` with coprime orders and an irreducible character `θ` of `C_Γ(S)`, the
degree of `Λ(θ)` divides `|Γ : C_Γ(S)| θ(1)`. -/
theorem index_mul_apply_one_eq_nat_mul_glaubermanLift (hcop : (Nat.card Γ).Coprime (Nat.card S))
    (hθ : θ ∈ irreducibleCharacters k (FixedPoints.subgroup S Γ)) :
    ∃ q : ℕ, ((FixedPoints.subgroup S Γ).index : k) * θ 1 = q * s.glaubermanLift θ 1 := by
  have h := s.relIndex_mul_apply_one_eq_nat_mul_glaubermanStage hcop hθ 0
  rwa [s.apply_zero, FixedPoints.subgroup_bot, relIndex_top_right, glaubermanStage_zero] at h

end GroupCompositionSeries

end TauCeti
