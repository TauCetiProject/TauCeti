/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.Glauberman.CompositionSeries
import TauCeti.GroupTheory.Solvable.Composition.Series
import TauCeti.RepresentationTheory.CharacterTable.Glauberman.Constituent
import TauCeti.RepresentationTheory.CharacterTable.Glauberman.Degree.Bound
import TauCeti.RepresentationTheory.CharacterTable.Glauberman.Independence
import TauCeti.RepresentationTheory.CharacterTable.Glauberman.PGroup

/-!
# Glauberman degree-divisibility

Let a finite solvable group `S` act on a finite group `Γ` with coprime orders. Glauberman
degree-divisibility says that the degree of the Glauberman correspondent of an `S`-invariant
irreducible character of `Γ` divides the degree of that character. Here it is a proposition about
all such actions, stated through Glauberman's construction `Λ` from irreducible characters of
`C_Γ(S)` to irreducible characters of `Γ`: `θ(1)` divides `Λ(θ)(1)`, the character `θ` being the
correspondent of `Λ(θ)`. Divisibility is expressed by a natural multiplier in the coefficient
field.

The proposition is not proved here. It is known to hold for all finite groups by a reduction of
Hartley and Turull completed by Geck, which rests on the classification of finite simple groups.
What is proved is that it is equivalent to its case of an acting group of prime order. In that case
the correspondent is the inverse cyclic correspondence of a single step, and can be described
without it, as the constituent of the restriction whose multiplicity is prime to the order.

## Main definitions

* `TauCeti.GlaubermanDegreeDivisibility k`: Glauberman degree-divisibility over the field `k`, for
  groups in fixed universes.

## Main results

* `TauCeti.glaubermanDegreeDivisibility_iff_forall_cyclicCorrespondent`: the reduction to acting
  groups of prime order.
* `TauCeti.glaubermanDegreeDivisibility_iff_forall_constituent`: the same reduction, with the
  correspondent described by its multiplicity in the restriction.
* `TauCeti.GlaubermanDegreeDivisibility.exists_eq_nat_mul_and_index_mul_eq_nat_mul`: together with
  the degree bound, `θ(1) ∣ Λ(θ)(1) ∣ |Γ : C_Γ(S)| θ(1)`.

## References

* B. Hartley, A. Turull, *On characters of coprime operator groups and the Glauberman character
  correspondence*, J. reine angew. Math. 451 (1994), Theorem A, p. 176.
* M. Geck, *Green functions and Glauberman degree-divisibility*, Ann. of Math. 192 (2020), §1.
-/

public section

open Subgroup

namespace TauCeti

universe u v w

/-- **Glauberman degree-divisibility** over a field `k`: for every finite solvable group `S` acting
on a finite group `Γ` with coprime orders and every irreducible character `θ` of `C_Γ(S)`, the
degree of `θ` divides the degree of its Glauberman lift `Λ(θ)`, along every composition series
of `S`. For `k` algebraically closed of characteristic zero, `Λ` is a bijection onto the
`S`-invariant irreducible characters of `Γ` (`TauCeti.GroupCompositionSeries.glaubermanLift_bijOn`)
which does not depend on the series, so this says that `θ*(1)` divides `θ(1)` for every invariant
irreducible character `θ` of `Γ` with correspondent `θ*`. The groups `Γ` and `S` range over the
universes `u` and `v`. -/
def GlaubermanDegreeDivisibility (k : Type w) [Field k] : Prop :=
  ∀ (Γ : Type u) (S : Type v) [Group Γ] [Group S] [Finite Γ] [Finite S] [MulDistribMulAction S Γ]
    [Group.IsSolvable S], (Nat.card Γ).Coprime (Nat.card S) → ∀ (s : GroupCompositionSeries S),
      ∀ θ ∈ irreducibleCharacters k (FixedPoints.subgroup S Γ),
        ∃ q : ℕ, s.glaubermanLift θ 1 = q * θ 1

/-- The definition of Glauberman degree-divisibility, unfolded. -/
theorem glaubermanDegreeDivisibility_def (k : Type w) [Field k] :
    GlaubermanDegreeDivisibility.{u, v, w} k ↔
      ∀ (Γ : Type u) (S : Type v) [Group Γ] [Group S] [Finite Γ] [Finite S]
        [MulDistribMulAction S Γ] [Group.IsSolvable S], (Nat.card Γ).Coprime (Nat.card S) →
        ∀ (s : GroupCompositionSeries S), ∀ θ ∈ irreducibleCharacters k (FixedPoints.subgroup S Γ),
          ∃ q : ℕ, s.glaubermanLift θ 1 = q * θ 1 :=
  Iff.rfl

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]

/-- **Reduction of degree-divisibility to prime order** (Hartley–Turull 1994, p. 176): Glauberman
degree-divisibility holds if and only if, for every group `S` of prime order acting on a finite
group `Γ` of order prime to `|S|`, the degree of the cyclic correspondent of every `S`-invariant
irreducible character of `Γ` divides the degree of that character. -/
theorem glaubermanDegreeDivisibility_iff_forall_cyclicCorrespondent :
    GlaubermanDegreeDivisibility.{u, v, w} k ↔
      ∀ (Γ : Type u) (S : Type v) [Group Γ] [Group S] [Finite Γ] [MulDistribMulAction S Γ],
        (Nat.card S).Prime → (Nat.card Γ).Coprime (Nat.card S) →
          ∀ χ ∈ invariantIrreducibleCharacters k S Γ,
            ∃ q : ℕ, χ 1 = q * cyclicCorrespondent S χ 1 := by
  refine ⟨fun h Γ S _ _ _ _ hS hcop χ hχ ↦ ?_, fun h Γ S _ _ _ _ _ _ hcop s θ hθ ↦ ?_⟩
  · have := Nat.finite_of_card_ne_zero hS.ne_zero
    have : Fact (Nat.card S).Prime := ⟨hS⟩
    have : IsCyclic S := isCyclic_of_prime_card rfl
    obtain ⟨s⟩ := nonempty_groupCompositionSeries (G := S)
    have hθ := cyclicCorrespondent_mem_irreducibleCharacters hcop hχ
    simpa only [s.glaubermanLift_eq_cyclicCorrespondentInv hcop hθ,
      cyclicCorrespondentInv_cyclicCorrespondent hcop hχ] using h Γ S hcop s _ hθ
  · -- Every step of the construction multiplies the degree by a natural number.
    have key (i : Fin (s.length + 1)) : ∃ q : ℕ, s.glaubermanStage θ i 1 = q * θ 1 := by
      induction i using Fin.reverseInduction with
      | last =>
        exact ⟨1, by simpa only [OneMemClass.coe_one, Nat.cast_one, one_mul] using
          s.glaubermanStage_last_apply θ 1⟩
      | cast i ih =>
        have := s.isCyclic_quotient i
        obtain ⟨q, hq⟩ := ih
        have hcop' := FixedPoints.coprime_natCard_quotient
          (H := (s i.castSucc).subgroupOf (s i.succ))
          (hcop.coprime_dvd_right (s i.succ).card_subgroup_dvd_card)
        have hη := restrict_quotientFixedPoints_mem_irreducibleCharacters (s i.castSucc) (s i.succ)
          (s.glaubermanStage_mem_irreducibleCharacters hcop hθ i.succ)
        have hprime := (s.step i).prime_relIndex
        rw [relIndex, index_eq_card] at hprime
        obtain ⟨r, hr⟩ := h _ _ hprime hcop' _
          (cyclicCorrespondentInv_mem_invariantIrreducibleCharacters hcop' hη)
        rw [cyclicCorrespondent_cyclicCorrespondentInv hcop' hη, ← glaubermanStep_apply_coe] at hr
        simp only [OneMemClass.coe_one] at hr
        exact ⟨r * q, by rw [s.glaubermanStage_castSucc, hr, hq, Nat.cast_mul, mul_assoc]⟩
    simpa only [s.glaubermanStage_zero] using key 0

/-- **Reduction of degree-divisibility to prime order, through multiplicities** (Hartley–Turull
1994, p. 176): Glauberman degree-divisibility holds if and only if, for every group `S` of prime
order acting on a finite group `Γ` of order prime to `|S|` and every `S`-invariant irreducible
character `χ` of `Γ`, the degree of an irreducible character of `C_Γ(S)` whose multiplicity `m` in
the restriction of `χ` is not divisible by `|S|` divides the degree of `χ`. There is exactly one
such constituent, the correspondent of `χ`
(`TauCeti.not_dvd_restrict_pairing_iff_eq_cyclicCorrespondent`). -/
theorem glaubermanDegreeDivisibility_iff_forall_constituent :
    GlaubermanDegreeDivisibility.{u, v, w} k ↔
      ∀ (Γ : Type u) (S : Type v) [Group Γ] [Group S] [Finite Γ] [MulDistribMulAction S Γ],
        (Nat.card S).Prime → (Nat.card Γ).Coprime (Nat.card S) →
          ∀ χ ∈ invariantIrreducibleCharacters k S Γ,
          ∀ β ∈ irreducibleCharacters k (FixedPoints.subgroup S Γ), ∀ m : ℕ,
            (Nat.card (FixedPoints.subgroup S Γ) : k)⁻¹ *
              ∑ᶠ t : FixedPoints.subgroup S Γ, χ t * β t⁻¹ = m → ¬ Nat.card S ∣ m →
            ∃ q : ℕ, χ 1 = q * β 1 := by
  rw [glaubermanDegreeDivisibility_iff_forall_cyclicCorrespondent]
  refine forall₂_congr fun Γ S ↦ forall₄_congr fun _ _ _ _ ↦ forall₄_congr fun hS hcop χ hχ ↦ ?_
  have := Nat.finite_of_card_ne_zero hS.ne_zero
  have : Fact (Nat.card S).Prime := ⟨hS⟩
  have : IsCyclic S := isCyclic_of_prime_card rfl
  have hp : IsPGroup (Nat.card S) S := .of_card (pow_one _).symm
  refine ⟨fun h β hβ m hm hdvd ↦ ?_, fun h ↦ ?_⟩
  · rwa [(not_dvd_restrict_pairing_iff_eq_cyclicCorrespondent hp hcop hχ hβ hm).1 hdvd]
  · -- The multiplicity of the correspondent is a natural number.
    have hθ := cyclicCorrespondent_mem_irreducibleCharacters hcop hχ
    obtain ⟨s⟩ := nonempty_groupCompositionSeries (G := S)
    obtain ⟨ε, hε⟩ := s.glaubermanLift_exists_restrict_pairing_eq_sign_add_mul hp hcop hθ
    obtain ⟨m, -, hm, -⟩ := hε _ hθ
    rw [s.glaubermanLift_eq_cyclicCorrespondentInv hcop hθ,
      cyclicCorrespondentInv_cyclicCorrespondent hcop hχ] at hm
    exact h _ hθ m hm
      ((not_dvd_restrict_pairing_iff_eq_cyclicCorrespondent hp hcop hχ hθ hm).2 rfl)

/-- **Degree-divisibility and the degree bound together**: if Glauberman degree-divisibility holds,
then `θ(1)` divides `Λ(θ)(1)`, which divides `|Γ : C_Γ(S)| θ(1)`. -/
theorem GlaubermanDegreeDivisibility.exists_eq_nat_mul_and_index_mul_eq_nat_mul
    (h : GlaubermanDegreeDivisibility.{u, v, w} k) {Γ : Type u} {S : Type v} [Group Γ] [Group S]
    [Finite Γ] [MulDistribMulAction S Γ] [Group.IsSolvable S]
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) (s : GroupCompositionSeries S)
    {θ : FixedPoints.subgroup S Γ → k}
    (hθ : θ ∈ irreducibleCharacters k (FixedPoints.subgroup S Γ)) :
    (∃ q : ℕ, s.glaubermanLift θ 1 = q * θ 1) ∧
      ∃ r : ℕ, ((FixedPoints.subgroup S Γ).index : k) * θ 1 = r * s.glaubermanLift θ 1 :=
  have := s.finite
  ⟨h Γ S hcop s θ hθ, s.index_mul_apply_one_eq_nat_mul_glaubermanLift hcop hθ⟩

end TauCeti
