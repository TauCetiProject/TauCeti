/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Matroid.MotivicZeta.Topological
public import TauCeti.FieldTheory.RatFunc.LocalExpansion
import TauCeti.Combinatorics.Matroid.CharacteristicPolynomial.Contraction
import TauCeti.Combinatorics.Matroid.Rank.ENat

/-!
# The topological zeta function of a matroid near zero

The topological zeta function of a finite loopless matroid on E is regular at s = 0.
Its value there is 1 and the value of its formal derivative is -|E|. More precisely,
it equals 1 - |E| s + s² h for a rational function h regular at zero. This includes the
empty matroid, whose topological zeta function is 1.

The expansion follows by induction on the size of the ground set from the recurrence over
flats and the two identities for reduced characteristic polynomials of contractions.

## References

* D. Jensen, M. Kutler and J. Usatine, *The motivic zeta functions of a matroid*,
  arXiv:1910.01291v1, Corollaries 2.3–2.4 and Corollary 7.2.
-/

public section

open Finset Polynomial TauCeti TauCeti.RationalSpecialization

namespace Matroid

variable {α : Type*}

private theorem eval_recurrence_denominator_zero_ne_zero (N : Matroid α) [N.Finite]
    [N.Loopless] (hE : N.E.Nonempty) :
    RatFunc.eval (RingHom.id ℚ) 0
      ((N.E.ncard : RatFunc ℚ) * RatFunc.X + (N.eRank.toNat : RatFunc ℚ)) ≠ 0 := by
  have hpoly : (N.E.ncard : RatFunc ℚ) * RatFunc.X + (N.eRank.toNat : RatFunc ℚ) =
      algebraMap ℚ[X] (RatFunc ℚ)
        (Polynomial.C (N.E.ncard : ℚ) * Polynomial.X + Polynomial.C (N.eRank.toNat : ℚ)) := by
    simp [RatFunc.algebraMap_X]
  have hDeval : RatFunc.eval (RingHom.id ℚ) 0
      ((N.E.ncard : RatFunc ℚ) * RatFunc.X + (N.eRank.toNat : RatFunc ℚ)) =
        (N.eRank.toNat : ℚ) := by
    rw [hpoly, RatFunc.eval_algebraMap]
    simp
  rw [hDeval]
  exact_mod_cast (N.toNat_eRank_pos_of_ground_nonempty hE).ne'

-- Substitute first-order expansions of the restrictions into the numerator of the recurrence.
private theorem recurrence_numerator_expansion (N : Matroid α) [N.Finite] [N.Loopless]
    (hE : N.E.Nonempty) (H : N.Flat → RatFunc ℚ)
    (hH : ∀ F ∈ Ioo (⊥ : N.Flat) ⊤,
      (N ↾ (F : Set α)).topologicalZeta =
        1 - ((F : Set α).ncard : RatFunc ℚ) * RatFunc.X + RatFunc.X ^ 2 * H F) :
    ((N.reducedCharacteristicPolynomial.eval 1 : ℤ) : RatFunc ℚ) +
        ∑ F ∈ Ioo (⊥ : N.Flat) ⊤,
          (((N ／ (F : Set α)).reducedCharacteristicPolynomial.eval 1 : ℤ) : RatFunc ℚ) *
            (N ↾ (F : Set α)).topologicalZeta =
      ((N.E.ncard : RatFunc ℚ) * RatFunc.X + (N.eRank.toNat : RatFunc ℚ)) *
          (1 - (N.E.ncard : RatFunc ℚ) * RatFunc.X) +
        RatFunc.X ^ 2 *
          (∑ F ∈ Ioo (⊥ : N.Flat) ⊤,
            (((N ／ (F : Set α)).reducedCharacteristicPolynomial.eval 1 : ℤ) : RatFunc ℚ) * H F +
              (N.E.ncard : RatFunc ℚ) ^ 2) := by
  classical
  let S := Ioo (⊥ : N.Flat) ⊤
  let c : N.Flat → RatFunc ℚ := fun F ↦
    (((N ／ (F : Set α)).reducedCharacteristicPolynomial.eval 1 : ℤ) : RatFunc ℚ)
  let c₀ : RatFunc ℚ := ((N.reducedCharacteristicPolynomial.eval 1 : ℤ) : RatFunc ℚ)
  -- Evaluate the characteristic-polynomial identities at 1 and cast to rational functions.
  have hrank := N.toNat_eRank_pos_of_ground_nonempty hE
  have hc₁ : c₀ + ∑ F ∈ S, c F = (N.eRank.toNat : RatFunc ℚ) := by
    have h := congrArg (Int.cast : ℤ → RatFunc ℚ)
      N.eval_one_reducedCharacteristicPolynomial_add_sum_contract
    push_cast at h
    exact h
  have hc₂ : ∑ F ∈ S, ((F : Set α).ncard : RatFunc ℚ) * c F =
      (N.E.ncard : RatFunc ℚ) * ((N.eRank.toNat : RatFunc ℚ) - 1) := by
    have h := congrArg (Int.cast : ℤ → RatFunc ℚ)
      N.eval_one_sum_ncard_mul_reducedCharacteristicPolynomial_contract
    push_cast at h
    rw [Nat.cast_sub hrank, Nat.cast_one] at h
    exact h
  have hs : ∑ F ∈ S, c F * (N ↾ (F : Set α)).topologicalZeta =
      ∑ F ∈ S, c F -
        RatFunc.X * ∑ F ∈ S, ((F : Set α).ncard : RatFunc ℚ) * c F +
        RatFunc.X ^ 2 * ∑ F ∈ S, c F * H F := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun F hF ↦ ?_
    rw [hH F hF]
    ring
  suffices hgoal : c₀ + ∑ F ∈ S, c F * (N ↾ (F : Set α)).topologicalZeta =
      ((N.E.ncard : RatFunc ℚ) * RatFunc.X + (N.eRank.toNat : RatFunc ℚ)) *
          (1 - (N.E.ncard : RatFunc ℚ) * RatFunc.X) +
        RatFunc.X ^ 2 *
          (∑ F ∈ S, c F * H F + (N.E.ncard : RatFunc ℚ) ^ 2) from hgoal
  rw [hs, hc₂]
  linear_combination hc₁

private theorem exists_expansion_of_restrictions (N : Matroid α) [N.Finite] [N.Loopless]
    (hE : N.E.Nonempty)
    (ih : ∀ F ∈ Ioo (⊥ : N.Flat) ⊤,
      ∃ h ∈ regularSubring (0 : ℚ), (N ↾ (F : Set α)).topologicalZeta =
        1 - ((N ↾ (F : Set α)).E.ncard : RatFunc ℚ) * RatFunc.X + RatFunc.X ^ 2 * h) :
    ∃ h ∈ regularSubring (0 : ℚ), N.topologicalZeta =
      1 - (N.E.ncard : RatFunc ℚ) * RatFunc.X + RatFunc.X ^ 2 * h := by
  classical
  let R := regularSubring (0 : ℚ)
  let S := Ioo (⊥ : N.Flat) ⊤
  let c : N.Flat → RatFunc ℚ := fun F ↦
    (((N ／ (F : Set α)).reducedCharacteristicPolynomial.eval 1 : ℤ) : RatFunc ℚ)
  -- Define the remainder of each proper restriction by removing its first-order terms.
  let H : N.Flat → RatFunc ℚ := fun F ↦
    ((N ↾ (F : Set α)).topologicalZeta - 1 +
      ((F : Set α).ncard : RatFunc ℚ) * RatFunc.X) / RatFunc.X ^ 2
  have hH : ∀ F ∈ S, H F ∈ R ∧
      (N ↾ (F : Set α)).topologicalZeta =
        1 - ((F : Set α).ncard : RatFunc ℚ) * RatFunc.X + RatFunc.X ^ 2 * H F := by
    intro F hF
    obtain ⟨h, hh, he⟩ := ih F hF
    rw [restrict_ground_eq] at he
    have hEq : H F = h := by
      simp only [H, he]
      field_simp [RatFunc.X_ne_zero]
      ring
    rw [hEq]
    exact ⟨hh, he⟩
  let n : RatFunc ℚ := N.E.ncard
  let D : RatFunc ℚ := n * RatFunc.X + (N.eRank.toNat : RatFunc ℚ)
  have hD0 : RatFunc.eval (RingHom.id ℚ) 0 D ≠ 0 :=
    eval_recurrence_denominator_zero_ne_zero N hE
  have hDne : D ≠ 0 := by
    intro h
    simp [h] at hD0
  refine ⟨(∑ F ∈ S, c F * H F + n ^ 2) / D, ?_, ?_⟩
  · apply div_mem_regularSubring _ hD0
    exact add_mem (sum_mem fun F hF ↦ mul_mem (intCast_mem R _) (hH F hF).1)
      (pow_mem (natCast_mem R _) 2)
  · have hsum := recurrence_numerator_expansion N hE H (fun F hF ↦ (hH F hF).2)
    let c₀ : RatFunc ℚ := ((N.reducedCharacteristicPolynomial.eval 1 : ℤ) : RatFunc ℚ)
    have hsum' : c₀ + ∑ F ∈ S, c F * (N ↾ (F : Set α)).topologicalZeta =
        D * (1 - n * RatFunc.X) +
          RatFunc.X ^ 2 * (∑ F ∈ S, c F * H F + n ^ 2) := hsum
    suffices hgoal : (c₀ + ∑ F ∈ S, c F * (N ↾ (F : Set α)).topologicalZeta) / D =
        1 - n * RatFunc.X +
          RatFunc.X ^ 2 * ((∑ F ∈ S, c F * H F + n ^ 2) / D) by
      rw [topologicalZeta_eq_sum_Ioo_div N hE]
      exact hgoal
    rw [hsum']
    field_simp

/-- **First-order expansion at zero.** The topological zeta function of a finite loopless
matroid on E is 1 - |E| s + s² h, where h is a rational function regular at zero. -/
theorem exists_topologicalZeta_eq_one_sub_mul_X_add (M : Matroid α) [M.Finite] [M.Loopless] :
    ∃ h ∈ regularSubring (0 : ℚ), M.topologicalZeta =
      1 - (M.E.ncard : RatFunc ℚ) * RatFunc.X + RatFunc.X ^ 2 * h := by
  classical
  -- Induct on the number of elements of the ground set.
  suffices H : ∀ k : ℕ, ∀ N : Matroid α, N.E.ncard = k →
      ∀ [N.Finite] [N.Loopless], ∃ h ∈ regularSubring (0 : ℚ), N.topologicalZeta =
        1 - (N.E.ncard : RatFunc ℚ) * RatFunc.X + RatFunc.X ^ 2 * h from
    H _ M rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro N hk _ _
    -- The empty matroid has topological zeta function 1.
    rcases N.E.eq_empty_or_nonempty with hE | hE
    · have hN : N = emptyOn α := ground_eq_empty_iff.mp hE
      subst hN
      exact ⟨0, zero_mem _, by simp⟩
    -- Every proper flat gives a strictly smaller loopless matroid, to which induction applies.
    apply exists_expansion_of_restrictions N hE
    intro F hF
    have hlt : (F : Set α) ⊂ N.E :=
      F.coe_subset_ground.ssubset_of_ne (Flat.mem_Ioo_bot_top_iff.mp hF).2
    have hcard : (N ↾ (F : Set α)).E.ncard < k := by
      rw [restrict_ground_eq, ← hk]
      exact Set.ncard_lt_ncard hlt N.ground_finite
    have : (N ↾ (F : Set α)).Loopless :=
      IsRestriction.loopless (M := N) ⟨F, F.coe_subset_ground, rfl⟩
    exact ih _ hcard (N ↾ (F : Set α)) rfl

private theorem expansion_at_zero (M : Matroid α) [M.Finite] [M.Loopless] :
    M.topologicalZeta ∈ regularSubring (0 : ℚ) ∧
      RatFunc.eval (RingHom.id ℚ) 0 M.topologicalZeta = 1 ∧
      ratFuncD ℚ M.topologicalZeta ∈ regularSubring (0 : ℚ) ∧
        RatFunc.eval (RingHom.id ℚ) 0 (ratFuncD ℚ M.topologicalZeta) = -(M.E.ncard : ℚ) := by
  obtain ⟨h, hh, he⟩ := M.exists_topologicalZeta_eq_one_sub_mul_X_add
  have he' : M.topologicalZeta = RatFunc.C 1 + RatFunc.C (-(M.E.ncard : ℚ)) * RatFunc.X +
      RatFunc.X ^ 2 * h := by
    rw [he]
    simp only [map_one, map_neg, map_natCast]
    ring
  have hreg := mem_regularSubring_zero_of_eq_add_mul_X_add_X_sq_mul hh he'
  exact ⟨hreg, eval_zero_of_eq_add_mul_X_add_X_sq_mul hh he',
    ratFuncD_mem_regularSubring hreg, eval_ratFuncD_zero_of_eq_add_mul_X_add_X_sq_mul hh he'⟩

variable (M : Matroid α) [M.Finite] [M.Loopless]

/-- The topological zeta function of a finite loopless matroid has no pole at zero. -/
theorem denom_topologicalZeta_eval_zero_ne_zero :
    M.topologicalZeta.denom.eval 0 ≠ 0 :=
  mem_regularSubring_iff.mp (expansion_at_zero M).1

/-- The topological zeta function of a finite loopless matroid takes the value 1 at zero. -/
@[simp]
theorem eval_topologicalZeta_zero :
    RatFunc.eval (RingHom.id ℚ) 0 M.topologicalZeta = 1 :=
  (expansion_at_zero M).2.1

/-- The formal derivative of the topological zeta function of a finite loopless matroid has no
pole at zero. -/
theorem denom_ratFuncD_topologicalZeta_eval_zero_ne_zero :
    (ratFuncD ℚ M.topologicalZeta).denom.eval 0 ≠ 0 :=
  mem_regularSubring_iff.mp (expansion_at_zero M).2.2.1

/-- At zero, the formal derivative of the topological zeta function of a finite loopless matroid
is the negative of the cardinality of its ground set. -/
@[simp]
theorem eval_ratFuncD_topologicalZeta_zero :
    RatFunc.eval (RingHom.id ℚ) 0 (ratFuncD ℚ M.topologicalZeta) = -(M.E.ncard : ℚ) :=
  (expansion_at_zero M).2.2.2

end Matroid
