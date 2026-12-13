/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DiophantineApproximation.Roth.Rational
import TauCeti.NumberTheory.DiophantineApproximation.Roth.Theorem
import TauCeti.NumberTheory.NumberField.PlacesOver.FinitePlace
import TauCeti.NumberTheory.Padics.PadicNorm

/-!
# Ridout's theorem

For a real algebraic number `α`, Ridout's theorem allows the approximation error
`|α - x|` of a rational number to be multiplied by p-adic norms of its reduced numerator
and denominator. The sets of numerator and denominator primes may overlap.

At a prime dividing the denominator the numerator has norm one, and conversely.
Thus a single target, zero or infinity, captures the desired factor even at a shared
prime. There are only finitely many choices of these targets.

## References

* D. Ridout, *The p-adic generalisation of the Thue–Siegel–Roth theorem*,
  Mathematika 5 (1958), 40–48.
* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, §6.2.
-/

public section

open NumberField Height Finset IntermediateField
open scoped OnePoint

namespace IsAlgebraic

variable {α : ℝ} (hα : IsAlgebraic ℚ α)

include hα in
/-- Roth's theorem at a real algebraic target with one choice per prime in `S`.
The primes in `T` measure the reduced numerator and the others the denominator. -/
private theorem finite_setOf_min_one_mul_prod_ite_le (S T : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    {κ : ℝ} (hκ : 2 < κ) :
    {x : ℚ | min 1 |α - x| * ∏ p ∈ S,
      (if p ∈ T then (padicNorm p x.num : ℝ) else (padicNorm p x.den : ℝ)) ≤
        mulHeight₁ x ^ (-κ)}.Finite := by
  let F := ℚ⟮α⟯
  have : FiniteDimensional ℚ F := adjoin.finiteDimensional hα.isIntegral
  have : NumberField F := {}
  let v := InfinitePlace.mk (Complex.ofRealHom.comp F.val.toRingHom)
  have hv (x : ℚ) : v.val ((x : F) - AdjoinSimple.gen ℚ α) = |α - x| := by
    rw [← InfinitePlace.coe_apply, InfinitePlace.apply, abs_sub_comm]
    simp [F, -Complex.ofReal_sub]
  have hex (p : ℕ) (hp : p ∈ S) : ∃ w : AbsoluteValue F ℝ, ∀ x : ℚ, w x = padicNorm p x := by
    let q : Nat.Primes := ⟨p, hS p hp⟩
    have : Fact p.Prime := ⟨hS p hp⟩
    obtain ⟨w, hw⟩ := nonempty_setOf_liesOver_finitePlace_mk F
      ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm q)
    rw [Set.mem_ofPred_eq, q.finitePlace_mk_val_eq_padic] at hw
    exact ⟨w, (w.liesOver_padic_iff p).mp hw⟩
  have : Nonempty (AbsoluteValue F ℝ) := ⟨v.val⟩
  choose! w hw using hex
  let b (p : ℕ) : OnePoint F := if p ∈ T then ↑(0 : F) else ∞
  refine (Rat.finite_setOf_mul_prod_onePointApprox_le S hS v w hw
    (AdjoinSimple.gen ℚ α) b hκ).subset ?_
  intro x hx
  rw [Set.mem_ofPred_eq, AbsoluteValue.onePointApprox_coe, hv]
  refine le_trans (le_of_eq (congrArg (min 1 |α - x| * ·) (prod_congr rfl ?_))) hx
  intro p hp
  have : Fact p.Prime := ⟨hS p hp⟩
  by_cases ht : p ∈ T
  · simp [b, ht, hw p hp, padicNorm.num_eq_min_one]
  · rw [ite_eq_right ht, padicNorm.den_eq_inv_max_one]
    simp [b, ht, hw p hp]

include hα in
/-- At the real place alone Roth's inequality has finitely many rational solutions
even with the error truncated at one. -/
theorem finite_setOf_min_one_abs_sub_le_mulHeight₁_rpow_neg {κ : ℝ} (hκ : 2 < κ) :
    {x : ℚ | min 1 |α - x| ≤ mulHeight₁ x ^ (-κ)}.Finite := by
  refine ((finite_setOfPred_mulHeight₁_le ℚ 1).union
    (hα.finite_setOfPred_abs_sub_le_mulHeight₁_rpow_neg hκ)).subset fun x hx ↦ ?_
  rw [Set.mem_ofPred_eq, min_le_iff] at hx
  rcases hx with h | h
  · exact Or.inl (le_of_not_gt fun hx ↦
      (Real.rpow_lt_one_of_one_lt_of_neg hx (by linarith : -κ < 0)).not_ge h)
  · rw [abs_sub_comm] at h
    exact Or.inr h

include hα in
/-- **Ridout's theorem**. Given finite sets of primes `S₁` and `S₂`, only finitely many
rationals approximate a real algebraic number to exponent `2 + ε` after discounting the
prime factors in `S₁` of the reduced numerator and those in `S₂` of the denominator. -/
theorem finite_setOf_ridout (S₁ S₂ : Finset ℕ)
    (hS₁ : ∀ p ∈ S₁, p.Prime) (hS₂ : ∀ p ∈ S₂, p.Prime) {ε : ℝ} (hε : 0 < ε) :
    {x : ℚ | |α - x| * (∏ p ∈ S₁, (padicNorm p x.num : ℝ)) * ∏ p ∈ S₂, (padicNorm p x.den : ℝ) ≤
      (max |(x.num : ℝ)| x.den) ^ (-2 - ε)}.Finite := by
  let S := S₁ ∪ S₂
  have hS (p : ℕ) (hp : p ∈ S) : p.Prime :=
    (mem_union.mp hp).elim (hS₁ p) (hS₂ p)
  -- Only the shared primes require a choice of target.
  refine ((S₁ ∩ S₂).powerset.finite_toSet.biUnion fun U _ ↦
    hα.finite_setOf_min_one_mul_prod_ite_le S (S₁ \ S₂ ∪ U) hS
      (κ := 2 + ε) (by linarith)).subset ?_
  intro x hx
  let U := (S₁ ∩ S₂).filter fun p ↦ padicNorm p x.num ≠ 1
  let T := S₁ \ S₂ ∪ U
  refine Set.mem_iUnion₂.mpr ⟨U, mem_powerset.mpr (filter_subset _ _), ?_⟩
  rw [Set.mem_ofPred_eq] at hx ⊢
  have hprod : (∏ p ∈ S, if p ∈ T then (padicNorm p x.num : ℝ) else (padicNorm p x.den : ℝ)) =
      (∏ p ∈ S₁, (padicNorm p x.num : ℝ)) * ∏ p ∈ S₂, (padicNorm p x.den : ℝ) := by
    have h₁ : S ∩ S₁ = S₁ := inter_eq_right.mpr subset_union_left
    have h₂ : S ∩ S₂ = S₂ := inter_eq_right.mpr subset_union_right
    rw [← h₁, ← h₂,
      ← prod_ite_mem, ← prod_ite_mem, ← prod_mul_distrib]
    refine prod_congr rfl fun p hp ↦ ?_
    have : Fact p.Prime := ⟨hS p hp⟩
    by_cases h₁ : p ∈ S₁
    · by_cases h₂ : p ∈ S₂
      · by_cases hnum : padicNorm p x.num = 1
        · simp [T, U, h₁, h₂, hnum]
        · rw [(padicNorm.num_eq_one_or_den_eq_one (p := p) x).resolve_left hnum]
          simp [T, U, h₁, h₂, hnum]
      · simp [T, U, h₁, h₂]
    · simp [T, U, h₁, (mem_union.mp hp).resolve_left h₁]
  rw [hprod, Rat.mulHeight₁_eq_max, Nat.cast_max, Nat.cast_natAbs, Int.cast_abs,
    neg_add, ← sub_eq_add_neg]
  rw [mul_assoc] at hx
  refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (mul_nonneg ?_ ?_)).trans hx <;>
    exact prod_nonneg fun p _ ↦ Rat.cast_nonneg.mpr (padicNorm.nonneg _)

end IsAlgebraic
