/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.Gamma0Dimension
import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.OddWeight
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Gamma1
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Elliptic.Gamma.One
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Index
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.Dimension

/-!
# The dimension of cusp forms on Γ₁(N)

For weight at least two, `gamma1CuspDim` expresses the dimension using only arithmetic
of the weight and level. This allows evaluation at every divisor of a level in the
old/new dimension formula.

For N > 2 the main term uses half the index in SL₂(ℤ). The order-three elliptic point
at level three contributes a floor correction. At level four the irregular cusp contributes
to the boundary correction only in even weight. In odd weight the sum of the dimensions
of modular and cusp forms treats both kinds of cusps alike, so away from level four the
Eisenstein dimension suffices to recover the cusp dimension.

The formula follows the organization of `CongruenceSubgroup.gamma0CuspDim`.
See Diamond and Shurman, *A First Course in Modular Forms*, Theorems 3.1.1, 3.5.1 and
3.6.1 (with the errata for pp. 74–75 and 90), and §§3.7–3.9.
-/

public section

open TauCeti TauCeti.RiemannSurface Matrix.SpecialLinearGroup
open scoped MatrixGroups

namespace CongruenceSubgroup

/-- The arithmetic dimension formula for `S_k(Γ₁(N))` in weights `k ≥ 2`.
At the two smallest positive levels the group equals `Γ₀(N)`. -/
def gamma1CuspDim (k : ℤ) (N : ℕ) : ℚ :=
  if N ≤ 2 then gamma0CuspDim k N else
    (k - 1) * (N.totient * (N * ∏ p ∈ N.primeFactors, (1 + (p : ℚ)⁻¹))) / 24 +
      (if k = 2 then 1 else 0) +
      (if N = 3 then (k / 3 : ℤ) - (k - 1 : ℚ) / 3 else 0) -
      (if N = 4 then (if Even k then 3 / 2 else 1)
       else (↑(∑ d ∈ N.divisors, d.totient * (N / d).totient) : ℚ) / 4)

theorem gamma1CuspDim_def (k : ℤ) (N : ℕ) :
    gamma1CuspDim k N =
      if N ≤ 2 then gamma0CuspDim k N else
        (k - 1) * (N.totient * (N * ∏ p ∈ N.primeFactors, (1 + (p : ℚ)⁻¹))) / 24 +
          (if k = 2 then 1 else 0) +
          (if N = 3 then (k / 3 : ℤ) - (k - 1 : ℚ) / 3 else 0) -
          (if N = 4 then (if Even k then 3 / 2 else 1)
           else (↑(∑ d ∈ N.divisors, d.totient * (N / d).totient) : ℚ) / 4) :=
  (rfl)

variable {N : ℕ} [NeZero N] {k : ℤ}

private theorem finrank_cuspForm_Gamma1_odd (hN : 2 < N) (hk : Odd k) (hk₃ : 3 ≤ k) :
    (Module.finrank ℂ (CuspForm (Gamma1 N) k) : ℚ) =
      (k - 1) * ((genus ((Gamma1 N).map sl2zToPSL2R).CompactifiedQuotient : ℚ) - 1) +
        (k / 3 : ℤ) * (if N = 3 then (1 : ℚ) else 0) +
        (k - 1) / 2 * Nat.card ((Gamma1 N).map sl2zToPSL2R).CuspOrbit -
        (if N = 4 then 1 else (Nat.card ((Gamma1 N).map sl2zToPSL2R).CuspOrbit : ℚ) / 2) := by
  have hn := neg_one_notMem_Gamma1 hN
  have hs := (Gamma1 N).finrank_cuspForm_map_mapGL_of_odd hn hk hk₃
  have h1 : N ≠ 1 := by omega
  simp only [card_orderThreeElliptic_Gamma1, h1, false_or] at hs
  by_cases h4 : N = 4
  · subst N
    rw [card_isRegular_cuspOrbit_Gamma1_four, card_not_isRegular_cuspOrbit_Gamma1_four] at hs
    rw [card_cuspOrbit_Gamma1_four]
    norm_num at hs ⊢
    linear_combination hs
  rw [ite_eq_right h4]
  have hm := (Gamma1 N).finrank_modularForm_map_mapGL_of_odd hn hk hk₃
  simp only [card_orderThreeElliptic_Gamma1, h1, false_or] at hm
  have hc := congrArg (Nat.cast : ℕ → ℚ)
    (Subgroup.CuspOrbit.card_isRegular_add_card_not_isRegular (Γ := (Gamma1 N).map sl2zToPSL2R)
      ((Gamma1 N).map (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ))))
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ k)
  have he := congrArg (Nat.cast : ℕ → ℚ)
    (finrank_modularForm_Gamma1_eq_finrank_cuspForm_add_card_cuspOrbit hN h4 hk₃)
  push_cast at hm hc he hs ⊢
  linear_combination (hs + hm - he + (n - 1) * hc) / 2

private theorem finrank_cuspForm_Gamma1_geometric (hN : 2 < N) (hk : 2 ≤ k) :
    (Module.finrank ℂ (CuspForm (Gamma1 N) k) : ℚ) =
      (k - 1) * ((genus ((Gamma1 N).map sl2zToPSL2R).CompactifiedQuotient : ℚ) - 1) +
        (k / 3 : ℤ) * (if N = 3 then (1 : ℚ) else 0) +
        (k - 1) / 2 * Nat.card ((Gamma1 N).map sl2zToPSL2R).CuspOrbit -
        (if N = 4 ∧ ¬Even k then 1 else
          (Nat.card ((Gamma1 N).map sl2zToPSL2R).CuspOrbit : ℚ) / 2) +
        (if k = 2 then 1 else 0) := by
  by_cases h2 : k = 2
  · subst k
    rw [Subgroup.finrank_cuspForm_map_mapGL_two]
    norm_num
    ring
  rw [ite_eq_right h2, add_zero]
  rcases Int.even_or_odd k with he | ho
  · have hdiv : k = 2 * (k / 2) := by rw [Int.even_iff] at he; omega
    have h := congrArg (Int.cast : ℤ → ℚ)
      ((Gamma1 N).finrank_cuspForm_map_mapGL he (by omega))
    rw [card_orderTwoElliptic_Gamma1, card_orderThreeElliptic_Gamma1,
      ite_eq_right (by omega : ¬(N = 1 ∨ N = 2))] at h
    rw [ite_eq_right (by simp [he] : ¬(N = 4 ∧ ¬Even k))]
    simp only [show N ≠ 1 by omega, false_or] at h
    have hd := congrArg (Int.cast : ℤ → ℚ) hdiv
    push_cast at h hd ⊢
    linear_combination h - (Nat.card ((Gamma1 N).map sl2zToPSL2R).CuspOrbit : ℚ) / 2 * hd
  · simpa only [Int.not_even_iff_odd.mpr ho, not_false_eq_true, and_true] using
      finrank_cuspForm_Gamma1_odd hN ho (by omega)

/-- The dimension of the full cusp space of level `Γ₁(N)` in any weight at least two,
including the elliptic and irregular cusp corrections at small levels. -/
theorem finrank_cuspForm_eq_gamma1CuspDim (N : ℕ) [NeZero N] (hk : 2 ≤ k) :
    (Module.finrank ℂ (CuspForm (Gamma1 N) k) : ℚ) = gamma1CuspDim k N := by
  rw [gamma1CuspDim_def]
  split
  · rename_i hN
    have hu : ∀ u : (ZMod N)ˣ, u = 1 := by
      have := NeZero.pos N
      interval_cases N <;> decide
    have heq : Gamma1 N = Gamma0 N := le_antisymm (Gamma1_le_Gamma0 N) fun g hg ↦
      (mem_Gamma1_iff_toHomUnits_eq_one ⟨g, hg⟩).mpr (hu _)
    rw [heq, finrank_cuspForm_eq_gamma0CuspDim]
  · rename_i hN
    have hn : 2 < N := by omega
    rw [finrank_cuspForm_Gamma1_geometric hn hk,
      Subgroup.genus_compactifiedQuotient_map_sl2zToPSL2R_eq,
      card_orderTwoElliptic_Gamma1, card_orderThreeElliptic_Gamma1]
    have hi := index_eq_two_mul_index_withCenter_of_neg_one_notMem (neg_one_notMem_Gamma1 hn)
    have hi' := congrArg (Nat.cast : ℕ → ℚ) hi
    rw [Gamma1_index, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient] at hi'
    push_cast at hi'
    rw [Gamma0_index_eq_mul_prod_one_add_inv] at hi'
    rw [hi', ite_eq_right (by omega : ¬(N = 1 ∨ N = 2))]
    simp only [show N ≠ 1 by omega, false_or, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    by_cases h4 : N = 4
    · subst N
      rw [card_cuspOrbit_Gamma1_four]
      by_cases he : Even k <;> norm_num [he] <;> ring
    · have hc := congrArg (Nat.cast : ℕ → ℚ) (card_cuspOrbit_Gamma1 N hn h4)
      rw [← hc, Nat.cast_mul, Nat.cast_ofNat]
      simp only [h4, false_and, ↓reduceIte]
      split_ifs <;> ring

end CongruenceSubgroup
