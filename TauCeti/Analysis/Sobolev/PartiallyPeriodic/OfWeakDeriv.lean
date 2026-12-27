/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.PartiallyPeriodic.Operators
import TauCeti.Algebra.BigOperators.MultiIndexChoose
import TauCeti.MeasureTheory.Group.FundamentalDomain.Discrete

/-!
# Partially periodic Sobolev functions, one derivative at a time

A function in `H⁰_Λ` whose weak partial derivatives lie in `Hᵏ_Λ` lies in `Hᵏ⁺¹_Λ`, and the squared
norm of an element of `Hᵏ⁺¹_Λ` is at most the squared norm of the function in `H⁰_Λ` plus the
squared norms of its partial derivatives in `Hᵏ_Λ`. So a statement about all orders can be proved by
induction, with the partial derivatives `weakDeriv i`, and without multi-indices.

## Main results

* `TauCeti.PartiallyPeriodicSobolev.exists_inclusion_eq_and_weakDeriv_eq`: a function in `H⁰_Λ`
  with weak partial derivatives in `Hᵏ_Λ` is in `Hᵏ⁺¹_Λ`.
* `TauCeti.PartiallyPeriodicSobolev.norm_sq_le_norm_inclusion_sq_add_sum_norm_weakDeriv_sq`: the
  recursive bound of the norm.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace TauCeti.PartiallyPeriodicSobolev

variable {n k : ℕ} {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))} [DiscreteTopology Λ]

/-- **A function in `H⁰_Λ` whose weak partial derivatives lie in `Hᵏ_Λ` lies in `Hᵏ⁺¹_Λ`.** -/
theorem exists_inclusion_eq_and_weakDeriv_eq (x : sobolevSpace Λ 0) (d : Fin n → sobolevSpace Λ k)
    (hd : ∀ i, HasWeakLineDerivOn volume ⊤ (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ)
      (d i : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) (EuclideanSpace.single i 1)) :
    ∃ y : sobolevSpace Λ (k + 1), inclusion (Nat.zero_le _) y = x ∧ ∀ i, weakDeriv i y = d i := by
  obtain ⟨F, hF⟩ := (Λ.hasAddFundamentalDomain_add_left volume).ExistsIsAddFundamentalDomain
  choose h hh using fun i ↦ exists_isWeakDerivFamily (d i)
  obtain ⟨g, hg, hgh⟩ := IsWeakDerivFamily.exists_succ hd hh
  have hx := (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ).aestronglyMeasurable
  have hmem : (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) ∈ sobolevSpace Λ (k + 1) := by
    refine (mem_sobolevSpace_iff_ae hF).2 ⟨fun _ ha ↦ ae_periodic x ha, ?_⟩
    rw [hg.sobolevNormSq_eq, hg.derivativeFamilyNormSq_lt_top_iff hx]
    intro α hα
    rcases eq_or_ne α 0 with rfl | h0
    · obtain ⟨g', hg'⟩ := exists_isWeakDerivFamily x
      rw [hg.zero_eq, ← hg'.zero_eq]
      exact memLp_of_isWeakDerivFamily hF x hg' (by simp)
    · obtain ⟨β, i, rfl, hβ⟩ := exists_eq_add_single h0
      exact (memLp_of_isWeakDerivFamily hF (d i) (hh i) (by omega)).ae_eq
        (ae_restrict_of_ae (hgh i β (by omega)).symm)
  refine ⟨⟨x, hmem⟩, Subtype.ext (coe_inclusion _ _), fun i ↦ sobolevSpace.ext ?_⟩
  exact weakDeriv_ae_eq i (x := ⟨x, hmem⟩) (hd i)

/-- The multi-indices of order `m + 1` arise from those of order `m` by raising one index. -/
private theorem sum_antidiagonalTuple_succ_le (m : ℕ) (f : (Fin n → ℕ) → ℝ≥0∞) :
    ∑ α ∈ Finset.Nat.antidiagonalTuple n (m + 1), f α ≤
      ∑ i, ∑ β ∈ Finset.Nat.antidiagonalTuple n m, f (β + Pi.single i 1) := by
  classical
  rw [← Finset.sum_product']
  set s := (Finset.univ : Finset (Fin n)) ×ˢ Finset.Nat.antidiagonalTuple n m
  have hsub : Finset.Nat.antidiagonalTuple n (m + 1) ⊆
      s.image fun p ↦ p.2 + Pi.single p.1 1 := fun α hα ↦ by
    rw [Finset.Nat.mem_antidiagonalTuple] at hα
    have h0 : α ≠ 0 := by rintro rfl; simp at hα
    obtain ⟨β, i, rfl, hβ⟩ := exists_eq_add_single h0
    have hβ' : β ∈ Finset.Nat.antidiagonalTuple n m :=
      Finset.Nat.mem_antidiagonalTuple.2 (by omega)
    exact Finset.mem_image.2 ⟨(i, β), Finset.mem_product.2 ⟨Finset.mem_univ i, hβ'⟩, rfl⟩
  refine (Finset.sum_le_sum_of_subset hsub).trans ?_
  exact Finset.sum_image_le_of_nonneg fun _ _ ↦ bot_le

/-- **The norm of `Hᵏ⁺¹_Λ`, one derivative at a time**: the squared norm is at most the squared norm
in `H⁰_Λ` plus the squared norms in `Hᵏ_Λ` of the partial derivatives. The two sides differ, because
the right side counts a mixed derivative several times. -/
theorem norm_sq_le_norm_inclusion_sq_add_sum_norm_weakDeriv_sq (x : sobolevSpace Λ (k + 1)) :
    ‖x‖ ^ 2 ≤ ‖inclusion (Nat.zero_le _) x‖ ^ 2 + ∑ i, ‖weakDeriv i x‖ ^ 2 := by
  obtain ⟨F, hF⟩ := (Λ.hasAddFundamentalDomain_add_left volume).ExistsIsAddFundamentalDomain
  obtain ⟨g, hg⟩ := exists_isWeakDerivFamily x
  have h : ‖x‖ₑ ^ 2 ≤ ‖inclusion (Nat.zero_le _) x‖ₑ ^ 2 + ∑ i, ‖weakDeriv i x‖ₑ ^ 2 := by
    have hd (i : Fin n) : ‖weakDeriv i x‖ₑ ^ 2 = derivativeFamilyNormSq F k fun α ↦
        g (α + Pi.single i 1) := by
      rw [eNorm_sq_eq_sobolevNormSq hF,
        sobolevNormSq_congr_ae (weakDeriv_ae_eq i (hg.hasWeakLineDerivOn_single i)),
        (hg.shift i).sobolevNormSq_eq]
    simp only [hd, derivativeFamilyNormSq_def]
    rw [eNorm_sq_eq_sobolevNormSq hF, eNorm_sq_eq_sobolevNormSq hF, coe_inclusion,
      sobolevNormSq_zero, hg.sobolevNormSq_eq, derivativeFamilyNormSq_def,
      Finset.sum_range_succ', Finset.Nat.antidiagonalTuple_zero_right, Finset.sum_singleton,
      hg.zero_eq, add_comm, Finset.sum_comm]
    gcongr
    exact sum_antidiagonalTuple_succ_le _ fun α ↦ ∫⁻ z in F, ‖g α z‖ₑ ^ 2
  have hsum : ∑ i, ‖weakDeriv i x‖ₑ ^ 2 ≠ ⊤ := ENNReal.sum_ne_top.2 fun _ _ ↦ by finiteness
  have h' := ENNReal.toReal_mono (by finiteness) h
  rw [ENNReal.toReal_add (by finiteness) hsum,
    ENNReal.toReal_sum fun _ _ ↦ by finiteness] at h'
  simpa only [ENNReal.toReal_pow, toReal_eNorm] using h'

end TauCeti.PartiallyPeriodicSobolev
