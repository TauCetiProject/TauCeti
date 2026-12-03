/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Order.Interval.Finset.Nat
import TauCeti.Data.Finsupp.Weight

/-!
# Lacunary weights and fixed-degree injectivity of `Finsupp.weight`

Building on `TauCeti.Data.Finsupp.Weight`, this file establishes affine invariance of fixed-degree
injectivity of `Finsupp.weight` on `{α : ι →₀ ℕ | α.degree = d}` and proves that `D`-lacunary
sequences (`D * y j < y i` for `i < j`) are strictly lexicographically monotone (hence injective)
on every slice of degree `d ≤ D`, with an application to tail sums `j ↦ ∑ h ∈ Finset.Ioo j N, f h`.

Adapted and generalized from `New.hasNoSmallRelations_of_lacunary` in
`src/Lib/GaloisRep/WeightCongruence.lean`, `New.HasNoSmallRelations.const_add_mul` in
`src/Lib/GaloisRep/Main/SplitCase.lean`, and `New.HasNoSmallRelations.injective` in
`src/Lib/GaloisRep/KillingPolynomials.lean` of [grh-lean](https://github.com/lsernau/grh-lean)
(commit `cf8d57980d503952316f62ee86a46790e7d60e8c`, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace TauCeti.Finsupp

section AffineInvariance
variable {ι : Type*}

/-- Shifting every weight by a constant `c` shifts `Finsupp.weight w α` by `α.degree • c`. -/
theorem weight_const_add {M : Type*} [AddCommMonoid M] (c : M) (w : ι → M) (α : ι →₀ ℕ) :
    Finsupp.weight (fun i ↦ c + w i) α = α.degree • c + Finsupp.weight w α := by
  simp only [Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum, smul_add,
    Finset.sum_add_distrib]
  exact congrArg (· + _)
    (map_sum (⟨⟨(· • c), zero_nsmul c⟩, fun m n ↦ add_nsmul c m n⟩ : ℕ →+ M) _ _).symm

/-- Affine scaling `i ↦ c + r • w i` acts on `Finsupp.weight` by `α.degree • c + r • weight w α`. -/
theorem weight_const_add_smul {R M : Type*} [Monoid R] [AddCommMonoid M] [DistribMulAction R M]
    (c : M) (r : R) (w : ι → M) (α : ι →₀ ℕ) :
    Finsupp.weight (fun i ↦ c + r • w i) α = α.degree • c + r • Finsupp.weight w α := by
  rw [weight_const_add, ← Finsupp.weight_smul_left r w α]; rfl

/-- Applying `x ↦ c + ε * x` with `ε` left-regular preserves fixed-degree weight injectivity. -/
theorem injOn_weight_const_add_mul_iff {R : Type*} [Semiring R] [IsCancelAdd R]
    (c : R) {ε : R} (hε : IsLeftRegular ε) (w : ι → R) (d : ℕ) :
    Set.InjOn (Finsupp.weight (fun i ↦ c + ε * w i)) {α : ι →₀ ℕ | α.degree = d} ↔
      Set.InjOn (Finsupp.weight w) {α : ι →₀ ℕ | α.degree = d} := by
  have hmul (α : ι →₀ ℕ) :
      Finsupp.weight (fun i ↦ c + ε * w i) α = α.degree • c + ε * Finsupp.weight w α := by
    simpa [smul_eq_mul] using weight_const_add_smul c ε w α
  refine ⟨fun h α hα β hβ heq ↦ h hα hβ ?_, fun h α hα β hβ heq ↦ h hα hβ ?_⟩
  · rw [Set.mem_ofPred_eq] at hα hβ; rw [hmul, hmul, hα, hβ, heq]
  · rw [Set.mem_ofPred_eq] at hα hβ; rw [hmul, hmul, hα, hβ] at heq; exact hε (add_left_cancel heq)

/-- Passing from `y : ι → ℕ` to `i ↦ -(y i : ℤ)` preserves fixed-degree weight injectivity. -/
theorem injOn_weight_neg_natCast_iff (y : ι → ℕ) (d : ℕ) :
    Set.InjOn (Finsupp.weight fun i ↦ -(y i : ℤ)) {α : ι →₀ ℕ | α.degree = d} ↔
      Set.InjOn (Finsupp.weight y) {α : ι →₀ ℕ | α.degree = d} := by
  have hcast (γ : ι →₀ ℕ) : Finsupp.weight (fun i ↦ -(y i : ℤ)) γ = -(Finsupp.weight y γ : ℤ) := by
    simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_neg_distrib]
  exact ⟨fun h α hα β hβ heq ↦ h hα hβ (by rw [hcast, hcast, heq]), fun h α hα β hβ heq ↦
    h hα hβ (Nat.cast_injective (R := ℤ) (neg_injective (by rwa [← hcast, ← hcast])))⟩

/-- `Finsupp.weight w` is injective on `{α | α.degree = 1}` iff `w` is injective. -/
theorem injOn_weight_degree_one_iff {M : Type*} [AddCommMonoid M] (w : ι → M) :
    Set.InjOn (Finsupp.weight w) {α : ι →₀ ℕ | α.degree = 1} ↔ Function.Injective w := by
  refine ⟨fun h i j hij ↦ ?_, fun h α hα β hβ heq ↦ ?_⟩
  · have hs : Finsupp.single i (1 : ℕ) = Finsupp.single j 1 :=
      h (by simp [Finsupp.degree_apply]) (by simp [Finsupp.degree_apply])
        (by simpa [Finsupp.weight_single] using hij)
    by_contra hne; simpa [Finsupp.single_eq_of_ne hne] using DFunLike.congr_fun hs i
  · have hsingle (γ : ι →₀ ℕ) (hγ : γ.degree = 1) : ∃ i, γ = Finsupp.single i 1 := by
      obtain ⟨i, hi⟩ : γ.support.Nonempty := by
        by_contra hemp; simp [Finsupp.degree_apply, Finset.not_nonempty_iff_eq_empty.mp hemp] at hγ
      have hgi : γ i = 1 := le_antisymm (hγ ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi)
        (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
      refine ⟨i, Finsupp.ext fun k ↦ ?_⟩
      by_cases hki : k = i
      · subst hki; simp [hgi]
      · simp only [Finsupp.single_eq_of_ne hki]; by_contra hkz
        have := Finset.add_le_sum (f := γ) (fun _ _ ↦ Nat.zero_le _) hi
          (Finsupp.mem_support_iff.mpr hkz) (Ne.symm hki)
        rw [← Finsupp.degree_apply] at this; omega
    obtain ⟨i, rfl⟩ := hsingle α hα; obtain ⟨j, rfl⟩ := hsingle β hβ
    simp only [Finsupp.weight_single, one_smul] at heq; rw [h heq]
end AffineInvariance

section Lacunary
variable {ι : Type*} [LinearOrder ι]

/-- If `y : ι → ℕ` is `D`-lacunary (`D * y j < y i` for `i < j`), then `Finsupp.weight y α <
Finsupp.weight y β` whenever `α, β` have equal degree `≤ D` and `α < β` lexicographically. -/
theorem weight_lt_weight_of_lacunary {y : ι → ℕ} {D : ℕ} {α β : ι →₀ ℕ}
    (hdeg : α.degree = β.degree) (hd : α.degree ≤ D)
    (h_gap : ∀ ⦃i j : ι⦄, i < j → D * y j < y i)
    {j : ι} (h_eq : ∀ i < j, α i = β i) (h_lt : α j < β j) :
    Finsupp.weight y α < Finsupp.weight y β := by
  classical
  have hlt_eq : α.filter (· < j) = β.filter (· < j) := Finsupp.ext fun i ↦ by
    by_cases hi : i < j <;> simp [hi, h_eq]
  have hdeg_split (γ : ι →₀ ℕ) :
      (γ.filter (· < j)).degree + γ j + (γ.filter (j < ·)).degree = γ.degree := by
    simpa [Finsupp.degree_eq_weight_one] using
      Finsupp.weight_filter_lt_add_smul_add_weight_filter_gt (fun _ : ι ↦ (1 : ℕ)) γ j
  have hgt_pos : 0 < (α.filter (j < ·)).degree := by
    have := hdeg_split α; have := hdeg_split β; rw [hlt_eq] at *; omega
  obtain ⟨i₀, hi₀⟩ : (α.filter (j < ·)).support.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [Finsupp.degree_apply, hemp, Finset.sum_empty] at hgt_pos; omega
  have h_gt_mul_lt : D * Finsupp.weight y (α.filter (j < ·)) < (α.filter (j < ·)).degree * y j := by
    rw [Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_lt_sum (fun i hi ↦ ?_) ⟨i₀, hi₀, ?_⟩
    · rw [Finsupp.support_filter, Finset.mem_filter] at hi; rw [smul_eq_mul, Nat.mul_left_comm]
      exact Nat.mul_le_mul_left _ (le_of_lt (h_gap hi.right))
    · have h := hi₀; rw [Finsupp.support_filter, Finset.mem_filter] at h
      rw [smul_eq_mul, Nat.mul_left_comm]
      exact Nat.mul_lt_mul_of_pos_left (h_gap h.right)
        (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi₀))
  have h_gt_lt : Finsupp.weight y (α.filter (j < ·)) < y j := Nat.lt_of_mul_lt_mul_left
    (h_gt_mul_lt.trans_le (Nat.mul_le_mul_right _ (by have := hdeg_split α; omega)))
  rw [← Finsupp.weight_filter_lt_add_smul_add_weight_filter_gt y α j,
    ← Finsupp.weight_filter_lt_add_smul_add_weight_filter_gt y β j, hlt_eq]
  have h_j_step : α j * y j + y j ≤ β j * y j :=
    (Nat.succ_mul (α j) (y j)).symm.trans_le (Nat.mul_le_mul_right _ h_lt)
  simp only [smul_eq_mul]; omega

/-- If `D * y j < y i` for `i < j`, then `Finsupp.weight y` is injective on `{α | α.degree = d}`
for every `d ≤ D`. -/
theorem injOn_weight_of_lacunary {y : ι → ℕ} {D d : ℕ} (hd : d ≤ D)
    (h_gap : ∀ ⦃i j : ι⦄, i < j → D * y j < y i) :
    Set.InjOn (Finsupp.weight y) {α : ι →₀ ℕ | α.degree = d} := by
  classical
  intro α hα β hβ heq; rw [Set.mem_ofPred_eq] at hα hβ; by_contra hne
  let diff := (α.support ∪ β.support).filter fun i ↦ α i ≠ β i
  have hmem (k : ι) (hk : α k ≠ β k) : k ∈ diff :=
    Finset.mem_filter.mpr ⟨by simp only [Finset.mem_union, Finsupp.mem_support_iff]; omega, hk⟩
  have hdiff : diff.Nonempty := by
    obtain ⟨k, hk⟩ := not_forall.mp (Finsupp.ext_iff.not.mp hne); exact ⟨k, hmem k hk⟩
  let j := diff.min' hdiff
  have hj_ne : α j ≠ β j := (Finset.mem_filter.mp (Finset.min'_mem diff hdiff)).right
  have h_eq : ∀ i < j, α i = β i := fun i hi ↦ by
    by_contra hine; exact not_lt_of_ge (Finset.min'_le diff i (hmem i hine)) hi
  rcases lt_or_gt_of_ne hj_ne with hlt | hgt
  · exact (weight_lt_weight_of_lacunary (hα.trans hβ.symm) (hα ▸ hd) h_gap h_eq hlt).ne heq
  · exact (weight_lt_weight_of_lacunary (hβ.trans hα.symm) (hβ ▸ hd) h_gap
      (fun i hi ↦ (h_eq i hi).symm) hgt).ne heq.symm

/-- Division form: if `y j < y i / D` for `i < j`, then `Finsupp.weight y` is injective on
`{α | α.degree = d}` for `d ≤ D`. -/
theorem injOn_weight_of_lt_div {y : ι → ℕ} {D d : ℕ} (hd : d ≤ D)
    (h_gap : ∀ ⦃i j : ι⦄, i < j → y j < y i / D) :
    Set.InjOn (Finsupp.weight y) {α : ι →₀ ℕ | α.degree = d} :=
  injOn_weight_of_lacunary hd fun i j hij ↦ by
    rcases Nat.eq_zero_or_pos D with rfl | hD
    · exact absurd (h_gap hij) (by simp)
    · have hle := (Nat.mul_le_mul_left D (Nat.succ_le_of_lt (h_gap hij))).trans (Nat.mul_div_le _ _)
      rw [Nat.mul_succ] at hle; omega
end Lacunary

/-- Tail-sum criterion: if `D * ∑ h ∈ Finset.Ioo j N, f h < f j` for `0 < j < N`, then the tail
sums `j ↦ ∑ h ∈ Finset.Ioo j N, f h` on `Fin N` are injective on `{α | α.degree = d}` for
`d ≤ D`. -/
theorem injOn_weight_tailSum_of_mul_sum_lt {N D d : ℕ} {f : ℕ → ℕ} (hd : d ≤ D)
    (hf : ∀ j : Fin N, 0 < (j : ℕ) → D * ∑ h ∈ Finset.Ioo (j : ℕ) N, f h < f j) :
    Set.InjOn (Finsupp.weight fun j : Fin N ↦ ∑ h ∈ Finset.Ioo (j : ℕ) N, f h)
      {α : Fin N →₀ ℕ | α.degree = d} :=
  injOn_weight_of_lacunary hd fun i j hij ↦ (hf j ((Nat.zero_le (i : ℕ)).trans_lt hij)).trans_le
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_Ioo.mpr ⟨Fin.lt_def.mp hij, j.isLt⟩))
end TauCeti.Finsupp
