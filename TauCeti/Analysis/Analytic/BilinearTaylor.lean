/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.DSlope

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import TauCeti.Analysis.Analytic.ExtractZeros
import TauCeti.Analysis.Calculus.DSlope.Basic

/-!
# Finite-order Taylor expansion for bilinear pairings of analytic functions

Given two one-variable analytic functions `f₁ : 𝕜 → E₁` and `f₂ : 𝕜 → E₂` at `z` and a continuous
bilinear map `Φ : E₁ →L[𝕜] E₂ →L[𝕜] E₃`, expanding both factors via iterated divided differences
(`TauCeti.sum_add_pow_sub_smul_iterate_dslope`) yields a finite-order Taylor expansion of
`w ↦ Φ (f₁ w) (f₂ w)` around `z` with an explicit `(w - z) ^ n • g w` remainder where `g` is
analytic at `z` and no completeness assumptions are required.

## Main results

* `AnalyticAt.exists_analyticAt_bilinear_add_pow_smul`: finite-order Taylor expansion for a
  continuous bilinear pairing of two analytic functions.
* `TauCeti.pow_inv_sum_range_eq_rev`: reindexing a scaled Taylor polynomial
  `(x ^ n)⁻¹ • ∑ k ∈ Finset.range n, x ^ k • C k` as a reverse-ordered principal part sum over
  `Fin n`.
-/

public section

namespace TauCeti

/-- Reindex a scaled Taylor polynomial `(x ^ n)⁻¹ • ∑ k ∈ Finset.range n, x ^ k • C k` as a
reverse-ordered sum over `Fin n` with negative powers `(x ^ (j + 1))⁻¹`. -/
theorem pow_inv_sum_range_eq_rev {𝕜 E : Type*} [GroupWithZero 𝕜] [AddCommMonoid E]
    [DistribMulAction 𝕜 E] {x : 𝕜} (hx : x ≠ 0) (n : ℕ) (C : ℕ → E) :
    (x ^ n)⁻¹ • ∑ k ∈ Finset.range n, x ^ k • C k =
      ∑ j : Fin n, (x ^ (j.val + 1))⁻¹ • C (n - 1 - j.val) := by
  rw [Finset.smul_sum]
  have hsum_range :
      ∑ k ∈ Finset.range n, (x ^ n)⁻¹ • x ^ k • C k =
        ∑ k ∈ Finset.range n, (x ^ (n - k))⁻¹ • C k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [smul_smul]
    congr 1
    have hkn : k ≤ n := (Finset.mem_range.mp hk).le
    rw [pow_sub₀ _ hx hkn, mul_inv_rev, inv_inv, ((Commute.refl x).pow_pow n k).inv_left₀.eq]
  rw [hsum_range, ← Fin.sum_univ_eq_sum_range, ← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj_lt : j.val < n := j.isLt
  have h2 : (j.rev : ℕ) = n - 1 - j.val := by rw [Fin.val_rev]; omega
  have h1 : n - (n - 1 - j.val) = j.val + 1 := by omega
  simp only [Fin.revPerm_apply, h2, h1]

end TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

private theorem bilinear_partial_sum_mul
    {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
    [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
    [NormedAddCommGroup E₃] [NormedSpace 𝕜 E₃]
    (Φ : E₁ →L[𝕜] E₂ →L[𝕜] E₃) (c₁ : ℕ → E₁) (c₂ : ℕ → E₂) (z w : 𝕜) (n : ℕ) :
    Φ (∑ i ∈ Finset.range n, (w - z) ^ i • c₁ i) (∑ j ∈ Finset.range n, (w - z) ^ j • c₂ j) =
      ∑ k ∈ Finset.range n, (w - z) ^ k •
        (∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p ↦ p.1 + p.2 = k),
          Φ (c₁ p.1) (c₂ p.2)) +
      (w - z) ^ n •
        ∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p ↦ n ≤ p.1 + p.2),
          (w - z) ^ (p.1 + p.2 - n) • Φ (c₁ p.1) (c₂ p.2) := by
  let F : ℕ × ℕ → E₃ := fun p ↦ (w - z) ^ (p.1 + p.2) • Φ (c₁ p.1) (c₂ p.2)
  have hS₁ : Φ (∑ i ∈ Finset.range n, (w - z) ^ i • c₁ i) =
      ∑ i ∈ Finset.range n, (w - z) ^ i • Φ (c₁ i) := by
    simp
  have hSS : Φ (∑ i ∈ Finset.range n, (w - z) ^ i • c₁ i)
      (∑ j ∈ Finset.range n, (w - z) ^ j • c₂ j) =
      ∑ p ∈ Finset.range n ×ˢ Finset.range n, F p := by
    rw [hS₁]
    simp only [sum_apply, smul_apply]
    simp only [map_sum, map_smul, Finset.smul_sum, smul_smul, ← pow_add]
    exact (Finset.sum_product (Finset.range n) (Finset.range n) F).symm
  have hpart : ∑ p ∈ Finset.range n ×ˢ Finset.range n, F p =
      ∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p ↦ p.1 + p.2 < n), F p +
      ∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p ↦ n ≤ p.1 + p.2), F p := by
    have := (Finset.sum_filter_add_sum_filter_not
      (Finset.range n ×ˢ Finset.range n) (fun p ↦ p.1 + p.2 < n) F).symm
    simpa only [not_lt] using this
  have hlow :
      ∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p ↦ p.1 + p.2 < n), F p =
        ∑ k ∈ Finset.range n, (w - z) ^ k •
          ∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p ↦ p.1 + p.2 = k),
            Φ (c₁ p.1) (c₂ p.2) := by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.range n ×ˢ Finset.range n).filter (fun p ↦ p.1 + p.2 < n))
      (t := Finset.range n) (g := fun p ↦ p.1 + p.2)
      (fun p hp ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hp).2) F
    rw [← hfib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [Finset.smul_sum, Finset.filter_filter]
    refine Finset.sum_congr ?_ fun p hp ↦ ?_
    · ext p
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hk ⊢
      omega
    · obtain ⟨_, hpk⟩ := Finset.mem_filter.mp hp
      simp [F, hpk]
  have hhigh :
      ∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p ↦ n ≤ p.1 + p.2), F p =
        (w - z) ^ n •
          ∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p ↦ n ≤ p.1 + p.2),
            (w - z) ^ (p.1 + p.2 - n) • Φ (c₁ p.1) (c₂ p.2) := by
    simp only [Finset.smul_sum, F]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    obtain ⟨_, hnp⟩ := Finset.mem_filter.mp hp
    rw [smul_smul, ← pow_add, Nat.add_sub_cancel' hnp]
  rw [hSS, hpart, hlow, hhigh]

/-- Finite-order Taylor expansion for a continuous bilinear pairing of two analytic functions
around `z`: the terms of degree `< n` are finite sums of constant bilinear values, and the remainder
carries a factor `(w - z) ^ n` times an analytic function at `z`. -/
theorem AnalyticAt.exists_analyticAt_bilinear_add_pow_smul
    {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
    [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
    [NormedAddCommGroup E₃] [NormedSpace 𝕜 E₃]
    (Φ : E₁ →L[𝕜] E₂ →L[𝕜] E₃) {f₁ : 𝕜 → E₁} {f₂ : 𝕜 → E₂} {z : 𝕜}
    (hf₁ : AnalyticAt 𝕜 f₁ z) (hf₂ : AnalyticAt 𝕜 f₂ z) (n : ℕ) :
    ∃ (C : ℕ → E₃) (g : 𝕜 → E₃),
      (∀ k, C k = ∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p ↦ p.1 + p.2 = k),
        Φ ((Function.swap dslope z)^[p.1] f₁ z) ((Function.swap dslope z)^[p.2] f₂ z)) ∧
      AnalyticAt 𝕜 g z ∧
      ∀ w, Φ (f₁ w) (f₂ w) = ∑ k ∈ Finset.range n, (w - z) ^ k • C k + (w - z) ^ n • g w := by
  let c₁ : ℕ → E₁ := fun i ↦ (Function.swap dslope z)^[i] f₁ z
  let c₂ : ℕ → E₂ := fun j ↦ (Function.swap dslope z)^[j] f₂ z
  let q₁ : 𝕜 → E₁ := (Function.swap dslope z)^[n] f₁
  let q₂ : 𝕜 → E₂ := (Function.swap dslope z)^[n] f₂
  let S₁ : 𝕜 → E₁ := fun w ↦ ∑ i ∈ Finset.range n, (w - z) ^ i • c₁ i
  let S₂ : 𝕜 → E₂ := fun w ↦ ∑ j ∈ Finset.range n, (w - z) ^ j • c₂ j
  let C : ℕ → E₃ := fun k ↦
    ∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p ↦ p.1 + p.2 = k), Φ (c₁ p.1) (c₂ p.2)
  let r : 𝕜 → E₃ := fun w ↦
    ∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p ↦ n ≤ p.1 + p.2),
      (w - z) ^ (p.1 + p.2 - n) • Φ (c₁ p.1) (c₂ p.2)
  let g : 𝕜 → E₃ := fun w ↦ r w + Φ (S₁ w) (q₂ w) + Φ (q₁ w) (f₂ w)
  have hS₁ : AnalyticAt 𝕜 S₁ z :=
    Finset.analyticAt_fun_sum _ fun i _ ↦
      ((analyticAt_id.sub analyticAt_const).pow i).smul analyticAt_const
  have hr : AnalyticAt 𝕜 r z :=
    Finset.analyticAt_fun_sum _ fun p _ ↦
      ((analyticAt_id.sub analyticAt_const).pow (p.1 + p.2 - n)).smul analyticAt_const
  have hg : AnalyticAt 𝕜 g z :=
    (hr.add ((Φ.analyticAt_bilinear _).comp₂ hS₁ (hf₂.iterate_dslope n))).add
      ((Φ.analyticAt_bilinear _).comp₂ (hf₁.iterate_dslope n) hf₂)
  refine ⟨C, g, fun _ ↦ rfl, hg, fun w ↦ ?_⟩
  have h₁ : f₁ w = S₁ w + (w - z) ^ n • q₁ w :=
    (TauCeti.sum_add_pow_sub_smul_iterate_dslope f₁ z w n).symm
  have h₂ : f₂ w = S₂ w + (w - z) ^ n • q₂ w :=
    (TauCeti.sum_add_pow_sub_smul_iterate_dslope f₂ z w n).symm
  have hsplit : Φ (f₁ w) (f₂ w) =
      Φ (S₁ w) (S₂ w) + (w - z) ^ n • (Φ (S₁ w) (q₂ w) + Φ (q₁ w) (f₂ w)) := by
    calc Φ (f₁ w) (f₂ w)
        = Φ (S₁ w + (w - z) ^ n • q₁ w) (f₂ w) := by rw [← h₁]
      _ = Φ (S₁ w) (f₂ w) + (w - z) ^ n • Φ (q₁ w) (f₂ w) := by
          rw [map_add, map_smul, add_apply, smul_apply]
      _ = Φ (S₁ w) (S₂ w + (w - z) ^ n • q₂ w) + (w - z) ^ n • Φ (q₁ w) (f₂ w) := by rw [← h₂]
      _ = Φ (S₁ w) (S₂ w) + (w - z) ^ n • (Φ (S₁ w) (q₂ w) + Φ (q₁ w) (f₂ w)) := by
          rw [map_add, map_smul, smul_add, add_assoc]
  rw [hsplit, bilinear_partial_sum_mul Φ c₁ c₂ z w n]
  dsimp only [g, C, r]
  simp only [smul_add]
  abel
