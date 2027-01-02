/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Hadamard.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Hadamard's lemma for compactly supported functions

A compactly supported `C^(k + 1)` function `f` on a real normed space that vanishes at a point `x`
factors as `f y = G y (y - x)` through a compactly supported `C^k` family `G` of continuous linear
maps (`HasCompactSupport.exists_contDiff_eq_apply_sub`). This is the Hadamard factorization
`ContDiff.sub_eq_hadamardFactor_apply` multiplied by a cutoff equal to one on the support of `f`
(in infinite dimension such an `f` is zero). It is the form of Hadamard's lemma that applies to
test functions: expanding `y - x` in a basis writes a test function vanishing at `x` as a sum of
test functions multiplied by affine functions vanishing at `x`.
-/

public section

noncomputable section

open Metric
open scoped ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Hadamard's lemma for compactly supported functions.** A compactly supported `C^(k + 1)`
function `f` with `f x = 0` is `f y = G y (y - x)` for a compactly supported `C^k` family `G` of
continuous linear maps. -/
theorem HasCompactSupport.exists_contDiff_eq_apply_sub {k : ℕ∞} {f : E → F}
    (hc : HasCompactSupport f) (hf : ContDiff ℝ (k + 1 : ℕ∞) f) {x : E} (hx : f x = 0) :
    ∃ G : E → E →L[ℝ] F, ContDiff ℝ k G ∧ HasCompactSupport G ∧ ∀ y, f y = G y (y - x) := by
  -- in infinite dimension a continuous compactly supported function vanishes
  rcases hc.eq_zero_or_finiteDimensional ℝ hf.continuous with rfl | hE
  · exact ⟨0, contDiff_const, .zero, fun _ ↦ rfl⟩
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall x
  let ρ : ContDiffBump x := ⟨max R 1, max R 1 + 1, by positivity, by linarith⟩
  have hH : ∀ y, f y = hadamardFactor f x y (y - x) := fun y ↦ by
    simpa [hx] using ContDiff.sub_eq_hadamardFactor_apply f
      (hf.of_le (by exact_mod_cast le_add_self)) x y
  refine ⟨fun y ↦ ρ y • hadamardFactor f x y,
    ρ.contDiff.smul (ContDiff.contDiff_hadamardFactor_of_succ k f hf x),
    ρ.hasCompactSupport.smul_right, fun y ↦ ?_⟩
  by_cases hy : y ∈ tsupport f
  · simp [ρ.one_of_mem_closedBall (closedBall_subset_closedBall (le_max_left _ _) (hR hy)),
      ← hH]
  · simp [← hH, image_eq_zero_of_notMem_tsupport hy]

open Complex Set

/-- A smooth function with compact support in `(0, ∞)` that vanishes at `1` is divisible by
`r² - 1`. -/
theorem ContDiff.exists_eq_sq_sub_one_mul {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ioi 0) (h1 : φ 1 = 0) :
    ∃ χ : ℝ → ℂ, ContDiffOn ℝ ∞ χ (Ioi 0) ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Ioi 0 ∧
      ∀ r, 0 < r → φ r = ((r : ℂ) ^ 2 - 1) * χ r := by
  have hfac (r : ℝ) : φ r = ((r : ℂ) - 1) * hadamardFactor φ 1 r 1 := by
    have h := ContDiff.sub_eq_hadamardFactor_apply φ (hφ.of_le (by simp)) 1 r
    rw [h1, sub_zero, ← mul_one (r - 1), ← smul_eq_mul (r - 1), map_smul, real_smul] at h
    simpa using h
  have hsub : tsupport (fun r : ℝ ↦ ((r : ℂ) + 1)⁻¹ * hadamardFactor φ 1 r 1) ⊆
      insert 1 (tsupport φ) := by
    refine closure_minimal (fun r hr ↦ ?_) ((isClosed_tsupport φ).insert 1)
    rcases eq_or_ne r 1 with rfl | hr1
    · exact mem_insert _ _
    refine mem_insert_of_mem _ (subset_tsupport φ ?_)
    rw [Function.mem_support, hfac]
    exact mul_ne_zero (sub_ne_zero.2 (by exact_mod_cast hr1)) (right_ne_zero_of_mul hr)
  refine ⟨_, ?_, (hc.isCompact.insert 1).of_isClosed_subset (isClosed_tsupport _) hsub,
    hsub.trans (insert_subset (mem_Ioi.2 one_pos) hs), fun r hr ↦ ?_⟩
  · refine ContDiffOn.mul (ContDiffOn.inv (ofRealCLM.contDiff.add contDiff_const).contDiffOn
        fun r (hr : 0 < r) ↦ ?_)
      ((hφ.contDiff_hadamardFactor φ 1).clm_apply contDiff_const).contDiffOn
    exact_mod_cast (by linarith : r + 1 ≠ 0)
  · have h : (r : ℂ) + 1 ≠ 0 := by exact_mod_cast (by linarith : r + 1 ≠ 0)
    rw [hfac]
    field_simp
    ring
