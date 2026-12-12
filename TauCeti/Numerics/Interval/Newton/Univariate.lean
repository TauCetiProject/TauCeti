/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Interval.Basic

import TauCeti.Analysis.Calculus.Deriv.MeanValue

/-!
# Univariate interval Newton test

For a real function `f` continuous on a nonempty compact interval `X = [a, b]` that has at every
point of `(a, b)` a derivative lying in a nonempty compact interval `D` avoiding `0`, and a base
point `x ∈ X`, the univariate interval Newton image `{x - f x / d | d ∈ D}` satisfies:
* every zero of `f` in `X` belongs to `{x - f x / d | d ∈ D}`;
* if `{x - f x / d | d ∈ D} ⊆ X`, then `f` has a unique zero in `X`;
* if `{x - f x / d | d ∈ D}` is disjoint from `X`, then `f` has no zero in `X`.

Only continuity on `X` and interior differentiability on `(a, b)` are required, so degenerate point
intervals `X = [a, a]` are covered as well.

## Main results

* `NonemptyInterval.intervalNewton_univariate`: zero enclosure, existence and uniqueness under
  inclusion in `X`, and zero exclusion under disjointness from `X`.

## References

* Prior formalization: [lean-NASC](https://github.com/bjbraams/lean-NASC) by B. J. Braams,
  commit `e3d2bb7`, `NASC/VerifiedComputation/Enclosures.lean`,
  `NASC.zeros_subset_intervalNewton_and_existsUnique` (the first two conclusions, with derivatives
  within `X` (`HasDerivWithinAt`) in `D` at every point of `X`). The proof here is adapted from it:
  secant slopes in `D`, then the intermediate value theorem at the endpoints.

* S. M. Rump, *Verification methods: rigorous results using floating-point arithmetic*,
  Acta Numerica 19 (2010), 287–449, Theorem 6.2, pp. 316–317.
-/

public section

namespace NonemptyInterval

/-- **Univariate interval Newton test.** Let `f : ℝ → ℝ` be continuous on a nonempty closed
interval `X`, with a derivative in `D` at every point of the open interval `(X.fst, X.snd)`,
`0 ∉ D`, and `x ∈ X`. With `N = (fun d ↦ x - f x / d) '' D`: every zero of `f` in `X` lies in
`N`; if `N ⊆ X`, then `f` has a unique zero in `X`; and if `Disjoint N X`, then `f` has no zero in
`X`. -/
theorem intervalNewton_univariate {f : ℝ → ℝ} (X D : NonemptyInterval ℝ) {x : ℝ} (hx : x ∈ X)
    (hD : (0 : ℝ) ∉ D) (hf : ContinuousOn f X)
    (hderiv : ∀ y ∈ Set.Ioo X.fst X.snd, ∃ d ∈ D, HasDerivAt f d y) :
    {y ∈ (X : Set ℝ) | f y = 0} ⊆ (fun d ↦ x - f x / d) '' (D : Set ℝ) ∧
      ((fun d ↦ x - f x / d) '' (D : Set ℝ) ⊆ X → ∃! y, y ∈ X ∧ f y = 0) ∧
      (Disjoint ((fun d ↦ x - f x / d) '' (D : Set ℝ)) X → ∀ y ∈ X, f y ≠ 0) := by
  rw [NonemptyInterval.coe_def] at hf
  have hmem (I : NonemptyInterval ℝ) {y : ℝ} : y ∈ I ↔ y ∈ Set.Icc I.fst I.snd :=
    NonemptyInterval.mem_def.trans Set.mem_Icc.symm
  have hsec {u v : ℝ} (hu : u ∈ X) (hv : v ∈ X) : ∃ d ∈ D, f v - f u = d * (v - u) := by
    obtain ⟨d, hd, h⟩ := TauCeti.exists_mem_sub_eq_mul_sub_of_hasDerivAt
      (Set.nonempty_Icc.2 D.fst_le_snd) hf
      (fun y hy ↦ (hderiv y hy).imp fun _ hd ↦ ⟨(hmem D).mp hd.1, hd.2⟩)
      ((hmem X).mp hu) ((hmem X).mp hv)
    exact ⟨d, (hmem D).mpr hd, h⟩
  have hzero : {y ∈ (X : Set ℝ) | f y = 0} ⊆ (fun d ↦ x - f x / d) '' (D : Set ℝ) := by
    rintro y ⟨hyX, hy0⟩
    obtain ⟨d, hdD, h⟩ := hsec hx (SetLike.mem_coe.mp hyX)
    refine ⟨d, SetLike.mem_coe.mpr hdD, ?_⟩
    have hfx : f x = d * (x - y) := by linarith
    simp only [hfx, mul_div_cancel_left₀ _ (ne_of_mem_of_not_mem hdD hD), sub_sub_cancel]
  refine ⟨hzero, fun hN ↦ ?_, fun hdisj y hyX hy0 ↦ Set.disjoint_left.mp hdisj
    (hzero ⟨SetLike.mem_coe.mpr hyX, hy0⟩) (SetLike.mem_coe.mpr hyX)⟩
  rw [NonemptyInterval.coe_def X] at hN
  obtain ⟨d₁, hd₁D, h₁⟩ := hsec hx ((hmem X).mpr (Set.left_mem_Icc.mpr X.fst_le_snd))
  obtain ⟨d₂, hd₂D, h₂⟩ := hsec hx ((hmem X).mpr (Set.right_mem_Icc.mpr X.fst_le_snd))
  have hN₁ : f x / d₁ ≤ x - X.fst := by
    linarith [(Set.mem_Icc.mp (hN ⟨d₁, SetLike.mem_coe.mpr hd₁D, rfl⟩)).1]
  have hN₂ : -f x / d₂ ≤ X.snd - x := by
    rw [neg_div]; linarith [(Set.mem_Icc.mp (hN ⟨d₂, SetLike.mem_coe.mpr hd₂D, rfl⟩)).2]
  have hd₁ := NonemptyInterval.mem_def.mp hd₁D
  have hd₂ := NonemptyInterval.mem_def.mp hd₂D
  obtain ⟨y₀, hy₀, hy₀0⟩ : (0 : ℝ) ∈ f '' Set.Icc X.fst X.snd := by
    rcases not_and_or.mp (mt NonemptyInterval.mem_def.mpr hD) with hpos | hneg
    · have hd₁ : 0 < d₁ := (not_le.mp hpos).trans_le hd₁.1
      have hd₂ : 0 < d₂ := (not_le.mp hpos).trans_le hd₂.1
      exact intermediate_value_Icc X.fst_le_snd hf
        ⟨by linarith [(div_le_iff₀ hd₁).mp hN₁], by linarith [(div_le_iff₀ hd₂).mp hN₂]⟩
    · have hd₁ : d₁ < 0 := hd₁.2.trans_lt (not_le.mp hneg)
      have hd₂ : d₂ < 0 := hd₂.2.trans_lt (not_le.mp hneg)
      exact intermediate_value_Icc' X.fst_le_snd hf
        ⟨by linarith [(div_le_iff_of_neg hd₂).mp hN₂],
          by linarith [(div_le_iff_of_neg hd₁).mp hN₁]⟩
  refine ⟨y₀, ⟨(hmem X).mpr hy₀, hy₀0⟩, fun y ⟨hyX, hy0⟩ ↦ ?_⟩
  obtain ⟨d, hdD, h⟩ := hsec ((hmem X).mpr hy₀) hyX
  exact sub_eq_zero.mp ((mul_eq_zero.mp (by linarith : d * (y - y₀) = 0)).resolve_left
    (ne_of_mem_of_not_mem hdD hD))

end NonemptyInterval
