/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.BooleanCube.Plancherel

/-!
# Sign-valued functions of degree at most one on the Boolean cube

A real function `f` on the cube `ι → ZMod 2` has *degree at most one* when its Walsh coefficients
vanish at every set of at least two coordinates, so that `f` is a constant plus a combination of
the coordinate functions `walsh {i}`. This file shows that a sign-valued function (`f x = ±1`)
of degree at most one is a constant sign or a coordinate function up to sign: it is `walsh S` or
`-walsh S` for a set `S` with at most one element. Statements about sign-valued functions
whose Walsh weight lies on the sets of size at most one, such as the equality case of the bound
on the noise stability of functions of mean zero, reduce to this classification.

## Main results

* `TauCeti.walshCoeff_sum_mul_walsh_singleton_add_eq_zero`: a constant plus a combination of the
  coordinate functions has degree at most one.
* `TauCeti.forall_walshCoeff_eq_zero_iff_exists_eq_walsh`: a sign-valued function has degree at
  most one if and only if it is `walsh S` or `-walsh S` for a set `S` with `#S ≤ 1`.

## References

* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014
  (arXiv:2105.10386), Exercise 1.19 and the remark after the Poincaré Inequality in Section 2.3.
-/

public section

open Finset

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A constant plus a combination of the coordinate functions `walsh {i}` has degree at most one:
its Walsh coefficients vanish at every set with at least two elements. -/
theorem walshCoeff_sum_mul_walsh_singleton_add_eq_zero (a : ι → ℝ) (c : ℝ) {S : Finset ι}
    (hS : 1 < #S) : walshCoeff (fun x ↦ ∑ i, a i * walsh {i} x + c) S = 0 := by
  have hf : (fun x ↦ ∑ i, a i * walsh {i} x + c) = (∑ i, a i • walsh {i}) + fun _ ↦ c := by
    ext x
    simp
  have hS₀ : S ≠ ∅ := by
    rintro rfl
    simp at hS
  have hS₁ (i : ι) : S ≠ {i} := by
    rintro rfl
    simp at hS
  simp [hf, walshCoeff_sum, hS₀, hS₁]

/-- For a sign-valued function of degree at most one, the Walsh coefficient at a singleton is
`0` or has square `1`. -/
private lemma walshCoeff_singleton_eq_zero_or_sq_eq_one {f : (ι → ZMod 2) → ℝ}
    (hf : ∀ x, f x = 1 ∨ f x = -1) (hdeg : ∀ S : Finset ι, 1 < #S → walshCoeff f S = 0)
    (i : ι) : walshCoeff f {i} = 0 ∨ walshCoeff f {i} ^ 2 = 1 := by
  -- The directional Laplacian in direction `i` is a multiple of `walsh {i}`.
  have hcoeff (S : Finset ι) (hS : S ≠ {i}) :
      walshCoeff (fun x ↦ (2 : ℝ)⁻¹ • (f x - f (x + Pi.single i 1))) S = 0 := by
    rw [walshCoeff_half_smul_sub_add_single]
    split_ifs with hi
    · refine hdeg S ?_
      by_contra! h
      exact hS (eq_singleton_iff_unique_mem.2 ⟨hi, fun j hj ↦ card_le_one.1 h j hj i hi⟩)
    · rfl
  -- Evaluating at `0` expresses the coefficient through two values of `f`.
  have h0 := congrFun (eq_walsh_smul_walshCoeff hcoeff) 0
  rw [walshCoeff_half_smul_sub_add_single] at h0
  simp only [mem_singleton, ite_true,
    walsh_zero, smul_eq_mul, one_mul, zero_add] at h0
  rw [← h0]
  rcases hf 0 with h | h <;> rcases hf (Pi.single i 1) with h' | h' <;> norm_num [h, h']

/-- **Sign-valued functions of degree at most one.** A sign-valued function on the cube has
degree at most one, that is, Walsh coefficients vanishing at every set with at least two
elements, if and only if it is `walsh S` or `-walsh S` for a set `S` with at most one element:
a constant sign, a coordinate function or the negative of one. -/
theorem forall_walshCoeff_eq_zero_iff_exists_eq_walsh {f : (ι → ZMod 2) → ℝ}
    (hf : ∀ x, f x = 1 ∨ f x = -1) :
    (∀ S : Finset ι, 1 < #S → walshCoeff f S = 0) ↔
      ∃ S : Finset ι, #S ≤ 1 ∧ (f = walsh S ∨ f = -walsh S) := by
  constructor
  · intro hdeg
    -- First find a set `T` with `#T ≤ 1` that carries all the Walsh weight of `f`.
    obtain ⟨T, hT, hzero⟩ : ∃ T : Finset ι, #T ≤ 1 ∧ ∀ S, S ≠ T → walshCoeff f S = 0 := by
      by_cases h : ∃ i, walshCoeff f {i} ≠ 0
      · obtain ⟨i, hi⟩ := h
        have hsq := (walshCoeff_singleton_eq_zero_or_sq_eq_one hf hdeg i).resolve_left hi
        refine ⟨{i}, by simp, fun S hS ↦ ?_⟩
        have hsum := sum_sq_walshCoeff_eq_one hf
        rw [← add_sum_erase _ _ (mem_univ {i}), hsq, add_eq_left] at hsum
        exact pow_eq_zero_iff two_ne_zero |>.1 <|
          (sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).1 hsum S (mem_erase.2 ⟨hS, mem_univ _⟩)
      · push Not at h
        refine ⟨∅, by simp, fun S hS ↦ ?_⟩
        rcases lt_or_ge 1 #S with hS1 | hS1
        · exact hdeg S hS1
        · obtain ⟨i, rfl⟩ :=
            card_eq_one.1 (le_antisymm hS1 (card_pos.2 (ne_empty_iff_nonempty.1 hS)))
          exact h i
    -- Then `f` is a multiple of `walsh T`, and its value at `0` is the multiplier.
    have hfT := eq_walsh_smul_walshCoeff hzero
    have h0 : f 0 = walshCoeff f T := by
      conv_lhs => rw [hfT]
      simp
    refine ⟨T, hT, ?_⟩
    rcases hf 0 with h | h
    · exact .inl (by rw [hfT, ← h0, h]; ext x; simp)
    · exact .inr (by rw [hfT, ← h0, h]; ext x; simp)
  · rintro ⟨T, hT, rfl | rfl⟩ S hS <;>
      simp only [walshCoeff_neg, walshCoeff_walsh, neg_eq_zero, ite_eq_right_iff,
        one_ne_zero, imp_false] <;>
      rintro rfl <;> omega

end TauCeti
