/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Multiresolution.Basic
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Expansion
import TauCeti.Analysis.InnerProductSpace.Parseval

/-!
# The refinement mask of a scaling function

The scaling function `φ` of an orthonormal multiresolution analysis lies in `V 0 ⊆ V 1`, so it has
an expansion `φ = ∑ₙ hₙ φ(2 · - n)` in the orthonormal basis `φ_{1,n} = √2 φ(2 · - n)` of `V 1`. The
sequence `h` is the *refinement mask*. In terms of atoms the equation reads
`φ = ∑ₙ (hₙ / √2) φ_{1,n}`, and with this normalization the Haar mask is `h₀ = h₁ = 1`.

Orthonormality of the integer translates of `φ` becomes `∑ₙ hₙ hₙ₊₂ₖ = 2 δ_{k,0}`. The mask is
determined by `φ`, and it is finite when `φ` has compact support. These three facts use only the
refinement equation and the orthonormality of the translates, not the spaces `V j`.

## Main results

* `TauCeti.exists_refinementMask`: existence and the orthogonality relations.
* `TauCeti.exists_finite_refinementMask`: the finite mask of a compactly supported scaling
  function.
* `TauCeti.mask_eq_inner`: `hₙ = √2 ⟪φ_{1,n}, φ⟫`.

## References

* A. Cohen, *Numerical Analysis of Wavelet Methods*, Studies in Mathematics and its Applications
  32, North-Holland, 2003, (2.6.5)–(2.6.7) and Lemma 2.6.1.
* R. A. DeVore, *Nonlinear approximation*, Acta Numerica 7 (1998), 51–150, §7.
-/

public section

open MeasureTheory Set
open scoped InnerProductSpace

namespace TauCeti

/-- A function `f` vanishing outside `[-R, R]` is orthogonal to `f(2 · - n)` when `|n| > 3R`: the
supports are disjoint. -/
theorem inner_waveletAtom_one_eq_zero {f : L2R} {R : ℝ}
    (hR : ∀ᵐ y : ℝ, R < |y| → f y = 0) {n : ℤ} (hn : 3 * R < |(n : ℝ)|) :
    ⟪waveletAtom 1 n f, f⟫_ℝ = 0 := by
  rw [L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  -- Replace `f` by its cutoff, so that its values at `2 y - n` can be read off pointwise.
  have hR' := coeFn_waveletAtom_of_ae_eq 1 n (f := f) (g := {y | |y| ≤ R}.indicator f) <| by
    filter_upwards [hR] with y hy
    by_cases h : |y| ≤ R
    · simp [h]
    · simp [h, hy (not_le.1 h)]
  filter_upwards [hR, hR'] with y hy hy'
  rw [hy']
  by_cases h : R < |y|
  · simp [hy h]
  · have : ¬ |2 * y - n| ≤ R := fun h' ↦ by
      have := abs_sub_abs_le_abs_sub (n : ℝ) (2 * y)
      rw [abs_sub_comm, abs_mul, abs_two] at this
      linarith
    simp [this]

variable {V : ℤ → Submodule ℝ L2R} {φ : L2R}

section Orthonormal

variable (ho : Orthonormal ℝ fun k : ℤ ↦ waveletAtom 0 k φ)
include ho

/-- **Orthogonality relations of the refinement mask.** If the integer translates of `φ` are
orthonormal, then a mask `h` of `φ`, `φ = ∑ₙ hₙ φ(2 · - n)`, satisfies `∑ₙ hₙ hₙ₊₂ₖ = 2 δ_{k,0}`. -/
theorem hasSum_mask_mul_mask {h : ℤ → ℝ}
    (hφ : HasSum (fun n : ℤ ↦ (h n / √2) • waveletAtom 1 n φ) φ) (k : ℤ) :
    HasSum (fun n : ℤ ↦ h n * h (n + 2 * k)) (if k = 0 then 2 else 0) := by
  have h2 : HasSum (fun n : ℤ ↦ (h (n + 2 * k) / √2) • waveletAtom 1 n φ)
      (waveletAtom 0 (-k) φ) :=
    ((Equiv.addRight (2 * k)).hasSum_iff.2 (hasSum_smul_waveletAtom hφ 0 (-k))).congr_fun
      fun n ↦ by simp
  have h3 := ((orthonormal_waveletAtom ho 1).hasSum_conj_mul_of_hasSum hφ h2).mul_left 2
  have h4 := orthonormal_iff_ite.1 ho 0 (-k)
  simp only [waveletAtom_zero_zero, zero_eq_neg] at h4
  rw [h4] at h3
  convert h3.congr_fun fun n ↦ ?_ using 1
  · split_ifs <;> simp
  · rw [conj_trivial, div_mul_div_comm, Real.mul_self_sqrt two_pos.le]
    ring

/-- The refinement mask of a function `φ` with orthonormal integer translates is determined by `φ`:
`hₙ = √2 ⟪φ_{1,n}, φ⟫`. -/
theorem mask_eq_inner {h : ℤ → ℝ}
    (hφ : HasSum (fun n : ℤ ↦ (h n / √2) • waveletAtom 1 n φ) φ) (n : ℤ) :
    h n = √2 * ⟪waveletAtom 1 n φ, φ⟫_ℝ := by
  rw [(orthonormal_waveletAtom ho 1).inner_eq_of_hasSum hφ n]
  field_simp

/-- A compactly supported function with orthonormal integer translates has only finite refinement
masks. -/
theorem finite_setOf_mask_ne_zero {h : ℤ → ℝ}
    (hφ : HasSum (fun n : ℤ ↦ (h n / √2) • waveletAtom 1 n φ) φ) {R : ℝ}
    (hR : ∀ᵐ y : ℝ, R < |y| → φ y = 0) : {n | h n ≠ 0}.Finite := by
  refine (Set.finite_Icc (-⌈3 * R⌉) ⌈3 * R⌉).subset fun n hn ↦ ?_
  rw [mem_Icc, ← abs_le]
  by_contra! hlt
  refine hn ?_
  rw [mask_eq_inner ho hφ, inner_waveletAtom_one_eq_zero hR, mul_zero]
  exact (Int.le_ceil _).trans_lt (by exact_mod_cast hlt)

end Orthonormal

/-- **Refinement mask.** The scaling function of an orthonormal multiresolution analysis satisfies
a refinement equation `φ = ∑ₙ hₙ φ(2 · - n)` in `L²(ℝ)`, with `∑ₙ hₙ hₙ₊₂ₖ = 2 δ_{k,0}`. -/
theorem exists_refinementMask (hV : IsOrthonormalMRA V φ) :
    ∃ h : ℤ → ℝ, HasSum (fun n : ℤ ↦ (h n / √2) • waveletAtom 1 n φ) φ ∧
      ∀ k : ℤ, HasSum (fun n : ℤ ↦ h n * h (n + 2 * k)) (if k = 0 then 2 else 0) := by
  have hφ : φ ∈ V 1 := by simpa using hV.le_succ 0 (by simpa using hV.waveletAtom_mem 0 0)
  rw [← hV.topologicalClosure_span_waveletAtom 1,
    ← (orthonormal_waveletAtom hV.orthonormal 1).hasSum_inner_smul_iff_mem_topologicalClosure] at hφ
  have h : HasSum (fun n : ℤ ↦ (√2 * ⟪waveletAtom 1 n φ, φ⟫_ℝ / √2) • waveletAtom 1 n φ) φ := by
    simpa using hφ
  exact ⟨_, h, hasSum_mask_mul_mask hV.orthonormal h⟩

/-- **Finite refinement mask.** The refinement equation of a compactly supported scaling function
is a finite sum. -/
theorem exists_finite_refinementMask (hV : IsOrthonormalMRA V φ) {R : ℝ}
    (hR : ∀ᵐ y : ℝ, R < |y| → φ y = 0) :
    ∃ h : ℤ → ℝ, {n | h n ≠ 0}.Finite ∧
      HasSum (fun n : ℤ ↦ (h n / √2) • waveletAtom 1 n φ) φ ∧
      ∀ k : ℤ, HasSum (fun n : ℤ ↦ h n * h (n + 2 * k)) (if k = 0 then 2 else 0) := by
  obtain ⟨h, hφ, hh⟩ := exists_refinementMask hV
  exact ⟨h, finite_setOf_mask_ne_zero hV.orthonormal hφ hR, hφ, hh⟩

end TauCeti
