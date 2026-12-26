/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Basic
import TauCeti.Analysis.InnerProductSpace.Spectrum

/-!
# Compact symmetric operators as diagonal sequences

A compact symmetric operator on a Hilbert space has an orthonormal basis of eigenvectors
(`ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector`). On a separable space this basis
is countable. This file pads it by zeros to a sequence, which gives one index type, `ℕ`, for finite-
and infinite-dimensional spaces. Parseval's identity remains true for the padded sequence.

## Main results

* `ContinuousLinearMap.exists_seq_apply_eq_smul_and_hasSum_inner_mul_inner`: the sequence of
  eigenvectors and eigenvalues of a compact symmetric operator.
-/

public section

open Module.End
open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  {T : E →L[𝕜] E}

/-- **A compact symmetric operator on a separable Hilbert space is diagonal in a sequence.** There
are pairwise orthogonal vectors `eₙ`, each of norm `1` or equal to `0`, and real numbers `tₙ` with
`T eₙ = tₙ eₙ`, such that Parseval's identity `⟪x, y⟫ = ∑ₙ ⟪x, eₙ⟫ ⟪eₙ, y⟫` holds. The numbers `tₙ`
at the zero vectors are `0`. -/
theorem exists_seq_apply_eq_smul_and_hasSum_inner_mul_inner [TopologicalSpace.SeparableSpace E]
    (hT : IsCompactOperator T) (hT' : (T : E →ₗ[𝕜] E).IsSymmetric) :
    ∃ (e : ℕ → E) (t : ℕ → ℝ), (∀ n, T (e n) = (t n : 𝕜) • e n) ∧
      (Pairwise fun m n ↦ ⟪e m, e n⟫_𝕜 = 0) ∧ (∀ n, ‖e n‖ = 1 ∨ e n = 0 ∧ t n = 0) ∧
        ∀ x y, HasSum (fun n ↦ ⟪x, e n⟫_𝕜 * ⟪e n, y⟫_𝕜) ⟪x, y⟫_𝕜 := by
  obtain ⟨s, c, nu, hcs, hc⟩ := exists_hilbertBasis_forall_hasEigenvector hT hT'
  have hc (i : s) : T (c i) = (RCLike.re (nu i) : 𝕜) • c i := by
    rw [RCLike.conj_eq_iff_re.1
      (hT'.conj_eigenvalue_eq_self (hasEigenvalue_of_hasEigenvector (hc i))), hcs]
    exact mem_eigenspace_iff.1 (hc i).1
  have : Countable s := c.orthonormal.countable_of_separableSpace
  obtain ⟨f, hf⟩ := exists_injective_nat s
  -- Extend the basis and the eigenvalues by zero along an injection of the index set into `ℕ`.
  let e : ℕ → E := Function.extend f c 0
  let t : ℕ → ℝ := Function.extend f (fun i ↦ RCLike.re (nu i)) 0
  have he (i : s) : e (f i) = c i := hf.extend_apply _ _ i
  have ht (i : s) : t (f i) = RCLike.re (nu i) := hf.extend_apply _ _ i
  have he0 {n : ℕ} (hn : n ∉ Set.range f) : e n = 0 := Function.extend_apply' _ _ _ hn
  have ht0 {n : ℕ} (hn : n ∉ Set.range f) : t n = 0 := Function.extend_apply' _ _ _ hn
  refine ⟨e, t, fun n ↦ ?_, fun m n hmn ↦ ?_, fun n ↦ ?_, fun x y ↦ ?_⟩
  · by_cases hn : n ∈ Set.range f
    · obtain ⟨i, rfl⟩ := hn
      rw [he, ht, hc]
    · rw [he0 hn, map_zero, smul_zero]
  · beta_reduce
    by_cases hm : m ∈ Set.range f
    · by_cases hn : n ∈ Set.range f
      · obtain ⟨i, rfl⟩ := hm
        obtain ⟨j, rfl⟩ := hn
        rw [he, he, c.orthonormal.2 (ne_of_apply_ne f hmn)]
      · rw [he0 hn, inner_zero_right]
    · rw [he0 hm, inner_zero_left]
  · by_cases hn : n ∈ Set.range f
    · obtain ⟨i, rfl⟩ := hn
      exact .inl (by rw [he, c.orthonormal.1 i])
    · exact .inr ⟨he0 hn, ht0 hn⟩
  · refine (hf.hasSum_iff fun n hn ↦ by rw [he0 hn]; simp).1 ?_
    simpa only [Function.comp_def, he] using c.hasSum_inner_mul_inner x y

end ContinuousLinearMap
