/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Normed.Module.Convex
import TauCeti.Analysis.Convex.HardyLittlewoodPolya
import TauCeti.Analysis.InnerProductSpace.EigenvalueInequalities.Lidskii.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Lidskii's theorem for Hermitian matrices and the trace norm

For Hermitian matrices `A` and `B` of size `n`, write `λ↓(A)` for the eigenvalues of `A` in
decreasing order (`Matrix.IsHermitian.eigenvalues₀`) and `λ↑(B)ᵢ = λ↓(B)_{n-1-i}` for those of `B`
in increasing order. Lidskii's theorem and Ky Fan's majorization, proved on main for symmetric
operators, place `λ↓(A) - λ↓(B)` in the convex hull of the permutations of `λ↓(A - B)`, and
`λ↓(A - B)` in the convex hull of the permutations of `λ↓(A) - λ↑(B)`. Since the `ℓ¹` norm is
convex and invariant under permutations, this gives the two-sided trace-norm bound

`∑ᵢ |λ↓ᵢ(A) - λ↓ᵢ(B)| ≤ ‖A - B‖₁ ≤ ∑ᵢ |λ↓ᵢ(A) - λ↑ᵢ(B)|`,

where `‖X‖₁ = Tr |X|` is written `RCLike.re (cfc (fun x : ℝ ↦ |x|) X).trace`.

## Main results

* `Matrix.IsHermitian.re_trace_cfc_abs`: the trace norm of a Hermitian matrix is the sum of the
  absolute values of its eigenvalues.
* `Matrix.IsHermitian.eigenvalues₀_sub_mem_convexHull`: Lidskii's theorem for matrices,
  `λ↓(A) - λ↓(B)` lies in the convex hull of the permutations of `λ↓(A - B)`.
* `Matrix.IsHermitian.eigenvalues₀_sub_mem_convexHull_sub_rev`: `λ↓(A - B)` lies in the convex
  hull of the permutations of `λ↓(A) - λ↑(B)`.
* `Matrix.IsHermitian.sum_abs_eigenvalues₀_sub_le_re_trace_cfc_abs_sub`,
  `Matrix.IsHermitian.re_trace_cfc_abs_sub_le_sum_abs_eigenvalues₀_sub_rev`: the two-sided
  trace-norm bound.

## References

* J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018, Lemma 5.27,
  p. 272.
* R. Bhatia, *Matrix Analysis*, Springer GTM 169 (1997), Thm III.4.1, p. 69, and Thm IV.3.4.
-/

public section

open Finset

namespace Matrix

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι 𝕜}

/-- The decreasing eigenvalues of `A - B` are those of the difference of the Euclidean operators
of `A` and `B`. -/
private theorem IsHermitian.eigenvalues₀_sub_eq (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (hA.sub hB).eigenvalues₀ = ((isSymmetric_toEuclideanLin_iff.mpr hA).sub
      (isSymmetric_toEuclideanLin_iff.mpr hB)).eigenvalues finrank_euclideanSpace := by
  rw [IsHermitian.eigenvalues₀_eq_eigenvalues]
  exact LinearMap.IsSymmetric.eigenvalues_congr (map_sub _ _ _) _ _ _

/-- **Lidskii's theorem** for Hermitian matrices: the vector `λ↓(A) - λ↓(B)` of differences of the
decreasing eigenvalues lies in the convex hull of the permutations of `λ↓(A - B)`. -/
theorem IsHermitian.eigenvalues₀_sub_mem_convexHull (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (fun i ↦ hA.eigenvalues₀ i - hB.eigenvalues₀ i) ∈ convexHull ℝ
      (Set.range fun σ : Equiv.Perm (Fin (Fintype.card ι)) ↦ (hA.sub hB).eigenvalues₀ ∘ σ) := by
  rw [hA.eigenvalues₀_sub_eq hB, hA.eigenvalues₀_eq_eigenvalues, hB.eigenvalues₀_eq_eigenvalues]
  exact LinearMap.IsSymmetric.eigenvalues_sub_mem_convexHull _ _ _

/-- **Ky Fan's majorization** for Hermitian matrices: the decreasing eigenvalues of `A - B` lie in
the convex hull of the permutations of `λ↓(A) - λ↑(B)`, where `λ↑(B)ᵢ = λ↓(B)_{n-1-i}`. -/
theorem IsHermitian.eigenvalues₀_sub_mem_convexHull_sub_rev (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    (hA.sub hB).eigenvalues₀ ∈ convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin (Fintype.card ι)) ↦
      (fun i ↦ hA.eigenvalues₀ i - hB.eigenvalues₀ i.rev) ∘ σ) := by
  rw [hA.eigenvalues₀_sub_eq hB, hA.eigenvalues₀_eq_eigenvalues, hB.eigenvalues₀_eq_eigenvalues]
  exact LinearMap.IsSymmetric.eigenvalues_sub_mem_convexHull_sub_rev _ _ _

/-- The trace norm `‖A‖₁ = Tr |A|` of a Hermitian matrix is the sum of the absolute values of its
eigenvalues. -/
theorem IsHermitian.re_trace_cfc_abs (hA : A.IsHermitian) :
    RCLike.re (cfc (fun x : ℝ ↦ |x|) A).trace = ∑ i, |hA.eigenvalues₀ i| := by
  simp only [hA.trace_cfc_eq_sum_eigenvalues₀, map_sum, RCLike.ofReal_re]

/-- **The lower trace-norm bound**: `∑ᵢ |λ↓ᵢ(A) - λ↓ᵢ(B)| ≤ ‖A - B‖₁` for Hermitian `A` and `B`,
with `‖X‖₁ = Tr |X|`. -/
theorem IsHermitian.sum_abs_eigenvalues₀_sub_le_re_trace_cfc_abs_sub (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    ∑ i, |hA.eigenvalues₀ i - hB.eigenvalues₀ i| ≤
      RCLike.re (cfc (fun x : ℝ ↦ |x|) (A - B)).trace := by
  rw [(hA.sub hB).re_trace_cfc_abs]
  simpa only [Real.norm_eq_abs] using
    (TauCeti.majorizes_of_mem_convexHull_range_comp_perm
      (hA.eigenvalues₀_sub_mem_convexHull hB)).sum_le_sum_of_convexOn convexOn_univ_norm
      fun _ ↦ Set.mem_univ _

/-- **The upper trace-norm bound**: `‖A - B‖₁ ≤ ∑ᵢ |λ↓ᵢ(A) - λ↑ᵢ(B)|` for Hermitian `A` and `B`,
with `‖X‖₁ = Tr |X|` and `λ↑(B)ᵢ = λ↓(B)_{n-1-i}`. -/
theorem IsHermitian.re_trace_cfc_abs_sub_le_sum_abs_eigenvalues₀_sub_rev (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    RCLike.re (cfc (fun x : ℝ ↦ |x|) (A - B)).trace ≤
      ∑ i, |hA.eigenvalues₀ i - hB.eigenvalues₀ i.rev| := by
  rw [(hA.sub hB).re_trace_cfc_abs]
  simpa only [Real.norm_eq_abs] using
    (TauCeti.majorizes_of_mem_convexHull_range_comp_perm
      (hA.eigenvalues₀_sub_mem_convexHull_sub_rev hB)).sum_le_sum_of_convexOn convexOn_univ_norm
      fun _ ↦ Set.mem_univ _

end Matrix
