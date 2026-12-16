/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Algebra.BigOperators.Finset.PartialSum
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily
import TauCeti.Analysis.InnerProductSpace.SingularValues.Projection
import TauCeti.Analysis.Matrix.Eigenvalues.Gram
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Partial diagonal sums of a positive semidefinite matrix

Let `A` be a positive semidefinite matrix and `s` a set of `k` indices. Schur's inequality bounds
the partial trace `∑_{v ∈ s} A v v` by the sum of the `k` largest eigenvalues of `A`. This file
proves a refinement that also records how `s` interacts with the remaining indices
(`Matrix.PosSemidef.sum_re_diag_add_sum_compl_le_prefixSum_eigenvalues₀`): if `(f c)` are vectors
supported on `s` that are pairwise orthogonal for the form of `A`, then

`∑_{v ∈ s} A v v + ∑_{v ∉ s} ∑_c |(A f_c) v|² / (f_c* A f_c) ≤ λ₀ + ⋯ + λₖ₋₁`.

Write `A = Bᴴ B` and let `W` be the span of the columns of `B` indexed by `s`, a space of dimension
at most `k`. By `LinearMap.sum_sq_norm_starProjection_apply_le`, the squared norms of the
projections to `W` of all the columns of `B` add up to at most the right-hand side. A column
indexed by `s` lies in `W` and contributes its squared norm `A v v`. The vectors `B f_c` are
orthogonal and lie in `W`, so Bessel's inequality bounds the contribution of every other column
below by the corresponding inner sum.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, second edition, Cambridge University Press,
  2013, Theorem 4.3.45 (Schur's inequality).
-/

public section

open Finset Module
open scoped InnerProductSpace ComplexOrder

namespace Matrix

variable {𝕜 n ι : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- A vector supported on `s` is sent by `B` into the span of the columns of `B` indexed
by `s`. -/
private theorem toEuclideanLin_toLp_mem_span_image (B : Matrix n n 𝕜) {s : Finset n} {x : n → 𝕜}
    (hx : ∀ v ∉ s, x v = 0) :
    B.toEuclideanLin (WithLp.toLp 2 x) ∈ Submodule.span 𝕜
      (s.image fun v ↦ B.toEuclideanLin (EuclideanSpace.basisFun n 𝕜 v) : Set _) := by
  rw [← (EuclideanSpace.basisFun n 𝕜).sum_repr (WithLp.toLp 2 x), map_sum]
  refine Submodule.sum_mem _ fun v _ ↦ ?_
  rw [map_smul]
  by_cases hv : v ∈ s
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_coe.mpr (mem_image_of_mem _ hv)))
  · simp [hx v hv]

/-- **A refinement of Schur's inequality for partial traces.** Let `A` be positive semidefinite
and let `(f c)` be vectors supported on `s`, pairwise orthogonal for the form of `A`. Then the sum
of the diagonal entries of `A` on `s`, plus the sum of `‖(A f_c) v‖² / (f_c* A f_c)` over all
indices `v` outside `s` and all `c`, is at most the sum of the `#s` largest eigenvalues of `A`.
Vectors with `f_c* A f_c = 0` contribute `0`. -/
theorem PosSemidef.sum_re_diag_add_sum_compl_le_prefixSum_eigenvalues₀ [Fintype ι]
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) (s : Finset n) {f : ι → n → 𝕜}
    (hf : ∀ c, ∀ v ∉ s, f c v = 0)
    (horth : Pairwise fun c d ↦ star (f c) ⬝ᵥ A *ᵥ f d = 0) :
    ∑ v ∈ s, RCLike.re (A v v) +
        ∑ v ∈ sᶜ, ∑ c, ‖(A *ᵥ f c) v‖ ^ 2 / RCLike.re (star (f c) ⬝ᵥ A *ᵥ f c) ≤
      TauCeti.prefixSum #s hA.isHermitian.eigenvalues₀ := by
  obtain ⟨B, rfl⟩ := posSemidef_iff_eq_conjTranspose_mul_self.mp hA
  let T := B.toEuclideanLin
  let e := EuclideanSpace.basisFun n 𝕜
  let W : Submodule 𝕜 (EuclideanSpace 𝕜 n) := Submodule.span 𝕜 (s.image fun v ↦ T (e v))
  let g (c : ι) : EuclideanSpace 𝕜 n := T (WithLp.toLp 2 (f c))
  have hW (v : n) (hv : v ∈ s) : T (e v) ∈ W :=
    Submodule.subset_span (mem_coe.mpr (mem_image_of_mem _ hv))
  have hgW (c : ι) : g c ∈ W := B.toEuclideanLin_toLp_mem_span_image (hf c)
  -- The captured energy is at most the sum of the `#s` largest eigenvalues.
  have hcap : ∑ v, ‖W.starProjection (T (e v))‖ ^ 2 ≤
      TauCeti.prefixSum #s hA.isHermitian.eigenvalues₀ := by
    have hWs : finrank 𝕜 W ≤ #s := (finrank_span_finset_le_card _).trans card_image_le
    refine (T.sum_sq_norm_starProjection_apply_le e W).trans ?_
    rw [TauCeti.prefixSum_eq_sum_castLE s.card_le_univ]
    simp only [eigenvalues₀_conjTranspose_mul_self_eq_sq_singularValues, Fin.val_castLE]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ T.singularValues i ^ 2)]
    exact sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hWs) fun _ _ _ ↦ sq_nonneg _
  refine le_trans ?_ hcap
  rw [← sum_add_sum_compl s]
  refine add_le_add (sum_le_sum fun v hv ↦ ?_) (sum_le_sum fun v _ ↦ ?_)
  · -- A column indexed by `s` lies in `W`, and its squared norm is a diagonal entry.
    rw [Submodule.starProjection_eq_self_iff.mpr (hW v hv), ← inner_self_eq_norm_sq (𝕜 := 𝕜),
      inner_toEuclideanLin_toEuclideanLin_eq_star_dotProduct_mulVec]
    simp [e]
  · -- For the other columns, use Bessel's inequality for the vectors `g c` of `W`.
    have hg : Pairwise fun c d ↦ ⟪g c, g d⟫_𝕜 = 0 := fun c d hcd ↦
      (inner_toEuclideanLin_toEuclideanLin_eq_star_dotProduct_mulVec B _ _).trans (horth hcd)
    refine (sum_congr rfl fun c _ ↦ ?_).trans_le
      (TauCeti.sum_sq_norm_inner_div_le_of_pairwise_inner_eq_zero hg univ _)
    rw [← W.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr (hgW c),
      norm_inner_symm, ← inner_self_eq_norm_sq (𝕜 := 𝕜) (g c)]
    simp only [g, T, inner_toEuclideanLin_toEuclideanLin_eq_star_dotProduct_mulVec]
    simp [e]

end Matrix
