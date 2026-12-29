/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Dimension.Submodule
import TauCeti.LinearAlgebra.Trace.Idempotent

/-!
# The kernel and the rank of a Gram matrix

For a finite family `v` of vectors of an inner product space, the Gram matrix `Matrix.gram 𝕜 v`
kills a coefficient vector `c` exactly when the combination `∑ i, c i • v i` vanishes
(`Matrix.gram_mulVec_eq_zero_iff`): one direction is the identity
`star c ⬝ᵥ gram 𝕜 v *ᵥ c = ⟪∑ i, c i • v i, ∑ i, c i • v i⟫`, the other reads the entries of
`gram 𝕜 v *ᵥ c` as the inner products `⟪v i, ∑ j, c j • v j⟫`. So the kernel of the Gram matrix
is the kernel of `Fintype.linearCombination 𝕜 v` (`Matrix.ker_mulVecLin_gram`), and by
rank–nullity the rank of the Gram matrix is the dimension of the span of the family
(`Matrix.rank_gram`), while its kernel has dimension the number of vectors minus that dimension
(`Matrix.finrank_ker_mulVecLin_gram`).

The second description of the entries needs no definiteness: over a seminormed inner product
space the Gram matrix still factors through `Fintype.linearCombination 𝕜 v`, so its rank is at
most the dimension of the span of the family (`Matrix.rank_gram_le`).

For equiangular lines with angle `α ≠ 0`, where the Gram matrix is `I + α S` for a Seidel matrix
`S`, the kernel dimension is the dimension of the eigenspace of `-1/α` in `S` (so `-1/α` is an
eigenvalue when `r < n`).

When the Gram matrix is essentially idempotent (`G * G = c • G`), taking traces and using
`rank G = r` yields `c * r = ∑ i, ‖v i‖ ^ 2`
(`Matrix.mul_finrank_span_eq_sum_norm_sq_of_gram_mul_gram`), so `n = c * r` for unit vectors
(`Matrix.card_eq_mul_finrank_span_of_gram_mul_gram`) and `c = n / r` for a nonempty family
(`Matrix.eq_card_div_finrank_span_of_gram_mul_gram`). These feed the equality case of the
relative bound for equiangular lines.

## References

* A. E. Brouwer, W. H. Haemers, *Spectra of graphs*, Springer, 2012, §10.6.1.
-/

public section

open Module

open scoped InnerProductSpace

/-- A nonempty finite family of unit vectors in a torsion-free seminormed module over a
characteristic-zero domain with the strong rank condition spans a subspace whose dimension is
nonzero in `𝕜`. -/
theorem TauCeti.finrank_span_range_ne_zero_of_norm_eq_one {𝕜 E n : Type*} [Ring 𝕜]
    [StrongRankCondition 𝕜] [IsDomain 𝕜] [CharZero 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E]
    [Module.IsTorsionFree 𝕜 E] [Finite n] [Nonempty n] {v : n → E}
    (hv : ∀ i, ‖v i‖ = 1) :
    (finrank 𝕜 (Submodule.span 𝕜 (Set.range v)) : 𝕜) ≠ 0 := by
  obtain ⟨i⟩ := ‹Nonempty n›
  have hne : v i ≠ 0 := fun h ↦ by simpa [h] using hv i
  exact Nat.cast_ne_zero.mpr (TauCeti.finrank_span_range_pos_of_ne_zero hne).ne'

namespace Matrix

variable {𝕜 E n : Type*} [RCLike 𝕜]

section Seminormed

variable [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The rank of the Gram matrix of a finite family of vectors is at most the dimension of their
span. This needs no definiteness of the inner product; over a normed space it is an equality,
`Matrix.rank_gram`. -/
theorem rank_gram_le [Finite n] (v : n → E) :
    (gram 𝕜 v).rank ≤ finrank 𝕜 (Submodule.span 𝕜 (Set.range v)) := by
  have := Fintype.ofFinite n
  have h : (gram 𝕜 v).mulVecLin =
      (LinearMap.pi fun i => innerₛₗ 𝕜 (v i)) ∘ₗ Fintype.linearCombination 𝕜 v := by
    refine LinearMap.ext fun c => funext fun i => ?_
    simp [mulVec, dotProduct, Fintype.linearCombination_apply, mul_comm]
  rw [← finrank_range_mulVecLin, h, LinearMap.range_comp, ← Fintype.range_linearCombination]
  exact Submodule.finrank_map_le _ _

end Seminormed

variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype n]

/-- The Gram matrix of a family `v` kills the coefficient vector `c` exactly when the linear
combination `∑ i, c i • v i` vanishes. -/
theorem gram_mulVec_eq_zero_iff {v : n → E} {c : n → 𝕜} :
    gram 𝕜 v *ᵥ c = 0 ↔ ∑ i, c i • v i = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hc := star_dotProduct_gram_mulVec v c c
    rwa [h, dotProduct_zero, eq_comm, inner_self_eq_zero] at hc
  · ext i
    simp [mulVec, dotProduct, mul_comm _ (c _), ← inner_smul_right, ← inner_sum, h]

/-- The kernel of the Gram matrix of a finite family `v` is the kernel of the linear combination
map `c ↦ ∑ i, c i • v i`. -/
theorem ker_mulVecLin_gram (v : n → E) :
    LinearMap.ker (gram 𝕜 v).mulVecLin = LinearMap.ker (Fintype.linearCombination 𝕜 v) := by
  ext c
  simp [gram_mulVec_eq_zero_iff, Fintype.linearCombination_apply]

/-- The kernel of the Gram matrix of a family of `n` vectors has dimension `n` minus the
dimension of the span of the family. -/
theorem finrank_ker_mulVecLin_gram (v : n → E) :
    finrank 𝕜 (LinearMap.ker (gram 𝕜 v).mulVecLin) =
      Fintype.card n - finrank 𝕜 (Submodule.span 𝕜 (Set.range v)) := by
  have h := (Fintype.linearCombination 𝕜 v).finrank_range_add_finrank_ker
  rw [Fintype.range_linearCombination, finrank_fintype_fun_eq_card] at h
  rw [ker_mulVecLin_gram]
  omega

omit [Fintype n] in
/-- The rank of the Gram matrix of a family of vectors is the dimension of their span. -/
theorem rank_gram [Finite n] (v : n → E) :
    (gram 𝕜 v).rank = finrank 𝕜 (Submodule.span 𝕜 (Set.range v)) := by
  have := Fintype.ofFinite n
  have h := (gram 𝕜 v).mulVecLin.finrank_range_add_finrank_ker
  have h' := (Fintype.linearCombination 𝕜 v).finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin, ker_mulVecLin_gram] at h
  rw [Fintype.range_linearCombination] at h'
  omega

/-- If the Gram matrix of a finite family `v` of vectors satisfies `G * G = c • G`, then `c` times
the dimension of `span v` equals the sum of squared norms `∑ i, ‖v i‖ ^ 2`. -/
theorem mul_finrank_span_eq_sum_norm_sq_of_gram_mul_gram {v : n → E} {c : 𝕜}
    (hG : gram 𝕜 v * gram 𝕜 v = c • gram 𝕜 v) :
    c * finrank 𝕜 (Submodule.span 𝕜 (Set.range v)) = ((∑ i, ‖v i‖ ^ 2 : ℝ) : 𝕜) := by
  classical
  have htr := TauCeti.LinearMap.trace_eq_mul_finrank_range (f := (gram 𝕜 v).mulVecLin) (a := c) (by
    rw [Module.End.mul_eq_comp, ← mulVecLin_mul, hG]
    -- `Matrix.mulVecLin` abbreviates `mulVecBilin 𝕜 𝕜`, so scalar linearity applies.
    exact map_smul (mulVecBilin 𝕜 𝕜) c (gram 𝕜 v))
  rw [trace_mulVecLin_eq, finrank_range_mulVecLin, rank_gram] at htr
  have htrace : (gram 𝕜 v).trace = ((∑ i, ‖v i‖ ^ 2 : ℝ) : 𝕜) := by
    simp [trace, gram_apply, inner_self_eq_norm_sq_to_K]
  exact htr.symm.trans htrace

/-- If the Gram matrix of a finite family `v` of unit vectors satisfies `G * G = c • G`, then
`card n = c * finrank (span v)`. -/
theorem card_eq_mul_finrank_span_of_gram_mul_gram {v : n → E} (hv : ∀ i, ‖v i‖ = 1) {c : 𝕜}
    (hG : gram 𝕜 v * gram 𝕜 v = c • gram 𝕜 v) :
    (Fintype.card n : 𝕜) = c * finrank 𝕜 (Submodule.span 𝕜 (Set.range v)) := by
  have h := mul_finrank_span_eq_sum_norm_sq_of_gram_mul_gram hG
  simpa [hv] using h.symm

/-- If the Gram matrix of a nonempty finite family `v` of unit vectors satisfies `G * G = c • G`,
then `c = card n / finrank (span v)`. -/
theorem eq_card_div_finrank_span_of_gram_mul_gram [Nonempty n] {v : n → E} (hv : ∀ i, ‖v i‖ = 1)
    {c : 𝕜} (hG : gram 𝕜 v * gram 𝕜 v = c • gram 𝕜 v) :
    c = (Fintype.card n : 𝕜) / finrank 𝕜 (Submodule.span 𝕜 (Set.range v)) :=
  eq_div_of_mul_eq (TauCeti.finrank_span_range_ne_zero_of_norm_eq_one hv)
    (card_eq_mul_finrank_span_of_gram_mul_gram hv hG).symm

end Matrix
