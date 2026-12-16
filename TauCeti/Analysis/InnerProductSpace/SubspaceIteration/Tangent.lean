/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.BasisSpan
public import TauCeti.Analysis.InnerProductSpace.Projection.Gap.Tangent
public import TauCeti.LinearAlgebra.Eigenspace.Dominant
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Family

/-!
# The tangent bound for subspace iteration

For an operator with an orthonormal eigenbasis, the dominant subspace at level `α` consists
of the coordinates with eigenvalue modulus at least `α`. If the remaining moduli are at most
`ρ * α`, then `Module.End.directedProjectionGap_map_pow_mul_sqrt_le` bounds the largest
principal tangent to the dominant subspace after `k` iterations by `ρ ^ k` times its initial
value when both gaps are less than one. The directed-gap formulation also covers right angles
and a singular operator that lowers the dimension of the iterated subspace.

## References

* Peter Arbenz, *Lecture Notes on Solving Large Scale Eigenvalue Problems*, ETH Zürich
  (2016), Theorem 8.6, p. 149, for the equal-dimensional Hermitian case.
-/

public section

open scoped InnerProductSpace Real

namespace Module.End

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [Fintype ι]

/-- In an orthonormal eigenbasis, the dominant subspace is spanned by exactly the basis
vectors whose eigenvalues have modulus at least the threshold. -/
theorem dominantSubspace_eq_spanIndices (T : End 𝕜 E) (b : OrthonormalBasis ι 𝕜 E)
    {d : ι → 𝕜} (hbd : ∀ i, T (b i) = d i • b i) (α : ℝ) :
    T.dominantSubspace α = b.spanIndices {i | α ≤ ‖d i‖} := by
  have := Module.Finite.of_basis b.toBasis
  let s := {i | α ≤ ‖d i‖}
  have heig (i : ι) : b i ∈ T.maxGenEigenspace (d i) :=
    eigenspace_le_maxGenEigenspace (mem_eigenspace_iff.mpr (hbd i))
  -- The complementary coordinate span lies in the subdominant subspace, so the dominant
  -- subspace cannot strictly contain the selected span.
  have hperp : (b.spanIndices s)ᗮ ≤ T.subdominantSubspace α := by
    rw [b.orthogonal_spanIndices, b.spanIndices_eq_span]
    exact Submodule.span_le.mpr (Set.image_subset_iff.mpr fun i hi ↦
      T.maxGenEigenspace_le_subdominantSubspace (lt_of_not_ge hi) (heig i))
  have hd := (T.disjoint_dominantSubspace_subdominantSubspace α).symm.mono_left hperp
  symm
  apply (le_iff_eq_of_codisjoint_of_disjoint (b.spanIndices s).isCompl_orthogonal.codisjoint hd).mp
  rw [b.spanIndices_eq_span]
  exact Submodule.span_le.mpr (Set.image_subset_iff.mpr fun i hi ↦
    T.maxGenEigenspace_le_dominantSubspace hi (heig i))

/-- **Subspace iteration, tangent bound.** Suppose `T` has an orthonormal eigenbasis and every
eigenvalue of modulus below `α` has modulus at most `ρ * α`. The largest principal tangent from
the image of `W` under `T ^ k` to the dominant subspace is at most `ρ ^ k` times that from `W`
when both directed gaps are less than one.
The cross-multiplied inequality holds for every starting subspace `W`. -/
theorem directedProjectionGap_map_pow_mul_sqrt_le (T : End 𝕜 E) (b : OrthonormalBasis ι 𝕜 E)
    {d : ι → 𝕜} (hbd : ∀ i, T (b i) = d i • b i) {α ρ : ℝ}
    (hρ : ∀ i, ‖d i‖ < α → ‖d i‖ ≤ ρ * α) (W : Submodule 𝕜 E) (k : ℕ) :
    letI := Module.Finite.of_basis b.toBasis
    let U := T.dominantSubspace α
    (W.map (T ^ k)).directedProjectionGap U * √(1 - W.directedProjectionGap U ^ 2) ≤
      ρ ^ k * W.directedProjectionGap U * √(1 - (W.map (T ^ k)).directedProjectionGap U ^ 2) := by
  classical
  have := Module.Finite.of_basis b.toBasis
  let s := {i | α ≤ ‖d i‖}
  dsimp only
  rw [T.dominantSubspace_eq_spanIndices b hbd]
  set U := b.spanIndices s
  by_cases hall : ∀ i, α ≤ ‖d i‖
  · have hzero (Z : Submodule 𝕜 E) : Z.directedProjectionGap U = 0 :=
      (Z.directedProjectionGap_eq_zero_iff _).mpr fun _ _ ↦
        b.mem_spanIndices_iff.mpr fun i hi ↦ (hi (hall i)).elim
    simp only [hzero, zero_mul, mul_zero, le_refl]
  obtain ⟨j, hj⟩ := not_forall.mp hall
  have hα := (norm_nonneg _).trans_lt (lt_of_not_ge hj)
  have hr := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hρ j (lt_of_not_ge hj))) hα
  have hs := W.directedProjectionGap_nonneg U
  refine ((W.map (T ^ k)).directedProjectionGap_mul_le_mul_sqrt_iff U (by positivity)).mpr ?_
  rintro _ ⟨x, hx, rfl⟩
  -- Apply the same criterion at the initial angle, where the gap inequality is equality.
  have hstart := (W.directedProjectionGap_mul_le_mul_sqrt_iff U
    (a := √(1 - W.directedProjectionGap U ^ 2)) hs).mp le_rfl x hx
  have hpow (i : ι) : (T ^ k) (b i) = d i ^ k • b i :=
    HasEigenvector.pow_apply ⟨mem_eigenspace_iff.mpr (hbd i), b.toBasis.ne_zero i⟩ k
  have hcoord (i : ι) : ‖⟪b i, (T ^ k) x⟫_𝕜‖ = ‖d i‖ ^ k * ‖⟪b i, x⟫_𝕜‖ := by
    simp only [← b.repr_apply_apply, b.repr_apply_of_eigenbasis _ hpow, norm_mul, norm_pow]
  -- Apply Parseval to the selected indices for the lower bound and the rest for the upper.
  have block (t : Set ι) :=
    (b.orthonormal.comp _ Subtype.val_injective).norm_starProjection_sq_eq_sum
      (b.span_range_comp_subtypeVal_eq_spanIndices t)
  have hlo : α ^ k * ‖U.starProjection x‖ ≤ ‖U.starProjection ((T ^ k) x)‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    simp only [U, mul_pow _ _ 2, block, Finset.mul_sum, Function.comp_apply, hcoord]
    gcongr with i
    exact i.property
  have hhi : ‖Uᗮ.starProjection ((T ^ k) x)‖ ≤ (ρ * α) ^ k * ‖Uᗮ.starProjection x‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    simp only [U, b.orthogonal_spanIndices, mul_pow _ _ 2, block, Finset.mul_sum,
      Function.comp_apply, hcoord]
    gcongr with i
    exact hρ i (lt_of_not_ge i.property)
  rw [mul_pow] at hhi
  linear_combination √(1 - W.directedProjectionGap U ^ 2) * hhi +
    ρ ^ k * α ^ k * hstart + ρ ^ k * W.directedProjectionGap U * hlo

end Module.End
