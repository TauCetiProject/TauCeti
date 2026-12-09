/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.BasisSpan
public import TauCeti.Analysis.InnerProductSpace.Projection.Gap
public import TauCeti.LinearAlgebra.Eigenspace.Dominant
import TauCeti.Analysis.InnerProductSpace.Orthonormal.SpanProjection

/-!
# Principal-angle bounds for subspace iteration

For an endomorphism with an orthonormal eigenbasis, the dominant subspace at `α` is the
coordinate span of the eigenvectors with eigenvalues of modulus at least `α`. The two
orthogonal components therefore satisfy separate norm bounds under iteration.

`Module.End.directedProjectionGap_map_pow_mul_sqrt_le` bounds the principal tangent from the
image under the `k`-th power to the dominant subspace. It uses the directed projection gap
and allows the starting subspace to have any dimension. The cross-multiplied form includes
subspaces for which the largest principal angle is a right angle.

## References

* Peter Arbenz, *Lecture Notes on Solving Large Scale Eigenvalue Problems* (2016),
  Theorem 8.6, for the equal-dimensional Hermitian case.
-/

public section

open scoped InnerProductSpace

namespace Module.End

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]

/-- In an orthonormal eigenbasis, the dominant subspace is spanned by the basis vectors
whose eigenvalues have modulus at least the threshold. -/
theorem dominantSubspace_eq_spanIndices (T : End 𝕜 E) (b : OrthonormalBasis ι 𝕜 E)
    {d : ι → 𝕜} (hbd : ∀ i, T (b i) = d i • b i) (α : ℝ) :
    T.dominantSubspace α = b.spanIndices {i | α ≤ ‖d i‖} := by
  let : FiniteDimensional 𝕜 E := Module.Finite.of_basis b.toBasis
  set S := b.spanIndices {i | α ≤ ‖d i‖} with hS_def
  have hmem (i : ι) : b i ∈ T.maxGenEigenspace (d i) :=
    eigenspace_le_maxGenEigenspace (mem_eigenspace_iff.mpr (hbd i))
  have hS : S ≤ T.dominantSubspace α := by
    rw [hS_def, b.spanIndices_eq_span, Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    exact T.maxGenEigenspace_le_dominantSubspace hi (hmem i)
  have hSorth : Sᗮ ≤ T.subdominantSubspace α := by
    rw [hS_def, b.orthogonal_spanIndices, b.spanIndices_eq_span, Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    exact T.maxGenEigenspace_le_subdominantSubspace (lt_of_not_ge hi) (hmem i)
  exact ((le_iff_eq_of_codisjoint_of_disjoint S.isCompl_orthogonal.codisjoint
    ((T.disjoint_dominantSubspace_subdominantSubspace α).symm.mono_left hSorth)).mp hS).symm

/-- On the projection onto the dominant subspace, the norm after `k` iterations is at least
`α ^ k` times its original value. -/
theorem pow_mul_norm_starProjection_dominantSubspace_le (T : End 𝕜 E)
    (b : OrthonormalBasis ι 𝕜 E) {d : ι → 𝕜} (hbd : ∀ i, T (b i) = d i • b i)
    {α : ℝ} (hα : 0 ≤ α) (x : E) (k : ℕ) :
    letI : FiniteDimensional 𝕜 E := Module.Finite.of_basis b.toBasis
    α ^ k * ‖(T.dominantSubspace α).starProjection x‖ ≤
      ‖(T.dominantSubspace α).starProjection ((T ^ k) x)‖ := by
  classical
  let : FiniteDimensional 𝕜 E := Module.Finite.of_basis b.toBasis
  let s := Finset.univ.filter fun i ↦ α ≤ ‖d i‖
  have hs : (s : Set ι) = {i | α ≤ ‖d i‖} := by ext i; simp [s]
  have hspan : (b.spanIndices (↑sᶜ : Set ι))ᗮ = T.dominantSubspace α := by
    rw [Finset.coe_compl, ← b.orthogonal_spanIndices, Submodule.orthogonal_orthogonal,
      hs, T.dominantSubspace_eq_spanIndices b hbd]
  apply le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
  rw [← hspan, mul_pow, b.norm_starProjection_orthogonal_spanIndices_sq,
    b.norm_starProjection_orthogonal_spanIndices_pow_apply_sq T hbd, Finset.mul_sum, compl_compl]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rw [← b.repr_apply_apply]
  have hi' : α ≤ ‖d i‖ := (Finset.mem_filter.mp hi).2
  gcongr

/-- On the projection orthogonal to the dominant subspace, the norm after `k` iterations
is at most `r ^ k` times its original value, where `r` bounds the subdominant eigenvalues. -/
theorem norm_starProjection_orthogonal_dominantSubspace_pow_apply_le (T : End 𝕜 E)
    (b : OrthonormalBasis ι 𝕜 E) {d : ι → 𝕜} (hbd : ∀ i, T (b i) = d i • b i)
    {α r : ℝ} (hr : ∀ i, ‖d i‖ < α → ‖d i‖ ≤ r) (x : E) (k : ℕ) :
    letI : FiniteDimensional 𝕜 E := Module.Finite.of_basis b.toBasis
    ‖(T.dominantSubspace α)ᗮ.starProjection ((T ^ k) x)‖ ≤
      r ^ k * ‖(T.dominantSubspace α)ᗮ.starProjection x‖ := by
  classical
  let : FiniteDimensional 𝕜 E := Module.Finite.of_basis b.toBasis
  let s := Finset.univ.filter fun i ↦ α ≤ ‖d i‖
  have hs : (s : Set ι) = {i | α ≤ ‖d i‖} := by ext i; simp [s]
  have hsmall {i : ι} (hi : i ∈ sᶜ) : ‖d i‖ < α := by simpa [s] using hi
  have hsum (y : E) : ‖(T.dominantSubspace α)ᗮ.starProjection y‖ ^ 2 =
      ∑ i ∈ sᶜ, ‖⟪b i, y⟫_𝕜‖ ^ 2 := by
    rw [T.dominantSubspace_eq_spanIndices b hbd, ← hs]
    exact b.norm_starProjection_orthogonal_spanIndices_sq s y
  by_cases hnonempty : (sᶜ : Finset ι).Nonempty
  · obtain ⟨j, hj⟩ := hnonempty
    have hr₀ := (norm_nonneg _).trans (hr j (hsmall hj))
    apply le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (pow_nonneg hr₀ _) (norm_nonneg _))
    rw [T.dominantSubspace_eq_spanIndices b hbd, ← hs,
      b.norm_starProjection_orthogonal_spanIndices_pow_apply_sq T hbd, mul_pow,
      b.norm_starProjection_orthogonal_spanIndices_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [← b.repr_apply_apply]
    have hi' := hr i (hsmall hi)
    gcongr
  · have hz (y : E) : ‖(T.dominantSubspace α)ᗮ.starProjection y‖ = 0 :=
      (pow_eq_zero_iff two_ne_zero).mp (by
        rw [hsum, Finset.not_nonempty_iff_eq_empty.mp hnonempty]; simp)
    simp only [hz, mul_zero, le_refl]

/-- If the subdominant eigenvalues have modulus at most `ρ * α`, then after `k` steps the
principal tangent to the dominant subspace is at most `ρ ^ k` times the starting tangent
whenever both angles are less than `π / 2`. The cross-multiplied inequality holds for every starting
subspace, including those at directed gap `1`. -/
theorem directedProjectionGap_map_pow_mul_sqrt_le (T : End 𝕜 E)
    (b : OrthonormalBasis ι 𝕜 E) {d : ι → 𝕜} (hbd : ∀ i, T (b i) = d i • b i)
    {α ρ : ℝ} (hρ : ∀ i, ‖d i‖ < α → ‖d i‖ ≤ ρ * α) (W : Submodule 𝕜 E) (k : ℕ) :
    letI : FiniteDimensional 𝕜 E := Module.Finite.of_basis b.toBasis
    let U := T.dominantSubspace α
    let s := W.directedProjectionGap U
    let t := (W.map (T ^ k)).directedProjectionGap U
    t * Real.sqrt (1 - s ^ 2) ≤ ρ ^ k * s * Real.sqrt (1 - t ^ 2) := by
  classical
  let : FiniteDimensional 𝕜 E := Module.Finite.of_basis b.toBasis
  dsimp only
  set U := T.dominantSubspace α with hU_def
  by_cases hall : ∀ i, α ≤ ‖d i‖
  · have hU : U = ⊤ := by
      have hset : {i | α ≤ ‖d i‖} = Set.univ := Set.eq_univ_of_forall hall
      rw [hU_def, T.dominantSubspace_eq_spanIndices b hbd, hset, b.spanIndices_eq_span,
        Set.image_univ, ← b.coe_toBasis, b.toBasis.span_eq]
    have hz (Z : Submodule 𝕜 E) : Z.directedProjectionGap U = 0 :=
      (Z.directedProjectionGap_eq_zero_iff U).mpr (hU ▸ le_top)
    simp [hz]
  obtain ⟨i, hi⟩ := not_forall.mp hall
  have hα : 0 < α := (norm_nonneg _).trans_lt (lt_of_not_ge hi)
  have hρ₀ : 0 ≤ ρ := nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans (hρ i (lt_of_not_ge hi))) hα
  let s := W.directedProjectionGap U
  have hs₀ : 0 ≤ s := W.directedProjectionGap_nonneg U
  have hs : Real.sqrt (1 - s ^ 2) * s ≤ s * Real.sqrt (1 - s ^ 2) := le_of_eq (mul_comm _ _)
  have hW := (W.mul_directedProjectionGap_le_mul_sqrt_iff U hs₀).mp hs
  rw [mul_comm ((W.map (T ^ k)).directedProjectionGap U)]
  apply ((W.map (T ^ k)).mul_directedProjectionGap_le_mul_sqrt_iff U
    (mul_nonneg (pow_nonneg hρ₀ _) hs₀)).mpr
  rintro _ ⟨x, hx, rfl⟩
  have hlow := T.pow_mul_norm_starProjection_dominantSubspace_le b hbd hα.le x k
  have hupp := T.norm_starProjection_orthogonal_dominantSubspace_pow_apply_le b hbd hρ x k
  calc
    Real.sqrt (1 - s ^ 2) * ‖Uᗮ.starProjection ((T ^ k) x)‖ ≤
        Real.sqrt (1 - s ^ 2) * ((ρ * α) ^ k * ‖Uᗮ.starProjection x‖) := by
      gcongr
    _ = ρ ^ k * (α ^ k * (Real.sqrt (1 - s ^ 2) * ‖Uᗮ.starProjection x‖)) := by
      rw [mul_pow]
      ring
    _ ≤ ρ ^ k * (α ^ k * (s * ‖U.starProjection x‖)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hW x hx) (pow_nonneg hα.le _))
        (pow_nonneg hρ₀ _)
    _ = ρ ^ k * s * (α ^ k * ‖U.starProjection x‖) := by ring
    _ ≤ ρ ^ k * s * ‖U.starProjection ((T ^ k) x)‖ := by
      gcongr

end Module.End
