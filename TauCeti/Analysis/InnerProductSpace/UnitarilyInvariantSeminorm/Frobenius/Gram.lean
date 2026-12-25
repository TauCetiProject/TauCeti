/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Trace
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Gram vectors for Frobenius seminorms

The squared Frobenius (Hilbert–Schmidt) seminorm of `X† Y` is the Hilbert–Schmidt inner product
of `X X†` and `Y Y†`. So for a family `(A i)` of linear maps `S → T`, the numbers `‖(A i)† A j‖²`
are the entries of a Gram matrix. For the translates `A g = ρ(g) P` of one map by a unitary
representation they are `‖P† ρ(g⁻¹ h) P‖²`: these squared seminorms form a function of positive
type on the group.

## Main results

* `TauCeti.UnitarilyInvariantSeminorm.trace_adjoint_comp_eq_sq_frobenius_adjoint_comp`: the
  identity `tr ((X X†)† (Y Y†)) = ‖X† Y‖²`.
* `TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_sum_comp_adjoint`: for `Q = ∑ A_i A_i†`,
  `‖Q‖² = ∑_i ∑_j ‖A_i† A_j‖²`.
* `TauCeti.UnitarilyInvariantSeminorm.exists_inner_eq_sq_frobenius_adjoint_comp`: vectors `u i`
  with `⟪u i, u j⟫ = ‖(A i)† A j‖²`.

## References

The vectors are those of `New.inner_hilbertSchmidtVector_translate` in
[`New/Spanning/SecondMoment/FewTranslates.lean`][few] of lsernau/grh-lean, as used in
`New.Filling.HasAmplitudeBlocks.sum_hilbertSchmidtNorm_sq_le` in
[`New/Spanning/Unfolding/Moments.lean`][moments]. Their matrix form follows
[TauCetiProject/TauCeti#48291](https://github.com/TauCetiProject/TauCeti/pull/48291) by sqrt-of-2.

[few]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/SecondMoment/FewTranslates.lean
[moments]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/Moments.lean
-/

public section

open Module LinearMap
open scoped InnerProductSpace Matrix.Norms.Frobenius

namespace TauCeti.UnitarilyInvariantSeminorm

variable {𝕜 R S T : Type*} [RCLike 𝕜]
  [NormedAddCommGroup R] [InnerProductSpace 𝕜 R] [FiniteDimensional 𝕜 R]
  [NormedAddCommGroup S] [InnerProductSpace 𝕜 S] [FiniteDimensional 𝕜 S]
  [NormedAddCommGroup T] [InnerProductSpace 𝕜 T] [FiniteDimensional 𝕜 T]

/-- The Hilbert–Schmidt inner product of `X X†` and `Y Y†` is the squared Frobenius seminorm of
`X† Y`. -/
theorem trace_adjoint_comp_eq_sq_frobenius_adjoint_comp (X : R →ₗ[𝕜] T) (Y : S →ₗ[𝕜] T) :
    trace 𝕜 T ((X ∘ₗ X.adjoint).adjoint ∘ₗ (Y ∘ₗ Y.adjoint)) =
      ((frobenius 𝕜 S R (X.adjoint ∘ₗ Y) ^ 2 : ℝ) : 𝕜) := by
  rw [sq_frobenius_eq_trace]
  calc trace 𝕜 T ((X ∘ₗ X.adjoint).adjoint ∘ₗ Y ∘ₗ Y.adjoint)
      = trace 𝕜 T (((X ∘ₗ X.adjoint) ∘ₗ Y) ∘ₗ Y.adjoint) := by
        rw [adjoint_comp, adjoint_adjoint, comp_assoc _ Y]
    _ = trace 𝕜 S (Y.adjoint ∘ₗ (X ∘ₗ X.adjoint) ∘ₗ Y) := trace_comp_comm' _ _
    _ = trace 𝕜 S ((X.adjoint ∘ₗ Y).adjoint ∘ₗ X.adjoint ∘ₗ Y) := by
        simp only [adjoint_comp, adjoint_adjoint, comp_assoc]

/-- For `Q = ∑ i ∈ s, A i ∘ₗ (A i)†`, the squared Frobenius seminorm of `Q` is the sum of the
squared Frobenius seminorms of all `(A i)† ∘ₗ A j` with `i, j ∈ s`. -/
theorem sq_frobenius_sum_comp_adjoint {ι : Type*} {V : ι → Type*} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace 𝕜 (V i)] [∀ i, FiniteDimensional 𝕜 (V i)] (A : ∀ i, V i →ₗ[𝕜] T)
    (s : Finset ι) :
    frobenius 𝕜 T T (∑ i ∈ s, A i ∘ₗ (A i).adjoint) ^ 2 =
      ∑ i ∈ s, ∑ j ∈ s, frobenius 𝕜 (V j) (V i) ((A i).adjoint ∘ₗ A j) ^ 2 := by
  rw [sq_frobenius_eq_re_trace, map_sum, ← Module.End.mul_eq_comp, Finset.sum_mul_sum]
  simp only [map_sum, Module.End.mul_eq_comp, trace_adjoint_comp_eq_sq_frobenius_adjoint_comp,
    RCLike.ofReal_re]

/-- For a family of linear maps `A i : S → T`, there are matrices `u i` whose
Frobenius inner products are the squared Frobenius seminorms `‖(A i)† A j‖²`. -/
theorem exists_inner_eq_sq_frobenius_adjoint_comp {ι : Type*} (A : ι → S →ₗ[𝕜] T) :
    ∃ u : ι → Matrix (Fin (finrank 𝕜 T)) (Fin (finrank 𝕜 T)) 𝕜, ∀ i j,
      ⟪u i, u j⟫_𝕜 = ((frobenius 𝕜 S S ((A i).adjoint ∘ₗ A j) ^ 2 : ℝ) : 𝕜) := by
  let e := stdOrthonormalBasis 𝕜 T
  refine ⟨fun i ↦ toMatrix e.toBasis e.toBasis (A i ∘ₗ (A i).adjoint), fun i j ↦ ?_⟩
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, ← toMatrix_adjoint e e, ← toMatrix_comp,
    ← trace_eq_matrix_trace 𝕜 e.toBasis, trace_adjoint_comp_eq_sq_frobenius_adjoint_comp]

end TauCeti.UnitarilyInvariantSeminorm
