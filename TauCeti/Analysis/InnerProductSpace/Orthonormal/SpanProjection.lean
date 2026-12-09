/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Crall, Claude Fable 5, GPT-6
-/
module

public import TauCeti.Analysis.InnerProductSpace.BasisSpan
public import TauCeti.Analysis.InnerProductSpace.Orthonormal.Family
import Mathlib.LinearAlgebra.Eigenspace.Basic
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates

/-!
# Projections onto selected orthonormal-basis spans

Parseval's identity for a finite orthonormal family computes the squared norm
of the projection onto a coordinate block. The complementary coordinate block
spans the orthogonal complement of the selected span.

## Main result

* `OrthonormalBasis.norm_starProjection_orthogonal_spanIndices_sq`: the
  complementary projection norm as a sum of squared inner products.
* `OrthonormalBasis.norm_starProjection_orthogonal_spanIndices_pow_apply_sq`: the
  complementary projection norm after taking powers in an orthonormal eigenbasis.

## Source

The selected-span construction is adapted from the AIQ-Kitware DKPS
formalization (`ForTauCeti/Analysis/InnerProductSpace/BasisSpan.lean`,
Apache-2.0). This proof specializes the orthonormal-family Parseval identity.
-/

public section

namespace OrthonormalBasis

open scoped InnerProductSpace

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [Fintype ι]

/-- The squared norm of the orthogonal projection onto the complement of a
selected coordinate block equals the sum of squared inner products with the
complementary basis vectors. -/
theorem norm_starProjection_orthogonal_spanIndices_sq [DecidableEq ι]
    (b : OrthonormalBasis ι 𝕜 E) (s : Finset ι) (x : E) :
    letI : FiniteDimensional 𝕜 E := Module.Finite.of_basis b.toBasis
    ‖(b.spanIndices (↑s : Set ι))ᗮ.starProjection x‖ ^ 2 =
      ∑ k ∈ sᶜ, ‖⟪b k, x⟫_𝕜‖ ^ 2 := by
  have : FiniteDimensional 𝕜 E := Module.Finite.of_basis b.toBasis
  have hcompl :
      Submodule.span 𝕜 (Set.range (b ∘ ((↑) : (sᶜ : Finset ι) → ι))) =
        (b.spanIndices (↑s : Set ι))ᗮ := by
    rw [b.orthogonal_spanIndices, ← Finset.coe_compl,
      b.span_range_comp_subtypeVal_eq_spanIndices]
  rw [(b.orthonormal.comp _ Subtype.val_injective).norm_starProjection_sq_eq_sum hcompl]
  exact Finset.sum_coe_sort sᶜ fun k ↦ ‖⟪b k, x⟫_𝕜‖ ^ 2

/-- After `k` applications of an endomorphism with orthonormal eigenbasis `b`, the squared norm
of the projection onto the complementary coordinate block is the sum of its original squared
coordinates weighted by the `2 * k`-th powers of the corresponding eigenvalue moduli. -/
theorem norm_starProjection_orthogonal_spanIndices_pow_apply_sq [DecidableEq ι]
    (b : OrthonormalBasis ι 𝕜 E) (T : Module.End 𝕜 E) {d : ι → 𝕜}
    (hbd : ∀ i, T (b i) = d i • b i) (s : Finset ι) (x : E) (k : ℕ) :
    letI : FiniteDimensional 𝕜 E := Module.Finite.of_basis b.toBasis
    ‖(b.spanIndices (↑s : Set ι))ᗮ.starProjection ((T ^ k) x)‖ ^ 2 =
      ∑ i ∈ sᶜ, (‖d i‖ ^ k) ^ 2 * ‖b.repr x i‖ ^ 2 := by
  let : FiniteDimensional 𝕜 E := Module.Finite.of_basis b.toBasis
  have hpow (i : ι) : (T ^ k) (b i) = d i ^ k • b i :=
    Module.End.HasEigenvector.pow_apply
      ⟨Module.End.mem_eigenspace_iff.mpr (hbd i), b.toBasis.ne_zero i⟩ k
  rw [b.norm_starProjection_orthogonal_spanIndices_sq]
  simp only [← b.repr_apply_apply, b.repr_apply_of_eigenbasis (T ^ k) hpow, norm_mul, norm_pow,
    mul_pow]

end OrthonormalBasis
