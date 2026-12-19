/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.InnerProductSpace.EigenvalueInequalities.Wielandt
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.InnerProductSpace.SingularValues.Compression

/-!
# The Gelfand–Naimark inequalities for singular values of products

For linear maps `B : E →ₗ[𝕜] F` and `A : F →ₗ[𝕜] G` between finite-dimensional inner product
spaces and indices `i 0 < ⋯ < i (k-1)`, the singular values satisfy
`∏ⱼ s_{i j}(A B) ≤ ∏ⱼ s_{i j}(B) · ∏_{j < k} sⱼ(A)`.
For `i j = j` this is Horn's product inequality `LinearMap.prod_singularValues_comp_le`, which the
proof uses. Indices at or beyond `dim E` give `0` on the left. Applied to the adjoints, it gives
the companion bound `∏ⱼ s_{i j}(A B) ≤ ∏ⱼ s_{i j}(A) · ∏_{j < k} sⱼ(B)`.

The squares `s_l(T) ^ 2` are the eigenvalues of `T† T`. Wielandt's principle for compressions
(`LinearMap.IsSymmetric.wielandt_minimax_compression`), with `Φ` the product, applied to
`P = (A B)† (A B)` gives a flag `M` on which every family `x` has
`∏ⱼ λ_{i j}(P) ≤ det` of the compression of `P` to the span of `x`; applied to `Q = B† B` it gives
an orthonormal family `x` in `M` with the determinant of the compression of `Q` at most
`∏ⱼ λ_{i j}(Q)`. With `ι` the isometry from `𝕜ᵏ` onto the span of `x`, these compressions are
`(A B ι)† (A B ι)` and `(B ι)† (B ι)`, whose eigenvalues are the squares of the singular values of
`A B ι` and `B ι`, and Horn's inequality for `A` and `B ι` compares them.

## Main results

* `LinearMap.prod_singularValues_comp_le_of_strictMono`: the Gelfand–Naimark inequality.
* `LinearMap.prod_singularValues_comp_le_of_strictMono_left`: the same inequality with the indices
  on the left factor `A`.

## References

* R. Bhatia, *Matrix Analysis*, Springer GTM 169 (1997), Theorem III.4.5, (III.17)–(III.18),
  pp. 71–72.
* A. W. Marshall, I. Olkin and B. C. Arnold, *Inequalities: Theory of Majorization and Its
  Applications*, 2nd ed., Springer, 2011, 9.H.1.c, p. 340.
-/

public section

open Module (finrank)
open Finset
open scoped InnerProductSpace

namespace LinearMap

variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [FiniteDimensional 𝕜 G]

/-- **The Gelfand–Naimark inequality.** For `B : E →ₗ[𝕜] F`, `A : F →ₗ[𝕜] G` and indices
`i 0 < ⋯ < i (k-1)`, `∏ⱼ s_{i j}(A B) ≤ ∏ⱼ s_{i j}(B) · ∏_{j < k} sⱼ(A)`. -/
theorem prod_singularValues_comp_le_of_strictMono (A : F →ₗ[𝕜] G) (B : E →ₗ[𝕜] F) {k : ℕ}
    {i : Fin k → ℕ} (hi : StrictMono i) :
    ∏ j, (A ∘ₗ B).singularValues (i j) ≤
      (∏ j, B.singularValues (i j)) * ∏ j ∈ Finset.range k, A.singularValues j := by
  have hR : 0 ≤ (∏ j, B.singularValues (i j)) * ∏ j ∈ Finset.range k, A.singularValues j :=
    mul_nonneg (prod_nonneg fun j _ ↦ B.singularValues_nonneg _)
      (prod_nonneg fun j _ ↦ A.singularValues_nonneg _)
  -- An index at or beyond `dim E` makes the left side `0`.
  by_cases hin : ∀ j, i j < finrank 𝕜 E
  swap
  · obtain ⟨j, hj⟩ := not_forall.1 hin
    rw [prod_eq_zero (mem_univ j) ((A ∘ₗ B).singularValues_of_finrank_le (not_lt.1 hj))]
    exact hR
  set T := A ∘ₗ B
  let i' : Fin k → Fin (finrank 𝕜 E) := fun j ↦ ⟨i j, hin j⟩
  have hi' : StrictMono i' := fun _ _ h ↦ Fin.mk_lt_mk.2 (hi h)
  -- Wielandt's principle for the product, applied to `T† T` and to `B† B`.
  have hΦ : MonotoneOn (fun μ : Fin k → ℝ ↦ ∏ j, μ j) (Set.univ.pi fun _ ↦ Set.Ici 0) :=
    fun _ hμ _ _ hle ↦ prod_le_prod₀ (fun j _ ↦ hμ j trivial) fun j _ ↦ hle j
  obtain ⟨M, hM, hMd, hPM⟩ := (T.isSymmetric_adjoint_comp_self.wielandt_minimax_compression rfl
    hi' (T.isPositive_adjoint_comp_self.nonneg_eigenvalues rfl) hΦ).1
  obtain ⟨x, hx, hxM, hQx⟩ := (B.isSymmetric_adjoint_comp_self.wielandt_minimax_compression rfl
    hi' (B.isPositive_adjoint_comp_self.nonneg_eigenvalues rfl) hΦ).2 M hM hMd
  -- The compressions to the span of `x`, along the isometry `ι` from `𝕜ᵏ`.
  set ι := hx.synthesisMapIsometry
  have hG : finrank 𝕜 (EuclideanSpace 𝕜 (Fin k)) = k := finrank_euclideanSpace_fin
  have hxι (j : Fin k) : x j ∈ LinearMap.range ι.toLinearMap :=
    ⟨EuclideanSpace.single j 1, by simp [ι]⟩
  have hP := hPM x hx.linearIndependent hxM _ _ (T ∘ₗ ι.toLinearMap).isSymmetric_adjoint_comp_self
    hG ι (fun y ↦ by simp only [comp_apply, adjoint_inner_left, LinearIsometry.coe_toLinearMap]) hxι
  have hQ := hQx _ _ (B ∘ₗ ι.toLinearMap).isSymmetric_adjoint_comp_self hG ι
    (fun y ↦ by simp only [comp_apply, adjoint_inner_left, LinearIsometry.coe_toLinearMap]) hxι
  -- Eigenvalues of `C† C` are squares of singular values.
  simp only [← sq_singularValues_fin, i', prod_pow] at hP hQ
  rw [Fin.prod_univ_eq_prod_range fun j ↦ (T ∘ₗ ι.toLinearMap).singularValues j] at hP
  rw [Fin.prod_univ_eq_prod_range fun j ↦ (B ∘ₗ ι.toLinearMap).singularValues j] at hQ
  -- Horn's inequality for `A` and `B ι`.
  have hHorn := prod_singularValues_comp_le A (B ∘ₗ ι.toLinearMap) k
  rw [prod_mul_distrib, ← comp_assoc] at hHorn
  have hsq : (∏ j, T.singularValues (i j)) ^ 2 ≤
      ((∏ j, B.singularValues (i j)) * ∏ j ∈ Finset.range k, A.singularValues j) ^ 2 := by
    calc (∏ j, T.singularValues (i j)) ^ 2
        ≤ (∏ j ∈ Finset.range k, (T ∘ₗ ι.toLinearMap).singularValues j) ^ 2 := hP
      _ ≤ ((∏ j ∈ Finset.range k, A.singularValues j) *
            ∏ j ∈ Finset.range k, (B ∘ₗ ι.toLinearMap).singularValues j) ^ 2 :=
          pow_le_pow_left₀ (prod_nonneg fun j _ ↦ singularValues_nonneg _ j) hHorn 2
      _ ≤ (∏ j ∈ Finset.range k, A.singularValues j) ^ 2 * (∏ j, B.singularValues (i j)) ^ 2 := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left hQ (sq_nonneg _)
      _ = _ := by ring
  exact (pow_le_pow_iff_left₀ (prod_nonneg fun j _ ↦ T.singularValues_nonneg _) hR
    two_ne_zero).1 hsq

/-- **The Gelfand–Naimark inequality, with the indices on the left factor.** For
`B : E →ₗ[𝕜] F`, `A : F →ₗ[𝕜] G` and indices `i 0 < ⋯ < i (k-1)`,
`∏ⱼ s_{i j}(A B) ≤ ∏ⱼ s_{i j}(A) · ∏_{j < k} sⱼ(B)`. -/
theorem prod_singularValues_comp_le_of_strictMono_left (A : F →ₗ[𝕜] G) (B : E →ₗ[𝕜] F) {k : ℕ}
    {i : Fin k → ℕ} (hi : StrictMono i) :
    ∏ j, (A ∘ₗ B).singularValues (i j) ≤
      (∏ j, A.singularValues (i j)) * ∏ j ∈ Finset.range k, B.singularValues j := by
  simpa only [← adjoint_comp, singularValues_adjoint] using
    prod_singularValues_comp_le_of_strictMono (adjoint B) (adjoint A) hi

end LinearMap
