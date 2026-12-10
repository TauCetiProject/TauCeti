/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.EigenvalueInequalities.Wielandt
public import TauCeti.Analysis.InnerProductSpace.SingularValues
public import TauCeti.Analysis.InnerProductSpace.SingularValues.Compression

/-!
# The Gelfand–Naimark inequalities

For linear maps `A : F →ₗ[𝕜] G` and `B : E →ₗ[𝕜] F` between finite-dimensional inner product
spaces and indices `i₀ < ⋯ < i_{k-1}`, the Gelfand–Naimark inequalities bound a product of
arbitrarily chosen singular values of `A B`:
`∏ⱼ σ_{iⱼ}(A B) ≤ ∏ⱼ σ_{iⱼ}(B) · ∏_{j < k} σⱼ(A)` and
`∏ⱼ σ_{iⱼ}(A B) ≤ ∏ⱼ σ_{iⱼ}(A) · ∏_{j < k} σⱼ(B)`.
For `iⱼ = j` the first is Horn's product inequality `LinearMap.prod_singularValues_comp_le`; for
general indices the products of singular values of `A B` it controls are the multiplicative
counterparts of Lidskii's sums `∑ⱼ λ_{iⱼ}`, and they are the input to Lidskii's log-majorization of
the eigenvalues of products of positive operators.

The singular values `σⱼ(C)` of `C : E →ₗ[𝕜] H` are the square roots of the eigenvalues of `C† C`,
so we apply Wielandt's principle for compressions
(`LinearMap.IsSymmetric.wielandt_minimax_compression`) with `Φ (μ) = ∏ⱼ √μⱼ`, to `(A B)† (A B)`
and to `B† B`. The compression of `C† C` to the span `X` of an orthonormal family is
`(C ι)† (C ι)` for the inclusion `ι : X → E`, so `Φ` of its eigenvalues is the product of the
singular values of `C ι`. One flag serves both operators: the eigenvector flag of `(A B)† (A B)`
gives `∏ⱼ σ_{iⱼ}(A B) ≤ ∏_{j < k} σⱼ(A B ι)` for every family in it, and on that flag some
orthonormal family has `∏_{j < k} σⱼ(B ι) ≤ ∏ⱼ σ_{iⱼ}(B)`. Horn's product inequality for `A` and
`B ι` joins the two. The second inequality is the first one for the adjoints.

## Main statements

* `LinearMap.prod_singularValues_comp_le_of_strictMono`:
  `∏ⱼ σ_{iⱼ}(A B) ≤ ∏ⱼ σ_{iⱼ}(B) · ∏_{j < k} σⱼ(A)`.
* `LinearMap.prod_singularValues_comp_le_of_strictMono'`:
  `∏ⱼ σ_{iⱼ}(A B) ≤ ∏ⱼ σ_{iⱼ}(A) · ∏_{j < k} σⱼ(B)`.

## References

* R. Bhatia, *Matrix Analysis*, Springer GTM 169 (1997), Thm III.4.5, (III.17)–(III.18),
  pp. 71–72.
* A. W. Marshall, I. Olkin and B. C. Arnold, *Inequalities: Theory of Majorization and Its
  Applications*, 2nd ed., Springer, 2011, 9.H.1.c, p. 340.
-/

public section

open Module Finset
open scoped InnerProductSpace

namespace LinearMap

variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [FiniteDimensional 𝕜 G]

/-- **Gelfand–Naimark.** For `A : F →ₗ[𝕜] G`, `B : E →ₗ[𝕜] F` and indices
`i 0 < ⋯ < i (k-1)`, `∏ⱼ σ_{i j}(A B) ≤ ∏ⱼ σ_{i j}(B) · ∏_{j < k} σⱼ(A)`. Indices from
`dim E` on give `0` on the left. -/
theorem prod_singularValues_comp_le_of_strictMono (A : F →ₗ[𝕜] G) (B : E →ₗ[𝕜] F) {k : ℕ}
    {i : Fin k → ℕ} (hi : StrictMono i) :
    ∏ j, (A ∘ₗ B).singularValues (i j) ≤
      (∏ j, B.singularValues (i j)) * ∏ j ∈ Finset.range k, A.singularValues j := by
  have hB0 : 0 ≤ ∏ j, B.singularValues (i j) := prod_nonneg fun j _ ↦ B.singularValues_nonneg _
  have hA0 : 0 ≤ ∏ j ∈ Finset.range k, A.singularValues j :=
    prod_nonneg fun j _ ↦ A.singularValues_nonneg _
  by_cases hik : ∃ j, finrank 𝕜 E ≤ i j
  · obtain ⟨j, hj⟩ := hik
    rw [prod_eq_zero (mem_univ j) ((A ∘ₗ B).singularValues_of_finrank_le hj)]
    exact mul_nonneg hB0 hA0
  push Not at hik
  -- The indices as elements of `Fin (dim E)`, and `Φ (μ) = ∏ⱼ √μⱼ`, monotone on all tuples.
  set i' : Fin k → Fin (finrank 𝕜 E) := fun j ↦ ⟨i j, hik j⟩
  have hi' : StrictMono i' := fun _ _ h ↦ hi h
  have hΦ : MonotoneOn (fun μ : Fin k → ℝ ↦ ∏ j, √(μ j)) (Set.univ.pi fun _ ↦ Set.Ici 0) :=
    fun _ _ _ _ h ↦ prod_le_prod₀ (fun _ _ ↦ Real.sqrt_nonneg _)
      fun j _ ↦ Real.sqrt_le_sqrt (h j)
  -- The eigenvector flag `M` of `(A B)† (A B)`, and an orthonormal family `x` on it that is
  -- extremal for `B† B`.
  obtain ⟨M, hM, hMd, hlow⟩ := ((A ∘ₗ B).isSymmetric_adjoint_comp_self.wielandt_minimax_compression
    rfl hi' ((A ∘ₗ B).isPositive_adjoint_comp_self.nonneg_eigenvalues rfl) hΦ).1
  obtain ⟨x, hx, hxM, hup⟩ := (B.isSymmetric_adjoint_comp_self.wielandt_minimax_compression rfl
    hi' (B.isPositive_adjoint_comp_self.nonneg_eigenvalues rfl) hΦ).2 M hM hMd
  set X := Submodule.span 𝕜 (Set.range x)
  have hX : finrank 𝕜 X = k := by rw [finrank_span_eq_card hx.linearIndependent, Fintype.card_fin]
  have hxX : ∀ j, x j ∈ LinearMap.range X.subtypeₗᵢ.toLinearMap := fun j ↦ by
    simpa using Submodule.subset_span (Set.mem_range_self j)
  -- The compression of `C† C` to `X` is `(C ι)† (C ι)` for the inclusion `ι : X → E`.
  have h1 := hlow x hx.linearIndependent hxM X _
    (A ∘ₗ B ∘ₗ X.subtype).isSymmetric_adjoint_comp_self hX X.subtypeₗᵢ
    (fun y ↦ by simp [adjoint_inner_left]) hxX
  have h2 := hup X _ (B ∘ₗ X.subtype).isSymmetric_adjoint_comp_self hX X.subtypeₗᵢ
    (fun y ↦ by simp [adjoint_inner_left]) hxX
  -- `Φ` of the eigenvalues of `C† C` is a product of singular values of `C`.
  simp only [← singularValues_fin] at h1 h2
  rw [Fin.prod_univ_eq_prod_range (fun j ↦ (A ∘ₗ B ∘ₗ X.subtype).singularValues j)] at h1
  rw [Fin.prod_univ_eq_prod_range (fun j ↦ (B ∘ₗ X.subtype).singularValues j)] at h2
  -- Horn's product inequality for `A` and `B ι` joins the two bounds.
  calc ∏ j, (A ∘ₗ B).singularValues (i j)
      ≤ ∏ j ∈ Finset.range k, (A ∘ₗ B ∘ₗ X.subtype).singularValues j := h1
    _ ≤ ∏ j ∈ Finset.range k, A.singularValues j * (B ∘ₗ X.subtype).singularValues j :=
      prod_singularValues_comp_le A _ k
    _ = (∏ j ∈ Finset.range k, (B ∘ₗ X.subtype).singularValues j) *
          ∏ j ∈ Finset.range k, A.singularValues j := by
      rw [prod_mul_distrib, mul_comm]
    _ ≤ (∏ j, B.singularValues (i j)) * ∏ j ∈ Finset.range k, A.singularValues j :=
      mul_le_mul_of_nonneg_right h2 hA0

/-- **Gelfand–Naimark, with the indices on the left factor.** For `A : F →ₗ[𝕜] G`,
`B : E →ₗ[𝕜] F` and indices `i 0 < ⋯ < i (k-1)`,
`∏ⱼ σ_{i j}(A B) ≤ ∏ⱼ σ_{i j}(A) · ∏_{j < k} σⱼ(B)`. -/
theorem prod_singularValues_comp_le_of_strictMono' (A : F →ₗ[𝕜] G) (B : E →ₗ[𝕜] F) {k : ℕ}
    {i : Fin k → ℕ} (hi : StrictMono i) :
    ∏ j, (A ∘ₗ B).singularValues (i j) ≤
      (∏ j, A.singularValues (i j)) * ∏ j ∈ Finset.range k, B.singularValues j := by
  simpa only [← adjoint_comp, singularValues_adjoint] using
    prod_singularValues_comp_le_of_strictMono (adjoint B) (adjoint A) hi

end LinearMap
