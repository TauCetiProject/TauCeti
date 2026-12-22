/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.EvenToOdd
public import TauCeti.Analysis.InnerProductSpace.TensorProduct.GradedTensorSum.Index
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.HermitianDilation
public import TauCeti.MeasureTheory.Function.LpSection.ExternalTensor.GradedTensorSum
import TauCeti.Analysis.InnerProductSpace.Spectral.BlockSum
import TauCeti.Analysis.InnerProductSpace.TensorProduct.Completion.Equiv
import TauCeti.Analysis.InnerProductSpace.TensorProduct.GradedTensorSum.Core
import TauCeti.Analysis.InnerProductSpace.TensorProduct.GradedTensorSum.GraphSpace
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Solvability
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Spectrum

/-!
# The product `D_P ⊗ 1 + Γ ⊗ D_Q` of two elliptic operators

Let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of order `m > 0`
between Hermitian bundles over a compact manifold `M`, with an elliptic formal adjoint `P'`, and
`Q : Γ(E₂) → Γ(F₂)` one of order `m₂ > 0` over a compact manifold `N`, with an elliptic formal
adjoint `Q'`. Their Hermitian dilations

`D_P = [[0, P'], [P, 0]]` on `L²(E) ⊕ L²(F)`, `D_Q = [[0, Q'], [Q, 0]]` on `L²(E₂) ⊕ L²(F₂)`

(`LinearPMap.hermitianDilation` of the realizations `TauCeti.sectionChartSobolevRealization`) are
self-adjoint with compact resolvent, so they have Hilbert bases of eigenvectors with real
eigenvalues. Atiyah and Singer combine them, with the grading `Γ = 1 ⊕ -1` of `L²(E) ⊕ L²(F)`,
into the self-adjoint operator

`D = D_P ⊗ 1 + Γ ⊗ D_Q`

on the completed Hilbert tensor product `(L²(E) ⊕ L²(F)) ⊗̂ (L²(E₂) ⊕ L²(F₂))`
(`HilbertBasis.gradedTensorSum`), whose square is `D_P² ⊗ 1 + 1 ⊗ D_Q²`
(`HilbertBasis.gradedTensorSum_apply_gradedTensorSum`). It is built from the eigenbases, and does
not depend on them (`HilbertBasis.gradedTensorSum_eq_gradedTensorSum`). This file identifies it
with the operator of `P` and `Q` on smooth sections.

* **Action on smooth sections.** For smooth sections `u₀` of `E`, `u₁` of `F`, `v₀` of `E₂` and
  `v₁` of `F₂`, `D` sends `(u₀, u₁) ⊗ (v₀, v₁)` to
  `(P' u₁, P u₀) ⊗ (v₀, v₁) + (u₀, -u₁) ⊗ (Q' v₁, Q v₀)`
  (`TauCeti.coe_tmul_toLp_mem_graph_gradedTensorSum`).
* **Smooth sections are a core.** `D` is the closure of its restriction to the finite sums of these
  pure tensors of smooth sections
  (`TauCeti.IsSectionClassicalElliptic.hasCore_gradedTensorSum_hermitianDilation`), since pairs of
  smooth sections are cores of `D_P` and `D_Q`
  (`TauCeti.IsSectionClassicalElliptic.hasCore_hermitianDilation_sectionChartSobolevRealization`).
* **Compact resolvent.** `D` has compact resolvent
  (`TauCeti.IsSectionClassicalElliptic.hasCompactResolvent_gradedTensorSum_hermitianDilation`).
* **The graph domain.** The domain of `D` is the intersection of
  `(H^m(M; E) ⊕ H^m(M; F)) ⊗̂ (L²(E₂) ⊕ L²(F₂))` and
  `(L²(E) ⊕ L²(F)) ⊗̂ (H^{m₂}(N; E₂) ⊕ H^{m₂}(N; F₂))` inside the completed tensor product of the
  `L²` spaces
  (`TauCeti.IsSectionClassicalElliptic.mem_domain_gradedTensorSum_hermitianDilation_iff`).
  Indeed the domain of `D` is the intersection of `G_P ⊗̂ (L²(E₂) ⊕ L²(F₂))` and
  `(L²(E) ⊕ L²(F)) ⊗̂ G_Q` for the graph spaces `G_P` and `G_Q` of `D_P` and `D_Q`
  (`HilbertBasis.mem_gradedTensorSum_domain_iff_mem_range_and_mem_range`), and these graph spaces
  are isomorphic to the Sobolev spaces, compatibly with the inclusions in `L²`
  (`exists_continuousLinearEquiv_graphSpace_hermitianDilation_sectionChartSobolevRealization` in the
  namespace `TauCeti.IsSectionClassicalElliptic`).
  The graph norm of `D` is computed in the partial graph spaces by
  `HilbertBasis.norm_sq_add_norm_sq_eq_two_mul_norm_sq_add_norm_gradedTensorSum_apply_sq`, so it
  is equivalent to the norm of this intersection of partial Sobolev spaces: there is `C > 0` with
  `‖x‖² + ‖y‖² ≤ C (‖u‖² + ‖D u‖²)` and `‖u‖² + ‖D u‖² ≤ C (‖x‖² + ‖y‖²)` whenever `x` and `y`
  in the two partial Sobolev spaces both map to `u`
  (`exists_pos_forall_norm_sq_add_norm_sq_le_and_le_gradedTensorSum_hermitianDilation` in the
  namespace `TauCeti.IsSectionClassicalElliptic`).
  For operators of order `1`, the graph norm of `D` on finite sums of pure tensors of smooth
  sections is equivalent to the norm of `H¹` on `M × N` of their four blocks
  (`exists_pos_forall_norm_sectionChartReading_sq_le_and_le_gradedTensorSum_hermitianDilation` in
  the namespace `TauCeti.IsSectionClassicalElliptic`, in
  `TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.GradedTensorSum.ProductSobolev`).
* **The product formula.** The kernel of `D` is finite-dimensional and invariant under the total
  grading `Γ ⊗ Γ₂`, and its graded dimension is the product of the indices of `P` and `Q`:

  `dim (ker D)₊ - dim (ker D)₋ = ind P · ind Q`

  for the extensions `P : H^s(M; E) → H^{s - m}(M; F)` and `Q : H^{s₂}(N; E₂) → H^{s₂ - m₂}(N; F₂)`,
  for all real `s` and `s₂`
  (`TauCeti.IsSectionClassicalElliptic.finrank_ker_gradedTensorSum_inf_eigenspace_sub`). This is the
  product formula of Atiyah and Singer, §9, for the kernel of `D`, whose even and odd parts are the
  kernels of the even-to-odd block of `D` and of its adjoint.
* **The even-to-odd block.** `D` is odd for `Γ ⊗ Γ₂`, so it restricts to the even-to-odd block
  `D⁺ : dom D ∩ (L²(E ⊕ F) ⊗̂ L²(E₂ ⊕ F₂))₊ → (L²(E ⊕ F) ⊗̂ L²(E₂ ⊕ F₂))₋`, with the graph norm of
  `D` on its source (`LinearPMap.evenToOddPart`). Since `D` is self-adjoint with compact resolvent,
  `D⁺` is a Fredholm operator
  (`TauCeti.IsSectionClassicalElliptic.isFredholm_evenToOddPart_gradedTensorSum_hermitianDilation`)
  whose kernel and cokernel are the even and odd parts of `ker D`, so that

  `index D⁺ = ind P · ind Q`

  (`TauCeti.IsSectionClassicalElliptic.index_evenToOddPart_gradedTensorSum_hermitianDilation`).

* **On the sections of the external tensor products.** The Hilbert tensor product of the two
  direct sums splits into the four completed tensor products of the summands, each of which
  `TauCeti.LpSection.completedTensorProdEquiv` identifies with the `L²` sections of an external
  tensor product `E ⊠ E₂`, `F ⊠ F₂`, `F ⊠ E₂` or `E ⊠ F₂` over `M × N`. Read there, the even-to-odd
  block of `D` is an operator
  `K : L²(E ⊠ E₂) ⊕ L²(F ⊠ F₂) → L²(F ⊠ E₂) ⊕ L²(E ⊠ F₂)`
  (`HilbertBasis.lpSectionExternalProductBlock`) which sends `(u₀ ⊠ v₀, u₁ ⊠ v₁)`, for smooth
  sections, to `(P u₀ ⊠ v₀ - u₁ ⊠ Q' v₁, u₀ ⊠ Q v₀ + P' u₁ ⊠ v₁)`
  (`TauCeti.prodTmul_toLp_mem_graph_lpSectionExternalProductBlock`), and

  `dim ker K - dim ker K† = ind P · ind Q`

  (`TauCeti.IsSectionClassicalElliptic.finrank_ker_lpSectionExternalProductBlock_sub`).

## Main results

* `TauCeti.coe_tmul_toLp_mem_graph_gradedTensorSum`: `D` on pure tensors of smooth sections.
* `TauCeti.IsSectionClassicalElliptic.hasCore_gradedTensorSum_hermitianDilation`: pure tensors of
  smooth sections span a core of `D`.
* `TauCeti.IsSectionClassicalElliptic.hasCompactResolvent_gradedTensorSum_hermitianDilation`: `D`
  has compact resolvent.
* `TauCeti.IsSectionClassicalElliptic.mem_domain_gradedTensorSum_hermitianDilation_iff`: the
  domain of `D` is the intersection of the two amplified Sobolev spaces.
* `exists_pos_forall_norm_sq_add_norm_sq_le_and_le_gradedTensorSum_hermitianDilation` in the
  namespace `TauCeti.IsSectionClassicalElliptic`: the graph norm of `D` is equivalent to the norm
  of that intersection.
* `TauCeti.IsSectionClassicalElliptic.finrank_ker_gradedTensorSum_inf_eigenspace_sub`: the graded
  dimension of `ker D` is `ind P · ind Q`.
* `TauCeti.IsSectionClassicalElliptic.isFredholm_graphSnd_gradedTensorSum_hermitianDilation`: `D`
  is Fredholm on its graph space.
* `TauCeti.IsSectionClassicalElliptic.isFredholm_evenToOddPart_gradedTensorSum_hermitianDilation`:
  the even-to-odd block `D⁺` of `D` is Fredholm.
* `TauCeti.IsSectionClassicalElliptic.index_evenToOddPart_gradedTensorSum_hermitianDilation`: its
  index is `ind P · ind Q`.
* `TauCeti.prodTmul_toLp_mem_graph_lpSectionExternalProductBlock`: the even-to-odd block on the
  `L²` sections of the external tensor products, on pointwise tensors of smooth sections.
* `TauCeti.IsSectionClassicalElliptic.finrank_ker_lpSectionExternalProductBlock_sub`: its kernel
  and the kernel of its adjoint differ in dimension by `ind P · ind Q`.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §9, pp. 526–530 (the product `D_P ⊗ 1 + Γ ⊗ D_Q` of two elliptic operators and the
  multiplicativity of the index).
* M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*, Academic
  Press, 1980, §VIII.10 (tensor products of unbounded operators).
-/

public section

noncomputable section

open Bundle MeasureTheory OpenPartialHomeomorph UniformSpace
open scoped ContDiff Manifold Distributions InnerProductSpace LinearPMap TensorProduct

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ] {hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm W F]
  {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
  {ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet}
  {b : Module.Basis κ ℂ V}
  {hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1}
  {hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1}
  {ι' κ' : Type*} [Fintype ι'] [Fintype κ'] {e' : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)}
  {t' : ι' → Trivialization W (π W F)} [∀ j, MemTrivializationAtlas (t' j)]
  {χ : ι' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet}
  {b' : Module.Basis κ' ℂ W}
  {hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1}
  {hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1}
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {P' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {m : ℝ} {hm : 0 ≤ m}

variable {n₂ : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (CoordinateSpace n₂) N]
  [T2Space N] [IsManifold 𝓘(ℝ, CoordinateSpace n₂) ∞ N] [CompactSpace N]
  [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N] {ν : Measure N}
  [IsFiniteMeasure ν] {hν : HasSmoothPositiveDensity (CoordinateSpace n₂) ν}
  {V₂ : Type*} [NormedAddCommGroup V₂] [NormedSpace ℂ V₂] [FiniteDimensional ℂ V₂]
  {E₂ : N → Type*} [TopologicalSpace (TotalSpace V₂ E₂)] [∀ x, NormedAddCommGroup (E₂ x)]
  [∀ x, InnerProductSpace ℂ (E₂ x)] [FiberBundle V₂ E₂] [VectorBundle ℝ V₂ E₂]
  [VectorBundle ℂ V₂ E₂]
  [ContMDiffVectorBundle ∞ V₂ E₂ 𝓘(ℝ, CoordinateSpace n₂)] [ContinuousFiberNorm V₂ E₂]
  {W₂ : Type*} [NormedAddCommGroup W₂] [NormedSpace ℂ W₂] [FiniteDimensional ℂ W₂]
  {F₂ : N → Type*} [TopologicalSpace (TotalSpace W₂ F₂)] [∀ x, NormedAddCommGroup (F₂ x)]
  [∀ x, InnerProductSpace ℂ (F₂ x)] [FiberBundle W₂ F₂] [VectorBundle ℝ W₂ F₂]
  [VectorBundle ℂ W₂ F₂]
  [ContMDiffVectorBundle ∞ W₂ F₂ 𝓘(ℝ, CoordinateSpace n₂)] [ContinuousFiberNorm W₂ F₂]
  {ι₂ κ₂ : Type*} [Fintype ι₂] [Fintype κ₂]
  {e₂ : ι₂ → OpenPartialHomeomorph N (CoordinateSpace n₂)}
  {he₂ : ∀ i, e₂ i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n₂) ∞ N}
  {ψ₂ : ∀ i, 𝓓(⟨(e₂ i).target, (e₂ i).open_target⟩, ℝ)}
  {t₂ : ι₂ → Trivialization V₂ (π V₂ E₂)} [∀ i, MemTrivializationAtlas (t₂ i)]
  {ρ₂ : ι₂ → C^∞⟮𝓘(ℝ, CoordinateSpace n₂), N; ℝ⟯} {hρ₂ : ∀ i, tsupport (ρ₂ i) ⊆ (t₂ i).baseSet}
  {b₂ : Module.Basis κ₂ ℂ V₂}
  {hψ₂ : ∀ x, ∑ i, (e₂ i).cutoffPullback (he₂ i) (ψ₂ i) 1 x = 1}
  {hρψ₂ : ∀ i, ∀ y ∈ tsupport (ψ₂ i), ρ₂ i ((e₂ i).symm y) = 1}
  {ι₂' κ₂' : Type*} [Fintype ι₂'] [Fintype κ₂']
  {e₂' : ι₂' → OpenPartialHomeomorph N (CoordinateSpace n₂)}
  {he₂' : ∀ j, e₂' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n₂) ∞ N}
  {φ₂ : ∀ j, 𝓓(⟨(e₂' j).target, (e₂' j).open_target⟩, ℝ)}
  {t₂' : ι₂' → Trivialization W₂ (π W₂ F₂)} [∀ j, MemTrivializationAtlas (t₂' j)]
  {χ₂ : ι₂' → C^∞⟮𝓘(ℝ, CoordinateSpace n₂), N; ℝ⟯} {hχ₂ : ∀ j, tsupport (χ₂ j) ⊆ (t₂' j).baseSet}
  {b₂' : Module.Basis κ₂' ℂ W₂}
  {hφ₂ : ∀ x, ∑ j, (e₂' j).cutoffPullback (he₂' j) (φ₂ j) 1 x = 1}
  {hχφ₂ : ∀ j, ∀ y ∈ tsupport (φ₂ j), χ₂ j ((e₂' j).symm y) = 1}
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₂, F₂⟯}
  {Q' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₂, F₂⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯}
  {m₂ : ℝ} {hm₂ : 0 ≤ m₂}

-- Hilbert bases `v` and `w` of eigenvectors of the Hermitian dilations `D_P` and `D_Q`, with real
-- eigenvalues `λ` and `μ`.
variable {ιv ιw : Type*}
  {v : HilbertBasis ιv ℂ (WithLp 2 (LpSection ℂ V E 2 μ × LpSection ℂ W F 2 μ))} {lam : ιv → ℝ}
  (hv : ∀ i, ∃ hi : v i ∈ (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ
      b' hφ hχφ P hm).hermitianDilation.domain,
    (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P
      hm).hermitianDilation ⟨v i, hi⟩ = (lam i : ℂ) • v i)
  {w : HilbertBasis ιw ℂ (WithLp 2 (LpSection ℂ V₂ E₂ 2 ν × LpSection ℂ W₂ F₂ 2 ν))}
  {mu : ιw → ℝ}
  (hw : ∀ j, ∃ hj : w j ∈ (sectionChartSobolevRealization hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂'
      φ₂ t₂' χ₂ hχ₂ b₂' hφ₂ hχφ₂ Q hm₂).hermitianDilation.domain,
    (sectionChartSobolevRealization hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂' φ₂ t₂' χ₂ hχ₂ b₂' hφ₂
      hχφ₂ Q hm₂).hermitianDilation ⟨w j, hj⟩ = (mu j : ℂ) • w j)

include hv hw

/-- **`D_P ⊗ 1 + Γ ⊗ D_Q` on smooth sections.** Let `P'` and `Q'` be classical formal adjoints of
the classical pseudodifferential operators `P : Γ(E) → Γ(F)` and `Q : Γ(E₂) → Γ(F₂)`, of the same
orders. For smooth sections `u₀` of `E`, `u₁` of `F`, `v₀` of `E₂` and `v₁` of `F₂`, the graded
tensor sum `D = D_P ⊗ 1 + Γ ⊗ D_Q` of the Hermitian dilations of their realizations sends
`(u₀, u₁) ⊗ (v₀, v₁)` to `(P' u₁, P u₀) ⊗ (v₀, v₁) + (u₀, -u₁) ⊗ (Q' v₁, Q v₀)`, for any
eigenbases of `D_P` and `D_Q`. -/
theorem coe_tmul_toLp_mem_graph_gradedTensorSum
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m₂)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m₂)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂ν = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂ν)
    (u₀ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (u₁ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
    (v₀ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯) (v₁ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₂, F₂⟯) :
    (((WithLp.toLp 2 (ContMDiffSection.toLp 2 μ u₀, ContMDiffSection.toLp 2 μ u₁) ⊗ₜ[ℂ]
          WithLp.toLp 2 (ContMDiffSection.toLp 2 ν v₀, ContMDiffSection.toLp 2 ν v₁) :
            WithLp 2 (LpSection ℂ V E 2 μ × LpSection ℂ W F 2 μ) ⊗[ℂ]
              WithLp 2 (LpSection ℂ V₂ E₂ 2 ν × LpSection ℂ W₂ F₂ 2 ν)) :
          Completion _),
      ((WithLp.toLp 2 (ContMDiffSection.toLp 2 μ (P' u₁), ContMDiffSection.toLp 2 μ (P u₀)) ⊗ₜ[ℂ]
            WithLp.toLp 2 (ContMDiffSection.toLp 2 ν v₀, ContMDiffSection.toLp 2 ν v₁) +
          WithLp.toLp 2 (ContMDiffSection.toLp 2 μ u₀, -ContMDiffSection.toLp 2 μ u₁) ⊗ₜ[ℂ]
            WithLp.toLp 2 (ContMDiffSection.toLp 2 ν (Q' v₁), ContMDiffSection.toLp 2 ν (Q v₀)) :
            WithLp 2 (LpSection ℂ V E 2 μ × LpSection ℂ W F 2 μ) ⊗[ℂ]
              WithLp 2 (LpSection ℂ V₂ E₂ 2 ν × LpSection ℂ W₂ F₂ 2 ν)) :
          Completion _)) ∈
      (v.gradedTensorSum w lam mu ((ContinuousLinearMap.id ℂ (LpSection ℂ V E 2 μ)).withLpProdMap 2
        (-ContinuousLinearMap.id ℂ (LpSection ℂ W F 2 μ)))).graph := by
  have h := HilbertBasis.coe_tmul_mem_graph_gradedTensorSum_of_isFormalAdjoint
    (Γ := (ContinuousLinearMap.id ℂ (LpSection ℂ V E 2 μ)).withLpProdMap 2
      (-ContinuousLinearMap.id ℂ (LpSection ℂ W F 2 μ)))
    (LinearPMap.isFormalAdjoint_hermitianDilation
      (dense_domain_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ
        P hm)) hv
    (LinearPMap.isFormalAdjoint_hermitianDilation
      (dense_domain_sectionChartSobolevRealization hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂' φ₂ t₂' χ₂
        hχ₂ b₂' hφ₂ hχφ₂ Q hm₂)) hw
    ⟨WithLp.toLp 2 (ContMDiffSection.toLp 2 μ u₀, ContMDiffSection.toLp 2 μ u₁),
      LinearPMap.mem_hermitianDilation_domain.2
      ⟨toLp_mem_domain_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ
          hχφ P hm u₀,
        (sectionChartSobolevRealization_le_adjoint hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ
          hχφ hm hP hP' hPP').1
          (toLp_mem_domain_sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ
            b hψ hρψ P' hm u₁)⟩⟩
    ⟨WithLp.toLp 2 (ContMDiffSection.toLp 2 ν v₀, ContMDiffSection.toLp 2 ν v₁),
      LinearPMap.mem_hermitianDilation_domain.2
      ⟨toLp_mem_domain_sectionChartSobolevRealization hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂' φ₂ t₂'
          χ₂ hχ₂ b₂' hφ₂ hχφ₂ Q hm₂ v₀,
        (sectionChartSobolevRealization_le_adjoint hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂' φ₂ t₂' χ₂
          hχ₂ b₂' hφ₂ hχφ₂ hm₂ hQ hQ' hQQ').1
          (toLp_mem_domain_sectionChartSobolevRealization hν he₂' φ₂ t₂' χ₂ hχ₂ b₂' hφ₂ hχφ₂ he₂
            ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ Q' hm₂ v₁)⟩⟩
  rw [hermitianDilation_sectionChartSobolevRealization_toLp hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ
      b' hφ hχφ hm hP hP' hPP' u₀ u₁,
    hermitianDilation_sectionChartSobolevRealization_toLp hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂' φ₂
      t₂' χ₂ hχ₂ b₂' hφ₂ hχφ₂ hm₂ hQ hQ' hQQ' v₀ v₁] at h
  simpa only [ContinuousLinearMap.withLpProdMap_apply, ContinuousLinearMap.id_apply,
    neg_apply, WithLp.toLp_fst, WithLp.toLp_snd] using h

/-- **Compact resolvent of `D_P ⊗ 1 + Γ ⊗ D_Q`.** Let `E` and `E₂` carry smooth Hermitian metrics,
and let `P : Γ(E) → Γ(F)` and `Q : Γ(E₂) → Γ(F₂)` be elliptic classical pseudodifferential operators
of positive orders with elliptic classical formal adjoints `P'` and `Q'`. The graded tensor sum
`D = D_P ⊗ 1 + Γ ⊗ D_Q` of the Hermitian dilations of their realizations has compact resolvent. -/
theorem IsSectionClassicalElliptic.hasCompactResolvent_gradedTensorSum_hermitianDilation
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hP'e : IsSectionClassicalElliptic m P')
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ) (hm₀ : 0 < m)
    (hE₂ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₂ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ V₂ E₂)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m₂)
    (hQe : IsSectionClassicalElliptic m₂ Q)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m₂)
    (hQ'e : IsSectionClassicalElliptic m₂ Q')
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂ν = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂ν) (hm₂₀ : 0 < m₂) :
    (v.gradedTensorSum w lam mu ((ContinuousLinearMap.id ℂ (LpSection ℂ V E 2 μ)).withLpProdMap 2
      (-ContinuousLinearMap.id ℂ (LpSection ℂ W F 2 μ)))).HasCompactResolvent := by
  have hS := (hPe.isSelfAdjoint_hermitianDilation_sectionChartSobolevRealization hμ he ψ t ρ hρ b
    hψ hρψ he' φ t' χ hχ b' hφ hχφ hm hP).eq_diagonalPMap hv
  have hT := (hQe.isSelfAdjoint_hermitianDilation_sectionChartSobolevRealization hν he₂ ψ₂ t₂ ρ₂
    hρ₂ b₂ hψ₂ hρψ₂ he₂' φ₂ t₂' χ₂ hχ₂ b₂' hφ₂ hχφ₂ hm₂ hQ).eq_diagonalPMap hw
  refine HilbertBasis.hasCompactResolvent_gradedTensorSum
    ContinuousLinearMap.isSelfAdjoint_withLpProdMap_id_neg
    ContinuousLinearMap.withLpProdMap_id_neg_mul_self
    (LinearPMap.eq_neg_of_inner_withLpProdMap_id_neg_ne_zero
      (dense_domain_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ
        P hm) hv) ?_ ?_
  · exact hS ▸ hasCompactResolvent_hermitianDilation_sectionChartSobolevRealization hμ he ψ t ρ hρ b
      hψ hρψ he' φ t' χ hχ b' hφ hχφ hE hP hPe hP' hP'e hPP' hm₀
  · exact hT ▸ hasCompactResolvent_hermitianDilation_sectionChartSobolevRealization hν he₂ ψ₂ t₂ ρ₂
      hρ₂ b₂ hψ₂ hρψ₂ he₂' φ₂ t₂' χ₂ hχ₂ b₂' hφ₂ hχφ₂ hE₂ hQ hQe hQ' hQ'e hQQ' hm₂₀

/-- **Smooth sections are a core of `D_P ⊗ 1 + Γ ⊗ D_Q`.** Let `E` and `E₂` carry smooth Hermitian
metrics, and let `P : Γ(E) → Γ(F)` and `Q : Γ(E₂) → Γ(F₂)` be elliptic classical
pseudodifferential operators with elliptic classical formal adjoints `P'` and `Q'`. The graded
tensor sum `D = D_P ⊗ 1 + Γ ⊗ D_Q` of the Hermitian dilations of their realizations is the closure
of its restriction to the span of the pure tensors `(u₀, u₁) ⊗ (v₀, v₁)` of pairs of classes of
smooth sections. -/
theorem IsSectionClassicalElliptic.hasCore_gradedTensorSum_hermitianDilation
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hP'e : IsSectionClassicalElliptic m P')
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hE₂ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₂ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ V₂ E₂)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m₂)
    (hQe : IsSectionClassicalElliptic m₂ Q)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m₂)
    (hQ'e : IsSectionClassicalElliptic m₂ Q')
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂ν = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂ν) :
    (v.gradedTensorSum w lam mu ((ContinuousLinearMap.id ℂ (LpSection ℂ V E 2 μ)).withLpProdMap 2
      (-ContinuousLinearMap.id ℂ (LpSection ℂ W F 2 μ)))).HasCore
      (Submodule.span ℂ (Set.image2 (fun x y ↦ ((x ⊗ₜ[ℂ] y : _ ⊗[ℂ] _) : Completion _))
        (((LinearMap.range (ContMDiffSection.toLp (I := 𝓘(ℝ, CoordinateSpace n)) (F := V)
            (E := E) 2 μ)).prod
          (LinearMap.range (ContMDiffSection.toLp (I := 𝓘(ℝ, CoordinateSpace n)) (F := W)
            (E := F) 2 μ))).comap (WithLp.linearEquiv 2 ℂ _).toLinearMap :
          Set (WithLp 2 (LpSection ℂ V E 2 μ × LpSection ℂ W F 2 μ)))
        (((LinearMap.range (ContMDiffSection.toLp (I := 𝓘(ℝ, CoordinateSpace n₂)) (F := V₂)
            (E := E₂) 2 ν)).prod
          (LinearMap.range (ContMDiffSection.toLp (I := 𝓘(ℝ, CoordinateSpace n₂)) (F := W₂)
            (E := F₂) 2 ν))).comap (WithLp.linearEquiv 2 ℂ _).toLinearMap :
          Set (WithLp 2 (LpSection ℂ V₂ E₂ 2 ν × LpSection ℂ W₂ F₂ 2 ν))))) :=
  HilbertBasis.hasCore_gradedTensorSum
    (LinearPMap.isFormalAdjoint_hermitianDilation
      (dense_domain_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ
        P hm)) hv
    (LinearPMap.isFormalAdjoint_hermitianDilation
      (dense_domain_sectionChartSobolevRealization hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂' φ₂ t₂' χ₂
        hχ₂ b₂' hφ₂ hχφ₂ Q hm₂)) hw
    ContinuousLinearMap.isSelfAdjoint_withLpProdMap_id_neg
    ContinuousLinearMap.withLpProdMap_id_neg_mul_self
    (LinearPMap.eq_neg_of_inner_withLpProdMap_id_neg_ne_zero
      (dense_domain_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ
        P hm) hv)
    (hPe.hasCore_hermitianDilation_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t'
      χ hχ b' hφ hχφ hm hE hP hP' hP'e hPP')
    (hQe.hasCore_hermitianDilation_sectionChartSobolevRealization hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂
      he₂' φ₂ t₂' χ₂ hχ₂ b₂' hφ₂ hχφ₂ hm₂ hE₂ hQ hQ' hQ'e hQQ')

/-- **The graph domain of `D_P ⊗ 1 + Γ ⊗ D_Q`.** Let `E` and `E₂` carry smooth Hermitian metrics,
and let `P : Γ(E) → Γ(F)` and `Q : Γ(E₂) → Γ(F₂)` be elliptic classical pseudodifferential operators
of orders `m` and `m₂` with elliptic classical formal adjoints `P'` and `Q'`. A vector `u` of
`(L²(E) ⊕ L²(F)) ⊗̂ (L²(E₂) ⊕ L²(F₂))` lies in the domain of the graded tensor sum
`D = D_P ⊗ 1 + Γ ⊗ D_Q` of the Hermitian dilations of their realizations if and only if it lies both
in `(H^m(M; E) ⊕ H^m(M; F)) ⊗̂ (L²(E₂) ⊕ L²(F₂))` and in
`(L²(E) ⊕ L²(F)) ⊗̂ (H^{m₂}(N; E₂) ⊕ H^{m₂}(N; F₂))`, embedded by the amplifications of the
inclusions of the Sobolev spaces in `L²`. This holds for every operator `Γ`. -/
theorem IsSectionClassicalElliptic.mem_domain_gradedTensorSum_hermitianDilation_iff
    (Γ : WithLp 2 (LpSection ℂ V E 2 μ × LpSection ℂ W F 2 μ) →L[ℂ]
      WithLp 2 (LpSection ℂ V E 2 μ × LpSection ℂ W F 2 μ))
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hP'e : IsSectionClassicalElliptic m P')
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hE₂ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₂ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ V₂ E₂)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m₂)
    (hQe : IsSectionClassicalElliptic m₂ Q)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m₂)
    (hQ'e : IsSectionClassicalElliptic m₂ Q')
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂ν = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂ν)
    {u : Completion (WithLp 2 (LpSection ℂ V E 2 μ × LpSection ℂ W F 2 μ) ⊗[ℂ]
      WithLp 2 (LpSection ℂ V₂ E₂ 2 ν × LpSection ℂ W₂ F₂ 2 ν))} :
    u ∈ (v.gradedTensorSum w lam mu Γ).domain ↔
      u ∈ Set.range (ContinuousLinearMap.rTensorCompletion (E := WithLp 2
          (sectionChartSobolevSpace he ψ t ρ hρ b m × sectionChartSobolevSpace he' φ t' χ hχ b' m))
          (WithLp 2 (LpSection ℂ V₂ E₂ 2 ν × LpSection ℂ W₂ F₂ 2 ν))
          ((sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hm).withLpProdMap 2
            (sectionChartSobolevToLpSection μ he' φ t' χ hχ b' hμ hφ hχφ hm))) ∧
        u ∈ Set.range (ContinuousLinearMap.lTensorCompletion (F := WithLp 2
          (sectionChartSobolevSpace he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ m₂ ×
            sectionChartSobolevSpace he₂' φ₂ t₂' χ₂ hχ₂ b₂' m₂))
          (WithLp 2 (LpSection ℂ V E 2 μ × LpSection ℂ W F 2 μ))
          ((sectionChartSobolevToLpSection ν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hν hψ₂ hρψ₂ hm₂).withLpProdMap 2
            (sectionChartSobolevToLpSection ν he₂' φ₂ t₂' χ₂ hχ₂ b₂' hν hφ₂ hχφ₂ hm₂))) := by
  obtain ⟨S, hS⟩ :=
    hPe.exists_continuousLinearEquiv_graphSpace_hermitianDilation_sectionChartSobolevRealization hμ
      he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm hE hP hP' hP'e hPP'
  obtain ⟨T, hT⟩ :=
    hQe.exists_continuousLinearEquiv_graphSpace_hermitianDilation_sectionChartSobolevRealization hν
      he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂' φ₂ t₂' χ₂ hχ₂ b₂' hφ₂ hχφ₂ hm₂ hE₂ hQ hQ' hQ'e hQQ'
  rw [HilbertBasis.mem_gradedTensorSum_domain_iff_mem_range_and_mem_range
    (hPe.isSelfAdjoint_hermitianDilation_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he'
      φ t' χ hχ b' hφ hχφ hm hP) hv
    (hQe.isSelfAdjoint_hermitianDilation_sectionChartSobolevRealization hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂
      hρψ₂ he₂' φ₂ t₂' χ₂ hχ₂ b₂' hφ₂ hχφ₂ hm₂ hQ) hw, ← hS, ← hT]
  refine and_congr ?_ ?_
  · rw [← ContinuousLinearMap.range_rTensorCompletion_comp_continuousLinearEquiv
      (E := WithLp 2 (sectionChartSobolevSpace he ψ t ρ hρ b m ×
        sectionChartSobolevSpace he' φ t' χ hχ b' m)) _ _ S]
  · rw [← ContinuousLinearMap.range_lTensorCompletion_comp_continuousLinearEquiv (F := WithLp 2
      (sectionChartSobolevSpace he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ m₂ ×
        sectionChartSobolevSpace he₂' φ₂ t₂' χ₂ hχ₂ b₂' m₂)) _ _ T]

namespace IsSectionClassicalElliptic

/-- **The graph norm of `D_P ⊗ 1 + Γ ⊗ D_Q` is equivalent to the norm of the partial Sobolev
spaces.** Let `E` and `E₂` carry smooth Hermitian metrics, and let `P : Γ(E) → Γ(F)` and
`Q : Γ(E₂) → Γ(F₂)` be elliptic classical pseudodifferential operators of orders `m` and `m₂` with
elliptic classical formal adjoints `P'` and `Q'`. Up to a constant, the graph norm of the graded
tensor sum `D = D_P ⊗ 1 + Γ ⊗ D_Q` of the Hermitian dilations of their realizations is the norm of
the intersection of `(H^m(M; E) ⊕ H^m(M; F)) ⊗̂ (L²(E₂) ⊕ L²(F₂))` and
`(L²(E) ⊕ L²(F)) ⊗̂ (H^{m₂}(N; E₂) ⊕ H^{m₂}(N; F₂))`, which is the domain of `D`
(`TauCeti.IsSectionClassicalElliptic.mem_domain_gradedTensorSum_hermitianDilation_iff`): there
is `C > 0` such that whenever `x` and `y` in these two spaces are mapped to the vector `u` of the
domain of `D` by the amplifications of the inclusions of the Sobolev spaces in `L²`,

`‖x‖² + ‖y‖² ≤ C (‖u‖² + ‖D u‖²)` and `‖u‖² + ‖D u‖² ≤ C (‖x‖² + ‖y‖²)`. -/
theorem exists_pos_forall_norm_sq_add_norm_sq_le_and_le_gradedTensorSum_hermitianDilation
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hP'e : IsSectionClassicalElliptic m P')
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hE₂ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₂ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ V₂ E₂)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m₂)
    (hQe : IsSectionClassicalElliptic m₂ Q)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m₂)
    (hQ'e : IsSectionClassicalElliptic m₂ Q')
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂ν = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : (v.gradedTensorSum w lam mu
        ((ContinuousLinearMap.id ℂ (LpSection ℂ V E 2 μ)).withLpProdMap 2
          (-ContinuousLinearMap.id ℂ (LpSection ℂ W F 2 μ)))).domain) x y,
      -- The types of `x` and `y` are left to be found from the amplifications: instance search
      -- does not find the norms on the completed tensor products of the Sobolev spaces with the
      -- `L²` spaces when these types are written out.
      ContinuousLinearMap.rTensorCompletion (E := WithLp 2
          (sectionChartSobolevSpace he ψ t ρ hρ b m × sectionChartSobolevSpace he' φ t' χ hχ b' m))
          (WithLp 2 (LpSection ℂ V₂ E₂ 2 ν × LpSection ℂ W₂ F₂ 2 ν))
          ((sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hm).withLpProdMap 2
            (sectionChartSobolevToLpSection μ he' φ t' χ hχ b' hμ hφ hχφ hm)) x =
          (u : Completion (WithLp 2 (LpSection ℂ V E 2 μ × LpSection ℂ W F 2 μ) ⊗[ℂ]
            WithLp 2 (LpSection ℂ V₂ E₂ 2 ν × LpSection ℂ W₂ F₂ 2 ν))) →
      ContinuousLinearMap.lTensorCompletion (F := WithLp 2
          (sectionChartSobolevSpace he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ m₂ ×
            sectionChartSobolevSpace he₂' φ₂ t₂' χ₂ hχ₂ b₂' m₂))
          (WithLp 2 (LpSection ℂ V E 2 μ × LpSection ℂ W F 2 μ))
          ((sectionChartSobolevToLpSection ν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hν hψ₂ hρψ₂ hm₂).withLpProdMap 2
            (sectionChartSobolevToLpSection ν he₂' φ₂ t₂' χ₂ hχ₂ b₂' hν hφ₂ hχφ₂ hm₂)) y =
          (u : Completion (WithLp 2 (LpSection ℂ V E 2 μ × LpSection ℂ W F 2 μ) ⊗[ℂ]
            WithLp 2 (LpSection ℂ V₂ E₂ 2 ν × LpSection ℂ W₂ F₂ 2 ν))) →
      ‖x‖ ^ 2 + ‖y‖ ^ 2 ≤ C * (‖u.val‖ ^ 2 +
        ‖v.gradedTensorSum w lam mu
          ((ContinuousLinearMap.id ℂ (LpSection ℂ V E 2 μ)).withLpProdMap 2
            (-ContinuousLinearMap.id ℂ (LpSection ℂ W F 2 μ))) u‖ ^ 2) ∧
      ‖u.val‖ ^ 2 +
        ‖v.gradedTensorSum w lam mu
          ((ContinuousLinearMap.id ℂ (LpSection ℂ V E 2 μ)).withLpProdMap 2
            (-ContinuousLinearMap.id ℂ (LpSection ℂ W F 2 μ))) u‖ ^ 2 ≤
        C * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  -- The graph spaces of `D_P` and `D_Q` are the Sobolev spaces, compatibly with the inclusions.
  obtain ⟨S, hS⟩ :=
    hPe.exists_continuousLinearEquiv_graphSpace_hermitianDilation_sectionChartSobolevRealization hμ
      he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm hE hP hP' hP'e hPP'
  obtain ⟨T, hT⟩ :=
    hQe.exists_continuousLinearEquiv_graphSpace_hermitianDilation_sectionChartSobolevRealization hν
      he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂' φ₂ t₂' χ₂ hχ₂ b₂' hφ₂ hχφ₂ hm₂ hE₂ hQ hQ' hQ'e hQQ'
  obtain ⟨C, hC, H⟩ := HilbertBasis.exists_pos_forall_norm_sq_add_norm_sq_le_and_le_gradedTensorSum
    (X := WithLp 2 (sectionChartSobolevSpace he ψ t ρ hρ b m ×
      sectionChartSobolevSpace he' φ t' χ hχ b' m))
    (Y := WithLp 2 (sectionChartSobolevSpace he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ m₂ ×
      sectionChartSobolevSpace he₂' φ₂ t₂' χ₂ hχ₂ b₂' m₂))
    (hPe.isSelfAdjoint_hermitianDilation_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he'
      φ t' χ hχ b' hφ hχφ hm hP) hv
    (hQe.isSelfAdjoint_hermitianDilation_sectionChartSobolevRealization hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂
      hρψ₂ he₂' φ₂ t₂' χ₂ hχ₂ b₂' hφ₂ hχφ₂ hm₂ hQ) hw
    ContinuousLinearMap.isSelfAdjoint_withLpProdMap_id_neg
    ContinuousLinearMap.withLpProdMap_id_neg_mul_self
    (LinearPMap.eq_neg_of_inner_withLpProdMap_id_neg_ne_zero
      (dense_domain_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ
        P hm) hv) S T
  refine ⟨C, hC, fun u x y hx hy ↦ H u x y ?_ ?_⟩
  · rwa [← hS] at hx
  · rwa [← hT] at hy

end IsSectionClassicalElliptic

/-- **The product formula for `D_P ⊗ 1 + Γ ⊗ D_Q`.** Let `E`, `F`, `E₂` and `F₂` carry smooth
Hermitian metrics, and let `P : Γ(E) → Γ(F)` and `Q : Γ(E₂) → Γ(F₂)` be elliptic classical
pseudodifferential operators of positive orders `m` and `m₂` with elliptic classical formal
adjoints `P'` and `Q'`. The kernel of the graded tensor sum `D = D_P ⊗ 1 + Γ ⊗ D_Q` of the Hermitian
dilations of their realizations has graded dimension `ind P · ind Q`: for all real `s` and `s₂`,

`dim (ker D)₊ - dim (ker D)₋ = ind (P : H^s → H^{s - m}) · ind (Q : H^{s₂} → H^{s₂ - m₂})`,

for the `±1`-eigenspaces of the total grading `Γ ⊗ Γ₂`, `Γ = 1 ⊕ -1` and `Γ₂ = 1 ⊕ -1`. -/
theorem IsSectionClassicalElliptic.finrank_ker_gradedTensorSum_inf_eigenspace_sub
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hP'e : IsSectionClassicalElliptic m P')
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ) (hm₀ : 0 < m)
    (hE₂ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₂ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ V₂ E₂)
    (hF₂ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F₂ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ W₂ F₂)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m₂)
    (hQe : IsSectionClassicalElliptic m₂ Q)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m₂)
    (hQ'e : IsSectionClassicalElliptic m₂ Q')
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂ν = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂ν) (hm₂₀ : 0 < m₂)
    (s s₂ : ℝ) :
    (Module.finrank ℂ ↥((v.gradedTensorSum w lam mu
          ((ContinuousLinearMap.id ℂ (LpSection ℂ V E 2 μ)).withLpProdMap 2
            (-ContinuousLinearMap.id ℂ (LpSection ℂ W F 2 μ)))).ker ⊓
        Module.End.eigenspace (TensorProduct.mapLCompletion
          ((ContinuousLinearMap.id ℂ (LpSection ℂ V E 2 μ)).withLpProdMap 2
            (-ContinuousLinearMap.id ℂ (LpSection ℂ W F 2 μ)))
          ((ContinuousLinearMap.id ℂ (LpSection ℂ V₂ E₂ 2 ν)).withLpProdMap 2
            (-ContinuousLinearMap.id ℂ (LpSection ℂ W₂ F₂ 2 ν))) :
              Module.End ℂ (Completion (WithLp 2 (LpSection ℂ V E 2 μ × LpSection ℂ W F 2 μ) ⊗[ℂ]
                WithLp 2 (LpSection ℂ V₂ E₂ 2 ν × LpSection ℂ W₂ F₂ 2 ν)))) 1) : ℤ) -
        Module.finrank ℂ ↥((v.gradedTensorSum w lam mu
          ((ContinuousLinearMap.id ℂ (LpSection ℂ V E 2 μ)).withLpProdMap 2
            (-ContinuousLinearMap.id ℂ (LpSection ℂ W F 2 μ)))).ker ⊓
        Module.End.eigenspace (TensorProduct.mapLCompletion
          ((ContinuousLinearMap.id ℂ (LpSection ℂ V E 2 μ)).withLpProdMap 2
            (-ContinuousLinearMap.id ℂ (LpSection ℂ W F 2 μ)))
          ((ContinuousLinearMap.id ℂ (LpSection ℂ V₂ E₂ 2 ν)).withLpProdMap 2
            (-ContinuousLinearMap.id ℂ (LpSection ℂ W₂ F₂ 2 ν))) :
              Module.End ℂ (Completion (WithLp 2 (LpSection ℂ V E 2 μ × LpSection ℂ W F 2 μ) ⊗[ℂ]
                WithLp 2 (LpSection ℂ V₂ E₂ 2 ν × LpSection ℂ W₂ F₂ 2 ν)))) (-1)) =
      (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m)).index *
        (sectionChartSobolevExtension he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ he₂' φ₂ t₂' χ₂ hχ₂ b₂' Q s₂
          (s₂ - m₂)).index := by
  have := (hasCompactResolvent_hermitianDilation_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ
    hρψ he' φ t' χ hχ b' hφ hχφ hE hP hPe hP' hP'e hPP' hm₀).finiteDimensional_ker
  have := (hasCompactResolvent_hermitianDilation_sectionChartSobolevRealization hν he₂ ψ₂ t₂ ρ₂
    hρ₂ b₂ hψ₂ hρψ₂ he₂' φ₂ t₂' χ₂ hχ₂ b₂' hφ₂ hχφ₂ hE₂ hQ hQe hQ' hQ'e hQQ'
    hm₂₀).finiteDimensional_ker
  rw [HilbertBasis.finrank_ker_gradedTensorSum_inf_eigenspace_sub_of_hermitianDilation
      (hPe.isClosed_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ
        hm hP)
      (dense_domain_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ
        P hm)
      (hQe.isClosed_sectionChartSobolevRealization hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂' φ₂ t₂' χ₂
        hχ₂ b₂' hφ₂ hχφ₂ hm₂ hQ)
      (dense_domain_sectionChartSobolevRealization hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂' φ₂ t₂' χ₂
        hχ₂ b₂' hφ₂ hχφ₂ Q hm₂) hv hw,
    hP'e.adjoint_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm
      hE hP hP' hPP',
    hQ'e.adjoint_sectionChartSobolevRealization hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂' φ₂ t₂' χ₂ hχ₂
      b₂' hφ₂ hχφ₂ hm₂ hE₂ hQ hQ' hQQ',
    hPe.finrank_ker_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ
      hP hm,
    hP'e.finrank_ker_sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ
      hP' hm,
    hQe.finrank_ker_sectionChartSobolevRealization hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂' φ₂ t₂' χ₂
      hχ₂ b₂' hφ₂ hχφ₂ hQ hm₂,
    hQ'e.finrank_ker_sectionChartSobolevRealization hν he₂' φ₂ t₂' χ₂ hχ₂ b₂' hφ₂ hχφ₂ he₂ ψ₂ t₂ ρ₂
      hρ₂ b₂ hψ₂ hρψ₂ hQ' hm₂,
    hPe.index_sectionChartSobolevExtension_eq_finrank_sub_finrank hμ hE hF hP hPP' hψ hρψ hφ hχφ s,
    hQe.index_sectionChartSobolevExtension_eq_finrank_sub_finrank hν hE₂ hF₂ hQ hQQ' hψ₂ hρψ₂ hφ₂
      hχφ₂ s₂]

/-- **`D_P ⊗ 1 + Γ ⊗ D_Q` is Fredholm on its graph space.** Let `E` and `E₂` carry smooth Hermitian
metrics, and let `P : Γ(E) → Γ(F)` and `Q : Γ(E₂) → Γ(F₂)` be elliptic classical
pseudodifferential operators of positive orders with elliptic classical formal adjoints `P'` and
`Q'`. The graded tensor sum `D = D_P ⊗ 1 + Γ ⊗ D_Q` of the Hermitian dilations of their
realizations, as a bounded operator from its graph space to the Hilbert tensor product, is
Fredholm, since `D` is self-adjoint with compact resolvent. -/
theorem IsSectionClassicalElliptic.isFredholm_graphSnd_gradedTensorSum_hermitianDilation
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hP'e : IsSectionClassicalElliptic m P')
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ) (hm₀ : 0 < m)
    (hE₂ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₂ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ V₂ E₂)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m₂)
    (hQe : IsSectionClassicalElliptic m₂ Q)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m₂)
    (hQ'e : IsSectionClassicalElliptic m₂ Q')
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂ν = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂ν) (hm₂₀ : 0 < m₂) :
    (v.gradedTensorSum w lam mu ((ContinuousLinearMap.id ℂ (LpSection ℂ V E 2 μ)).withLpProdMap 2
      (-ContinuousLinearMap.id ℂ (LpSection ℂ W F 2 μ)))).graphSnd.IsFredholm :=
  (HilbertBasis.isSelfAdjoint_gradedTensorSum ContinuousLinearMap.isSelfAdjoint_withLpProdMap_id_neg
      ContinuousLinearMap.withLpProdMap_id_neg_mul_self
      (LinearPMap.eq_neg_of_inner_withLpProdMap_id_neg_ne_zero
        (dense_domain_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ
          hχφ P hm) hv)).isFredholm_graphSnd_of_hasCompactResolvent
    (hPe.hasCompactResolvent_gradedTensorSum_hermitianDilation hv hw hE hP hP' hP'e hPP' hm₀ hE₂
      hQ hQe hQ' hQ'e hQQ' hm₂₀)

/-- **The even-to-odd block of `D_P ⊗ 1 + Γ ⊗ D_Q` is Fredholm.** Let `E` and `E₂` carry smooth
Hermitian metrics, and let `P : Γ(E) → Γ(F)` and `Q : Γ(E₂) → Γ(F₂)` be elliptic classical
pseudodifferential operators of positive orders with elliptic classical formal adjoints `P'` and
`Q'`. The graded tensor sum `D = D_P ⊗ 1 + Γ ⊗ D_Q` of the Hermitian dilations of their
realizations is odd for the total grading `Γ ⊗ Γ₂`, `Γ = 1 ⊕ -1` and `Γ₂ = 1 ⊕ -1`, and its
even-to-odd block `D⁺ : dom D ∩ (L²(E ⊕ F) ⊗̂ L²(E₂ ⊕ F₂))₊ → (L²(E ⊕ F) ⊗̂ L²(E₂ ⊕ F₂))₋`, with
the graph norm on its source, is a Fredholm operator. -/
theorem IsSectionClassicalElliptic.isFredholm_evenToOddPart_gradedTensorSum_hermitianDilation
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hP'e : IsSectionClassicalElliptic m P')
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ) (hm₀ : 0 < m)
    (hE₂ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₂ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ V₂ E₂)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m₂)
    (hQe : IsSectionClassicalElliptic m₂ Q)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m₂)
    (hQ'e : IsSectionClassicalElliptic m₂ Q')
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂ν = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂ν) (hm₂₀ : 0 < m₂) :
    (LinearPMap.evenToOddPart fun _ _ ↦ HilbertBasis.mapLCompletion_mem_graph_gradedTensorSum
      (LinearPMap.eq_neg_of_inner_withLpProdMap_id_neg_ne_zero
        (dense_domain_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ
          hχφ P hm) hv)
      (LinearPMap.eq_neg_of_inner_withLpProdMap_id_neg_ne_zero
        (dense_domain_sectionChartSobolevRealization hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂' φ₂ t₂'
          χ₂ hχ₂ b₂' hφ₂ hχφ₂ Q hm₂) hw)).IsFredholm :=
  LinearPMap.isFredholm_evenToOddPart _ (ContinuousLinearMap.involutive_of_mul_self_eq_one
      (TensorProduct.mapLCompletion_mul_self_eq_one
        ContinuousLinearMap.withLpProdMap_id_neg_mul_self
        ContinuousLinearMap.withLpProdMap_id_neg_mul_self))
    (hPe.isFredholm_graphSnd_gradedTensorSum_hermitianDilation hv hw hE hP hP' hP'e hPP' hm₀ hE₂ hQ
      hQe hQ' hQ'e hQQ' hm₂₀)

/-- **The index of the even-to-odd block of `D_P ⊗ 1 + Γ ⊗ D_Q` is `ind P · ind Q`.** Let `E`,
`F`, `E₂` and `F₂` carry smooth Hermitian metrics, and let `P : Γ(E) → Γ(F)` and
`Q : Γ(E₂) → Γ(F₂)` be elliptic classical pseudodifferential operators of positive orders `m` and
`m₂` with elliptic classical formal adjoints `P'` and `Q'`. The even-to-odd block `D⁺` of the
graded tensor sum `D = D_P ⊗ 1 + Γ ⊗ D_Q` of the Hermitian dilations of their realizations, for
the total grading `Γ ⊗ Γ₂`, `Γ = 1 ⊕ -1` and `Γ₂ = 1 ⊕ -1`, has index, for all real `s` and `s₂`,

`index D⁺ = ind (P : H^s → H^{s - m}) · ind (Q : H^{s₂} → H^{s₂ - m₂})`.

This is the multiplicativity of the index of Atiyah and Singer, §9, for the Fredholm operator `D⁺`
(`TauCeti.IsSectionClassicalElliptic.isFredholm_evenToOddPart_gradedTensorSum_hermitianDilation`)
on the graph space of `D`. -/
theorem IsSectionClassicalElliptic.index_evenToOddPart_gradedTensorSum_hermitianDilation
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hP'e : IsSectionClassicalElliptic m P')
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ) (hm₀ : 0 < m)
    (hE₂ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₂ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ V₂ E₂)
    (hF₂ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F₂ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ W₂ F₂)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m₂)
    (hQe : IsSectionClassicalElliptic m₂ Q)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m₂)
    (hQ'e : IsSectionClassicalElliptic m₂ Q')
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂ν = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂ν) (hm₂₀ : 0 < m₂)
    (s s₂ : ℝ) :
    (LinearPMap.evenToOddPart fun _ _ ↦ HilbertBasis.mapLCompletion_mem_graph_gradedTensorSum
      (LinearPMap.eq_neg_of_inner_withLpProdMap_id_neg_ne_zero
        (dense_domain_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ
          hχφ P hm) hv)
      (LinearPMap.eq_neg_of_inner_withLpProdMap_id_neg_ne_zero
        (dense_domain_sectionChartSobolevRealization hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂' φ₂ t₂'
          χ₂ hχ₂ b₂' hφ₂ hχφ₂ Q hm₂) hw)).index =
      (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m)).index *
        (sectionChartSobolevExtension he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ he₂' φ₂ t₂' χ₂ hχ₂ b₂' Q s₂
          (s₂ - m₂)).index := by
  have hD := HilbertBasis.isSelfAdjoint_gradedTensorSum
    ContinuousLinearMap.isSelfAdjoint_withLpProdMap_id_neg
    ContinuousLinearMap.withLpProdMap_id_neg_mul_self
    (LinearPMap.eq_neg_of_inner_withLpProdMap_id_neg_ne_zero
      (dense_domain_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ
        hχφ P hm) hv) (c := w) (mu := mu)
  rw [LinearPMap.index_evenToOddPart
    (fun _ _ ↦ HilbertBasis.mapLCompletion_mem_graph_gradedTensorSum
      (LinearPMap.eq_neg_of_inner_withLpProdMap_id_neg_ne_zero
        (dense_domain_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ
          hχφ P hm) hv)
      (LinearPMap.eq_neg_of_inner_withLpProdMap_id_neg_ne_zero
        (dense_domain_sectionChartSobolevRealization hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂' φ₂ t₂'
          χ₂ hχ₂ b₂' hφ₂ hχφ₂ Q hm₂) hw)) (ContinuousLinearMap.involutive_of_mul_self_eq_one
      (TensorProduct.mapLCompletion_mul_self_eq_one
        ContinuousLinearMap.withLpProdMap_id_neg_mul_self
        ContinuousLinearMap.withLpProdMap_id_neg_mul_self))
    hD (hPe.hasCompactResolvent_gradedTensorSum_hermitianDilation hv hw hE hP
      hP' hP'e hPP' hm₀ hE₂ hQ hQe hQ' hQ'e hQQ' hm₂₀).isClosed_range]
  exact hPe.finrank_ker_gradedTensorSum_inf_eigenspace_sub hv hw hE hF hP hP' hP'e hPP' hm₀ hE₂
    hF₂ hQ hQe hQ' hQ'e hQQ' hm₂₀ s s₂

/-- **The external product block on smooth sections.** Let `P'` and `Q'` be classical formal
adjoints of the classical pseudodifferential operators `P : Γ(E) → Γ(F)` and `Q : Γ(E₂) → Γ(F₂)`, of
the same orders. For smooth sections `u₀` of `E`, `u₁` of `F`, `v₀` of `E₂` and `v₁` of `F₂`, the
even-to-odd block `K : L²(E ⊠ E₂) ⊕ L²(F ⊠ F₂) → L²(F ⊠ E₂) ⊕ L²(E ⊠ F₂)` of
`D = D_P ⊗ 1 + Γ ⊗ D_Q`, read on the `L²` sections of the external tensor products over `M × N`,
sends the pair of pointwise tensors `(u₀ ⊠ v₀, u₁ ⊠ v₁)` to
`(P u₀ ⊠ v₀ - u₁ ⊠ Q' v₁, u₀ ⊠ Q v₀ + P' u₁ ⊠ v₁)`, for any eigenbases of `D_P` and `D_Q`: it is the
Atiyah–Singer block `[[P ⊗ 1, -(1 ⊗ Q')], [1 ⊗ Q, P' ⊗ 1]]`. -/
theorem prodTmul_toLp_mem_graph_lpSectionExternalProductBlock
    [∀ x, FiniteDimensional ℂ (E x)] [∀ x, FiniteDimensional ℂ (F x)]
    [∀ y, FiniteDimensional ℂ (E₂ y)] [∀ y, FiniteDimensional ℂ (F₂ y)]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m₂)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m₂)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂ν = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂ν)
    (u₀ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (u₁ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
    (v₀ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯) (v₁ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₂, F₂⟯) :
    (WithLp.toLp 2 (LpSection.prodTmul (ContMDiffSection.toLp 2 μ u₀)
          (ContMDiffSection.toLp 2 ν v₀),
        LpSection.prodTmul (ContMDiffSection.toLp 2 μ u₁) (ContMDiffSection.toLp 2 ν v₁)),
      WithLp.toLp 2 (LpSection.prodTmul (ContMDiffSection.toLp 2 μ (P u₀))
            (ContMDiffSection.toLp 2 ν v₀) -
          LpSection.prodTmul (ContMDiffSection.toLp 2 μ u₁) (ContMDiffSection.toLp 2 ν (Q' v₁)),
        LpSection.prodTmul (ContMDiffSection.toLp 2 μ u₀) (ContMDiffSection.toLp 2 ν (Q v₀)) +
          LpSection.prodTmul (ContMDiffSection.toLp 2 μ (P' u₁))
            (ContMDiffSection.toLp 2 ν v₁))) ∈
      (v.lpSectionExternalProductBlock w lam mu).graph := by
  -- The `L²` classes of the four smooth sections lie in the domains of the realizations.
  have hu₀ := toLp_mem_domain_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ
    b' hφ hχφ P hm u₀
  have hv₀ := toLp_mem_domain_sectionChartSobolevRealization hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂' φ₂
    t₂' χ₂ hχ₂ b₂' hφ₂ hχφ₂ Q hm₂ v₀
  have hu₁ := toLp_mem_domain_sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ
    b hψ hρψ P' hm u₁
  have hv₁ := toLp_mem_domain_sectionChartSobolevRealization hν he₂' φ₂ t₂' χ₂ hχ₂ b₂' hφ₂ hχφ₂ he₂
    ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ Q' hm₂ v₁
  -- The realizations of `P'` and `Q'` lie below the adjoints of those of `P` and `Q`.
  have hTle := sectionChartSobolevRealization_le_adjoint hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b'
    hφ hχφ hm hP hP' hPP'
  have hSle := sectionChartSobolevRealization_le_adjoint hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂' φ₂
    t₂' χ₂ hχ₂ b₂' hφ₂ hχφ₂ hm₂ hQ hQ' hQQ'
  have hx' := hTle.2 (x := ⟨_, hu₁⟩) (y := ⟨_, hTle.1 hu₁⟩) rfl
  have hy' := hSle.2 (x := ⟨_, hv₁⟩) (y := ⟨_, hSle.1 hv₁⟩) rfl
  rw [sectionChartSobolevRealization_toLp hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ P' hm
    hP' u₁] at hx'
  rw [sectionChartSobolevRealization_toLp hν he₂' φ₂ t₂' χ₂ hχ₂ b₂' hφ₂ hχφ₂ he₂ ψ₂ t₂ ρ₂ hρ₂ b₂
    hψ₂ hρψ₂ Q' hm₂ hQ' v₁] at hy'
  -- The abstract action on pointwise tensors, read through the realizations.
  have h := HilbertBasis.prodTmul_mem_graph_lpSectionExternalProductBlock
    (dense_domain_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ
      P hm) hv
    (dense_domain_sectionChartSobolevRealization hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂' φ₂ t₂' χ₂
      hχ₂ b₂' hφ₂ hχφ₂ Q hm₂) hw
    ⟨_, hu₀⟩ ⟨_, hv₀⟩ ⟨_, hTle.1 hu₁⟩ ⟨_, hSle.1 hv₁⟩
  rwa [sectionChartSobolevRealization_toLp hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P hm
      hP u₀,
    sectionChartSobolevRealization_toLp hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂' φ₂ t₂' χ₂ hχ₂ b₂'
      hφ₂ hχφ₂ Q hm₂ hQ v₀, ← hx', ← hy'] at h

/-- **The index of the external product block on `L²` sections is `ind P · ind Q`.** Let `E`, `F`,
`E₂` and `F₂` carry smooth Hermitian metrics, and let `P : Γ(E) → Γ(F)` and `Q : Γ(E₂) → Γ(F₂)` be
elliptic classical pseudodifferential operators of positive orders `m` and `m₂` with elliptic
classical formal adjoints `P'` and `Q'`. The even-to-odd block
`K : L²(E ⊠ E₂) ⊕ L²(F ⊠ F₂) → L²(F ⊠ E₂) ⊕ L²(E ⊠ F₂)` of `D = D_P ⊗ 1 + Γ ⊗ D_Q`, read on the `L²`
sections of the external tensor products over `M × N`, satisfies, for all real `s` and `s₂`,

`dim ker K - dim ker K† = ind (P : H^s → H^{s - m}) · ind (Q : H^{s₂} → H^{s₂ - m₂})`.

This is the multiplicativity of the index of Atiyah and Singer, §9, for the external product of `P`
and `Q` acting on the sections of the external tensor products. -/
theorem IsSectionClassicalElliptic.finrank_ker_lpSectionExternalProductBlock_sub
    [∀ x, FiniteDimensional ℂ (E x)] [∀ x, FiniteDimensional ℂ (F x)]
    [∀ y, FiniteDimensional ℂ (E₂ y)] [∀ y, FiniteDimensional ℂ (F₂ y)]
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hP'e : IsSectionClassicalElliptic m P')
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ) (hm₀ : 0 < m)
    (hE₂ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₂ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ V₂ E₂)
    (hF₂ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F₂ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ W₂ F₂)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m₂)
    (hQe : IsSectionClassicalElliptic m₂ Q)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m₂)
    (hQ'e : IsSectionClassicalElliptic m₂ Q')
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂ν = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂ν) (hm₂₀ : 0 < m₂)
    (s s₂ : ℝ) :
    (Module.finrank ℂ (v.lpSectionExternalProductBlock w lam mu).ker : ℤ) -
        Module.finrank ℂ (v.lpSectionExternalProductBlock w lam mu)†.ker =
      (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m)).index *
        (sectionChartSobolevExtension he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ he₂' φ₂ t₂' χ₂ hχ₂ b₂' Q s₂
          (s₂ - m₂)).index := by
  have hΓv := LinearPMap.eq_neg_of_inner_withLpProdMap_id_neg_ne_zero
    (dense_domain_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P
      hm) hv
  have hΓw := LinearPMap.eq_neg_of_inner_withLpProdMap_id_neg_ne_zero
    (dense_domain_sectionChartSobolevRealization hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂' φ₂ t₂' χ₂
      hχ₂ b₂' hφ₂ hχφ₂ Q hm₂) hw
  rw [HilbertBasis.finrank_ker_lpSectionExternalProductBlock hΓv hΓw,
    HilbertBasis.finrank_ker_adjoint_lpSectionExternalProductBlock hΓv hΓw]
  exact hPe.finrank_ker_gradedTensorSum_inf_eigenspace_sub hv hw hE hF hP hP' hP'e hPP' hm₀ hE₂
    hF₂ hQ hQe hQ' hQ'e hQQ' hm₂₀ s s₂

end TauCeti
