/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Northcott
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.HermitianDilation
public import TauCeti.Analysis.Normed.Operator.LinearPMap.GraphSpace
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.L2
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Eigenbasis
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.Cutoff
import TauCeti.Analysis.Normed.Operator.Compact.Pi
import TauCeti.Analysis.Normed.Operator.LinearPMap.CommonDomain
import TauCeti.Analysis.Normed.Operator.LinearPMap.CommonDomain.GraphSpace
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.EquivariantIndex
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Smooth
import TauCeti.Topology.Algebra.Module.LinearPMap.CommonDomain

/-!
# The self-adjoint operator `[[0, P*], [P, 0]]` of an elliptic operator between bundles

Let `M` be a compact manifold modelled on `ℝⁿ`, `μ` a finite measure on `M` with a smooth positive
density, and `E`, `F` smooth complex vector bundles with Hermitian fibres. Let `P : Γ(E) → Γ(F)` be
an elliptic classical pseudodifferential operator of order `m ≥ 0`, and `Q : Γ(F) → Γ(E)` an
elliptic classical formal adjoint of `P` of order `m`: `∫ ⟪P u, v⟫ dμ = ∫ ⟪u, Q v⟫ dμ`. Let `T` be
the realization of `P` in `L²`, from `L²(E, μ)` to `L²(F, μ)` with domain `H^m(M; E)`
(`TauCeti.sectionChartSobolevRealization`). Its **Hermitian dilation**

`D_P = [[0, T†], [T, 0]]`, `D_P (f, g) = (T† g, T f)`,

on the Hilbert direct sum `L²(E, μ) ⊕ L²(F, μ)` (`LinearPMap.hermitianDilation`) is the operator
by which Atiyah and Singer combine an elliptic operator and its adjoint into one self-adjoint
operator, whose kernel holds the kernel and the cokernel of `P`. This file identifies it with the
operator `[[0, Q], [P, 0]]` of the two elliptic operators, on the domain `H^m(M; E) × H^m(M; F)`.

* **Self-adjointness.** `D_P` is self-adjoint
  (`IsSectionClassicalElliptic.isSelfAdjoint_hermitianDilation_sectionChartSobolevRealization`),
  since `T` is closed by the elliptic estimate.
* **Domain and action.** The adjoint `T†` is the realization of `Q`, with domain `H^m(M; F)`, by
  elliptic regularity for the weak solutions of `Q f = g`. So `D_P` has the domain
  `H^m(M; E) × H^m(M; F)`
  (`IsSectionClassicalElliptic.mem_domain_hermitianDilation_sectionChartSobolevRealization_iff`)
  and acts there by `(x, y) ↦ (Q y, P x)`, through the extensions of `P` and `Q` to the Sobolev
  spaces (`hermitianDilation_sectionChartSobolevRealization_apply`). On smooth sections it
  is `(u, v) ↦ (Q v, P u)` (`hermitianDilation_sectionChartSobolevRealization_toLp`). The
  action only needs `Q` to be a formal adjoint, since the realization of `Q` lies in `T†` in any
  case.
* **Graph space.** The graph space of `D_P` is isomorphic to the Hilbert sum
  `H^m(M; E) ⊕ H^m(M; F)`, compatibly with the inclusions of both in `L²(E, μ) ⊕ L²(F, μ)`
  (`exists_continuousLinearEquiv_graphSpace_hermitianDilation_sectionChartSobolevRealization`, in
  the namespace `TauCeti.IsSectionClassicalElliptic`): the graph norm of `D_P` is equivalent to the
  Sobolev norm.
* **Smooth sections are a core.** `D_P` is the closure of its restriction to pairs of classes of
  smooth sections
  (`IsSectionClassicalElliptic.hasCore_hermitianDilation_sectionChartSobolevRealization`).
* **Kernel.** The kernel of `D_P` is `ker P × ker Q`
  (`IsSectionClassicalElliptic.mem_ker_hermitianDilation_sectionChartSobolevRealization_iff`),
  the kernel and the cokernel of `P` on the two summands.
* **Compact resolvent.** For `m > 0`, `D_P` has compact resolvent
  (`hasCompactResolvent_hermitianDilation_sectionChartSobolevRealization`, in the namespace
  `TauCeti.IsSectionClassicalElliptic`), since its domain `H^m(M; E) × H^m(M; F)` embeds
  compactly in `L²(E, μ) ⊕ L²(F, μ)` by Rellich's theorem. So `L²(E, μ) ⊕ L²(F, μ)` has a
  Hilbert basis of eigenvectors of `D_P` with real eigenvalues
  (`IsSelfAdjoint.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent`).
* **Eigenvectors are smooth.** For `m > 0`, an eigenvector of `D_P` with eigenvalue `z` is a pair
  of classes of smooth sections `u` of `E` and `v` of `F` with `Q v = z u` and `P u = z v`
  (`exists_toLp_eq_of_hermitianDilation_sectionChartSobolevRealization_eq_smul`, in the namespace
  `TauCeti.IsSectionClassicalElliptic`).
  Its components lie in `H^m`, and elliptic regularity of `P` and `Q` turns `x, y ∈ H^s` into
  `x, y ∈ H^{s + m}` through `P x = z y` and `Q y = z x`, so both lie in every Sobolev space.
  Hence `L²(E, μ) ⊕ L²(F, μ)` has a Hilbert basis of eigenvectors of `D_P` that are pairs of smooth
  sections, with eigenvalues only finitely many of which lie in a bounded set
  (`exists_hilbertBasis_hermitianDilation_sectionChartSobolevRealization_toLp_eq`, in the same
  namespace).
  Smooth eigenvectors are what the finite spectral truncations of `D_P ⊗ 1 + Γ ⊗ D_Q` need in
  order to have smooth kernels on the product.

For the order-`1` operators of the external product index, these are the operators `D_P` and
`D_Q` from which the product operator `D_P ⊗ 1 + Γ ⊗ D_Q` on the external product bundle is built.

## Main results

All declarations are in the namespace `TauCeti`.

* `IsSectionClassicalElliptic.isSelfAdjoint_hermitianDilation_sectionChartSobolevRealization`:
  `D_P` is self-adjoint.
* `IsSectionClassicalElliptic.mem_domain_hermitianDilation_sectionChartSobolevRealization_iff`:
  its domain is `H^m(M; E) × H^m(M; F)`.
* `hermitianDilation_sectionChartSobolevRealization_apply`,
  `hermitianDilation_sectionChartSobolevRealization_toLp`: it acts by `(x, y) ↦ (Q y, P x)`.
* `exists_continuousLinearEquiv_graphSpace_hermitianDilation_sectionChartSobolevRealization`, in
  the namespace `TauCeti.IsSectionClassicalElliptic`: its graph space is `H^m(M; E) ⊕ H^m(M; F)`
  up to isomorphism.
* `IsSectionClassicalElliptic.hasCore_hermitianDilation_sectionChartSobolevRealization`:
  pairs of smooth sections are a core.
* `IsSectionClassicalElliptic.mem_ker_hermitianDilation_sectionChartSobolevRealization_iff`:
  its kernel is `ker P × ker Q`.
* `hasCompactResolvent_hermitianDilation_sectionChartSobolevRealization`, in the namespace
  `TauCeti.IsSectionClassicalElliptic`: for `m > 0` it has compact resolvent.
* `exists_toLp_eq_of_hermitianDilation_sectionChartSobolevRealization_eq_smul`, in the namespace
  `TauCeti.IsSectionClassicalElliptic`: for `m > 0` its eigenvectors are pairs of smooth sections.
* `exists_hilbertBasis_hermitianDilation_sectionChartSobolevRealization_toLp_eq`, in the namespace
  `TauCeti.IsSectionClassicalElliptic`: for `m > 0` it has a Hilbert basis of eigenvectors that
  are pairs of smooth sections.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §9 (the operators `[[0, P*], [P, 0]]` combined into the external product).
* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Chapter III, §5 (elliptic operators between bundles on a compact manifold, their closures and
  adjoints).
* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, 2nd ed., Springer, 2001,
  Chapter I, §8 (smoothness of the eigenvectors of an elliptic operator on a compact manifold and
  the basis of smooth eigensections, Theorem 8.4).
-/

public section

noncomputable section

open Bundle MeasureTheory OpenPartialHomeomorph
open scoped ContDiff Manifold Distributions InnerProductSpace LinearPMap

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ] (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm W F]
  {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
  (t : ι → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t i)]
  (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
  (b : Module.Basis κ ℂ V)
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
  {ι' κ' : Type*} [Fintype ι'] [Fintype κ'] {e' : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ))
  (t' : ι' → Trivialization W (π W F)) [∀ j, MemTrivializationAtlas (t' j)]
  (χ : ι' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet)
  (b' : Module.Basis κ' ℂ W)
  (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
  (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {m : ℝ} (hm : 0 ≤ m)

/-! ### Self-adjointness -/

/-- **The operator `[[0, P*], [P, 0]]` is self-adjoint.** For an elliptic classical
pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m ≥ 0` on a compact manifold, the Hermitian
dilation `[[0, T†], [T, 0]]` on `L²(E, μ) ⊕ L²(F, μ)` of the realization `T` of `P` in `L²`, with
domain `H^m(M; E)`, is self-adjoint. -/
theorem IsSectionClassicalElliptic.isSelfAdjoint_hermitianDilation_sectionChartSobolevRealization
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P) :
    IsSelfAdjoint (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ
      P hm).hermitianDilation :=
  LinearPMap.isSelfAdjoint_hermitianDilation
    (hPe.isClosed_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ
      hm hP)
    (dense_domain_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ
      P hm)

/-! ### Domain and action -/

/-- **The action of `[[0, P*], [P, 0]]`.** Let `Q : Γ(F) → Γ(E)` be a classical formal adjoint of
order `m` of the classical pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m ≥ 0`. If the
components of a vector `u` in the domain of the Hermitian dilation of the realization of `P` are
the images in `L²` of `x ∈ H^m(M; E)` and `y ∈ H^m(M; F)`, then the dilation sends `u` to the images
of the extensions `Q y` and `P x`. -/
theorem hermitianDilation_sectionChartSobolevRealization_apply
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hPQ : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q v x⟫_ℂ ∂μ)
    {u : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P
      hm).hermitianDilation.domain}
    {x : sectionChartSobolevSpace he ψ t ρ hρ b m} {y : sectionChartSobolevSpace he' φ t' χ hχ b' m}
    (hx : sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hm x =
      (u : WithLp 2 (LpSection ℂ V E 2 μ × LpSection ℂ W F 2 μ)).fst)
    (hy : sectionChartSobolevToLpSection μ he' φ t' χ hχ b' hμ hφ hχφ hm y =
      (u : WithLp 2 (LpSection ℂ V E 2 μ × LpSection ℂ W F 2 μ)).snd) :
    (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P
      hm).hermitianDilation u =
      WithLp.toLp 2
        (sectionChartSobolevSpaceZeroEquivLpSection μ he ψ t ρ hρ b hμ hψ hρψ
          (sectionChartSobolevExtension he' φ t' χ hχ b' he ψ t ρ hρ b Q m 0 y),
        sectionChartSobolevSpaceZeroEquivLpSection μ he' φ t' χ hχ b' hμ hφ hχφ
          (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P m 0 x)) := by
  have hle := sectionChartSobolevRealization_le_adjoint hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ
    hχφ hm hP hQ hPQ
  -- The second component lies in the domain `H^m(M; F)` of the realization of `Q`, on which the
  -- adjoint agrees with that realization.
  have hyQ : (u : WithLp 2 (LpSection ℂ V E 2 μ × LpSection ℂ W F 2 μ)).snd ∈
      (sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ Q
        hm).domain :=
    (mem_domain_sectionChartSobolevRealization_iff hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ
      Q hm).2 ⟨y, hy⟩
  rw [LinearPMap.hermitianDilation_apply, ← hle.2 (x := ⟨_, hyQ⟩) rfl,
    sectionChartSobolevRealization_apply hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ Q hm hy,
    sectionChartSobolevRealization_apply hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P hm hx]

/-- **`[[0, P*], [P, 0]]` on smooth sections.** Let `Q : Γ(F) → Γ(E)` be a classical formal adjoint
of order `m` of the classical pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m ≥ 0`. The
Hermitian dilation of the realization of `P` sends the pair of classes of smooth sections `u` of
`E` and `v` of `F` to the pair of classes of `Q v` and `P u`. -/
theorem hermitianDilation_sectionChartSobolevRealization_toLp
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hPQ : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q v x⟫_ℂ ∂μ)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
    (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P
      hm).hermitianDilation
      ⟨WithLp.toLp 2 (ContMDiffSection.toLp 2 μ u, ContMDiffSection.toLp 2 μ v),
        LinearPMap.mem_hermitianDilation_domain.2
          ⟨toLp_mem_domain_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ
            b' hφ hχφ P hm u,
          (sectionChartSobolevRealization_le_adjoint hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ
            hχφ hm hP hQ hPQ).1
            (toLp_mem_domain_sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ
              b hψ hρψ Q hm v)⟩⟩ =
      WithLp.toLp 2 (ContMDiffSection.toLp 2 μ (Q v), ContMDiffSection.toLp 2 μ (P u)) := by
  rw [hermitianDilation_sectionChartSobolevRealization_apply hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ
      b' hφ hχφ hm hP hQ hPQ
      (sectionChartSobolevToLpSection_toSectionChartSobolevSpace he ψ t ρ hρ b hμ hψ hρψ hm u)
      (sectionChartSobolevToLpSection_toSectionChartSobolevSpace he' φ t' χ hχ b' hμ hφ hχφ hm v),
    sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hQ hφ hχφ (by linarith),
    sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hP hψ hρψ (by linarith),
    sectionChartSobolevSpaceZeroEquivLpSection_toSectionChartSobolevSpace,
    sectionChartSobolevSpaceZeroEquivLpSection_toSectionChartSobolevSpace]

/-- **The domain of `[[0, P*], [P, 0]]` is `H^m(M; E) × H^m(M; F)`.** Let `E` carry a smooth
Hermitian metric, and let `Q : Γ(F) → Γ(E)` be an elliptic classical formal adjoint of order `m` of
the classical pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m ≥ 0`. A vector of
`L²(E, μ) ⊕ L²(F, μ)` lies in the domain of the Hermitian dilation of the realization of `P` exactly
when its components are images of elements of `H^m(M; E)` and of `H^m(M; F)`. -/
theorem IsSectionClassicalElliptic.mem_domain_hermitianDilation_sectionChartSobolevRealization_iff
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m) (hQe : IsSectionClassicalElliptic m Q)
    (hPQ : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q v x⟫_ℂ ∂μ)
    {u : WithLp 2 (LpSection ℂ V E 2 μ × LpSection ℂ W F 2 μ)} :
    u ∈ (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P
      hm).hermitianDilation.domain ↔
      (∃ x, sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hm x = u.fst) ∧
        ∃ y, sectionChartSobolevToLpSection μ he' φ t' χ hχ b' hμ hφ hχφ hm y = u.snd := by
  rw [LinearPMap.mem_hermitianDilation_domain,
    hQe.adjoint_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm
      hE hP hQ hPQ,
    mem_domain_sectionChartSobolevRealization_iff, mem_domain_sectionChartSobolevRealization_iff]

/-! ### Cores and kernel -/

/-- **Smooth sections are a core of `[[0, P*], [P, 0]]`.** Let `E` carry a smooth Hermitian
metric, let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of order
`m ≥ 0`, and let `Q : Γ(F) → Γ(E)` be an elliptic classical formal adjoint of `P` of order `m`.
The Hermitian dilation of the realization of `P` is the closure of its restriction to the pairs of
classes of smooth sections of `E` and of `F`. -/
theorem IsSectionClassicalElliptic.hasCore_hermitianDilation_sectionChartSobolevRealization
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m) (hQe : IsSectionClassicalElliptic m Q)
    (hPQ : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q v x⟫_ℂ ∂μ) :
    (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P
      hm).hermitianDilation.HasCore
      (((LinearMap.range (ContMDiffSection.toLp (I := 𝓘(ℝ, CoordinateSpace n)) (F := V) (E := E) 2
          μ)).prod
        (LinearMap.range (ContMDiffSection.toLp (I := 𝓘(ℝ, CoordinateSpace n)) (F := W) (E := F) 2
          μ))).comap (WithLp.linearEquiv 2 ℂ _).toLinearMap) := by
  refine LinearPMap.hasCore_hermitianDilation
    (hPe.isClosed_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ
      hm hP)
    (dense_domain_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ
      P hm)
    (hPe.hasCore_range_toLp_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ
      b' hφ hχφ hm hP) ?_
  rw [hQe.adjoint_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm
    hE hP hQ hPQ]
  exact hQe.hasCore_range_toLp_sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ
    b hψ hρψ hm hQ

/-- **The kernel of `[[0, P*], [P, 0]]` is `ker P × ker Q`.** Let `E` carry a smooth Hermitian
metric, and let `Q : Γ(F) → Γ(E)` be an elliptic classical formal adjoint of order `m` of the
classical pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m ≥ 0`. A vector of
`L²(E, μ) ⊕ L²(F, μ)` lies in the kernel of the Hermitian dilation of the realization of `P` exactly
when its first component lies in the kernel of the realization of `P` and its second in that of
the realization of `Q`. -/
theorem IsSectionClassicalElliptic.mem_ker_hermitianDilation_sectionChartSobolevRealization_iff
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m) (hQe : IsSectionClassicalElliptic m Q)
    (hPQ : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q v x⟫_ℂ ∂μ)
    {u : WithLp 2 (LpSection ℂ V E 2 μ × LpSection ℂ W F 2 μ)} :
    u ∈ (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P
      hm).hermitianDilation.ker ↔
      u.fst ∈ (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P
        hm).ker ∧
      u.snd ∈ (sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ Q
        hm).ker := by
  rw [LinearPMap.mem_ker_hermitianDilation,
    hQe.adjoint_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm
      hE hP hQ hPQ]

/-! ### Graph space and compact resolvent -/

namespace IsSectionClassicalElliptic

/-- The Hermitian dilation of the realization of `P` is the operator `(x, y) ↦ (Q y, P x)` on
`H^m(M; E) × H^m(M; F)`, read in `L²` through the product of the two Sobolev inclusions, when `Q` is
an elliptic classical formal adjoint of `P`. -/
private theorem exists_hermitianDilation_sectionChartSobolevRealization_eq_domainOperator
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m) (hQe : IsSectionClassicalElliptic m Q)
    (hPQ : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q v x⟫_ℂ ∂μ) :
    ∃ (A : sectionChartSobolevSpace he ψ t ρ hρ b m × sectionChartSobolevSpace he' φ t' χ hχ b' m
        →L[ℂ] WithLp 2 (LpSection ℂ V E 2 μ × LpSection ℂ W F 2 μ))
      (hι : Function.Injective ((WithLp.prodContinuousLinearEquiv 2 ℂ (LpSection ℂ V E 2 μ)
        (LpSection ℂ W F 2 μ)).symm.toContinuousLinearMap ∘L
          (sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hm).prodMap
            (sectionChartSobolevToLpSection μ he' φ t' χ hχ b' hμ hφ hχφ hm))),
      (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P
        hm).hermitianDilation =
        LinearMap.domainOperator ((WithLp.prodContinuousLinearEquiv 2 ℂ (LpSection ℂ V E 2 μ)
          (LpSection ℂ W F 2 μ)).symm.toContinuousLinearMap ∘L
            (sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hm).prodMap
              (sectionChartSobolevToLpSection μ he' φ t' χ hχ b' hμ hφ hχφ hm)).toLinearMap
          A.toLinearMap hι :=
  ⟨(WithLp.prodContinuousLinearEquiv 2 ℂ (LpSection ℂ V E 2 μ)
      (LpSection ℂ W F 2 μ)).symm.toContinuousLinearMap ∘L
      (((sectionChartSobolevSpaceZeroEquivLpSection μ he ψ t ρ hρ b hμ hψ
          hρψ).toContinuousLinearMap ∘L
        sectionChartSobolevExtension he' φ t' χ hχ b' he ψ t ρ hρ b Q m 0).comp
          (ContinuousLinearMap.snd ℂ _ _)).prod
      (((sectionChartSobolevSpaceZeroEquivLpSection μ he' φ t' χ hχ b' hμ hφ
          hχφ).toContinuousLinearMap ∘L
        sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P m 0).comp
          (ContinuousLinearMap.fst ℂ _ _)),
    (WithLp.prodContinuousLinearEquiv 2 ℂ _ _).symm.injective.comp
      ((sectionChartSobolevToLpSection_injective he ψ t ρ hρ b hμ hψ hρψ hm).prodMap
        (sectionChartSobolevToLpSection_injective he' φ t' χ hχ b' hμ hφ hχφ hm)),
    LinearPMap.hermitianDilation_eq_domainOperator (sectionChartSobolevRealization_def ..)
      ((hQe.adjoint_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ
        hm hE hP hQ hPQ).trans (sectionChartSobolevRealization_def ..))⟩

/-- **The graph space of `[[0, P*], [P, 0]]` is `H^m(M; E) × H^m(M; F)`.** Let `E` carry a smooth
Hermitian metric, let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of
order `m ≥ 0`, and let `Q : Γ(F) → Γ(E)` be an elliptic classical formal adjoint of `P` of order
`m`. There is an isomorphism from the Hilbert sum `H^m(M; E) ⊕ H^m(M; F)` onto the graph space of
the Hermitian dilation `D_P` of the realization of `P`, whose composite with the inclusion of that
graph space in `L²(E, μ) ⊕ L²(F, μ)` is the product of the two Sobolev inclusions. So the graph
norm of `D_P` is equivalent to the norm of `H^m(M; E) ⊕ H^m(M; F)`. -/
theorem exists_continuousLinearEquiv_graphSpace_hermitianDilation_sectionChartSobolevRealization
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m) (hQe : IsSectionClassicalElliptic m Q)
    (hPQ : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q v x⟫_ℂ ∂μ) :
    ∃ S : WithLp 2 (sectionChartSobolevSpace he ψ t ρ hρ b m ×
        sectionChartSobolevSpace he' φ t' χ hχ b' m) ≃L[ℂ]
        (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P
          hm).hermitianDilation.graphSpace,
      (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P
          hm).hermitianDilation.graphFst ∘L (S : _ →L[ℂ] _) =
        (sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hm).withLpProdMap 2
          (sectionChartSobolevToLpSection μ he' φ t' χ hχ b' hμ hφ hχφ hm) := by
  obtain ⟨A, hι, hD⟩ := exists_hermitianDilation_sectionChartSobolevRealization_eq_domainOperator
    hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm hE hP hQ hQe hPQ
  have hcl := (hPe.isSelfAdjoint_hermitianDilation_sectionChartSobolevRealization hμ he ψ t ρ hρ b
    hψ hρψ he' φ t' χ hχ b' hφ hχφ hm hP).isClosed
  rw [hD] at hcl ⊢
  refine ⟨(WithLp.prodContinuousLinearEquiv 2 ℂ _ _).trans
    (ContinuousLinearMap.domainOperatorGraphSpaceEquiv hcl), ?_⟩
  rw [← ContinuousLinearEquiv.comp_coe, ← ContinuousLinearMap.comp_assoc,
    ContinuousLinearMap.graphFst_comp_domainOperatorGraphSpaceEquiv,
    ContinuousLinearMap.withLpProdMap_def, ContinuousLinearMap.comp_assoc]

/-- **`[[0, P*], [P, 0]]` has compact resolvent.** Let `E` carry a smooth Hermitian metric, let
`P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of order `m > 0`, and let
`Q : Γ(F) → Γ(E)` be an elliptic classical formal adjoint of `P` of order `m`. The Hermitian
dilation of the realization of `P` has compact resolvent: its domain `H^m(M; E) × H^m(M; F)` embeds
compactly in `L²(E, μ) ⊕ L²(F, μ)`. -/
theorem hasCompactResolvent_hermitianDilation_sectionChartSobolevRealization
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m) (hQe : IsSectionClassicalElliptic m Q)
    (hPQ : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q v x⟫_ℂ ∂μ) (hm : 0 < m) :
    (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P
      hm.le).hermitianDilation.HasCompactResolvent := by
  -- The dilation is the operator `(x, y) ↦ (Q y, P x)` on `H^m(M; E) × H^m(M; F)`, read in `L²`
  -- through the product `ι` of the two inclusions.
  obtain ⟨A, hι, hD⟩ := exists_hermitianDilation_sectionChartSobolevRealization_eq_domainOperator
    hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm.le hE hP hQ hQe hPQ
  -- The inclusion `ι` is compact by Rellich's theorem in each summand.
  set L := (WithLp.prodContinuousLinearEquiv 2 ℂ (LpSection ℂ V E 2 μ)
    (LpSection ℂ W F 2 μ)).symm.toContinuousLinearMap
  have hcι : IsCompactOperator (L ∘L
      (sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hm.le).prodMap
        (sectionChartSobolevToLpSection μ he' φ t' χ hχ b' hμ hφ hχφ hm.le)) :=
    ((isCompactOperator_sectionChartSobolevToLpSection he ψ t ρ hρ b hμ hψ hρψ hm).prodMap
      (isCompactOperator_sectionChartSobolevToLpSection he' φ t' χ hχ b' hμ hφ hχφ hm)).clm_comp L
  have hI := (hPe.isSelfAdjoint_hermitianDilation_sectionChartSobolevRealization hμ he ψ t ρ hρ b
    hψ hρψ he' φ t' χ hχ b' hφ hχφ hm.le hP).I_mem_continuousResolventSet
  rw [hD] at hI ⊢
  exact ContinuousLinearMap.hasCompactResolvent_domainOperator hcι
    (ContinuousLinearMap.mem_continuousResolventSet_domainOperator_iff.1 hI)

/-! ### Eigenvectors -/

omit [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] [ContinuousFiberNorm V E]
  [ContinuousFiberNorm W F] in
include hψ hρψ hφ hχφ in
/-- One step of the elliptic bootstrap for the eigenvectors of `[[0, P*], [P, 0]]`: if `x₀` and
`y₀` in `H^m` satisfy `P x₀ = z y₀` in `H⁰(M; F)`, and lie in `H^s` for some `s ≥ m`, then `x₀`
lies in `H^{s + m}(M; E)`. -/
private theorem exists_sectionChartSobolevInclusion_eq_of_extension_eq_smul
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    {z : ℂ} {x₀ : sectionChartSobolevSpace he ψ t ρ hρ b m}
    {y₀ : sectionChartSobolevSpace he' φ t' χ hχ b' m}
    (h₀ : sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P m 0 x₀ =
      z • sectionChartSobolevInclusion he' φ t' χ hχ b' hm y₀)
    {s : ℝ} (hs : m ≤ s) {x : sectionChartSobolevSpace he ψ t ρ hρ b s}
    {y : sectionChartSobolevSpace he' φ t' χ hχ b' s}
    (hx : sectionChartSobolevInclusion he ψ t ρ hρ b hs x = x₀)
    (hy : sectionChartSobolevInclusion he' φ t' χ hχ b' hs y = y₀) :
    ∃ x' : sectionChartSobolevSpace he ψ t ρ hρ b (s + m),
      sectionChartSobolevInclusion he ψ t ρ hρ b (le_add_of_nonneg_right hm) x' = x := by
  -- By elliptic regularity it suffices that `P x = z y` in `H^{s - m}(M; F)`, and this follows
  -- from `P x₀ = z y₀` in `H⁰(M; F)`, since `H^{s - m}(M; F) ⊆ H⁰(M; F)` is injective.
  refine hPe.exists_sectionChartSobolevInclusion_eq hP hψ hρψ hφ hχφ
    (le_add_of_nonneg_right hm) (y := sectionChartSobolevInclusion he' φ t' χ hχ b'
      (by linarith : s + m - m ≤ s) (z • y)) ?_
  refine sectionChartSobolevInclusion_injective he' φ t' χ hχ b' (by linarith : 0 ≤ s - m) ?_
  have h := DFunLike.congr_fun
    (sectionChartSobolevExtension_comp_sectionChartSobolevInclusion_of_mem (he' := he')
      (φ := φ) (t' := t') (hχ := hχ) (b' := b') hP hψ hρψ hs (by linarith : (0 : ℝ) ≤ s - m)
      (by linarith) le_rfl) x
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hx, h₀, ← hy] at h
  rw [← h, sectionChartSobolevInclusion_sectionChartSobolevInclusion_apply,
    sectionChartSobolevInclusion_sectionChartSobolevInclusion_apply, map_smul, map_smul,
    sectionChartSobolevInclusion_sectionChartSobolevInclusion_apply]

omit [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] [ContinuousFiberNorm V E]
  [ContinuousFiberNorm W F] in
include hψ hρψ hφ hχφ in
/-- The elliptic bootstrap for the eigenvectors of `[[0, P*], [P, 0]]`: if `x ∈ H^m(M; E)` and
`y ∈ H^m(M; F)` satisfy `Q y = z x` and `P x = z y` in `H⁰`, for elliptic `P` and `Q` of order
`m > 0`, then `x` and `y` are smooth sections. -/
private theorem exists_toSectionChartSobolevSpace_eq_of_extension_eq_smul
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m) (hQe : IsSectionClassicalElliptic m Q)
    (hm : 0 < m) {z : ℂ} {x : sectionChartSobolevSpace he ψ t ρ hρ b m}
    {y : sectionChartSobolevSpace he' φ t' χ hχ b' m}
    (hQy : sectionChartSobolevExtension he' φ t' χ hχ b' he ψ t ρ hρ b Q m 0 y =
      z • sectionChartSobolevInclusion he ψ t ρ hρ b hm.le x)
    (hPx : sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P m 0 x =
      z • sectionChartSobolevInclusion he' φ t' χ hχ b' hm.le y) :
    ∃ u v, toSectionChartSobolevSpace he ψ t ρ hρ b m u = x ∧
      toSectionChartSobolevSpace he' φ t' χ hχ b' m v = y := by
  -- Bootstrap: `x` and `y` lie in every `H^{m + k m}`.
  have hk (k : ℕ) : ∃ (x' : sectionChartSobolevSpace he ψ t ρ hρ b (m + k * m))
      (y' : sectionChartSobolevSpace he' φ t' χ hχ b' (m + k * m)),
      sectionChartSobolevInclusion he ψ t ρ hρ b
          (le_add_of_nonneg_right (by positivity)) x' = x ∧
        sectionChartSobolevInclusion he' φ t' χ hχ b'
          (le_add_of_nonneg_right (by positivity)) y' = y := by
    induction k with
    | zero =>
      refine ⟨sectionChartSobolevInclusion he ψ t ρ hρ b (by simp) x,
        sectionChartSobolevInclusion he' φ t' χ hχ b' (by simp) y, ?_, ?_⟩ <;> simp
    | succ k ih =>
      -- `P x = z y` and `Q y = z x` each gain the order `m`.
      obtain ⟨x', y', hx', hy'⟩ := ih
      obtain ⟨x'', hx''⟩ := exists_sectionChartSobolevInclusion_eq_of_extension_eq_smul he ψ t ρ
        hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm.le hP hPe hPx _ hx' hy'
      obtain ⟨y'', hy''⟩ := exists_sectionChartSobolevInclusion_eq_of_extension_eq_smul he' φ t' χ
        hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ hm.le hQ hQe hQy _ hy' hx'
      have hle : m + (k + 1 : ℕ) * m ≤ m + k * m + m := by push_cast; linarith
      refine ⟨sectionChartSobolevInclusion he ψ t ρ hρ b hle x'',
        sectionChartSobolevInclusion he' φ t' χ hχ b' hle y'', ?_, ?_⟩
      · rw [sectionChartSobolevInclusion_sectionChartSobolevInclusion_apply, ← hx', ← hx'',
          sectionChartSobolevInclusion_sectionChartSobolevInclusion_apply]
      · rw [sectionChartSobolevInclusion_sectionChartSobolevInclusion_apply, ← hy', ← hy'',
          sectionChartSobolevInclusion_sectionChartSobolevInclusion_apply]
  -- So `x` and `y` lie in every Sobolev space, hence are smooth.
  have hka {a : ℝ} : ∃ k : ℕ, a ≤ m + k * m := by
    obtain ⟨k, hk⟩ := exists_nat_ge ((a - m) / m)
    exact ⟨k, by rw [div_le_iff₀ hm] at hk; linarith⟩
  obtain ⟨u, hu⟩ := (mem_range_toSectionChartSobolevSpace_iff hψ hρψ x).2 fun a hma ↦ by
    obtain ⟨k, hak⟩ := hka (a := a)
    obtain ⟨x', -, rfl, -⟩ := hk k
    exact ⟨sectionChartSobolevInclusion he ψ t ρ hρ b hak x',
      sectionChartSobolevInclusion_sectionChartSobolevInclusion_apply ..⟩
  obtain ⟨v, hv⟩ := (mem_range_toSectionChartSobolevSpace_iff hφ hχφ y).2 fun a hma ↦ by
    obtain ⟨k, hak⟩ := hka (a := a)
    obtain ⟨-, y', -, rfl⟩ := hk k
    exact ⟨sectionChartSobolevInclusion he' φ t' χ hχ b' hak y',
      sectionChartSobolevInclusion_sectionChartSobolevInclusion_apply ..⟩
  exact ⟨u, v, hu, hv⟩

/-- **Eigenvectors of `[[0, P*], [P, 0]]` are pairs of smooth sections.** Let `E` carry a smooth
Hermitian metric, let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of
order `m > 0`, and let `Q : Γ(F) → Γ(E)` be an elliptic classical formal adjoint of `P` of order
`m`. If a vector `f` of the domain of the Hermitian dilation of the realization of `P` satisfies
`D_P f = z f`, then `f` is the pair of classes of smooth sections `u` of `E` and `v` of `F` with
`Q v = z u` and `P u = z v`. -/
theorem exists_toLp_eq_of_hermitianDilation_sectionChartSobolevRealization_eq_smul
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m) (hQe : IsSectionClassicalElliptic m Q)
    (hPQ : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q v x⟫_ℂ ∂μ) (hm : 0 < m) {z : ℂ}
    {f : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P
      hm.le).hermitianDilation.domain}
    (hf : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P
      hm.le).hermitianDilation f = z • (f : WithLp 2 (LpSection ℂ V E 2 μ × LpSection ℂ W F 2 μ))) :
    ∃ u v, Q v = z • u ∧ P u = z • v ∧
      WithLp.toLp 2 (ContMDiffSection.toLp 2 μ u, ContMDiffSection.toLp 2 μ v) =
        (f : WithLp 2 (LpSection ℂ V E 2 μ × LpSection ℂ W F 2 μ)) := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  rcases f with ⟨f, hfm⟩
  have hf₀ := hf
  -- The components of `f` are the images of `x ∈ H^m(M; E)` and `y ∈ H^m(M; F)`, with
  -- `Q y = z x` and `P x = z y` in `H⁰`.
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := (hQe.mem_domain_hermitianDilation_sectionChartSobolevRealization_iff
    hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm.le hE hP hQ hPQ).1 hfm
  rw [hermitianDilation_sectionChartSobolevRealization_apply hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ
    b' hφ hχφ hm.le hP hQ hPQ hx hy] at hf
  have hQy : sectionChartSobolevExtension he' φ t' χ hχ b' he ψ t ρ hρ b Q m 0 y =
      z • sectionChartSobolevInclusion he ψ t ρ hρ b hm.le x :=
    (sectionChartSobolevSpaceZeroEquivLpSection μ he ψ t ρ hρ b hμ hψ hρψ).injective <| by
      rw [map_smul, ← sectionChartSobolevToLpSection_apply, hx, ← WithLp.smul_fst, ← hf,
        WithLp.toLp_fst]
  have hPx : sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P m 0 x =
      z • sectionChartSobolevInclusion he' φ t' χ hχ b' hm.le y :=
    (sectionChartSobolevSpaceZeroEquivLpSection μ he' φ t' χ hχ b' hμ hφ hχφ).injective <| by
      rw [map_smul, ← sectionChartSobolevToLpSection_apply, hy, ← WithLp.smul_snd, ← hf,
        WithLp.toLp_snd]
  -- By elliptic regularity, `x` and `y` are smooth sections `u` and `v`.
  obtain ⟨u, v, rfl, rfl⟩ := exists_toSectionChartSobolevSpace_eq_of_extension_eq_smul he ψ t ρ hρ b
    hψ hρψ he' φ t' χ hχ b' hφ hχφ hP hPe hQ hQe hm hQy hPx
  rw [sectionChartSobolevToLpSection_toSectionChartSobolevSpace] at hx hy
  -- On smooth sections the dilation is `(u, v) ↦ (Q v, P u)`, which gives the equations.
  have huv : WithLp.toLp 2 (ContMDiffSection.toLp 2 μ u, ContMDiffSection.toLp 2 μ v) = f := by
    rw [hx, hy]
    exact WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))
  subst huv
  have h := (hermitianDilation_sectionChartSobolevRealization_toLp hμ he ψ t ρ hρ b hψ hρψ he' φ t'
    χ hχ b' hφ hχφ hm.le hP hQ hPQ u v).symm.trans hf₀
  refine ⟨u, v, ContMDiffSection.toLp_injective (p := 2) (μ := μ) ?_,
    ContMDiffSection.toLp_injective (p := 2) (μ := μ) ?_, rfl⟩
  · simpa using congrArg WithLp.fst h
  · simpa using congrArg WithLp.snd h

/-- **The smooth eigenbasis of `[[0, P*], [P, 0]]`.** Let `E` carry a smooth Hermitian metric, let
`P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of order `m > 0`, and let
`Q : Γ(F) → Γ(E)` be an elliptic classical formal adjoint of `P` of order `m`. Then
`L²(E, μ) ⊕ L²(F, μ)` has a Hilbert basis of eigenvectors of the Hermitian dilation `D_P` of the
realization of `P`, with real eigenvalues `λₖ`, each of which is the pair of classes of smooth
sections `uₖ` of `E` and `vₖ` of `F` with `Q vₖ = λₖ uₖ` and `P uₖ = λₖ vₖ`; only finitely many of
the `λₖ` lie in any bounded set. -/
theorem exists_hilbertBasis_hermitianDilation_sectionChartSobolevRealization_toLp_eq
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m) (hQe : IsSectionClassicalElliptic m Q)
    (hPQ : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q v x⟫_ℂ ∂μ) (hm : 0 < m) :
    ∃ (κ : Type) (B : HilbertBasis κ ℂ (WithLp 2 (LpSection ℂ V E 2 μ × LpSection ℂ W F 2 μ)))
      (u : κ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
      (v : κ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) (lam : κ → ℝ),
      (∀ k, (∃ hk : B k ∈ (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b'
          hφ hχφ P hm.le).hermitianDilation.domain,
          (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P
            hm.le).hermitianDilation ⟨B k, hk⟩ = (lam k : ℂ) • B k) ∧
        B k = WithLp.toLp 2 (ContMDiffSection.toLp 2 μ (u k), ContMDiffSection.toLp 2 μ (v k)) ∧
        Q (v k) = (lam k : ℂ) • u k ∧ P (u k) = (lam k : ℂ) • v k) ∧
        Northcott fun k ↦ |lam k| := by
  have hK := hasCompactResolvent_hermitianDilation_sectionChartSobolevRealization hμ he ψ t ρ hρ b
    hψ hρψ he' φ t' χ hχ b' hφ hχφ hE hP hPe hQ hQe hPQ hm
  obtain ⟨κ, B, lam, hB⟩ :=
    (hPe.isSelfAdjoint_hermitianDilation_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he'
      φ t' χ hχ b' hφ hχφ hm.le hP).exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent
      hK
  choose hBk hBD using hB
  choose u v hQv hPu huv using fun k ↦
    exists_toLp_eq_of_hermitianDilation_sectionChartSobolevRealization_eq_smul hμ he ψ t ρ hρ b hψ
      hρψ he' φ t' χ hχ b' hφ hχφ hE hP hPe hQ hQe hPQ hm (f := ⟨B k, hBk k⟩) (hBD k)
  refine ⟨κ, B, u, v, lam, fun k ↦ ⟨⟨hBk k, hBD k⟩, (huv k).symm, hQv k, hPu k⟩, ?_⟩
  simpa only [Complex.norm_real, Real.norm_eq_abs] using
    hK.northcott_norm_of_orthonormal B.orthonormal fun k ↦ ⟨hBk k, hBD k⟩

end IsSectionClassicalElliptic

end TauCeti
