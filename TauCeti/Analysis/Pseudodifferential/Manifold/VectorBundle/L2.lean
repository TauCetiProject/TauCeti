/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import TauCeti.LinearAlgebra.LinearPMap.CommonDomain
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Fredholm
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.L2
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Pairing
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Compact
import TauCeti.Analysis.InnerProductSpace.Complex.Basic
import TauCeti.Analysis.InnerProductSpace.LinearPMap.CommonDomain
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent
import TauCeti.Analysis.Normed.Operator.LinearPMap.CommonDomain
import TauCeti.Analysis.Normed.Operator.LinearPMap.CommonDomain.Spectrum
import TauCeti.Topology.Algebra.Module.LinearPMap.CommonDomain

/-!
# Pseudodifferential operators between bundles on a compact manifold as operators in `L²`

Let `M` be a compact manifold modelled on `ℝⁿ`, `μ` a finite measure on `M` with a smooth positive
density (`TauCeti.HasSmoothPositiveDensity`), and `E`, `F` smooth complex vector bundles with
finite-dimensional model fibres whose fibres carry Hermitian inner products with continuous norms
(`TauCeti.ContinuousFiberNorm`). Read the Sobolev spaces `H^s(M; E)` and `H^s(M; F)` through chart
and frame data whose chart cutoffs add up to `1` (`TauCeti.sectionChartSobolevSpace`). For
`s ≥ 0` these are subspaces of `L²(E, μ)` and `L²(F, μ)` (`TauCeti.sectionChartSobolevToLpSection`),
with `H⁰ = L²` (`TauCeti.sectionChartSobolevSpaceZeroEquivLpSection`).

A classical pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m ≥ 0` extends to a bounded
operator `H^m(M; E) → H⁰(M; F)` (`TauCeti.sectionChartSobolevExtension`). Read in `L²`, this is an
unbounded operator from `L²(E, μ)` to `L²(F, μ)` with domain `H^m(M; E)`, its **realization in
`L²`** (`TauCeti.sectionChartSobolevRealization`): a section `f ∈ L²(E, μ)` lies in its domain
exactly when `f ∈ H^m(M; E)` (`TauCeti.mem_domain_sectionChartSobolevRealization_iff`), whatever
the operator `P` (`TauCeti.domain_sectionChartSobolevRealization_eq`), and its value is then the
extension of `P` applied to `f`. On smooth sections it is `P`
(`TauCeti.sectionChartSobolevRealization_toLp`), and its domain is dense
(`TauCeti.dense_domain_sectionChartSobolevRealization`).

* **Formal adjoints.** If `Q : Γ(F) → Γ(E)` is a classical pseudodifferential operator of order `m`
  and a formal adjoint of `P` for `μ` and the Hermitian metrics,
  `∫ ⟪P u, v⟫ dμ = ∫ ⟪u, Q v⟫ dμ`, then the realizations of `P` and `Q` are formal adjoints of each
  other in `L²` (`TauCeti.isFormalAdjoint_sectionChartSobolevRealization`), so the realization of
  `Q` lies in the adjoint of that of `P` (`TauCeti.sectionChartSobolevRealization_le_adjoint`).
  Conversely, formally adjoint realizations make `Q` a formal adjoint of `P`, as they agree with
  `P` and `Q` on smooth sections
  (`TauCeti.integral_inner_eq_of_isFormalAdjoint_sectionChartSobolevRealization`).
* **Closedness.** If `P` is elliptic, its realization is a **closed** operator
  (`TauCeti.IsSectionClassicalElliptic.isClosed_sectionChartSobolevRealization`), by the elliptic
  estimate `‖x‖_{H^m} ≤ C (‖P x‖_{H⁰} + ‖x‖_{H⁰})`
  (`TauCeti.IsSectionClassicalElliptic.exists_norm_le_mul_norm_sectionChartSobolevExtension_add`).
* **Weak solutions.** Suppose the Hermitian metric of `E` is smooth: its real part is a smooth
  Riemannian metric (`IsContMDiffRiemannianBundle`). Let `Q : Γ(F) → Γ(E)` be elliptic of order
  `m`, with formal adjoint `P`. Every weak `L²` solution of `Q f = g`, that is every
  `f ∈ L²(F, μ)` with `⟪f, P u⟫ = ⟪g, u⟫` for some `g ∈ L²(E, μ)` and all smooth `u`, lies in
  `H^m(M; F)`
  (`IsSectionClassicalElliptic.exists_sectionChartSobolevToLpSection_eq_of_forall_inner_eq`).
  Indeed `Q` maps `f ∈ H⁰(M; F)` to an element of `H^{-m}(M; E)`, whose pairings with the smooth
  sections `v` of `E` (`TauCeti.sectionChartSobolevPairing`) are `⟪P v, f⟫ = ⟪v, g⟫`, those of
  `g`. These pairings determine the elements of `H^{-m}(M; E)`
  (`TauCeti.eq_of_forall_sectionChartSobolevPairing_eq`), so `Q f = g`, and elliptic regularity
  on the Sobolev scale (`TauCeti.IsSectionClassicalElliptic.exists_sectionChartSobolevInclusion_eq`)
  puts `f` in `H^m(M; F)`. So the weak equation `Q f = g` describes the graph of the realization
  of `Q`
  (`IsSectionClassicalElliptic.mem_graph_sectionChartSobolevRealization_iff_forall_inner_eq`).
* **Adjoints.** Consequently the adjoint of the realization of `P` is the realization of its
  elliptic formal adjoint `Q`, with domain `H^m(M; F)`
  (`TauCeti.IsSectionClassicalElliptic.adjoint_sectionChartSobolevRealization`). In particular
  the realization of a formally self-adjoint elliptic operator `P : Γ(E) → Γ(E)` is
  **self-adjoint**
  (`TauCeti.IsSectionClassicalElliptic.isSelfAdjoint_sectionChartSobolevRealization`).
* **Elliptic regularity in `L²`.** If `P` is elliptic of order `m ≥ 0`, then for `y` in the
  domain of its realization `A` and `s ≥ 0`, `A y ∈ H^s(M; F)` exactly when `y ∈ H^{s + m}(M; E)`
  (`TauCeti.IsSectionClassicalElliptic.sectionChartSobolevRealization_apply_mem_range_iff`); in
  particular the kernel of `A` lies in every `H^s(M; E)`, and if `A y` is the class of a smooth
  section `f`, then `y` is the class of a smooth section `u` with `P u = f`
  (`TauCeti.IsSectionClassicalElliptic.exists_toLp_eq_of_sectionChartSobolevRealization_eq_toLp`).
* **Sums, multiples and compositions.** The realization of the identity is the identity of
  `L²(E, μ)` (`TauCeti.sectionChartSobolevRealization_one`); with domain `H^r(M; E)` it still maps
  `f` to `f` (`TauCeti.sectionChartSobolevRealization_id_apply`). The realization of a sum `P + R`
  is the sum of the realizations on their common domain
  (`TauCeti.sectionChartSobolevRealization_add_apply`,
  `TauCeti.sectionChartSobolevRealization_id_add_apply`), and the realization of a multiple `a P`
  is `a` times that of `P` (`TauCeti.sectionChartSobolevRealization_smul`). For `Q : Γ(F) → Γ(G)`
  of order `m' ≥ 0`, the realization of `Q ∘ P` is the composite of the realizations on its domain
  `H^{m' + m}(M; E)` (`TauCeti.sectionChartSobolevRealization_comp_apply`). If `P` is elliptic,
  this domain is exactly the set of `f ∈ H^m(M; E)` with `P f ∈ H^{m'}(M; F)`
  (`TauCeti.IsSectionClassicalElliptic.mem_domain_sectionChartSobolevRealization_comp_iff`).
* **Compact resolvent.** For `m > 0` the domain `H^m(M; E)` embeds compactly in `L²(E, μ)`
  (`TauCeti.isCompactOperator_sectionChartSobolevToLpSection`), so the realization of
  `P : Γ(E) → Γ(E)` has compact resolvent as soon as it has a resolvent point
  (`TauCeti.hasCompactResolvent_sectionChartSobolevRealization_iff`), and then a discrete spectrum
  (`TauCeti.finite_inter_spectrum_sectionChartSobolevRealization`) consisting of eigenvalues
  (`TauCeti.mem_spectrum_sectionChartSobolevRealization_iff`). This is the case for a
  formally self-adjoint elliptic `P` when the Hermitian metric is smooth
  (`TauCeti.IsSectionClassicalElliptic.hasCompactResolvent_sectionChartSobolevRealization`), whose
  realization therefore has a Hilbert basis of eigenvectors with real eigenvalues.

This is the bundle form of `TauCeti.chartSobolevRealization`, for operators on functions. Its
self-adjoint realizations are the closed operators on `L²` through which the spectral theory and
the functional calculus of elliptic operators between bundles, such as Dirac-type operators and
the Laplacians of elliptic complexes, are developed.

## Main definitions

* `TauCeti.sectionChartSobolevRealization`: the realization of `P : Γ(E) → Γ(F)` as an operator from
  `L²(E, μ)` to `L²(F, μ)` with domain `H^m(M; E)`.

## Main results

* `TauCeti.sectionChartSobolevRealization_toLp`: on smooth sections the realization is `P`.
* `TauCeti.dense_domain_sectionChartSobolevRealization`: its domain is dense.
* `TauCeti.isFormalAdjoint_sectionChartSobolevRealization`,
  `TauCeti.sectionChartSobolevRealization_le_adjoint`: formal adjoints give formally adjoint
  realizations.
* `TauCeti.integral_inner_eq_of_isFormalAdjoint_sectionChartSobolevRealization`: conversely,
  formally adjoint realizations come from formal adjoints.
* `TauCeti.IsSectionClassicalElliptic.isClosed_sectionChartSobolevRealization`: the realization of
  an elliptic operator is closed.
* `TauCeti.sectionChartSobolevPairing_comp_sectionChartSobolevExtension`: pairing the extension
  `H⁰(M; F) → H^{-m}(M; E)` of an operator with a smooth section `v` is the `L²` inner product with
  its formal adjoint applied to `v`.
* `TauCeti.IsSectionClassicalElliptic.exists_sectionChartSobolevToLpSection_eq_of_forall_inner_eq`:
  weak `L²` solutions of an elliptic equation lie in `H^m(M; F)`.
* `TauCeti.IsSectionClassicalElliptic.mem_graph_sectionChartSobolevRealization_iff_forall_inner_eq`:
  the graph of the realization of an elliptic operator consists of the weak solutions `(f, g)` of
  `Q f = g`.
* `TauCeti.IsSectionClassicalElliptic.sectionChartSobolevRealization_apply_mem_range_iff`: elliptic
  regularity in `L²`; with
  `ker_sectionChartSobolevRealization_subset_range_sectionChartSobolevToLpSection` in the same
  namespace, the regularity of the kernel, and with
  `exists_toLp_eq_of_sectionChartSobolevRealization_eq_toLp`, smooth solutions for smooth
  right-hand sides.
* `TauCeti.sectionChartSobolevRealization_one`, `TauCeti.sectionChartSobolevRealization_id_apply`,
  `TauCeti.sectionChartSobolevRealization_add_apply`, `TauCeti.sectionChartSobolevRealization_smul`,
  `TauCeti.sectionChartSobolevRealization_comp_apply`,
  `TauCeti.IsSectionClassicalElliptic.mem_domain_sectionChartSobolevRealization_comp_iff`: the
  realizations of the identity, of sums, of scalar multiples and of compositions.
* `TauCeti.IsSectionClassicalElliptic.adjoint_sectionChartSobolevRealization`: the adjoint of the
  realization is the realization of the elliptic formal adjoint.
* `TauCeti.IsSectionClassicalElliptic.isSelfAdjoint_sectionChartSobolevRealization`: a formally
  self-adjoint elliptic operator has a self-adjoint realization.
* `TauCeti.sectionChartSobolevRealization_toLp_of_eq_smul` and
  `TauCeti.exists_mem_domain_sectionChartSobolevRealization_eq_smul` give the eigenvector
  equations for the realization from one smooth eigensection or an indexed family.
* `TauCeti.hasCompactResolvent_sectionChartSobolevRealization_iff`,
  `TauCeti.finite_inter_spectrum_sectionChartSobolevRealization`,
  `TauCeti.mem_spectrum_sectionChartSobolevRealization_iff`: for `m > 0`, compact resolvent
  and a discrete spectrum of eigenvalues as soon as there is a resolvent point.
* `TauCeti.IsSectionClassicalElliptic.hasCompactResolvent_sectionChartSobolevRealization`: a
  formally self-adjoint elliptic operator of positive order has compact resolvent when the
  Hermitian metric is smooth.

## References

* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, 2nd ed., Springer, 2001,
  Chapter I, §8 (operators on a compact manifold as closed operators in `L²`, their closedness
  from the elliptic estimate, their adjoints, and the discrete spectrum, Theorem 8.3).
* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Chapter III, §5 (elliptic operators between bundles on a compact manifold, their closures and
  adjoints).
-/

public section

noncomputable section

open Bundle MeasureTheory OpenPartialHomeomorph
open scoped ContDiff Manifold Distributions InnerProductSpace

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
  (P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
  {m : ℝ} (hm : 0 ≤ m)

/-! ### The realization in `L²` -/

/-- The **realization in `L²`** of an operator `P : Γ(E) → Γ(F)` between the smooth sections of
bundles with Hermitian fibres over a compact manifold, with domain the Sobolev space `H^m(M; E)` of
chart and frame data, `m ≥ 0`: the partial operator `LinearMap.domainOperator` from `L²(E, μ)` to
`L²(F, μ)` of the pair formed by the injection `TauCeti.sectionChartSobolevToLpSection` of
`H^m(M; E)` into `L²(E, μ)` and the extension `H^m(M; E) → H⁰(M; F)` of `P`
(`TauCeti.sectionChartSobolevExtension`) read in `L²` through `H⁰(M; F) = L²(F, μ)`. Its domain is
the image of `H^m(M; E)`, and it sends the image of `x` to that of the extension of `P` at `x`.
The extension is meaningful when `P` satisfies the a priori estimate
`‖P u‖_{H⁰} ≤ C ‖u‖_{H^m}` on smooth sections, for instance when `P` is a classical
pseudodifferential operator of order `m`; it then agrees with `P` on smooth sections
(`TauCeti.sectionChartSobolevRealization_toLp`). Otherwise the extension, and with it the
realization, is a junk value unrelated to `P`. -/
def sectionChartSobolevRealization : LpSection ℂ V E 2 μ →ₗ.[ℂ] LpSection ℂ W F 2 μ :=
  LinearMap.domainOperator (sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hm).toLinearMap
    ((sectionChartSobolevSpaceZeroEquivLpSection μ he' φ t' χ hχ b' hμ hφ hχφ :
        sectionChartSobolevSpace he' φ t' χ hχ b' 0 →L[ℂ] LpSection ℂ W F 2 μ) ∘L
      sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P m 0).toLinearMap
    (sectionChartSobolevToLpSection_injective he ψ t ρ hρ b hμ hψ hρψ hm)

/-- The realization is the partial operator `LinearMap.domainOperator` of the injection
`H^m(M; E) → L²(E, μ)` and the extension of `P` read in `L²`; rewrite with this lemma to apply the
graph and domain lemmas of `domainOperator`, and evaluate with
`TauCeti.sectionChartSobolevRealization_apply`. -/
theorem sectionChartSobolevRealization_def :
    sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P hm =
      LinearMap.domainOperator
        (sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hm).toLinearMap
        ((sectionChartSobolevSpaceZeroEquivLpSection μ he' φ t' χ hχ b' hμ hφ hχφ :
            sectionChartSobolevSpace he' φ t' χ hχ b' 0 →L[ℂ] LpSection ℂ W F 2 μ) ∘L
          sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P m 0).toLinearMap
        (sectionChartSobolevToLpSection_injective he ψ t ρ hρ b hμ hψ hρψ hm) :=
  (rfl)

/-- **Evaluation of the realization.** The realization sends the image in `L²(E, μ)` of
`x ∈ H^m(M; E)` to the image in `L²(F, μ)` of the extension of `P` at `x`. -/
theorem sectionChartSobolevRealization_apply
    {y : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P
      hm).domain}
    {x : sectionChartSobolevSpace he ψ t ρ hρ b m}
    (hx : sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hm x = y) :
    sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P hm y =
      sectionChartSobolevSpaceZeroEquivLpSection μ he' φ t' χ hχ b' hμ hφ hχφ
        (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P m 0 x) :=
  -- The domain of the realization depends on it, so `sectionChartSobolevRealization_def` cannot be
  -- rewritten here; `domainOperator_apply` applies through the definitional unfolding instead.
  LinearMap.domainOperator_apply _ _ _ hx

/-- **The domain of the realization is `H^m(M; E)`.** A section in `L²(E, μ)` lies in the domain of
the realization exactly when it is the image of an element of `H^m(M; E)`. -/
theorem mem_domain_sectionChartSobolevRealization_iff {f : LpSection ℂ V E 2 μ} :
    f ∈ (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P
      hm).domain ↔ ∃ x, sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hm x = f := by
  rw [sectionChartSobolevRealization_def]
  exact LinearMap.mem_domain_domainOperator_iff _ _ _

/-- **The domain of the realization does not depend on the operator.** The realizations of any two
operators `P, Q : Γ(E) → Γ(F)` have the same domain, the image of `H^m(M; E)` in `L²(E, μ)`. -/
theorem domain_sectionChartSobolevRealization_eq
    (Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
    (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P hm).domain =
      (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ Q
        hm).domain :=
  Submodule.ext fun _ ↦
    (mem_domain_sectionChartSobolevRealization_iff hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ
      P hm).trans
      (mem_domain_sectionChartSobolevRealization_iff hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ
        hχφ Q hm).symm

/-- The image in `L²(E, μ)` of an element of `H^m(M; E)` lies in the domain of the realization. -/
theorem sectionChartSobolevToLpSection_mem_domain_sectionChartSobolevRealization
    (x : sectionChartSobolevSpace he ψ t ρ hρ b m) :
    sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hm x ∈
      (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P
        hm).domain :=
  (mem_domain_sectionChartSobolevRealization_iff hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P
    hm).2 ⟨x, rfl⟩

/-- Smooth sections lie in the domain of the realization. -/
theorem toLp_mem_domain_sectionChartSobolevRealization
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    ContMDiffSection.toLp 2 μ u ∈
      (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P
        hm).domain := by
  rw [← sectionChartSobolevToLpSection_toSectionChartSobolevSpace he ψ t ρ hρ b hμ hψ hρψ hm u]
  exact sectionChartSobolevToLpSection_mem_domain_sectionChartSobolevRealization hμ he ψ t ρ hρ b
    hψ hρψ he' φ t' χ hχ b' hφ hχφ P hm _

/-- **On smooth sections the realization is `P`.** For a classical pseudodifferential operator
`P : Γ(E) → Γ(F)` of order `m`, the realization of `P` sends the class of a smooth section `u` in
`L²(E, μ)` to the class of `P u` in `L²(F, μ)`. -/
theorem sectionChartSobolevRealization_toLp
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P hm
        ⟨ContMDiffSection.toLp 2 μ u, toLp_mem_domain_sectionChartSobolevRealization hμ he ψ t ρ hρ
          b hψ hρψ he' φ t' χ hχ b' hφ hχφ P hm u⟩ =
      ContMDiffSection.toLp 2 μ (P u) := by
  rw [sectionChartSobolevRealization_apply hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P hm
      (sectionChartSobolevToLpSection_toSectionChartSobolevSpace he ψ t ρ hρ b hμ hψ hρψ hm u),
    sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hP hψ hρψ (by linarith),
    sectionChartSobolevSpaceZeroEquivLpSection_toSectionChartSobolevSpace]

/-- **The realization on smoother sections.** For a classical pseudodifferential operator
`P : Γ(E) → Γ(F)` of order `m ≥ 0`, `m ≤ r` and `0 ≤ q ≤ r - m`, the realization of `P` sends the
image in `L²(E, μ)` of `x ∈ H^r(M; E) ⊆ H^m(M; E)` to the image in `L²(F, μ)` of the extension
`H^r(M; E) → H^q(M; F)` of `P` at `x`. -/
theorem sectionChartSobolevRealization_apply_sectionChartSobolevInclusion
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) {r q : ℝ} (hmr : m ≤ r) (hq : 0 ≤ q)
    (hqr : q ≤ r - m)
    {y : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P
      hm).domain}
    {x : sectionChartSobolevSpace he ψ t ρ hρ b r}
    (hx : sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hm
      (sectionChartSobolevInclusion he ψ t ρ hρ b hmr x) = y) :
    sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P hm y =
      sectionChartSobolevToLpSection μ he' φ t' χ hχ b' hμ hφ hχφ hq
        (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P r q x) := by
  rw [sectionChartSobolevRealization_apply hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P hm hx,
    sectionChartSobolevToLpSection_apply, ← ContinuousLinearMap.comp_apply
      (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P m 0),
    sectionChartSobolevExtension_comp_sectionChartSobolevInclusion_of_mem hP hψ hρψ hmr hq
      (by rw [sub_self]) hqr, ContinuousLinearMap.comp_apply]

/-- The domain `H^m(M; E)` of the realization is dense in `L²(E, μ)`: it contains the smooth
sections. -/
theorem dense_domain_sectionChartSobolevRealization :
    Dense ((sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P
      hm).domain : Set (LpSection ℂ V E 2 μ)) :=
  (ContMDiffSection.denseRange_toLp (I := 𝓘(ℝ, CoordinateSpace n)) 2 μ
      ENNReal.ofNat_ne_top).mono <| by
    rintro _ ⟨u, rfl⟩
    exact toLp_mem_domain_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b'
      hφ hχφ P hm u

variable {P}

/-- **The adjoint of the realization is tested against smooth sections.** For a classical
pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m ≥ 0` and `f` in the domain of the adjoint
of its realization, `⟪f, P v⟫ = ⟪(P)† f, v⟫` in `L²` for every smooth section `v` of `E`. -/
theorem inner_toLp_eq_inner_adjoint_sectionChartSobolevRealization
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (f : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P
      hm).adjoint.domain) (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    ⟪(f : LpSection ℂ W F 2 μ), ContMDiffSection.toLp 2 μ (P v)⟫_ℂ =
      ⟪(sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P
        hm).adjoint f, ContMDiffSection.toLp 2 μ v⟫_ℂ := by
  have h := LinearPMap.adjoint_isFormalAdjoint (dense_domain_sectionChartSobolevRealization hμ he ψ
    t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P hm) f
    ⟨_, toLp_mem_domain_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ
      hχφ P hm v⟩
  rw [sectionChartSobolevRealization_toLp hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P hm hP
    v] at h
  exact h.symm

/-- **Formal adjoints have formally adjoint realizations.** If `P : Γ(E) → Γ(F)` and
`Q : Γ(F) → Γ(E)` are classical pseudodifferential operators of order `m ≥ 0` and `Q` is a formal
adjoint of `P` for `μ` and the Hermitian metrics, then `⟪P f, g⟫ = ⟪f, Q g⟫` in `L²` for `f` in
the domain `H^m(M; E)` of the realization of `P` and `g` in the domain `H^m(M; F)` of that of
`Q`. -/
theorem isFormalAdjoint_sectionChartSobolevRealization
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hPQ : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q v x⟫_ℂ ∂μ) :
    (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P
      hm).IsFormalAdjoint
      (sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ Q hm) := by
  rw [sectionChartSobolevRealization_def, sectionChartSobolevRealization_def]
  refine LinearMap.isFormalAdjoint_domainOperator_iff.2 fun x y ↦ ?_
  have h := inner_sectionChartSobolevToLpSection_eq_of_forall_integral_inner_eq he ψ t ρ hρ b hμ
    hψ hρψ he' φ t' χ hχ b' hφ hχφ hPQ hm le_rfl hm le_rfl
    (sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hP hψ hρψ (by linarith))
    (sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hQ hφ hχφ (by linarith)) x y
  simpa using h

/-- **The realization of a formal adjoint lies in the adjoint.** If `P : Γ(E) → Γ(F)` and
`Q : Γ(F) → Γ(E)` are classical pseudodifferential operators of order `m ≥ 0` and `Q` is a formal
adjoint of `P` for `μ` and the Hermitian metrics, the adjoint of the realization of `P` extends the
realization of `Q`. For a formally self-adjoint `P` this says that the realization of `P` is
symmetric. -/
theorem sectionChartSobolevRealization_le_adjoint
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hPQ : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q v x⟫_ℂ ∂μ) :
    sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ Q hm ≤
      (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P
        hm).adjoint :=
  (isFormalAdjoint_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ
    hm hP hQ hPQ).le_adjoint
    (dense_domain_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P
      hm)

/-- **Formally adjoint realizations come from formal adjoints.** If `P : Γ(E) → Γ(F)` and
`Q : Γ(F) → Γ(E)` are classical pseudodifferential operators of order `m ≥ 0` whose realizations in
`L²` are formal adjoints of each other, `⟪P f, g⟫ = ⟪f, Q g⟫` for `f` in the domain `H^m(M; E)` and
`g` in the domain `H^m(M; F)`, then `Q` is a formal adjoint of `P` for `μ` and the Hermitian
metrics: `∫ ⟪P u, v⟫ dμ = ∫ ⟪u, Q v⟫ dμ` for all smooth sections `u` and `v`. This is the converse
of `TauCeti.isFormalAdjoint_sectionChartSobolevRealization`; for `Q = P` it says that an operator
with a symmetric realization is formally self-adjoint. -/
theorem integral_inner_eq_of_isFormalAdjoint_sectionChartSobolevRealization
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hPQ : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P
      hm).IsFormalAdjoint
      (sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ Q hm))
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
    ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q v x⟫_ℂ ∂μ := by
  have h := hPQ ⟨_, toLp_mem_domain_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t'
    χ hχ b' hφ hχφ P hm u⟩ ⟨_, toLp_mem_domain_sectionChartSobolevRealization hμ he' φ t' χ hχ b'
    hφ hχφ he ψ t ρ hρ b hψ hρψ Q hm v⟩
  rwa [sectionChartSobolevRealization_toLp hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P hm hP,
    sectionChartSobolevRealization_toLp hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ Q hm hQ,
    ContMDiffSection.inner_toLp, ContMDiffSection.inner_toLp] at h

/-- **The realization of an elliptic operator is closed.** If `P : Γ(E) → Γ(F)` is an elliptic
classical pseudodifferential operator of order `m ≥ 0`, its realization from `L²(E, μ)` to
`L²(F, μ)` with domain `H^m(M; E)` is a closed operator: by the elliptic estimate, the norm of the
Hilbert space `H^m(M; E)` is bounded by the graph norm. -/
theorem IsSectionClassicalElliptic.isClosed_sectionChartSobolevRealization
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P) :
    (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P
      hm).IsClosed := by
  rw [sectionChartSobolevRealization_def]
  set J₀ := sectionChartSobolevSpaceZeroEquivLpSection μ he ψ t ρ hρ b hμ hψ hρψ
  set J₀' := sectionChartSobolevSpaceZeroEquivLpSection μ he' φ t' χ hχ b' hμ hφ hχφ
  -- The norms on `H⁰(M; E)` and `H⁰(M; F)` are bounded by those on `L²`.
  set K₀ := (J₀.symm : LpSection ℂ V E 2 μ →L[ℂ] sectionChartSobolevSpace he ψ t ρ hρ b 0)
  set K₀' := (J₀'.symm : LpSection ℂ W F 2 μ →L[ℂ] sectionChartSobolevSpace he' φ t' χ hχ b' 0)
  set D := max ‖K₀‖ ‖K₀'‖
  have hJ₀ (y : sectionChartSobolevSpace he ψ t ρ hρ b 0) : ‖y‖ ≤ D * ‖J₀ y‖ := by
    simpa [K₀] using (K₀.le_opNorm (J₀ y)).trans (by gcongr; exact le_max_left _ _)
  have hJ₀' (y : sectionChartSobolevSpace he' φ t' χ hχ b' 0) : ‖y‖ ≤ D * ‖J₀' y‖ := by
    simpa [K₀'] using (K₀'.le_opNorm (J₀' y)).trans (by gcongr; exact le_max_right _ _)
  obtain ⟨C, hC⟩ := hPe.exists_norm_le_mul_norm_sectionChartSobolevExtension_add (t := t)
    (hρ := hρ) (b := b) (t' := t') (hχ := hχ) (b' := b') hP hψ hρψ hφ hχφ (s := m) hm
  -- The elliptic estimate bounds the norm of `H^m(M; E)` by the graph norm.
  refine ContinuousLinearMap.isClosed_domainOperator_of_norm_le (C := |C| * D) fun x ↦ ?_
  have hPx := hJ₀' (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P m 0 x)
  have hx := hJ₀ (sectionChartSobolevInclusion he ψ t ρ hρ b hm x)
  rw [sub_self] at hC
  calc ‖x‖ ≤ |C| * (‖sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P m 0 x‖ +
        ‖sectionChartSobolevInclusion he ψ t ρ hρ b hm x‖) :=
        (hC x).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
    _ ≤ |C| * (D * ‖J₀' (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P m 0 x)‖ +
        D * ‖J₀ (sectionChartSobolevInclusion he ψ t ρ hρ b hm x)‖) := by gcongr
    _ = |C| * D * (‖sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hm x‖ +
        ‖((J₀' : sectionChartSobolevSpace he' φ t' χ hχ b' 0 →L[ℂ] LpSection ℂ W F 2 μ) ∘L
          sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P m 0) x‖) := by
        rw [sectionChartSobolevToLpSection_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.coe_coe]
        ring

/-! ### Elliptic regularity in `L²` -/

section Regularity

/-- **Elliptic regularity in `L²`.** On a compact manifold, let `P : Γ(E) → Γ(F)` be an elliptic
classical pseudodifferential operator of order `m ≥ 0`, with realization `A` from `L²(E, μ)` to
`L²(F, μ)` of domain `H^m(M; E)`. For `y` in the domain of `A` and `s ≥ 0`, `A y ∈ H^s(M; F)` if
and only if `y ∈ H^{s + m}(M; E)`. -/
theorem IsSectionClassicalElliptic.sectionChartSobolevRealization_apply_mem_range_iff
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    {s : ℝ} (hs : 0 ≤ s)
    (y : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P
      hm).domain) :
    sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P hm y ∈
        Set.range (sectionChartSobolevToLpSection μ he' φ t' χ hχ b' hμ hφ hχφ hs) ↔
      (y : LpSection ℂ V E 2 μ) ∈
        Set.range
          (sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ (add_nonneg hs hm)) := by
  obtain ⟨x, hx⟩ := (mem_domain_sectionChartSobolevRealization_iff hμ he ψ t ρ hρ b hψ hρψ he' φ t'
    χ hχ b' hφ hχφ P hm).1 y.property
  rw [sectionChartSobolevRealization_apply hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P hm hx]
  constructor
  · -- If `P x ∈ H^s(M; F)`, then `x ∈ H^{s + m}(M; E)`.
    rintro ⟨z, hz⟩
    rw [sectionChartSobolevToLpSection_apply] at hz
    obtain ⟨x', rfl⟩ := hPe.exists_sectionChartSobolevInclusion_eq_of_add_eq hP hψ hρψ hφ hχφ
      (zero_add m) rfl hs
      ((sectionChartSobolevSpaceZeroEquivLpSection μ he' φ t' χ hχ b' hμ hφ hχφ).injective hz).symm
    exact ⟨x', by rw [← hx, sectionChartSobolevToLpSection_sectionChartSobolevInclusion]⟩
  · -- If `x ∈ H^{s + m}(M; E)`, then `P x ∈ H^s(M; F)`.
    rintro ⟨x', hx'⟩
    have hxx' : sectionChartSobolevInclusion he ψ t ρ hρ b (le_add_of_nonneg_left hs : m ≤ s + m)
        x' = x :=
      sectionChartSobolevToLpSection_injective he ψ t ρ hρ b hμ hψ hρψ hm (by
        rw [sectionChartSobolevToLpSection_sectionChartSobolevInclusion, hx', hx])
    refine ⟨sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P (s + m) s x', ?_⟩
    rw [sectionChartSobolevToLpSection_apply, ← hxx']
    congr 1
    exact (DFunLike.congr_fun (sectionChartSobolevExtension_comp_sectionChartSobolevInclusion_of_mem
      hP hψ hρψ (le_add_of_nonneg_left hs) hs (by simp) (by simp)) x').symm

namespace IsSectionClassicalElliptic

/-- **The kernel of the realization is regular.** On a compact manifold, let `P : Γ(E) → Γ(F)` be
an elliptic classical pseudodifferential operator of order `m ≥ 0`. The kernel of its realization
from `L²(E, μ)` to `L²(F, μ)` lies in `H^s(M; E)` for every `s ≥ 0`. -/
theorem ker_sectionChartSobolevRealization_subset_range_sectionChartSobolevToLpSection
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    {s : ℝ} (hs : 0 ≤ s) :
    ((sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P hm).ker :
        Set (LpSection ℂ V E 2 μ)) ⊆
      Set.range (sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hs) := by
  intro f hf
  obtain ⟨y, rfl, hy⟩ := LinearPMap.mem_ker_iff.1 hf
  -- `A y = 0` lies in `H^s(M; F)`, so `y ∈ H^{s + m}(M; E) ⊆ H^s(M; E)`.
  refine range_sectionChartSobolevToLpSection_subset he ψ t ρ hρ b hμ hψ hρψ hs
    (le_add_of_nonneg_right hm) ?_
  exact (hPe.sectionChartSobolevRealization_apply_mem_range_iff hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ
    hχ b' hφ hχφ hm hP hs y).1 ⟨0, by rw [hy, map_zero]⟩

/-- **Smooth right-hand sides give smooth solutions.** On a compact manifold, let
`P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of order `m ≥ 0`. If its
realization from `L²(E, μ)` to `L²(F, μ)` sends `y` to the class of a smooth section `f` of `F`,
then `y` is the class of a smooth section `u` of `E` with `P u = f`. -/
theorem exists_toLp_eq_of_sectionChartSobolevRealization_eq_toLp
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    {y : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P
      hm).domain}
    {f : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hy : sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P hm y =
      ContMDiffSection.toLp 2 μ f) :
    ∃ u, P u = f ∧ ContMDiffSection.toLp 2 μ u = y := by
  obtain ⟨x, hx⟩ := (mem_domain_sectionChartSobolevRealization_iff hμ he ψ t ρ hρ b hψ hρψ he' φ t'
    χ hχ b' hφ hχφ P hm).1 y.property
  rw [sectionChartSobolevRealization_apply hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P hm hx,
    ← sectionChartSobolevSpaceZeroEquivLpSection_toSectionChartSobolevSpace he' φ t' χ hχ b' hμ hφ
      hχφ f] at hy
  -- The extension of `P` at `x` is the smooth section `f`, of order `0 = m - m`, so `x` is smooth.
  have key (r : ℝ) (hr : r = m - m)
      (h : sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P m r x =
        toSectionChartSobolevSpace he' φ t' χ hχ b' r f) :
      ∃ u, toSectionChartSobolevSpace he ψ t ρ hρ b m u = x ∧ P u = f := by
    subst hr
    exact hPe.exists_toSectionChartSobolevSpace_eq hP hψ hρψ hφ hχφ h
  obtain ⟨u, rfl, hu⟩ := key 0 (sub_self m).symm
    ((sectionChartSobolevSpaceZeroEquivLpSection μ he' φ t' χ hχ b' hμ hφ hχφ).injective hy)
  exact ⟨u, hu, by rw [← hx, sectionChartSobolevToLpSection_toSectionChartSobolevSpace]⟩

end IsSectionClassicalElliptic

end Regularity

/-! ### Compositions -/

/-- **The realization of the identity.** With domain `H⁰(M; E) = L²(E, μ)`, the realization of the
identity operator of `Γ(E)` is the identity of `L²(E, μ)`. -/
@[simp]
theorem sectionChartSobolevRealization_one :
    sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ 1 le_rfl =
      (LinearMap.id : LpSection ℂ V E 2 μ →ₗ[ℂ] LpSection ℂ V E 2 μ).toPMap ⊤ := by
  set J₀ := sectionChartSobolevSpaceZeroEquivLpSection μ he ψ t ρ hρ b hμ hψ hρψ
  have hext : sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b 1 0 0 = 1 := by
    rw [Module.End.one_eq_id]
    exact sectionChartSobolevExtension_id_self
  have hJ₀ (f : LpSection ℂ V E 2 μ) :
      sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ le_rfl (J₀.symm f) = f := by
    simp [J₀]
  refine LinearPMap.ext (top_unique fun f _ ↦ ?_) fun f hf _ ↦ ?_
  · exact (mem_domain_sectionChartSobolevRealization_iff hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ
      hρψ 1 le_rfl).2 ⟨_, hJ₀ f⟩
  · rw [sectionChartSobolevRealization_apply hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ 1 le_rfl
      (y := ⟨f, hf⟩) (hJ₀ f), hext]
    simp [J₀]

/-- **The realization of the identity on `H^r`.** With domain `H^r(M; E)`, `r ≥ 0`, the realization
in `L²(E, μ)` of the identity operator of `Γ(E)` maps every `f` in its domain to `f`. -/
@[simp]
theorem sectionChartSobolevRealization_id_apply {r : ℝ} (hr : 0 ≤ r)
    (f : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ LinearMap.id
      hr).domain) :
    sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ LinearMap.id hr f =
      f := by
  obtain ⟨x, hx⟩ := (mem_domain_sectionChartSobolevRealization_iff hμ he ψ t ρ hρ b hψ hρψ he ψ t
    ρ hρ b hψ hρψ _ hr).1 f.property
  rw [sectionChartSobolevRealization_apply hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ _ hr
      (y := f) hx,
    sectionChartSobolevExtension_id_eq_sectionChartSobolevInclusion hψ hρψ hr,
    ← sectionChartSobolevToLpSection_apply, hx]

/-- **The realization of a sum.** Let `P, R : Γ(E) → Γ(F)` be classical pseudodifferential
operators of orders `m, m' ≤ r`, where `r ≥ 0`. The realizations in `L²` of `P + R`, `P` and `R`
all have domain `H^r(M; E)`, and `(P + R) f = P f + R f` on it. -/
theorem sectionChartSobolevRealization_add_apply
    {R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    {m' r : ℝ} (hr : 0 ≤ r) (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hR : R ∈ sectionClassicalPseudodifferentialOperators m') (hmr : m ≤ r) (hm'r : m' ≤ r)
    (f : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ (P + R)
      hr).domain) :
    ∃ (hfP : (f : LpSection ℂ V E 2 μ) ∈ (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ
        he' φ t' χ hχ b' hφ hχφ P hr).domain)
      (hfR : (f : LpSection ℂ V E 2 μ) ∈ (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ
        he' φ t' χ hχ b' hφ hχφ R hr).domain),
      sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ (P + R) hr f =
        sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P hr
            ⟨f, hfP⟩ +
          sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ R hr
            ⟨f, hfR⟩ := by
  obtain ⟨x, hx⟩ := (mem_domain_sectionChartSobolevRealization_iff hμ he ψ t ρ hρ b hψ hρψ he' φ t'
    χ hχ b' hφ hχφ _ hr).1 f.property
  have hfP : (f : LpSection ℂ V E 2 μ) ∈ (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ
      he' φ t' χ hχ b' hφ hχφ P hr).domain := by
    rw [← hx]
    exact sectionChartSobolevToLpSection_mem_domain_sectionChartSobolevRealization hμ he ψ t ρ hρ b
      hψ hρψ he' φ t' χ hχ b' hφ hχφ P hr x
  have hfR : (f : LpSection ℂ V E 2 μ) ∈ (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ
      he' φ t' χ hχ b' hφ hχφ R hr).domain := by
    rw [← hx]
    exact sectionChartSobolevToLpSection_mem_domain_sectionChartSobolevRealization hμ he ψ t ρ hρ b
      hψ hρψ he' φ t' χ hχ b' hφ hχφ R hr x
  refine ⟨hfP, hfR, ?_⟩
  rw [sectionChartSobolevRealization_apply hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ _ hr
      (y := f) hx,
    sectionChartSobolevRealization_apply hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P hr
      (y := ⟨f, hfP⟩) hx,
    sectionChartSobolevRealization_apply hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ R hr
      (y := ⟨f, hfR⟩) hx,
    sectionChartSobolevExtension_add_of_mem hP hR hψ hρψ (by linarith) (by linarith),
    add_apply, map_add]

/-- **The realization of `1 + S`.** For a classical pseudodifferential operator `S : Γ(E) → Γ(E)`
of order `r ≥ 0`, the realizations in `L²(E, μ)` of `1 + S` and of `S`, both with domain
`H^r(M; E)`, satisfy `(1 + S) f = f + S f`. -/
theorem sectionChartSobolevRealization_id_add_apply
    {S : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} {r : ℝ}
    (hr : 0 ≤ r) (hS : S ∈ sectionClassicalPseudodifferentialOperators r)
    (f : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
      (LinearMap.id + S) hr).domain) :
    ∃ hf : (f : LpSection ℂ V E 2 μ) ∈ (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ
        he ψ t ρ hρ b hψ hρψ S hr).domain,
      sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
          (LinearMap.id + S) hr f =
        f + sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ S hr
          ⟨f, hf⟩ := by
  obtain ⟨hfid, hf, h⟩ := sectionChartSobolevRealization_add_apply hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ
    hρ b hψ hρψ hr id_mem_sectionClassicalPseudodifferentialOperators hS hr le_rfl f
  refine ⟨hf, ?_⟩
  rw [h, sectionChartSobolevRealization_id_apply hμ he ψ t ρ hρ b hψ hρψ hr ⟨f, hfid⟩]

/-- **The realization of a scalar multiple.** For a classical pseudodifferential operator
`P : Γ(E) → Γ(F)` of order `m ≥ 0` and `a ∈ ℂ`, the realization in `L²` of `a P`, with domain
`H^m(M; E)`, is `a` times the realization of `P`. This moves the `L²` theory between two
normalizations of a principal symbol, such as `c |ξ|² Id` and `|ξ|² Id` for a Laplace-type
operator: for `a ≠ 0` the two realizations have the same kernel (`LinearPMap.ker_smul`), their
resolvents are related by `LinearPMap.resolvent_smul`, and when both are self-adjoint with compact
resolvent the Green operator of `a P` is `a⁻¹` times that of `P` (`LinearPMap.greenOperator_smul`).
-/
theorem sectionChartSobolevRealization_smul (a : ℂ)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ (a • P) hm =
      a • sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P hm := by
  refine LinearPMap.ext (domain_sectionChartSobolevRealization_eq hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ
    hχ b' hφ hχφ _ hm P) fun f hf hg ↦ ?_
  obtain ⟨x, hx⟩ := (mem_domain_sectionChartSobolevRealization_iff hμ he ψ t ρ hρ b hψ hρψ he' φ t'
    χ hχ b' hφ hχφ P hm).1 hg
  rw [LinearPMap.smul_apply,
    sectionChartSobolevRealization_apply hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ _ hm
      (y := ⟨f, hf⟩) hx,
    sectionChartSobolevRealization_apply hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P hm
      (y := ⟨f, hg⟩) hx,
    sectionChartSobolevExtension_smul_of_mem a hP hψ hρψ (sub_self m).ge, smul_apply, map_smul]

section Comp

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
  {G : M → Type*} [TopologicalSpace (TotalSpace X G)] [∀ x, NormedAddCommGroup (G x)]
  [∀ x, InnerProductSpace ℂ (G x)] [FiberBundle X G] [VectorBundle ℝ X G] [VectorBundle ℂ X G]
  [ContMDiffVectorBundle ∞ X G 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm X G]
  {ι'' κ'' : Type*} [Fintype ι''] [Fintype κ'']
  {e'' : ι'' → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he'' : ∀ l, e'' l ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ϑ : ∀ l, 𝓓(⟨(e'' l).target, (e'' l).open_target⟩, ℝ))
  (t'' : ι'' → Trivialization X (π X G)) [∀ l, MemTrivializationAtlas (t'' l)]
  (σ : ι'' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hσ : ∀ l, tsupport (σ l) ⊆ (t'' l).baseSet)
  (b'' : Module.Basis κ'' ℂ X)
  (hϑ : ∀ x, ∑ l, (e'' l).cutoffPullback (he'' l) (ϑ l) 1 x = 1)
  (hσϑ : ∀ l, ∀ y ∈ tsupport (ϑ l), σ l ((e'' l).symm y) = 1)
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); X, G⟯}
  {m' r : ℝ} (hm' : 0 ≤ m') (hr : 0 ≤ r)

/-- **The realization of a composition.** Let `P : Γ(E) → Γ(F)` and `Q : Γ(F) → Γ(G)` be classical
pseudodifferential operators of orders `m, m' ≥ 0`, and `r = m' + m`. Every `f` in the domain
`H^r(M; E)` of the realization of `Q ∘ P` lies in the domain `H^m(M; E)` of the realization of
`P`, its image `P f` lies in the domain `H^{m'}(M; F)` of the realization of `Q`, and
`Q (P f) = (Q ∘ P) f`. -/
theorem sectionChartSobolevRealization_comp_apply
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m') (hmr : m' + m = r)
    (f : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he'' ϑ t'' σ hσ b'' hϑ hσϑ
      (Q ∘ₗ P) hr).domain) :
    ∃ (hf : (f : LpSection ℂ V E 2 μ) ∈ (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ
        he' φ t' χ hχ b' hφ hχφ P hm).domain)
      (hPf : sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P hm
          ⟨f, hf⟩ ∈ (sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he'' ϑ t'' σ hσ b''
            hϑ hσϑ Q hm').domain),
      sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he'' ϑ t'' σ hσ b'' hϑ hσϑ Q hm'
          ⟨_, hPf⟩ =
        sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he'' ϑ t'' σ hσ b'' hϑ hσϑ
          (Q ∘ₗ P) hr f := by
  obtain ⟨x, hx⟩ := (mem_domain_sectionChartSobolevRealization_iff hμ he ψ t ρ hρ b hψ hρψ he'' ϑ
    t'' σ hσ b'' hϑ hσϑ _ hr).1 f.property
  have hmr' : m ≤ r := by linarith
  -- `f` is the image of `x ∈ H^r(M; E) ⊆ H^m(M; E)`, and `P f` that of `P x ∈ H^{m'}(M; F)`.
  have hxm : sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hm
      (sectionChartSobolevInclusion he ψ t ρ hρ b hmr' x) = f := by
    rw [sectionChartSobolevToLpSection_sectionChartSobolevInclusion, hx]
  have hf : (f : LpSection ℂ V E 2 μ) ∈ (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ
      he' φ t' χ hχ b' hφ hχφ P hm).domain := by
    rw [← hxm]
    exact sectionChartSobolevToLpSection_mem_domain_sectionChartSobolevRealization hμ he ψ t ρ hρ b
      hψ hρψ he' φ t' χ hχ b' hφ hχφ P hm _
  have hPx : sectionChartSobolevToLpSection μ he' φ t' χ hχ b' hμ hφ hχφ hm'
      (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P r m' x) =
        sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P hm
          ⟨f, hf⟩ :=
    (sectionChartSobolevRealization_apply_sectionChartSobolevInclusion hμ he ψ t ρ hρ b hψ hρψ he' φ
      t' χ hχ b' hφ hχφ P hm hP hmr' hm' (by linarith) (y := ⟨f, hf⟩) hxm).symm
  have hPf : sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P hm
      ⟨f, hf⟩ ∈ (sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he'' ϑ t'' σ hσ b'' hϑ
        hσϑ Q hm').domain := by
    rw [← hPx]
    exact sectionChartSobolevToLpSection_mem_domain_sectionChartSobolevRealization hμ he' φ t' χ hχ
      b' hφ hχφ he'' ϑ t'' σ hσ b'' hϑ hσϑ Q hm' _
  refine ⟨hf, hPf, ?_⟩
  rw [sectionChartSobolevRealization_apply hμ he' φ t' χ hχ b' hφ hχφ he'' ϑ t'' σ hσ b'' hϑ hσϑ Q
      hm' (y := ⟨_, hPf⟩) hPx,
    sectionChartSobolevRealization_apply hμ he ψ t ρ hρ b hψ hρψ he'' ϑ t'' σ hσ b'' hϑ hσϑ _ hr
      (y := f) hx, ← ContinuousLinearMap.comp_apply,
    sectionChartSobolevExtension_comp_of_mem hP hQ hψ hρψ hφ hχφ (by linarith) (by simp)]

/-- **The domain of the realization of a composition with an elliptic operator.** Let
`P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of order `m ≥ 0`,
`Q : Γ(F) → Γ(G)` a classical pseudodifferential operator of order `m' ≥ 0`, and `r = m' + m`. A
section `f ∈ L²(E, μ)` lies in the domain `H^r(M; E)` of the realization of `Q ∘ P` exactly when
it lies in the domain `H^m(M; E)` of the realization of `P` and `P f` lies in the domain
`H^{m'}(M; F)` of the realization of `Q`. The forward direction holds without ellipticity
(`TauCeti.sectionChartSobolevRealization_comp_apply`); the converse is elliptic regularity. -/
theorem IsSectionClassicalElliptic.mem_domain_sectionChartSobolevRealization_comp_iff
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m') (hmr : m' + m = r)
    {f : LpSection ℂ V E 2 μ} :
    f ∈ (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he'' ϑ t'' σ hσ b'' hϑ hσϑ
        (Q ∘ₗ P) hr).domain ↔
      ∃ hf : f ∈ (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P
          hm).domain,
        sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P hm
            ⟨f, hf⟩ ∈
          (sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he'' ϑ t'' σ hσ b'' hϑ hσϑ Q
            hm').domain := by
  refine ⟨fun hf ↦ ?_, fun ⟨hf, hPf⟩ ↦ ?_⟩
  · obtain ⟨hf, hPf, -⟩ := sectionChartSobolevRealization_comp_apply hμ he ψ t ρ hρ b hψ hρψ he' φ
      t' χ hχ b' hφ hχφ hm he'' ϑ t'' σ hσ b'' hϑ hσϑ hm' hr hP hQ hmr ⟨f, hf⟩
    exact ⟨hf, hPf⟩
  -- `P f ∈ H^{m'}(M; F)`, so by elliptic regularity `f ∈ H^{m' + m}(M; E) = H^r(M; E)`.
  subst hmr
  exact (mem_domain_sectionChartSobolevRealization_iff hμ he ψ t ρ hρ b hψ hρψ he'' ϑ t'' σ hσ b''
    hϑ hσϑ _ hr).2 <| (hPe.sectionChartSobolevRealization_apply_mem_range_iff hμ he ψ t ρ hρ b hψ
      hρψ he' φ t' χ hχ b' hφ hχφ hm hP hm' ⟨f, hf⟩).1 <|
    (mem_domain_sectionChartSobolevRealization_iff hμ he' φ t' χ hχ b' hφ hχφ he'' ϑ t'' σ hσ b''
      hϑ hσϑ Q hm').1 hPf

end Comp

/-! ### Weak solutions and self-adjointness -/

section SelfAdjoint

variable {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}

omit [ContinuousFiberNorm V E] in
include hψ hρψ in
/-- **Transposition into `H^{-m}(M; E)`.** If `P : Γ(E) → Γ(F)` is a formal adjoint of a
classical pseudodifferential operator `Q : Γ(F) → Γ(E)` of order `m`, then pairing the extension
`H⁰(M; F) → H^{-m}(M; E)` of `Q` with a smooth section `v` of `E` is the `L²` inner product with
`P v`, read through `H⁰(M; F) = L²(F, μ)`. -/
theorem sectionChartSobolevPairing_comp_sectionChartSobolevExtension
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hPQ : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q v x⟫_ℂ ∂μ)
    (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
    sectionChartSobolevPairing μ he ψ t ρ hρ b v (0 - m) ∘L
        sectionChartSobolevExtension he' φ t' χ hχ b' he ψ t ρ hρ b Q 0 (0 - m) =
      innerSL ℂ (ContMDiffSection.toLp 2 μ (P v)) ∘L
        (sectionChartSobolevSpaceZeroEquivLpSection μ he' φ t' χ hχ b' hμ hφ hχφ :
          sectionChartSobolevSpace he' φ t' χ hχ b' 0 →L[ℂ] LpSection ℂ W F 2 μ) := by
  -- Put the real fibre metric `Re ⟪·, ·⟫_ℂ` in scope so that `hE` can be used as an instance.
  let _ := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E := hE
  refine LinearMap.rangeClosure_ext _ fun u ↦ ?_
  rw [ContinuousLinearMap.comp_apply,
    sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hQ hφ hχφ le_rfl,
    sectionChartSobolevPairing_toSectionChartSobolevSpace hμ hψ hρψ]
  simp [ContMDiffSection.inner_toLp, extendRCLike_innerₗ_eq_inner, hPQ]

/-- **Weak equations hold in `H^{-m}(M; E)`.** Let `Q : Γ(F) → Γ(E)` be a classical
pseudodifferential operator of order `m ≥ 0` with a formal adjoint `P : Γ(E) → Γ(F)`,
`∫ ⟪P u, v⟫ dμ = ∫ ⟪u, Q v⟫ dμ`, the Hermitian metric of `E` being smooth. If `f ∈ L²(F, μ)` and
`g ∈ L²(E, μ)` satisfy `⟪f, P u⟫ = ⟪g, u⟫` for every smooth section `u` of `E`, that is `Q f = g`
weakly, then the extension `H⁰(M; F) → H^{-m}(M; E)` of `Q` maps `f` to `g`: both are read in
`H⁰` through `H⁰ = L²`, and `g` is included into `H^{-m}(M; E)`. No ellipticity is assumed. -/
theorem sectionChartSobolevExtension_eq_sectionChartSobolevInclusion_of_forall_inner_eq
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hPQ : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q v x⟫_ℂ ∂μ)
    {f : LpSection ℂ W F 2 μ} {g : LpSection ℂ V E 2 μ}
    (hfg : ∀ u, ⟪f, ContMDiffSection.toLp 2 μ (P u)⟫_ℂ = ⟪g, ContMDiffSection.toLp 2 μ u⟫_ℂ) :
    sectionChartSobolevExtension he' φ t' χ hχ b' he ψ t ρ hρ b Q 0 (0 - m)
        ((sectionChartSobolevSpaceZeroEquivLpSection μ he' φ t' χ hχ b' hμ hφ hχφ).symm f) =
      sectionChartSobolevInclusion he ψ t ρ hρ b (by linarith : 0 - m ≤ 0)
        ((sectionChartSobolevSpaceZeroEquivLpSection μ he ψ t ρ hρ b hμ hψ hρψ).symm g) := by
  -- Put the real fibre metric `Re ⟪·, ·⟫_ℂ` in scope so that `hE` can be used as an instance.
  let _ := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E := hE
  -- Both sides have the pairing `⟪P v, f⟫ = ⟪v, g⟫` with every smooth section `v` of `E`.
  refine eq_of_forall_sectionChartSobolevPairing_eq hμ hψ hρψ fun v ↦ ?_
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
    sectionChartSobolevPairing_comp_sectionChartSobolevInclusion hμ hψ hρψ,
    sectionChartSobolevPairing_comp_sectionChartSobolevExtension hμ he ψ t ρ hρ b hψ hρψ he' φ
      t' χ hχ b' hφ hχφ hE hQ hPQ,
    sectionChartSobolevPairing_apply_eq_inner_sectionChartSobolevSpaceZeroEquivLpSection
      hμ hψ hρψ hE]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, innerSL_apply_apply]
  rw [← inner_conj_symm, hfg, inner_conj_symm]

/-- **Elliptic regularity for weak `L²` solutions.** Let `M` be a compact manifold modelled on
`ℝⁿ`, `μ` a finite measure with a smooth positive density, and `E`, `F` bundles with
Hermitian fibres, that of `E` smooth: its real part `Re ⟪·, ·⟫_ℂ` is a smooth Riemannian metric.
Let `Q : Γ(F) → Γ(E)` be an elliptic classical pseudodifferential operator of order `m ≥ 0` with a
formal adjoint `P : Γ(E) → Γ(F)`, `∫ ⟪P u, v⟫ dμ = ∫ ⟪u, Q v⟫ dμ`. If `f ∈ L²(F, μ)` and
`g ∈ L²(E, μ)` satisfy `⟪f, P u⟫ = ⟪g, u⟫` for every smooth section `u` of `E`, that is `Q f = g`
weakly, then `f` lies in the Sobolev space `H^m(M; F)`. No chart or frame data of `E` is
assumed; only the Sobolev data of `F` enters the statement. -/
theorem IsSectionClassicalElliptic.exists_sectionChartSobolevToLpSection_eq_of_forall_inner_eq
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQe : IsSectionClassicalElliptic m Q)
    (hPQ : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q v x⟫_ℂ ∂μ)
    {f : LpSection ℂ W F 2 μ} {g : LpSection ℂ V E 2 μ}
    (hfg : ∀ u, ⟪f, ContMDiffSection.toLp 2 μ (P u)⟫_ℂ = ⟪g, ContMDiffSection.toLp 2 μ u⟫_ℂ) :
    ∃ x : sectionChartSobolevSpace he' φ t' χ hχ b' m,
      sectionChartSobolevToLpSection μ he' φ t' χ hχ b' hμ hφ hχφ hm x = f := by
  -- Chart and frame data of `E` to read `Q f` in `H^{-m}(M; E)`.
  obtain ⟨N, c, ψ, ρ, hψ, hρ, hρψ⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (M := M)
      (F := V) (V := E)
  have he (i : Fin N) := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, CoordinateSpace n))
    (n := ∞) (c i)
  set t : Fin N → Trivialization V (π V E) := fun i ↦ trivializationAt V E (c i)
  set b := Module.finBasis ℂ V
  -- Put the real fibre metric `Re ⟪·, ·⟫_ℂ` in scope so that `hE` can be used as an instance.
  let _ := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E := hE
  set J₀ := sectionChartSobolevSpaceZeroEquivLpSection μ he ψ t ρ hρ b hμ hψ hρψ
  -- `Q` maps `f ∈ H⁰(M; F)` to `g ∈ H⁰(M; E)`, read in `H^{-m}(M; E)`.
  have hQfg := sectionChartSobolevExtension_eq_sectionChartSobolevInclusion_of_forall_inner_eq hμ
    he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm hE hQ hPQ hfg
  -- Elliptic regularity on the Sobolev scale puts `f` in `H^m(M; F)`.
  obtain ⟨x, hx⟩ := hQe.exists_sectionChartSobolevInclusion_eq hQ hφ hχφ hψ hρψ hm
    (y := sectionChartSobolevInclusion he ψ t ρ hρ b (by linarith : m - m ≤ 0) (J₀.symm g))
    (by rw [hQfg, ← ContinuousLinearMap.comp_apply,
      sectionChartSobolevInclusion_comp_sectionChartSobolevInclusion])
  refine ⟨x, ?_⟩
  rw [sectionChartSobolevToLpSection_apply, hx, ContinuousLinearEquiv.apply_symm_apply]

/-- **The graph of the realization of an elliptic operator, by weak equations.** Let `M` be a
compact manifold modelled on `ℝⁿ`, `μ` a finite measure with a smooth positive density, and `E`,
`F` bundles with Hermitian fibres, that of `E` smooth. Let `Q : Γ(F) → Γ(E)` be an elliptic
classical pseudodifferential operator of order `m ≥ 0` with a formal adjoint `P : Γ(E) → Γ(F)` of
order `m`. Then `(f, g)` lies on the graph of the realization of `Q` from `L²(F, μ)` to `L²(E, μ)`
with domain `H^m(M; F)` exactly when `f` is a weak solution of `Q f = g`: `⟪f, P u⟫ = ⟪g, u⟫` for
every smooth section `u` of `E`. -/
theorem IsSectionClassicalElliptic.mem_graph_sectionChartSobolevRealization_iff_forall_inner_eq
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m) (hQe : IsSectionClassicalElliptic m Q)
    (hPQ : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q v x⟫_ℂ ∂μ)
    {f : LpSection ℂ W F 2 μ} {g : LpSection ℂ V E 2 μ} :
    (f, g) ∈ (sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ Q
        hm).graph ↔
      ∀ u, ⟪f, ContMDiffSection.toLp 2 μ (P u)⟫_ℂ = ⟪g, ContMDiffSection.toLp 2 μ u⟫_ℂ := by
  -- The realizations of `Q` and `P` are formally adjoint; that of `P` is `P` on smooth sections.
  have hadj (y : (sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ Q
      hm).domain) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
      ⟪sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ Q hm y,
        ContMDiffSection.toLp 2 μ u⟫_ℂ = ⟪(y : LpSection ℂ W F 2 μ),
          ContMDiffSection.toLp 2 μ (P u)⟫_ℂ := by
    rw [← sectionChartSobolevRealization_toLp hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P hm
      hP u]
    exact (isFormalAdjoint_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b'
      hφ hχφ hm hP hQ hPQ).symm y ⟨_, _⟩
  refine ⟨fun h u ↦ ?_, fun hfg ↦ ?_⟩
  · obtain ⟨y, rfl, rfl⟩ := (LinearPMap.mem_graph_iff _).1 h
    exact (hadj y u).symm
  -- A weak solution lies in `H^m(M; F)` by elliptic regularity.
  have hdom := (mem_domain_sectionChartSobolevRealization_iff hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ
    hρ b hψ hρψ Q hm).2 <| hQe.exists_sectionChartSobolevToLpSection_eq_of_forall_inner_eq hμ he' φ
      t' χ hχ b' hφ hχφ hm hE hQ hPQ hfg
  -- Both sides have the same inner products with the classes of smooth sections, which are dense.
  exact (LinearPMap.mem_graph_iff _).2 ⟨⟨f, hdom⟩, rfl,
    (ContMDiffSection.denseRange_toLp (I := 𝓘(ℝ, CoordinateSpace n)) 2 μ
      ENNReal.ofNat_ne_top).eq_of_inner_left ℂ fun u ↦ (hadj ⟨f, hdom⟩ u).trans (hfg u)⟩

/-- **The adjoint of the realization is the realization of the formal adjoint.** Let `M` be a
compact manifold modelled on `ℝⁿ`, `μ` a finite measure with a smooth positive
density, and `E`, `F` bundles with Hermitian fibres, that of `E` smooth. Let `P : Γ(E) → Γ(F)` be a
classical pseudodifferential operator of order `m ≥ 0` with an elliptic formal adjoint
`Q : Γ(F) → Γ(E)` of order `m`: `∫ ⟪P u, v⟫ dμ = ∫ ⟪u, Q v⟫ dμ` for all smooth `u` and `v`. Then the
adjoint of the realization of `P` from `L²(E, μ)` to `L²(F, μ)` with domain `H^m(M; E)` is the
realization of `Q`, with domain `H^m(M; F)`. -/
theorem IsSectionClassicalElliptic.adjoint_sectionChartSobolevRealization
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m) (hQe : IsSectionClassicalElliptic m Q)
    (hPQ : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q v x⟫_ℂ ∂μ) :
    (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P
      hm).adjoint =
      sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ Q hm := by
  have hle := sectionChartSobolevRealization_le_adjoint hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ
    hχφ hm hP hQ hPQ
  refine (LinearPMap.eq_of_le_of_domain_eq hle (le_antisymm hle.1 fun f hf ↦ ?_)).symm
  -- An element `f` of the domain of the adjoint satisfies `⟪f, P u⟫ = ⟪g, u⟫` for all smooth `u`,
  -- for `g` its image, so it is a weak solution of `Q f = g`.
  obtain ⟨x, rfl⟩ := hQe.exists_sectionChartSobolevToLpSection_eq_of_forall_inner_eq hμ he' φ t' χ
    hχ b' hφ hχφ hm hE hQ hPQ
    (g := (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P
      hm).adjoint ⟨f, hf⟩)
    (inner_toLp_eq_inner_adjoint_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ
      hχ b' hφ hχφ hm hP ⟨f, hf⟩)
  exact sectionChartSobolevToLpSection_mem_domain_sectionChartSobolevRealization hμ he' φ t' χ hχ
    b' hφ hχφ he ψ t ρ hρ b hψ hρψ Q hm x

/-- **Formally self-adjoint elliptic operators have self-adjoint realizations.** On a compact
manifold modelled on `ℝⁿ`, with a finite measure `μ` that has a smooth positive
density, let `E` be a bundle with a smooth Hermitian metric. The realization in `L²(E, μ)` with
domain `H^m(M; E)` of a formally self-adjoint elliptic classical pseudodifferential operator
`P : Γ(E) → Γ(E)` of order `m ≥ 0` is self-adjoint. -/
theorem IsSectionClassicalElliptic.isSelfAdjoint_sectionChartSobolevRealization
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hPP : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P v x⟫_ℂ ∂μ) :
    IsSelfAdjoint
      (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm) :=
  LinearPMap.isSelfAdjoint_def.mpr
    (hPe.adjoint_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ hm hE
      hP hP hPP)

end SelfAdjoint

/-! ### Compact resolvent -/

section CompactResolvent

/-- **Smooth eigensections are eigenvectors of the realization.** For a classical
pseudodifferential operator `P : Γ(E) → Γ(E)` of order `m`, if a smooth section `u` satisfies
`P u = z u`, then the realization of `P` sends the class of `u` in `L²(E, μ)` to `z` times that
class. -/
theorem sectionChartSobolevRealization_toLp_of_eq_smul
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} {z : ℂ} (hPu : P u = z • u) :
    sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm
        ⟨ContMDiffSection.toLp 2 μ u, toLp_mem_domain_sectionChartSobolevRealization hμ he ψ t ρ hρ
          b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm u⟩ =
      z • ContMDiffSection.toLp 2 μ u := by
  rw [sectionChartSobolevRealization_toLp hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm hP,
    hPu, map_smul]

variable {hμ he ψ t ρ hρ b hψ hρψ hm} in
/-- A family represented by smooth eigensections of a classical operator of order `m ≥ 0`
lies in the domain of its realization and satisfies the same eigenvector equations there.
Neither orthonormality nor completeness of the family is required. -/
theorem exists_mem_domain_sectionChartSobolevRealization_eq_smul
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    {ν : Type*} {B : ν → LpSection ℂ V E 2 μ}
    {u : ν → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} {lam : ν → ℂ}
    (hB : ∀ k, B k = ContMDiffSection.toLp 2 μ (u k) ∧ P (u k) = lam k • u k)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (k : ν) :
    ∃ hk : B k ∈
        (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm).domain,
      sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm
        ⟨B k, hk⟩ = lam k • B k := by
  obtain ⟨hBk, hPu⟩ := hB k
  rw [hBk]
  exact ⟨_, sectionChartSobolevRealization_toLp_of_eq_smul hμ he ψ t ρ hρ b hψ hρψ hm hP hPu⟩

/-- **Compact resolvent of a realization of positive order.** For `m > 0`, the realization in
`L²(E, μ)` of an operator `P : Γ(E) → Γ(E)` with domain `H^m(M; E)` has compact resolvent exactly
when its resolvent set is nonempty: the domain embeds compactly in `L²(E, μ)`. -/
theorem hasCompactResolvent_sectionChartSobolevRealization_iff
    (P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
    (hm : 0 < m) :
    (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm.le).HasCompactResolvent ↔
      (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
        hm.le).continuousResolventSet.Nonempty := by
  refine ⟨LinearPMap.HasCompactResolvent.nonempty_continuousResolventSet, fun ⟨z, hz⟩ ↦ ?_⟩
  rw [sectionChartSobolevRealization_def] at hz ⊢
  exact ContinuousLinearMap.hasCompactResolvent_domainOperator
    (isCompactOperator_sectionChartSobolevToLpSection he ψ t ρ hρ b hμ hψ hρψ hm)
    (ContinuousLinearMap.mem_continuousResolventSet_domainOperator_iff.1 hz)

/-- **The spectrum of a realization of positive order is discrete.** For `m > 0`, if the
realization in `L²(E, μ)` of an operator `P : Γ(E) → Γ(E)` with domain `H^m(M; E)` has a resolvent
point, then its spectrum meets every bounded set of `ℂ` in finitely many points. -/
theorem finite_inter_spectrum_sectionChartSobolevRealization
    (P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
    (hm : 0 < m)
    (h₀ : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm.le).continuousResolventSet.Nonempty) {s : Set ℂ} (hs : Bornology.IsBounded s) :
    (s ∩ (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm.le).spectrum).Finite := by
  rw [sectionChartSobolevRealization_def] at h₀ ⊢
  exact ContinuousLinearMap.finite_inter_spectrum_domainOperator
    (isCompactOperator_sectionChartSobolevToLpSection he ψ t ρ hρ b hμ hψ hρψ hm) h₀ hs

/-- **The spectrum of a realization of positive order consists of eigenvalues.** For `m > 0`, if
the realization in `L²(E, μ)` of an operator `P : Γ(E) → Γ(E)` with domain `H^m(M; E)` has a
resolvent point, then `z` lies in its spectrum exactly when it is an eigenvalue: the kernel of the
shift by `z` is nonzero. -/
theorem mem_spectrum_sectionChartSobolevRealization_iff
    (P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
    (hm : 0 < m)
    (h₀ : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm.le).continuousResolventSet.Nonempty) {z : ℂ} :
    z ∈ (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
        hm.le).spectrum ↔
      ((sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
        hm.le).subScalar z).ker ≠ ⊥ := by
  rw [sectionChartSobolevRealization_def] at h₀ ⊢
  exact ContinuousLinearMap.mem_spectrum_domainOperator_iff
    (isCompactOperator_sectionChartSobolevToLpSection he ψ t ρ hρ b hμ hψ hρψ hm) h₀

/-- **Formally self-adjoint elliptic operators have compact resolvent.** On a compact manifold
modelled on `ℝⁿ`, with a finite measure `μ` that has a smooth positive density, let `E` be a bundle
with a smooth Hermitian metric. The realization in `L²(E, μ)` with domain `H^m(M; E)` of a formally
self-adjoint elliptic classical pseudodifferential operator `P : Γ(E) → Γ(E)` of order `m > 0` has
compact resolvent. So `L²(E, μ)` has a Hilbert basis of eigenvectors of the realization, with real
eigenvalues (`IsSelfAdjoint.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent`). -/
theorem IsSectionClassicalElliptic.hasCompactResolvent_sectionChartSobolevRealization
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hm : 0 < m) (hPP : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P v x⟫_ℂ ∂μ) :
    (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm.le).HasCompactResolvent :=
  (hasCompactResolvent_sectionChartSobolevRealization_iff hμ he ψ t ρ hρ b hψ hρψ P hm).2
    ⟨_, (hPe.isSelfAdjoint_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ hm.le hE hP
      hPP).I_mem_continuousResolventSet⟩

end CompactResolvent

end TauCeti
