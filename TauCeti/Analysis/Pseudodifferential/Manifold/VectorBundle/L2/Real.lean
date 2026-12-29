/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Northcott
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Green
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.L2
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.Complexification
public import TauCeti.Geometry.Manifold.DifferentialOperator.FormalAdjoint.Complexification
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Complexification.Lp
public import TauCeti.LinearAlgebra.LinearPMap.Comap
public import TauCeti.LinearAlgebra.LinearPMap.RestrictScalars
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Eigenbasis
import TauCeti.Analysis.InnerProductSpace.LinearPMap.RealForm
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.Cutoff
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Adjoint
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Spectrum
import TauCeti.Geometry.Manifold.DifferentialOperator.FormalAdjoint.WithFiberMetric
import TauCeti.Topology.Algebra.Module.LinearPMap.Comap

/-!
# Self-adjoint realizations of real elliptic operators

Let `M` be a compact manifold modelled on `ℝⁿ`, `μ` a finite measure on `M` with a smooth positive
density, and `V` a smooth real vector bundle over `M` with a smooth Riemannian metric `g`. Let
`P : Γ(V) → Γ(V)` be a real operator, formally self-adjoint for `μ` and `g`, whose
complexification `P_ℂ` (`ContMDiffSection.complexifyLinearMap`) is an elliptic classical
pseudodifferential operator of order `m ≥ 0` on the complexified bundle `ℂ ⊗ V`. Its realization
`A` in `L²(ℂ ⊗ V, μ)`, for the Hermitian metric of `g`, with domain the Sobolev space
`H^m(M; ℂ ⊗ V)` (`Bundle.ContMDiffRiemannianMetric.complexifiedRealization`, the realization
`TauCeti.sectionChartSobolevRealization` of `P_ℂ` for these Hermitian fibres) is self-adjoint
(`Bundle.ContMDiffRiemannianMetric.isSelfAdjoint_complexifiedRealization`) and agrees with `P_ℂ`
on smooth sections (`Bundle.ContMDiffRiemannianMetric.complexifiedRealization_toLp`), so with `P`
on real ones (`Bundle.ContMDiffRiemannianMetric.complexifiedRealization_oneTmulLp_toLp`).

**The realization on real sections.** The operator `T_P` that `A` induces on the real space
`L²(V, μ)` (`Bundle.ContMDiffRiemannianMetric.realRealization`) is the pullback of `A` along the
inclusion `u ↦ 1 ⊗ u` of real sections into complex ones (`LinearPMap.comap`,
`Bundle.ContMDiffRiemannianMetric.realRealization_eq`): `(u, w)` lies on its graph exactly when
`(1 ⊗ u, 1 ⊗ w)` lies on the graph of `A`. Its graph consists of the weak solutions of
`P u = w`, `⟪u, P a⟫ = ⟪w, a⟫` for all smooth sections `a`
(`Bundle.ContMDiffRiemannianMetric.mem_graph_realRealization_iff_forall_inner_eq`). It contains
`(s, P s)` for every smooth section `s`, so it is self-adjoint
(`Bundle.ContMDiffRiemannianMetric.isSelfAdjoint_realRealization`, by
`LinearPMap.IsFormalAdjoint.isSelfAdjoint_of_forall_mem_graph`), with domain the `u` with
`1 ⊗ u ∈ H^m(M; ℂ ⊗ V)` (`Bundle.ContMDiffRiemannianMetric.mem_domain_realRealization_iff`), and
it is the only self-adjoint operator agreeing with `P` on smooth sections
(`TauCeti.eq_realRealization`). The description of the domain holds for every elliptic real operator
`P`, formally self-adjoint or not, and so does that of the graph, with the weak equations tested
against a real formal adjoint of `P`, which exists
(`TauCeti.exists_isFormalAdjoint_of_complexifyLinearMap_mem`). For formally self-adjoint `P` and
`m > 0` the operator `T_P` has compact resolvent
(`Bundle.ContMDiffRiemannianMetric.hasCompactResolvent_realRealization`, by
`IsSelfAdjoint.hasCompactResolvent_of_intertwines`), and its eigenvectors are classes of smooth
eigensections (`Bundle.ContMDiffRiemannianMetric.exists_toLp_eq_of_realRealization_eq_smul`): the
real part `u` of the smooth complex eigensection `v` with `1 ⊗ f = v`, given by the complex theory
(`TauCeti.IsSectionClassicalElliptic.exists_toLp_eq_of_sectionChartSobolevRealization_eq_smul`),
has `1 ⊗ (f - u) = i (1 ⊗ Im v)`, which forces `f = u`
(`Bundle.ContMDiffRiemannianMetric.oneTmulLp_eq_I_smul_oneTmulLp_iff`). So `L²(V, μ)` has a
Hilbert basis of smooth real eigensections of `P` with real eigenvalues, only finitely many of
which lie in any bounded set (`Bundle.ContMDiffRiemannianMetric.exists_hilbertBasis_toLp_eq`);
this holds in particular for every formally self-adjoint real differential operator of Laplace
type (`TauCeti.IsSectionLaplaceType.exists_hilbertBasis_toLp_eq`).

**Elliptic regularity on real sections.** Sobolev regularity of a real section `w ∈ L²(V, μ)` is
stated here as the membership of `1 ⊗ w` in `H^s(M; ℂ ⊗ V)`. No comparison is made with the real
Sobolev space `H^s(M; V)` of fixed points of conjugation
(`TauCeti.sectionChartRealSobolevSpace`). For `y` in the domain of `T_P` and `s ≥ 0`,
`1 ⊗ T_P y ∈ H^s(M; ℂ ⊗ V)` exactly when `1 ⊗ y ∈ H^(s + m)(M; ℂ ⊗ V)`
(`Bundle.ContMDiffRiemannianMetric.oneTmulLp_realRealization_mem_range_iff`), and if `T_P y` is the
class of a smooth section `f`, then `y` is the class of a smooth section `u` with `P u = f`
(`Bundle.ContMDiffRiemannianMetric.exists_toLp_eq_of_realRealization_eq_toLp`). The same holds for
weak solutions: if `P` and `Q` are formally adjoint, with `Q_ℂ` elliptic, and `u ∈ L²(V, μ)` is a
weak solution of `Q u = w`, `⟪u, P a⟫ = ⟪w, a⟫` for all smooth sections `a`, then
`1 ⊗ w ∈ H^s(M; ℂ ⊗ V)` exactly when `1 ⊗ u ∈ H^(s + m)(M; ℂ ⊗ V)`
(`TauCeti.oneTmulLp_mem_range_sectionChartSobolevToLpSection_iff_of_forall_inner_eq`), and `u` is
smooth with `Q u = w` when `w` is the class of a smooth section
(`TauCeti.exists_toLp_eq_of_forall_inner_eq`). These follow from elliptic regularity for the
realization of a complexified elliptic operator
(`TauCeti.IsSectionClassicalElliptic.sectionChartSobolevRealization_apply_mem_range_iff`,
`TauCeti.IsSectionClassicalElliptic.exists_toLp_eq_of_sectionChartSobolevRealization_eq_toLp`):
for a graph point `(y, T_P y)` of `T_P`, the pair `(1 ⊗ y, 1 ⊗ T_P y)` lies on the graph of `A`,
and for a weak solution `u` of `Q u = w`, the pair `(1 ⊗ u, 1 ⊗ w)` lies on the graph of the
realization of `Q_ℂ`.

This file also shows that **every self-adjoint operator `T` on the real space `L²(V, μ)` that
agrees with `P` on smooth sections is the restriction of `A` to real sections**: for real
`u, w ∈ L²(V)`,

`(u, w) ∈ graph T ↔ (1 ⊗ u, 1 ⊗ w) ∈ graph A`

(`TauCeti.mem_graph_iff_mem_graph_complexifiedRealization`), where `u ↦ 1 ⊗ u` is the inclusion of
real sections into complex ones (`Bundle.ContMDiffRiemannianMetric.oneTmulLp`). So the domain of
`T` consists of the `u` with `1 ⊗ u ∈ H^m(M; ℂ ⊗ V)`
(`TauCeti.mem_domain_iff_oneTmulLp_mem_domain_complexifiedRealization`,
`Bundle.ContMDiffRiemannianMetric.mem_domain_complexifiedRealization_iff`), where `T` takes the
values of `A` (`TauCeti.oneTmulLp_apply_eq_complexifiedRealization`). Self-adjoint operators
defined by other means, for instance as Laplacians of Hilbert complexes of weak derivatives, are
thereby identified with the pseudodifferential realization and carry its Sobolev regularity. The
operator `T` may act on the `L²` space of a continuous metric `G` presented differently from `g`,
for instance the Gram metric of forms; the statements transport along `G = g`
(`TauCeti.WithFiberMetric.lpSectionCongr`).

The identification passes to the objects of Hodge theory built from `T` and `A`. The kernel of `T`
is the real part of that of `A` (`TauCeti.oneTmulLp_mem_ker_complexifiedRealization_iff`). The
orthogonal projection onto `ker A` sends `1 ⊗ u` to `1 ⊗ Π u`, where `Π` is the orthogonal
projection onto `ker T`
(`TauCeti.starProjection_ker_complexifiedRealization_oneTmulLp`). For `m > 0` the realization has
compact resolvent (`Bundle.ContMDiffRiemannianMetric.hasCompactResolvent_complexifiedRealization`),
so it has a Green operator `G_A` (`LinearPMap.greenOperator`), and `G_A` sends `1 ⊗ f` to `1 ⊗ w`,
where `w` is the solution of `T w = f - Π f` orthogonal to `ker T`
(`TauCeti.greenOperator_complexifiedRealization_oneTmulLp`). Real sections orthogonal to `ker T`
become orthogonal to `ker A` (`TauCeti.oneTmulLp_mem_orthogonal_ker_complexifiedRealization`): such
a section is a limit of sections `T v`, whose images `A (1 ⊗ v)` lie in the range of the
self-adjoint `A`, and `(ker A)ᗮ` is closed.

The argument is uniqueness of self-adjoint extensions of an elliptic operator. It follows the
comparison of the rough Laplacian with its pseudodifferential realization
(`SobolevH1.mem_graph_roughLaplacian_iff_mem_graph_sectionChartSobolevRealization`, in the
namespace `CovariantDerivative`, in
`TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.H2`):

* if `(u, w)` lies on the graph of `T`, then `u` is a weak solution of `P u = w`, by the symmetry
  of `T` with the graph points `(s, P s)`. Hence `1 ⊗ u` is a weak solution of
  `P_ℂ (1 ⊗ u) = 1 ⊗ w`: testing against `1 ⊗ s` this is the real equation, and testing against
  `i ⊗ s` it follows by complex linearity, since every complex smooth section is
  `1 ⊗ s + i ⊗ s'`. By elliptic regularity, the weak solutions are the pairs on the graph of `A`
  (`IsSectionClassicalElliptic.mem_graph_sectionChartSobolevRealization_iff_forall_inner_eq`, in
  the namespace `TauCeti`);
* conversely, if `(1 ⊗ u, 1 ⊗ w)` lies on the graph of `A`, then for every `z` in the domain of
  `T` the first step puts `(1 ⊗ z, 1 ⊗ T z)` on the graph of the symmetric operator `A`, so
  `⟪w, z⟫ = ⟪u, T z⟫`, and `(u, w)` lies on the graph of the self-adjoint `T`.

## Main definitions

* `Bundle.ContMDiffRiemannianMetric.complexifiedRealization`: the realization of `P_ℂ` in
  `L²(ℂ ⊗ V, μ)` with domain `H^m(M; ℂ ⊗ V)`, for the Hermitian metric of `g`.
* `Bundle.ContMDiffRiemannianMetric.realRealization`: the operator it induces on the real space
  `L²(V, μ)`.

## Main results

* `Bundle.ContMDiffRiemannianMetric.isSelfAdjoint_complexifiedRealization`: the realization of
  `P_ℂ` is self-adjoint.
* `Bundle.ContMDiffRiemannianMetric.hasCompactResolvent_complexifiedRealization`: for `m > 0` it
  has compact resolvent.
* `TauCeti.mem_graph_complexifiedRealization_iff_forall_inner_eq`: for a real operator `Q` with a
  formal adjoint `P` and `Q_ℂ` elliptic, and for real `u, w ∈ L²(V)`, the pair `(1 ⊗ u, 1 ⊗ w)` lies
  on the graph of the realization of `Q_ℂ` exactly when `u` is a weak solution of `Q u = w`, tested
  against `P`.
* `TauCeti.mem_graph_iff_mem_graph_complexifiedRealization`: `T` is the restriction to real
  sections of the realization of `P_ℂ`.
* `TauCeti.mem_domain_iff_oneTmulLp_mem_domain_complexifiedRealization`: the domain of `T` is the
  real part of `H^m(M; ℂ ⊗ V)`.
* `TauCeti.oneTmulLp_apply_eq_complexifiedRealization`: on its domain `T` takes the values of the
  realization.
* `TauCeti.oneTmulLp_mem_ker_complexifiedRealization_iff`,
  `TauCeti.starProjection_ker_complexifiedRealization_oneTmulLp`,
  `TauCeti.greenOperator_complexifiedRealization_oneTmulLp`: the kernel of `T` is the real part of
  that of the realization, the orthogonal projection onto the kernel of the realization sends
  `1 ⊗ u` to `1 ⊗ Π u`, and its Green operator sends `1 ⊗ f` to `1 ⊗ w` when `T w = f - Π f`
  with `w ⊥ ker T`.
* `Bundle.ContMDiffRiemannianMetric.mem_graph_realRealization_iff_forall_inner_eq`: the graph of
  the realization on real sections consists of the weak solutions.
* `TauCeti.exists_isFormalAdjoint_of_complexifyLinearMap_mem`: real operators have real formal
  adjoints.
* `Bundle.ContMDiffRiemannianMetric.isSelfAdjoint_realRealization`,
  `Bundle.ContMDiffRiemannianMetric.mem_domain_realRealization_iff`,
  `Bundle.ContMDiffRiemannianMetric.hasCompactResolvent_realRealization`: it is self-adjoint, with
  domain the real part of `H^m(M; ℂ ⊗ V)`, and for `m > 0` it has compact resolvent.
* `TauCeti.eq_realRealization`: it is the only self-adjoint operator on `L²(V, μ)` that agrees
  with `P` on smooth sections.
* `Bundle.ContMDiffRiemannianMetric.exists_hilbertBasis_toLp_eq`,
  `TauCeti.IsSectionLaplaceType.exists_hilbertBasis_toLp_eq`: `L²(V, μ)` has a Hilbert basis of
  smooth eigensections of `P` with discrete real eigenvalues, in particular for operators of
  Laplace type.
* `Bundle.ContMDiffRiemannianMetric.oneTmulLp_realRealization_mem_range_iff`,
  `TauCeti.oneTmulLp_mem_range_sectionChartSobolevToLpSection_iff_of_forall_inner_eq`: elliptic
  regularity of the realization on real sections,
  `1 ⊗ T_P y ∈ H^s(M; ℂ ⊗ V) ↔ 1 ⊗ y ∈ H^(s + m)(M; ℂ ⊗ V)`, and of weak solutions `u` of real
  equations `Q u = w`, `1 ⊗ w ∈ H^s(M; ℂ ⊗ V) ↔ 1 ⊗ u ∈ H^(s + m)(M; ℂ ⊗ V)`.
* `Bundle.ContMDiffRiemannianMetric.exists_toLp_eq_of_realRealization_eq_toLp`,
  `TauCeti.exists_toLp_eq_of_forall_inner_eq`: smooth right-hand sides give smooth solutions.

## References

* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, 2nd ed., Springer, 2001,
  Chapter I, §8 (elliptic operators on a compact manifold as self-adjoint operators in `L²`).
-/

public noncomputable section

open Bundle ContMDiffSection MeasureTheory
open scoped ContDiff Manifold TensorProduct InnerProductSpace Distributions

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ] (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] V x)] [∀ x, IsComplexificationTopology (V x)]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ F V)
  {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
  (t : ι → Trivialization (Complexification F) (π (Complexification F) fun x ↦ ℂ ⊗[ℝ] V x))
  [∀ i, MemTrivializationAtlas (t i)]
  (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
  (b : Module.Basis κ ℂ (Complexification F))
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯}
  {m : ℝ} (hm : 0 ≤ m)

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

-- Statements here install the Hermitian fibres of `g` on `ℂ ⊗ V` and the real structure they
-- induce with `letI`, as `Bundle.ContMDiffRiemannianMetric.complexifiedRealization` does; these
-- local tactics install the same instances at the start of a proof, the second one together with
-- the smooth structure of `ℂ ⊗ V` for that real structure.
local macro "hermitian_fibres " g:term:max F:term:max V:term:max : tactic => `(tactic| (
    let := fun x ↦ ($g).complexificationNormedAddCommGroup x
    let := fun x ↦ ($g).complexificationInnerProductSpace x
    let := ($g).continuousFiberNorm_complexification
    let : NormedSpace ℝ (Complexification $F) := NormedSpace.complexToReal
    let := fun x ↦ (NormedSpace.complexToReal : NormedSpace ℝ (ℂ ⊗[ℝ] $V x)).toModule
    have : VectorBundle ℝ (Complexification $F) (fun x ↦ ℂ ⊗[ℝ] $V x) :=
      instVectorBundleRealComplexification $F $V))

local macro "smooth_hermitian_fibres " g:term:max F:term:max V:term:max I:term:max : tactic =>
  `(tactic| (
    hermitian_fibres $g $F $V
    have : ContMDiffVectorBundle ∞ (Complexification $F) (fun x ↦ ℂ ⊗[ℝ] $V x) $I :=
      instContMDiffVectorBundleComplexification))

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [FiniteDimensional ℝ F]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)] in
/-- **Weak equations complexify.** For real sections `u, w ∈ L²(V, μ)`, the equations
`⟪1 ⊗ u, P_ℂ s⟫ = ⟪1 ⊗ w, s⟫` for all smooth sections `s` of `ℂ ⊗ V` are equivalent to
`⟪u, P a⟫ = ⟪w, a⟫` for all smooth sections `a` of `V`. -/
private theorem forall_inner_oneTmulLp_toLp_complexifyLinearMap_eq_iff
    {u w : LpSection ℝ F (WithFiberMetric g.toContinuousRiemannianMetric) 2 μ} :
    letI := fun x ↦ g.complexificationNormedAddCommGroup x
    letI := fun x ↦ g.complexificationInnerProductSpace x
    letI := g.continuousFiberNorm_complexification
    letI : NormedSpace ℝ (Complexification F) := NormedSpace.complexToReal
    letI (x : M) : Module ℝ (ℂ ⊗[ℝ] V x) :=
      (NormedSpace.complexToReal : NormedSpace ℝ (ℂ ⊗[ℝ] V x)).toModule
    haveI : VectorBundle ℝ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) :=
      instVectorBundleRealComplexification F V
    (∀ s : Cₛ^∞⟮I₀; Complexification F, fun x ↦ ℂ ⊗[ℝ] V x⟯,
      ⟪g.oneTmulLp μ 2 u, ContMDiffSection.toLp 2 μ (complexifyLinearMap P s)⟫_ℂ =
        ⟪g.oneTmulLp μ 2 w, ContMDiffSection.toLp 2 μ s⟫_ℂ) ↔
      ∀ a, ⟪u, WithFiberMetric.toLp μ 2 g.toContinuousRiemannianMetric (P a)⟫_ℝ =
        ⟪w, WithFiberMetric.toLp μ 2 g.toContinuousRiemannianMetric a⟫_ℝ := by
  hermitian_fibres g F V
  -- Against a real test section `1 ⊗ a` the complex equation is the real one.
  have hreal (a : Cₛ^∞⟮I₀; F, V⟯) :
      ⟪g.oneTmulLp μ 2 u, ContMDiffSection.toLp 2 μ (oneTmulLinearMap I₀ F ∞ V (P a))⟫_ℂ =
        ⟪g.oneTmulLp μ 2 w, ContMDiffSection.toLp 2 μ (oneTmulLinearMap I₀ F ∞ V a)⟫_ℂ ↔
      ⟪u, WithFiberMetric.toLp μ 2 g.toContinuousRiemannianMetric (P a)⟫_ℝ =
        ⟪w, WithFiberMetric.toLp μ 2 g.toContinuousRiemannianMetric a⟫_ℝ := by
    rw [← g.oneTmulLp_toLp, ← g.oneTmulLp_toLp, g.inner_oneTmulLp, g.inner_oneTmulLp]
    exact Complex.ofReal_inj
  refine ⟨fun h a ↦ (hreal a).1 ?_, fun huw s ↦ ?_⟩
  · rw [← complexifyLinearMap_oneTmulLinearMap]
    exact h _
  -- Every complex test section is `1 ⊗ a + i (1 ⊗ a')`.
  rw [← oneTmulLinearMap_realPartLinearMap_add_ITmulLinearMap_imaginaryPartLinearMap s]
  simp only [map_add, complexifyLinearMap_oneTmulLinearMap, ← I_smul_oneTmulLinearMap, map_smul,
    inner_add_right, inner_smul_right, (hreal _).2 (huw _)]

variable (P) in
/-- **The realization of the complexification of a real operator.** For a real operator
`P : Γ(V) → Γ(V)` on a real bundle `V` with a smooth Riemannian metric `g`, the realization
`TauCeti.sectionChartSobolevRealization` of its complexification `P_ℂ` in the complex space
`L²(ℂ ⊗ V, μ)` of the complexified bundle with the Hermitian metric of `g`
(`Bundle.ContMDiffRiemannianMetric.complexificationInnerProductSpace`), with domain the Sobolev
space `H^m(M; ℂ ⊗ V)` of the given chart and frame data. The definition installs these Hermitian
fibres, and the real structure of `ℂ ⊗ V` that they induce, for the realization; its value is the
realization (`Bundle.ContMDiffRiemannianMetric.complexifiedRealization_eq`). -/
def _root_.Bundle.ContMDiffRiemannianMetric.complexifiedRealization :
    letI := fun x ↦ g.complexificationNormedAddCommGroup x
    letI := fun x ↦ g.complexificationInnerProductSpace x
    letI := g.continuousFiberNorm_complexification
    LpSection ℂ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) 2 μ →ₗ.[ℂ]
      LpSection ℂ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) 2 μ :=
  letI := fun x ↦ g.complexificationNormedAddCommGroup x
  letI := fun x ↦ g.complexificationInnerProductSpace x
  letI := g.continuousFiberNorm_complexification
  letI : NormedSpace ℝ (Complexification F) := NormedSpace.complexToReal
  letI (x : M) : Module ℝ (ℂ ⊗[ℝ] V x) :=
    (NormedSpace.complexToReal : NormedSpace ℝ (ℂ ⊗[ℝ] V x)).toModule
  haveI : VectorBundle ℝ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) :=
    instVectorBundleRealComplexification F V
  haveI : ContMDiffVectorBundle ∞ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) I₀ :=
    instContMDiffVectorBundleComplexification
  sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
    (complexifyLinearMap P) hm

variable (P) in
/-- The realization of the complexification of `P` is the realization of `P_ℂ` for the Hermitian
fibres of `g`. -/
theorem _root_.Bundle.ContMDiffRiemannianMetric.complexifiedRealization_eq :
    letI := fun x ↦ g.complexificationNormedAddCommGroup x
    letI := fun x ↦ g.complexificationInnerProductSpace x
    letI := g.continuousFiberNorm_complexification
    letI : NormedSpace ℝ (Complexification F) := NormedSpace.complexToReal
    letI (x : M) : Module ℝ (ℂ ⊗[ℝ] V x) :=
      (NormedSpace.complexToReal : NormedSpace ℝ (ℂ ⊗[ℝ] V x)).toModule
    haveI : VectorBundle ℝ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) :=
      instVectorBundleRealComplexification F V
    haveI : ContMDiffVectorBundle ∞ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) I₀ :=
      instContMDiffVectorBundleComplexification
    g.complexifiedRealization hμ he ψ t ρ hρ b hψ hρψ P hm =
      sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
        (complexifyLinearMap P) hm :=
  (rfl)

variable (P) in
/-- **The domain of the realization of the complexification is `H^m(M; ℂ ⊗ V)`.** -/
theorem _root_.Bundle.ContMDiffRiemannianMetric.mem_domain_complexifiedRealization_iff :
    letI := fun x ↦ g.complexificationNormedAddCommGroup x
    letI := fun x ↦ g.complexificationInnerProductSpace x
    letI := g.continuousFiberNorm_complexification
    letI : NormedSpace ℝ (Complexification F) := NormedSpace.complexToReal
    letI (x : M) : Module ℝ (ℂ ⊗[ℝ] V x) :=
      (NormedSpace.complexToReal : NormedSpace ℝ (ℂ ⊗[ℝ] V x)).toModule
    haveI : VectorBundle ℝ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) :=
      instVectorBundleRealComplexification F V
    haveI : ContMDiffVectorBundle ∞ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) I₀ :=
      instContMDiffVectorBundleComplexification
    ∀ {f : LpSection ℂ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) 2 μ},
      f ∈ (g.complexifiedRealization hμ he ψ t ρ hρ b hψ hρψ P hm).domain ↔
        ∃ x : sectionChartSobolevSpace he ψ t ρ hρ b m,
          sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hm x = f := by
  smooth_hermitian_fibres g F V I₀
  intro f
  rw [g.complexifiedRealization_eq hμ he ψ t ρ hρ b hψ hρψ P hm]
  exact mem_domain_sectionChartSobolevRealization_iff hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
    (complexifyLinearMap P) hm

variable (P) in
/-- **Smooth sections lie in the domain of the realization of the complexification.** -/
theorem _root_.Bundle.ContMDiffRiemannianMetric.toLp_mem_domain_complexifiedRealization
    (s : Cₛ^∞⟮I₀; Complexification F, fun x ↦ ℂ ⊗[ℝ] V x⟯) :
    letI := fun x ↦ g.complexificationNormedAddCommGroup x
    letI := fun x ↦ g.complexificationInnerProductSpace x
    letI := g.continuousFiberNorm_complexification
    letI : NormedSpace ℝ (Complexification F) := NormedSpace.complexToReal
    letI (x : M) : Module ℝ (ℂ ⊗[ℝ] V x) :=
      (NormedSpace.complexToReal : NormedSpace ℝ (ℂ ⊗[ℝ] V x)).toModule
    haveI : VectorBundle ℝ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) :=
      instVectorBundleRealComplexification F V
    haveI : ContMDiffVectorBundle ∞ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) I₀ :=
      instContMDiffVectorBundleComplexification
    ContMDiffSection.toLp 2 μ s ∈
      (g.complexifiedRealization hμ he ψ t ρ hρ b hψ hρψ P hm).domain := by
  smooth_hermitian_fibres g F V I₀
  rw [g.complexifiedRealization_eq hμ he ψ t ρ hρ b hψ hρψ P hm]
  exact toLp_mem_domain_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ
    hρψ _ hm s

/-- **On smooth sections the realization of the complexification is `P_ℂ`.** It sends the class
of a smooth section `s` of `ℂ ⊗ V` to the class of `P_ℂ s`. -/
theorem _root_.Bundle.ContMDiffRiemannianMetric.complexifiedRealization_toLp
    (hP : complexifyLinearMap P ∈ sectionClassicalPseudodifferentialOperators m)
    (s : Cₛ^∞⟮I₀; Complexification F, fun x ↦ ℂ ⊗[ℝ] V x⟯) :
    letI := fun x ↦ g.complexificationNormedAddCommGroup x
    letI := fun x ↦ g.complexificationInnerProductSpace x
    letI := g.continuousFiberNorm_complexification
    letI : NormedSpace ℝ (Complexification F) := NormedSpace.complexToReal
    letI (x : M) : Module ℝ (ℂ ⊗[ℝ] V x) :=
      (NormedSpace.complexToReal : NormedSpace ℝ (ℂ ⊗[ℝ] V x)).toModule
    haveI : VectorBundle ℝ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) :=
      instVectorBundleRealComplexification F V
    haveI : ContMDiffVectorBundle ∞ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) I₀ :=
      instContMDiffVectorBundleComplexification
    ∀ hs : ContMDiffSection.toLp 2 μ s ∈
        (g.complexifiedRealization hμ he ψ t ρ hρ b hψ hρψ P hm).domain,
      g.complexifiedRealization hμ he ψ t ρ hρ b hψ hρψ P hm ⟨_, hs⟩ =
        ContMDiffSection.toLp 2 μ (complexifyLinearMap P s) := by
  smooth_hermitian_fibres g F V I₀
  rw [g.complexifiedRealization_eq hμ he ψ t ρ hρ b hψ hρψ P hm]
  exact fun _ ↦ sectionChartSobolevRealization_toLp hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
    _ hm hP s

/-- **On real smooth sections the realization of the complexification is `P`.** It sends
`1 ⊗ s`, for the class of a smooth section `s` of `V`, to `1 ⊗ P s`. -/
theorem _root_.Bundle.ContMDiffRiemannianMetric.complexifiedRealization_oneTmulLp_toLp
    (hP : complexifyLinearMap P ∈ sectionClassicalPseudodifferentialOperators m)
    (s : Cₛ^∞⟮I₀; F, V⟯) :
    letI := fun x ↦ g.complexificationNormedAddCommGroup x
    letI := fun x ↦ g.complexificationInnerProductSpace x
    letI := g.continuousFiberNorm_complexification
    letI : NormedSpace ℝ (Complexification F) := NormedSpace.complexToReal
    letI (x : M) : Module ℝ (ℂ ⊗[ℝ] V x) :=
      (NormedSpace.complexToReal : NormedSpace ℝ (ℂ ⊗[ℝ] V x)).toModule
    haveI : VectorBundle ℝ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) :=
      instVectorBundleRealComplexification F V
    haveI : ContMDiffVectorBundle ∞ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) I₀ :=
      instContMDiffVectorBundleComplexification
    ∀ hs : g.oneTmulLp μ 2 (WithFiberMetric.toLp μ 2 g.toContinuousRiemannianMetric s) ∈
        (g.complexifiedRealization hμ he ψ t ρ hρ b hψ hρψ P hm).domain,
      g.complexifiedRealization hμ he ψ t ρ hρ b hψ hρψ P hm ⟨_, hs⟩ =
        g.oneTmulLp μ 2 (WithFiberMetric.toLp μ 2 g.toContinuousRiemannianMetric (P s)) := by
  smooth_hermitian_fibres g F V I₀
  rw [g.oneTmulLp_toLp, g.oneTmulLp_toLp, ← complexifyLinearMap_oneTmulLinearMap]
  exact g.complexifiedRealization_toLp hμ he ψ t ρ hρ b hψ hρψ hm hP _

/-- **The realization of the complexification is self-adjoint.** If `P` is formally self-adjoint
for `μ` and `g` and its complexification `P_ℂ` is an elliptic classical pseudodifferential operator
of order `m ≥ 0`, the realization of `P_ℂ` in `L²(ℂ ⊗ V, μ)` with domain `H^m(M; ℂ ⊗ V)` is
self-adjoint. -/
theorem _root_.Bundle.ContMDiffRiemannianMetric.isSelfAdjoint_complexifiedRealization
    (hP : complexifyLinearMap P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m (complexifyLinearMap P))
    (hPP : ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).symm.toLinearMap).IsFormalAdjoint
      ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).symm.toLinearMap) μ) :
    letI := fun x ↦ g.complexificationNormedAddCommGroup x
    letI := fun x ↦ g.complexificationInnerProductSpace x
    letI := g.continuousFiberNorm_complexification
    IsSelfAdjoint (g.complexifiedRealization hμ he ψ t ρ hρ b hψ hρψ P hm) := by
  smooth_hermitian_fibres g F V I₀
  -- The real part of the Hermitian metric of `ℂ ⊗ V` is the smooth complexified metric.
  have hE := g.isContMDiffRiemannianBundle_rclikeToReal_complexification
  rw [g.complexifiedRealization_eq hμ he ψ t ρ hρ b hψ hρψ P hm]
  exact hPe.isSelfAdjoint_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ hm hE hP
    (LinearMap.isFormalAdjoint_iff_forall_integral_inner_complexifyLinearMap_eq.1 hPP)

/-- **The realization of the complexification has compact resolvent.** If `P` is formally
self-adjoint for `μ` and `g` and its complexification `P_ℂ` is an elliptic classical
pseudodifferential operator of order `m > 0`, the realization of `P_ℂ` in `L²(ℂ ⊗ V, μ)` with domain
`H^m(M; ℂ ⊗ V)` has compact resolvent, so it has a Green operator (`LinearPMap.greenOperator`). -/
theorem _root_.Bundle.ContMDiffRiemannianMetric.hasCompactResolvent_complexifiedRealization
    (hP : complexifyLinearMap P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m (complexifyLinearMap P)) (hm₀ : 0 < m)
    (hPP : ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).symm.toLinearMap).IsFormalAdjoint
      ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).symm.toLinearMap) μ) :
    letI := fun x ↦ g.complexificationNormedAddCommGroup x
    letI := fun x ↦ g.complexificationInnerProductSpace x
    letI := g.continuousFiberNorm_complexification
    (g.complexifiedRealization hμ he ψ t ρ hρ b hψ hρψ P hm).HasCompactResolvent := by
  smooth_hermitian_fibres g F V I₀
  have hE := g.isContMDiffRiemannianBundle_rclikeToReal_complexification
  rw [g.complexifiedRealization_eq hμ he ψ t ρ hρ b hψ hρψ P hm]
  exact hPe.hasCompactResolvent_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ hE hP hm₀
    (LinearMap.isFormalAdjoint_iff_forall_integral_inner_complexifyLinearMap_eq.1 hPP)

/-- **The graph of the realization on real sections, by weak equations.** Let `P` and `Q` be real
operators on the sections of `V`, formally adjoint to each other for `μ` and `g`, whose
complexifications are classical pseudodifferential operators of order `m ≥ 0`, with `Q_ℂ` elliptic.
For real sections `u, w ∈ L²(V, μ)`, the pair `(1 ⊗ u, 1 ⊗ w)` lies on the graph of the realization
of `Q_ℂ` exactly when `u` is a weak solution of `Q u = w`: `⟪u, P a⟫ = ⟪w, a⟫` for every smooth
section `a` of `V`. So the weak solutions of `Q u = w` in `L²` have `1 ⊗ u ∈ H^m(M; ℂ ⊗ V)`
(`Bundle.ContMDiffRiemannianMetric.mem_domain_complexifiedRealization_iff`). For a formally
self-adjoint operator take `Q = P`. The space `L²(V, μ)` may be taken for any continuous metric `G`
equal to `g`. -/
theorem mem_graph_complexifiedRealization_iff_forall_inner_eq
    {G : ContinuousRiemannianMetric F V} (hG : G = g.toContinuousRiemannianMetric)
    {Q : Cₛ^∞⟮I₀; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I₀; F, V⟯}
    (hP : complexifyLinearMap P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : complexifyLinearMap Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQe : IsSectionClassicalElliptic m (complexifyLinearMap Q))
    (hPQ : ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).symm.toLinearMap).IsFormalAdjoint
      ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).toLinearMap ∘ₗ Q ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).symm.toLinearMap) μ)
    {u w : LpSection ℝ F (WithFiberMetric G) 2 μ} :
    (g.oneTmulLp μ 2 (WithFiberMetric.lpSectionCongr μ 2 hG u),
      g.oneTmulLp μ 2 (WithFiberMetric.lpSectionCongr μ 2 hG w)) ∈
      (g.complexifiedRealization hμ he ψ t ρ hρ b hψ hρψ Q hm).graph ↔
      ∀ a, ⟪u, WithFiberMetric.toLp μ 2 G (P a)⟫_ℝ = ⟪w, WithFiberMetric.toLp μ 2 G a⟫_ℝ := by
  subst hG
  simp only [WithFiberMetric.lpSectionCongr_refl, LinearIsometryEquiv.coe_refl, id_eq]
  smooth_hermitian_fibres g F V I₀
  rw [g.complexifiedRealization_eq hμ he ψ t ρ hρ b hψ hρψ Q hm]
  -- The real part of the Hermitian metric of `ℂ ⊗ V` is the smooth complexified metric.
  have hE := g.isContMDiffRiemannianBundle_rclikeToReal_complexification
  -- The complexifications `P_ℂ` and `Q_ℂ` are formally adjoint for the Hermitian metrics.
  have hPQℂ := LinearMap.isFormalAdjoint_iff_forall_integral_inner_complexifyLinearMap_eq.1 hPQ
  exact (hQe.mem_graph_sectionChartSobolevRealization_iff_forall_inner_eq hμ he ψ t ρ hρ b hψ hρψ
    he ψ t ρ hρ b hψ hρψ hm hE hP hQ hPQℂ).trans
      (forall_inner_oneTmulLp_toLp_complexifyLinearMap_eq_iff g)

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] V x)] [∀ x, IsComplexificationTopology (V x)] in
/-- **Weak equations from the graph of `T`.** If `T` is self-adjoint on `L²(V, μ)` and agrees with
`P` on smooth sections, then for `(u, w)` on its graph, `u` is a weak solution of `P u = w`. -/
private theorem inner_toLp_eq_of_mem_graph
    {T : LpSection ℝ F (WithFiberMetric g.toContinuousRiemannianMetric) 2 μ →ₗ.[ℝ]
      LpSection ℝ F (WithFiberMetric g.toContinuousRiemannianMetric) 2 μ}
    (hT : IsSelfAdjoint T)
    (hTP : ∀ s, (WithFiberMetric.toLp μ 2 g.toContinuousRiemannianMetric s,
      WithFiberMetric.toLp μ 2 g.toContinuousRiemannianMetric (P s)) ∈ T.graph)
    {u w : LpSection ℝ F (WithFiberMetric g.toContinuousRiemannianMetric) 2 μ}
    (huw : (u, w) ∈ T.graph) (a : Cₛ^∞⟮I₀; F, V⟯) :
    ⟪u, WithFiberMetric.toLp μ 2 g.toContinuousRiemannianMetric (P a)⟫_ℝ =
      ⟪w, WithFiberMetric.toLp μ 2 g.toContinuousRiemannianMetric a⟫_ℝ := by
  have ha := LinearPMap.mem_domain_of_mem_graph (hTP a)
  have h := (IsSelfAdjoint.mem_graph_iff_forall_inner_eq hT).1 huw ⟨_, ha⟩
  rw [← (LinearPMap.image_iff ha).2 (hTP a)] at h
  exact h.symm

/-- **Symmetry against the domain of `T`.** If `1 ⊗ u` lies in `H^m(M; ℂ ⊗ V)`, then for every `z`
in the domain of `T`, `⟪u, T z⟫ = ⟪A (1 ⊗ u), 1 ⊗ z⟫`, where `A` is the realization of `P_ℂ`:
`(1 ⊗ z, 1 ⊗ T z)` lies on the graph of the self-adjoint operator `A`. -/
private theorem inner_apply_eq_inner_complexifiedRealization
    (hP : complexifyLinearMap P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m (complexifyLinearMap P))
    (hPP : ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).symm.toLinearMap).IsFormalAdjoint
      ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).symm.toLinearMap) μ)
    {T : LpSection ℝ F (WithFiberMetric g.toContinuousRiemannianMetric) 2 μ →ₗ.[ℝ]
      LpSection ℝ F (WithFiberMetric g.toContinuousRiemannianMetric) 2 μ}
    (hT : IsSelfAdjoint T)
    (hTP : ∀ s, (WithFiberMetric.toLp μ 2 g.toContinuousRiemannianMetric s,
      WithFiberMetric.toLp μ 2 g.toContinuousRiemannianMetric (P s)) ∈ T.graph)
    {u : LpSection ℝ F (WithFiberMetric g.toContinuousRiemannianMetric) 2 μ} :
    letI := fun x ↦ g.complexificationNormedAddCommGroup x
    letI := fun x ↦ g.complexificationInnerProductSpace x
    letI := g.continuousFiberNorm_complexification
    ∀ (hu : g.oneTmulLp μ 2 u ∈
        (g.complexifiedRealization hμ he ψ t ρ hρ b hψ hρψ P hm).domain) (z : T.domain),
      ((⟪u, T z⟫_ℝ : ℝ) : ℂ) =
        ⟪g.complexifiedRealization hμ he ψ t ρ hρ b hψ hρψ P hm ⟨_, hu⟩, g.oneTmulLp μ 2 z⟫_ℂ := by
  hermitian_fibres g F V
  intro hu z
  have hz := (mem_graph_complexifiedRealization_iff_forall_inner_eq hμ g he ψ t ρ hρ b hψ hρψ hm
    rfl hP hP hPe hPP).2 (inner_toLp_eq_of_mem_graph g hT hTP (T.mem_graph z))
  simp only [WithFiberMetric.lpSectionCongr_refl, LinearIsometryEquiv.coe_refl, id_eq] at hz
  have hzd := LinearPMap.mem_domain_of_mem_graph hz
  rw [← g.inner_oneTmulLp, (LinearPMap.image_iff hzd).2 hz]
  exact ((IsSelfAdjoint.mem_graph_iff_forall_inner_eq
    (g.isSelfAdjoint_complexifiedRealization hμ he ψ t ρ hρ b hψ hρψ hm hP hPe hPP)).1
      (LinearPMap.mem_graph _ ⟨_, hu⟩) ⟨_, hzd⟩).symm

/-- **A self-adjoint operator agreeing with a real elliptic operator on smooth sections is its
realization.** On a compact manifold modelled on `ℝⁿ`, with a finite measure `μ` with a smooth
positive density, let `V` be a real bundle with a smooth Riemannian metric `g`, and
`P : Γ(V) → Γ(V)` a real operator, formally self-adjoint for `μ` and `g`, whose complexification
`P_ℂ` is an elliptic classical pseudodifferential operator of order `m ≥ 0`. Let `T` be a
self-adjoint operator on the real space `L²(V, μ)` with `(s, P s)` on its graph for every smooth
section `s`. Then `(u, w)` lies on the graph of `T` exactly when `(1 ⊗ u, 1 ⊗ w)` lies on the graph
of the realization of `P_ℂ` in `L²(ℂ ⊗ V, μ)` with domain `H^m(M; ℂ ⊗ V)`. The space `L²(V, μ)` may
be taken for any continuous metric `G` equal to `g`. -/
theorem mem_graph_iff_mem_graph_complexifiedRealization
    {G : ContinuousRiemannianMetric F V} (hG : G = g.toContinuousRiemannianMetric)
    (hP : complexifyLinearMap P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m (complexifyLinearMap P))
    (hPP : ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).symm.toLinearMap).IsFormalAdjoint
      ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).symm.toLinearMap) μ)
    {T : LpSection ℝ F (WithFiberMetric G) 2 μ →ₗ.[ℝ]
      LpSection ℝ F (WithFiberMetric G) 2 μ}
    (hT : IsSelfAdjoint T)
    (hTP : ∀ s, (WithFiberMetric.toLp μ 2 G s,
      WithFiberMetric.toLp μ 2 G (P s)) ∈ T.graph)
    {u w : LpSection ℝ F (WithFiberMetric G) 2 μ} :
    (u, w) ∈ T.graph ↔ (g.oneTmulLp μ 2 (WithFiberMetric.lpSectionCongr μ 2 hG u),
      g.oneTmulLp μ 2 (WithFiberMetric.lpSectionCongr μ 2 hG w)) ∈
      (g.complexifiedRealization hμ he ψ t ρ hρ b hψ hρψ P hm).graph := by
  subst hG
  refine ⟨fun h ↦ (mem_graph_complexifiedRealization_iff_forall_inner_eq hμ g he ψ t ρ hρ b hψ hρψ
    hm rfl hP hP hPe hPP).2 (inner_toLp_eq_of_mem_graph g hT hTP h), fun h ↦
      (IsSelfAdjoint.mem_graph_iff_forall_inner_eq hT).2 fun z ↦ ?_⟩
  simp only [WithFiberMetric.lpSectionCongr_refl, LinearIsometryEquiv.coe_refl, id_eq] at h
  hermitian_fibres g F V
  -- Test against `z` in the domain of `T`: `⟪u, T z⟫ = ⟪A (1 ⊗ u), 1 ⊗ z⟫ = ⟪w, z⟫`.
  have hz := inner_apply_eq_inner_complexifiedRealization hμ g he ψ t ρ hρ b hψ hρψ hm hP hPe hPP
    hT hTP (LinearPMap.mem_domain_of_mem_graph h) z
  rw [← (LinearPMap.image_iff _).2 h, g.inner_oneTmulLp] at hz
  exact_mod_cast hz.symm

/-- **The domain of `T` is the real part of `H^m(M; ℂ ⊗ V)`.** Under the hypotheses of
`TauCeti.mem_graph_iff_mem_graph_complexifiedRealization`, a real section
`u ∈ L²(V, μ)` lies in the domain of `T` exactly when `1 ⊗ u` lies in `H^m(M; ℂ ⊗ V)`. -/
theorem mem_domain_iff_oneTmulLp_mem_domain_complexifiedRealization
    {G : ContinuousRiemannianMetric F V} (hG : G = g.toContinuousRiemannianMetric)
    (hP : complexifyLinearMap P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m (complexifyLinearMap P))
    (hPP : ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).symm.toLinearMap).IsFormalAdjoint
      ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).symm.toLinearMap) μ)
    {T : LpSection ℝ F (WithFiberMetric G) 2 μ →ₗ.[ℝ]
      LpSection ℝ F (WithFiberMetric G) 2 μ}
    (hT : IsSelfAdjoint T)
    (hTP : ∀ s, (WithFiberMetric.toLp μ 2 G s,
      WithFiberMetric.toLp μ 2 G (P s)) ∈ T.graph)
    {u : LpSection ℝ F (WithFiberMetric G) 2 μ} :
    u ∈ T.domain ↔ g.oneTmulLp μ 2 (WithFiberMetric.lpSectionCongr μ 2 hG u) ∈
      (g.complexifiedRealization hμ he ψ t ρ hρ b hψ hρψ P hm).domain := by
  refine ⟨fun hu ↦ LinearPMap.mem_domain_of_mem_graph
    ((mem_graph_iff_mem_graph_complexifiedRealization hμ g he ψ t ρ hρ b hψ hρψ hm hG hP hPe hPP
      hT hTP).1 (T.mem_graph ⟨u, hu⟩)), fun hu ↦ ?_⟩
  subst hG
  simp only [WithFiberMetric.lpSectionCongr_refl, LinearIsometryEquiv.coe_refl, id_eq] at hu
  hermitian_fibres g F V
  -- `u` lies in the domain of `T† = T`: `z ↦ ⟪u, T z⟫ = ⟪A (1 ⊗ u), 1 ⊗ z⟫` is bounded, `A` being
  -- the symmetric realization of `P_ℂ`.
  rw [← LinearPMap.isSelfAdjoint_def.1 hT, LinearPMap.mem_adjoint_domain_iff]
  refine AddMonoidHomClass.continuous_of_bound _
    ‖g.complexifiedRealization hμ he ψ t ρ hρ b hψ hρψ P hm ⟨_, hu⟩‖ fun z ↦ ?_
  rw [LinearMap.comp_apply, LinearPMap.toFun_eq_coe, innerₛₗ_apply_apply, ← Complex.norm_real,
    inner_apply_eq_inner_complexifiedRealization hμ g he ψ t ρ hρ b hψ hρψ hm hP hPe hPP hT hTP
      hu z]
  refine (norm_inner_le_norm _ _).trans_eq ?_
  rw [LinearIsometry.norm_map, Submodule.norm_coe]

/-- **On its domain, `T` takes the values of the realization.** Under the hypotheses of
`TauCeti.mem_graph_iff_mem_graph_complexifiedRealization`, for `u` in the domain
of `T`, `1 ⊗ T u` is the realization of `P_ℂ` at `1 ⊗ u`. -/
theorem oneTmulLp_apply_eq_complexifiedRealization
    {G : ContinuousRiemannianMetric F V} (hG : G = g.toContinuousRiemannianMetric)
    (hP : complexifyLinearMap P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m (complexifyLinearMap P))
    (hPP : ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).symm.toLinearMap).IsFormalAdjoint
      ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).symm.toLinearMap) μ)
    {T : LpSection ℝ F (WithFiberMetric G) 2 μ →ₗ.[ℝ]
      LpSection ℝ F (WithFiberMetric G) 2 μ}
    (hT : IsSelfAdjoint T)
    (hTP : ∀ s, (WithFiberMetric.toLp μ 2 G s,
      WithFiberMetric.toLp μ 2 G (P s)) ∈ T.graph)
    (u : T.domain) :
    ∀ hu : g.oneTmulLp μ 2 (WithFiberMetric.lpSectionCongr μ 2 hG u) ∈
      (g.complexifiedRealization hμ he ψ t ρ hρ b hψ hρψ P hm).domain,
      g.oneTmulLp μ 2 (WithFiberMetric.lpSectionCongr μ 2 hG (T u)) =
        g.complexifiedRealization hμ he ψ t ρ hρ b hψ hρψ P hm ⟨_, hu⟩ :=
  fun hu ↦ (LinearPMap.image_iff hu).2 ((mem_graph_iff_mem_graph_complexifiedRealization hμ g he ψ
    t ρ hρ b hψ hρψ hm hG hP hPe hPP hT hTP).1 (T.mem_graph u))

/-! ### Kernel, kernel projection and Green operator

The identification of `T` with the realization `A` of `P_ℂ` on real sections passes to the objects
of Hodge theory built from them: the kernels, the orthogonal projections onto the kernels, and the
Green operators. Apart from the kernel statement, these are the abstract transfer lemmas
`IsSelfAdjoint.map_mem_orthogonal_ker_of_intertwines`,
`IsSelfAdjoint.starProjection_ker_map_eq_of_intertwines` and
`LinearPMap.greenOperator_map_of_intertwines` applied to `1 ⊗ ·`, which intertwines `T` with `A`
(`TauCeti.oneTmulLp_intertwines_complexifiedRealization`). -/

/-- **`1 ⊗ ·` intertwines `T` with the realization.** Under the hypotheses of
`TauCeti.mem_graph_iff_mem_graph_complexifiedRealization`, the real-linear isometry `1 ⊗ ·` (after
transport along `G = g`) sends the domain of `T` into that of the realization `A` of `P_ℂ`, with
`A (1 ⊗ v) = 1 ⊗ T v`. This is the hypothesis of the abstract transfer lemmas
`IsSelfAdjoint.map_mem_orthogonal_ker_of_intertwines`,
`IsSelfAdjoint.starProjection_ker_map_eq_of_intertwines` and
`LinearPMap.greenOperator_map_of_intertwines`. -/
theorem oneTmulLp_intertwines_complexifiedRealization
    {G : ContinuousRiemannianMetric F V} (hG : G = g.toContinuousRiemannianMetric)
    (hP : complexifyLinearMap P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m (complexifyLinearMap P))
    (hPP : ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).symm.toLinearMap).IsFormalAdjoint
      ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).symm.toLinearMap) μ)
    {T : LpSection ℝ F (WithFiberMetric G) 2 μ →ₗ.[ℝ]
      LpSection ℝ F (WithFiberMetric G) 2 μ}
    (hT : IsSelfAdjoint T)
    (hTP : ∀ s, (WithFiberMetric.toLp μ 2 G s,
      WithFiberMetric.toLp μ 2 G (P s)) ∈ T.graph)
    (v : T.domain) :
    letI := fun x ↦ g.complexificationNormedAddCommGroup x
    letI := fun x ↦ g.complexificationInnerProductSpace x
    letI := g.continuousFiberNorm_complexification
    ∃ h : (g.oneTmulLp μ 2).comp (WithFiberMetric.lpSectionCongr μ 2 hG).toLinearIsometry v ∈
        (g.complexifiedRealization hμ he ψ t ρ hρ b hψ hρψ P hm).domain,
      g.complexifiedRealization hμ he ψ t ρ hρ b hψ hρψ P hm ⟨_, h⟩ =
        (g.oneTmulLp μ 2).comp (WithFiberMetric.lpSectionCongr μ 2 hG).toLinearIsometry (T v) :=
  ⟨_, (oneTmulLp_apply_eq_complexifiedRealization hμ g he ψ t ρ hρ b hψ hρψ hm hG hP hPe hPP hT hTP
    v ((mem_domain_iff_oneTmulLp_mem_domain_complexifiedRealization hμ g he ψ t ρ hρ b hψ hρψ hm hG
      hP hPe hPP hT hTP).1 v.property)).symm⟩

/-- **The kernel of `T` is the real part of the kernel of the realization.** Under the hypotheses of
`TauCeti.mem_graph_iff_mem_graph_complexifiedRealization`, a real section `u ∈ L²(V, μ)` lies in the
kernel of `T` exactly when `1 ⊗ u` lies in the kernel of the realization of `P_ℂ`. -/
theorem oneTmulLp_mem_ker_complexifiedRealization_iff
    {G : ContinuousRiemannianMetric F V} (hG : G = g.toContinuousRiemannianMetric)
    (hP : complexifyLinearMap P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m (complexifyLinearMap P))
    (hPP : ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).symm.toLinearMap).IsFormalAdjoint
      ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).symm.toLinearMap) μ)
    {T : LpSection ℝ F (WithFiberMetric G) 2 μ →ₗ.[ℝ]
      LpSection ℝ F (WithFiberMetric G) 2 μ}
    (hT : IsSelfAdjoint T)
    (hTP : ∀ s, (WithFiberMetric.toLp μ 2 G s,
      WithFiberMetric.toLp μ 2 G (P s)) ∈ T.graph)
    {u : LpSection ℝ F (WithFiberMetric G) 2 μ} :
    g.oneTmulLp μ 2 (WithFiberMetric.lpSectionCongr μ 2 hG u) ∈
      (g.complexifiedRealization hμ he ψ t ρ hρ b hψ hρψ P hm).ker ↔ u ∈ T.ker := by
  rw [LinearPMap.mem_ker_iff_mem_graph, LinearPMap.mem_ker_iff_mem_graph,
    mem_graph_iff_mem_graph_complexifiedRealization hμ g he ψ t ρ hρ b hψ hρψ hm hG hP hPe hPP hT
      hTP, map_zero, map_zero]

/-- **Real sections orthogonal to the kernel.** Under the hypotheses of
`TauCeti.mem_graph_iff_mem_graph_complexifiedRealization`, for a real section `u ∈ L²(V, μ)`
orthogonal to the kernel of `T`, `1 ⊗ u` is orthogonal to the kernel of the realization of
`P_ℂ`. -/
theorem oneTmulLp_mem_orthogonal_ker_complexifiedRealization
    {G : ContinuousRiemannianMetric F V} (hG : G = g.toContinuousRiemannianMetric)
    (hP : complexifyLinearMap P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m (complexifyLinearMap P))
    (hPP : ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).symm.toLinearMap).IsFormalAdjoint
      ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).symm.toLinearMap) μ)
    {T : LpSection ℝ F (WithFiberMetric G) 2 μ →ₗ.[ℝ]
      LpSection ℝ F (WithFiberMetric G) 2 μ}
    (hT : IsSelfAdjoint T)
    (hTP : ∀ s, (WithFiberMetric.toLp μ 2 G s,
      WithFiberMetric.toLp μ 2 G (P s)) ∈ T.graph)
    {u : LpSection ℝ F (WithFiberMetric G) 2 μ} (hu : u ∈ T.kerᗮ) :
    letI := fun x ↦ g.complexificationNormedAddCommGroup x
    letI := fun x ↦ g.complexificationInnerProductSpace x
    letI := g.continuousFiberNorm_complexification
    g.oneTmulLp μ 2 (WithFiberMetric.lpSectionCongr μ 2 hG u) ∈
      (g.complexifiedRealization hμ he ψ t ρ hρ b hψ hρψ P hm).kerᗮ := by
  hermitian_fibres g F V
  exact hT.map_mem_orthogonal_ker_of_intertwines
    (g.isSelfAdjoint_complexifiedRealization hμ he ψ t ρ hρ b hψ hρψ hm hP hPe hPP).isFormalAdjoint
    (map_continuous _)
    (oneTmulLp_intertwines_complexifiedRealization hμ g he ψ t ρ hρ b hψ hρψ hm hG hP hPe hPP hT
      hTP) hu

/-- **Kernel projections of real sections are computed on real sections.** Under the hypotheses
of `TauCeti.mem_graph_iff_mem_graph_complexifiedRealization`, if a real section `u ∈ L²(V, μ)`
splits as `u = v + (u - v)` with `v` in the kernel of `T` and `u - v` orthogonal to it, then the
orthogonal projection onto the kernel of the realization of `P_ℂ` sends `1 ⊗ u` to `1 ⊗ v`. -/
theorem starProjection_ker_complexifiedRealization_oneTmulLp_of_mem
    {G : ContinuousRiemannianMetric F V} (hG : G = g.toContinuousRiemannianMetric)
    (hP : complexifyLinearMap P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m (complexifyLinearMap P))
    (hPP : ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).symm.toLinearMap).IsFormalAdjoint
      ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).symm.toLinearMap) μ)
    {T : LpSection ℝ F (WithFiberMetric G) 2 μ →ₗ.[ℝ]
      LpSection ℝ F (WithFiberMetric G) 2 μ}
    (hT : IsSelfAdjoint T)
    (hTP : ∀ s, (WithFiberMetric.toLp μ 2 G s,
      WithFiberMetric.toLp μ 2 G (P s)) ∈ T.graph)
    {u v : LpSection ℝ F (WithFiberMetric G) 2 μ} (hv : v ∈ T.ker) (huv : u - v ∈ T.kerᗮ) :
    letI := fun x ↦ g.complexificationNormedAddCommGroup x
    letI := fun x ↦ g.complexificationInnerProductSpace x
    letI := g.continuousFiberNorm_complexification
    ∀ [(g.complexifiedRealization hμ he ψ t ρ hρ b hψ hρψ P hm).ker.HasOrthogonalProjection],
      (g.complexifiedRealization hμ he ψ t ρ hρ b hψ hρψ P hm).ker.starProjection
          (g.oneTmulLp μ 2 (WithFiberMetric.lpSectionCongr μ 2 hG u)) =
        g.oneTmulLp μ 2 (WithFiberMetric.lpSectionCongr μ 2 hG v) := by
  hermitian_fibres g F V
  intro _
  exact hT.starProjection_ker_map_eq_of_intertwines
    (g.isSelfAdjoint_complexifiedRealization hμ he ψ t ρ hρ b hψ hρψ hm hP hPe hPP).isFormalAdjoint
    (oneTmulLp_intertwines_complexifiedRealization hμ g he ψ t ρ hρ b hψ hρψ hm hG hP hPe hPP hT
      hTP) hv huv

/-- **The kernel projection of a real section is real.** Under the hypotheses of
`TauCeti.mem_graph_iff_mem_graph_complexifiedRealization`, the orthogonal projection onto the
kernel of the realization of `P_ℂ` sends `1 ⊗ u`, for a real section `u ∈ L²(V, μ)`, to
`1 ⊗ Π u`, where `Π` is the orthogonal projection onto the kernel of `T`. -/
theorem starProjection_ker_complexifiedRealization_oneTmulLp
    {G : ContinuousRiemannianMetric F V} (hG : G = g.toContinuousRiemannianMetric)
    (hP : complexifyLinearMap P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m (complexifyLinearMap P))
    (hPP : ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).symm.toLinearMap).IsFormalAdjoint
      ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).symm.toLinearMap) μ)
    {T : LpSection ℝ F (WithFiberMetric G) 2 μ →ₗ.[ℝ]
      LpSection ℝ F (WithFiberMetric G) 2 μ}
    (hT : IsSelfAdjoint T)
    (hTP : ∀ s, (WithFiberMetric.toLp μ 2 G s,
      WithFiberMetric.toLp μ 2 G (P s)) ∈ T.graph)
    [T.ker.HasOrthogonalProjection] (u : LpSection ℝ F (WithFiberMetric G) 2 μ) :
    letI := fun x ↦ g.complexificationNormedAddCommGroup x
    letI := fun x ↦ g.complexificationInnerProductSpace x
    letI := g.continuousFiberNorm_complexification
    ∀ [(g.complexifiedRealization hμ he ψ t ρ hρ b hψ hρψ P hm).ker.HasOrthogonalProjection],
      (g.complexifiedRealization hμ he ψ t ρ hρ b hψ hρψ P hm).ker.starProjection
          (g.oneTmulLp μ 2 (WithFiberMetric.lpSectionCongr μ 2 hG u)) =
        g.oneTmulLp μ 2 (WithFiberMetric.lpSectionCongr μ 2 hG (T.ker.starProjection u)) :=
  starProjection_ker_complexifiedRealization_oneTmulLp_of_mem hμ g he ψ t ρ hρ b hψ hρψ hm hG hP hPe
    hPP hT hTP (T.ker.starProjection_apply_mem u) (T.ker.sub_starProjection_mem_orthogonal u)

/-- **The Green operator of the realization on a real solution.** Under the hypotheses of
`TauCeti.mem_graph_iff_mem_graph_complexifiedRealization`, if a real section `w` in the domain of
`T`, orthogonal to its kernel, solves `T w = f` up to an element of the kernel of `T`, then the
Green operator of the realization of `P_ℂ` (`LinearPMap.greenOperator`) sends `1 ⊗ f` to
`1 ⊗ w`. Since `T w` is orthogonal to the kernel of the self-adjoint `T`, the condition on `w` says
that `T w = f - Π f`, where `Π` is the orthogonal projection onto the kernel of `T`. -/
theorem greenOperator_complexifiedRealization_oneTmulLp
    {G : ContinuousRiemannianMetric F V} (hG : G = g.toContinuousRiemannianMetric)
    (hP : complexifyLinearMap P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m (complexifyLinearMap P))
    (hPP : ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).symm.toLinearMap).IsFormalAdjoint
      ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).symm.toLinearMap) μ)
    {T : LpSection ℝ F (WithFiberMetric G) 2 μ →ₗ.[ℝ]
      LpSection ℝ F (WithFiberMetric G) 2 μ}
    (hT : IsSelfAdjoint T)
    (hTP : ∀ s, (WithFiberMetric.toLp μ 2 G s,
      WithFiberMetric.toLp μ 2 G (P s)) ∈ T.graph)
    {f : LpSection ℝ F (WithFiberMetric G) 2 μ} (w : T.domain)
    (hw : (w : LpSection ℝ F (WithFiberMetric G) 2 μ) ∈ T.kerᗮ) (hf : f - T w ∈ T.ker) :
    letI := fun x ↦ g.complexificationNormedAddCommGroup x
    letI := fun x ↦ g.complexificationInnerProductSpace x
    letI := g.continuousFiberNorm_complexification
    ∀ (hA : IsSelfAdjoint (g.complexifiedRealization hμ he ψ t ρ hρ b hψ hρψ P hm))
      (hc : (g.complexifiedRealization hμ he ψ t ρ hρ b hψ hρψ P hm).HasCompactResolvent),
      LinearPMap.greenOperator _ hA hc
          (g.oneTmulLp μ 2 (WithFiberMetric.lpSectionCongr μ 2 hG f)) =
        g.oneTmulLp μ 2 (WithFiberMetric.lpSectionCongr μ 2 hG w) := by
  hermitian_fibres g F V
  intro hA hc
  exact LinearPMap.greenOperator_map_of_intertwines hA hc hT
    (oneTmulLp_intertwines_complexifiedRealization hμ g he ψ t ρ hρ b hψ hρψ hm hG hP hPe hPP hT
      hTP) w hw hf

/-! ### The realization on real sections

The operator that the realization `A` of `P_ℂ` induces on the real space `L²(V, μ)` is the
pullback of `A` along `1 ⊗ ·` (`LinearPMap.comap`): its graph consists of the pairs `(u, w)` with
`(1 ⊗ u, 1 ⊗ w)` on the graph of `A`. If `P` is formally self-adjoint, it is self-adjoint by
elliptic regularity, the weak solutions of `P u = w` being exactly the points of its graph, and
for `m > 0` it has compact resolvent because `A` does. So the results above apply to it, with `T`
this operator. -/

variable (P) in
/-- **The realization of a real elliptic operator on real sections.** For a real operator
`P : Γ(V) → Γ(V)`, the operator on the real space `L²(V, μ)` induced by the realization `A` of its
complexification in `L²(ℂ ⊗ V, μ)` with domain `H^m(M; ℂ ⊗ V)`
(`Bundle.ContMDiffRiemannianMetric.complexifiedRealization`): `(u, w)` lies on its graph exactly
when `(1 ⊗ u, 1 ⊗ w)` lies on the graph of `A`
(`Bundle.ContMDiffRiemannianMetric.mem_graph_realRealization_iff`). -/
def _root_.Bundle.ContMDiffRiemannianMetric.realRealization :
    LpSection ℝ F (WithFiberMetric g.toContinuousRiemannianMetric) 2 μ →ₗ.[ℝ]
      LpSection ℝ F (WithFiberMetric g.toContinuousRiemannianMetric) 2 μ :=
  letI := fun x ↦ g.complexificationNormedAddCommGroup x
  letI := fun x ↦ g.complexificationInnerProductSpace x
  letI := g.continuousFiberNorm_complexification
  ((g.complexifiedRealization hμ he ψ t ρ hρ b hψ hρψ P hm).restrictScalars ℝ).comap
    (g.oneTmulLp μ 2).toLinearMap (g.oneTmulLp μ 2).toLinearMap

variable (P) in
/-- The realization of `P` on real sections is the pullback (`LinearPMap.comap`) of the realization
of `P_ℂ` along `1 ⊗ ·`. -/
theorem _root_.Bundle.ContMDiffRiemannianMetric.realRealization_eq :
    letI := fun x ↦ g.complexificationNormedAddCommGroup x
    letI := fun x ↦ g.complexificationInnerProductSpace x
    letI := g.continuousFiberNorm_complexification
    g.realRealization hμ he ψ t ρ hρ b hψ hρψ P hm =
      ((g.complexifiedRealization hμ he ψ t ρ hρ b hψ hρψ P hm).restrictScalars ℝ).comap
        (g.oneTmulLp μ 2).toLinearMap (g.oneTmulLp μ 2).toLinearMap :=
  (rfl)

variable (P) in
/-- **The graph of the realization on real sections.** `(u, w)` lies on the graph of the
realization of `P` on real sections exactly when `(1 ⊗ u, 1 ⊗ w)` lies on the graph of the
realization of `P_ℂ`. -/
theorem _root_.Bundle.ContMDiffRiemannianMetric.mem_graph_realRealization_iff
    {u w : LpSection ℝ F (WithFiberMetric g.toContinuousRiemannianMetric) 2 μ} :
    letI := fun x ↦ g.complexificationNormedAddCommGroup x
    letI := fun x ↦ g.complexificationInnerProductSpace x
    letI := g.continuousFiberNorm_complexification
    (u, w) ∈ (g.realRealization hμ he ψ t ρ hρ b hψ hρψ P hm).graph ↔
      (g.oneTmulLp μ 2 u, g.oneTmulLp μ 2 w) ∈
        (g.complexifiedRealization hμ he ψ t ρ hρ b hψ hρψ P hm).graph := by
  hermitian_fibres g F V
  exact LinearPMap.mem_graph_comap_restrictScalars_iff (g.oneTmulLp μ 2).injective

variable (P) in
/-- **`1 ⊗ ·` intertwines the realization on real sections with the realization of `P_ℂ`.** It
sends the domain of the realization `T` of `P` on real sections into that of the realization `A`
of `P_ℂ`, with `A (1 ⊗ u) = 1 ⊗ T u`. -/
theorem _root_.Bundle.ContMDiffRiemannianMetric.intertwines_realRealization :
    letI := fun x ↦ g.complexificationNormedAddCommGroup x
    letI := fun x ↦ g.complexificationInnerProductSpace x
    letI := g.continuousFiberNorm_complexification
    (g.realRealization hμ he ψ t ρ hρ b hψ hρψ P hm).Intertwines
      ((g.complexifiedRealization hμ he ψ t ρ hρ b hψ hρψ P hm).restrictScalars ℝ)
      (g.oneTmulLp μ 2).toContinuousLinearMap := by
  hermitian_fibres g F V
  exact LinearPMap.intertwines_comap (X := (g.oneTmulLp μ 2).toContinuousLinearMap) _
    (g.oneTmulLp μ 2).injective

/-- **The graph of the realization on real sections, by weak equations.** Let `P` and `Q` be real
operators on the sections of `V`, formally adjoint to each other for `μ` and `g`, such that the
complexification `Q_ℂ` is an elliptic classical pseudodifferential operator of order `m ≥ 0`. Then
`(u, w)` lies on the graph of the realization of `Q` on real sections exactly when `u` is a weak
solution of `Q u = w`: `⟪u, P a⟫ = ⟪w, a⟫` for every smooth section `a` of `V`. -/
theorem _root_.Bundle.ContMDiffRiemannianMetric.mem_graph_realRealization_iff_forall_inner_eq
    {Q : Cₛ^∞⟮I₀; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I₀; F, V⟯}
    (hQ : complexifyLinearMap Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQe : IsSectionClassicalElliptic m (complexifyLinearMap Q))
    (hPQ : ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).symm.toLinearMap).IsFormalAdjoint
      ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).toLinearMap ∘ₗ Q ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).symm.toLinearMap) μ)
    {u w : LpSection ℝ F (WithFiberMetric g.toContinuousRiemannianMetric) 2 μ} :
    (u, w) ∈ (g.realRealization hμ he ψ t ρ hρ b hψ hρψ Q hm).graph ↔
      ∀ a, ⟪u, WithFiberMetric.toLp μ 2 g.toContinuousRiemannianMetric (P a)⟫_ℝ =
        ⟪w, WithFiberMetric.toLp μ 2 g.toContinuousRiemannianMetric a⟫_ℝ := by
  smooth_hermitian_fibres g F V I₀
  -- `P_ℂ` is classical, as the formal adjoint of `Q_ℂ` for the smooth Hermitian metric of `g`.
  have hE := g.isContMDiffRiemannianBundle_rclikeToReal_complexification
  have hP := mem_sectionClassicalPseudodifferentialOperators_of_forall_integral_inner_eq hμ hE hE hQ
    (LinearMap.isFormalAdjoint_iff_forall_integral_inner_complexifyLinearMap_eq.1 hPQ.symm)
  have h := mem_graph_complexifiedRealization_iff_forall_inner_eq hμ g he ψ t ρ hρ b hψ hρψ hm rfl
    hP hQ hQe hPQ (u := u) (w := w)
  simp only [WithFiberMetric.lpSectionCongr_refl, LinearIsometryEquiv.coe_refl, id_eq] at h
  rw [g.mem_graph_realRealization_iff hμ he ψ t ρ hρ b hψ hρψ Q hm]
  exact h

/-- **Smooth sections lie on the graph of the realization on real sections.** For every smooth
section `s` of `V`, the pair `(s, P s)` lies on the graph of the realization of `P` on real
sections. -/
theorem _root_.Bundle.ContMDiffRiemannianMetric.toLp_mem_graph_realRealization
    (hP : complexifyLinearMap P ∈ sectionClassicalPseudodifferentialOperators m)
    (s : Cₛ^∞⟮I₀; F, V⟯) :
    (WithFiberMetric.toLp μ 2 g.toContinuousRiemannianMetric s,
      WithFiberMetric.toLp μ 2 g.toContinuousRiemannianMetric (P s)) ∈
      (g.realRealization hμ he ψ t ρ hρ b hψ hρψ P hm).graph := by
  smooth_hermitian_fibres g F V I₀
  rw [g.mem_graph_realRealization_iff hμ he ψ t ρ hρ b hψ hρψ P hm]
  have hs : g.oneTmulLp μ 2 (WithFiberMetric.toLp μ 2 g.toContinuousRiemannianMetric s) ∈
      (g.complexifiedRealization hμ he ψ t ρ hρ b hψ hρψ P hm).domain := by
    rw [g.oneTmulLp_toLp]
    exact g.toLp_mem_domain_complexifiedRealization hμ he ψ t ρ hρ b hψ hρψ P hm _
  exact (LinearPMap.image_iff hs).1
    (g.complexifiedRealization_oneTmulLp_toLp hμ he ψ t ρ hρ b hψ hρψ hm hP s hs).symm

/-- **Smooth sections lie in the domain of the realization on real sections.** For every smooth
section `s` of `V`, its class lies in the domain of the realization of `P` on real sections. -/
theorem _root_.Bundle.ContMDiffRiemannianMetric.toLp_mem_domain_realRealization
    (hP : complexifyLinearMap P ∈ sectionClassicalPseudodifferentialOperators m)
    (s : Cₛ^∞⟮I₀; F, V⟯) :
    WithFiberMetric.toLp μ 2 g.toContinuousRiemannianMetric s ∈
      (g.realRealization hμ he ψ t ρ hρ b hψ hρψ P hm).domain :=
  LinearPMap.mem_domain_of_mem_graph
    (g.toLp_mem_graph_realRealization hμ he ψ t ρ hρ b hψ hρψ hm hP s)

/-- **On smooth sections the realization on real sections is `P`.** It sends the class of a
smooth section `s` of `V` to the class of `P s`. -/
theorem _root_.Bundle.ContMDiffRiemannianMetric.realRealization_toLp
    (hP : complexifyLinearMap P ∈ sectionClassicalPseudodifferentialOperators m)
    (s : Cₛ^∞⟮I₀; F, V⟯)
    (hs : WithFiberMetric.toLp μ 2 g.toContinuousRiemannianMetric s ∈
      (g.realRealization hμ he ψ t ρ hρ b hψ hρψ P hm).domain) :
    g.realRealization hμ he ψ t ρ hρ b hψ hρψ P hm ⟨_, hs⟩ =
      WithFiberMetric.toLp μ 2 g.toContinuousRiemannianMetric (P s) :=
  ((LinearPMap.image_iff hs).2
    (g.toLp_mem_graph_realRealization hμ he ψ t ρ hρ b hψ hρψ hm hP s)).symm

/-- **The realization on real sections is self-adjoint.** If `P` is formally self-adjoint for `μ`
and `g` and its complexification `P_ℂ` is an elliptic classical pseudodifferential operator of
order `m ≥ 0`, the realization of `P` on the real space `L²(V, μ)` is self-adjoint. -/
theorem _root_.Bundle.ContMDiffRiemannianMetric.isSelfAdjoint_realRealization
    (hP : complexifyLinearMap P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m (complexifyLinearMap P))
    (hPP : ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).symm.toLinearMap).IsFormalAdjoint
      ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).symm.toLinearMap) μ) :
    IsSelfAdjoint (g.realRealization hμ he ψ t ρ hρ b hψ hρψ P hm) := by
  hermitian_fibres g F V
  -- The pullback of the symmetric `A` is symmetric, and its weak solutions, tested against the
  -- smooth points `(s, P s)` of its graph, lie on its graph.
  refine LinearPMap.IsFormalAdjoint.isSelfAdjoint_of_forall_mem_graph
    ((g.isSelfAdjoint_complexifiedRealization hμ he ψ t ρ hρ b hψ hρψ hm hP hPe
      hPP).isFormalAdjoint.comap_restrictScalars (g.oneTmulLp μ 2) (g.oneTmulLp μ 2))
    (S := Set.range fun s ↦ (WithFiberMetric.toLp μ 2 g.toContinuousRiemannianMetric s,
      WithFiberMetric.toLp μ 2 g.toContinuousRiemannianMetric (P s))) ?_ fun u w h ↦ ?_
  · rintro _ ⟨s, rfl⟩
    exact g.toLp_mem_graph_realRealization hμ he ψ t ρ hρ b hψ hρψ hm hP s
  · exact (g.mem_graph_realRealization_iff_forall_inner_eq hμ he ψ t ρ hρ b hψ hρψ hm hP hPe
      hPP).2 fun a ↦ h _ ⟨a, rfl⟩

include hμ in
/-- **Real operators have real formal adjoints.** Let `Q` be a real operator on the sections of `V`
whose complexification `Q_ℂ` is a classical pseudodifferential operator of order `m`. Then some real
operator `P` on the sections of `V` is formally adjoint to `Q` for `μ` and `g`. It is the real part
of the Hermitian formal adjoint of `Q_ℂ` on real sections. -/
theorem exists_isFormalAdjoint_of_complexifyLinearMap_mem
    {Q : Cₛ^∞⟮I₀; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I₀; F, V⟯}
    (hQ : complexifyLinearMap Q ∈ sectionClassicalPseudodifferentialOperators m) :
    ∃ P : Cₛ^∞⟮I₀; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I₀; F, V⟯,
      ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).symm.toLinearMap).IsFormalAdjoint
      ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).toLinearMap ∘ₗ Q ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).symm.toLinearMap) μ := by
  smooth_hermitian_fibres g F V I₀
  have hE := g.isContMDiffRiemannianBundle_rclikeToReal_complexification
  obtain ⟨R, -, hR⟩ :=
    exists_mem_sectionClassicalPseudodifferentialOperators_forall_integral_inner_eq hμ hE hE hQ
  refine ⟨realPartLinearMap I₀ F ∞ V ∘ₗ R.restrictScalars ℝ ∘ₗ oneTmulLinearMap I₀ F ∞ V,
    ((LinearMap.isFormalAdjoint_contMDiffSectionEquiv_iff _ _).2 fun t s _ ↦ ?_).symm⟩
  -- The metric of `g` against a real section is the real part of the Hermitian one.
  have hre (v : Cₛ^∞⟮I₀; Complexification F, fun x ↦ ℂ ⊗[ℝ] V x⟯) (a : Cₛ^∞⟮I₀; F, V⟯) (x : M) :
      g.inner x (a x) (realPartLinearMap I₀ F ∞ V v x) =
        RCLike.re ⟪oneTmulLinearMap I₀ F ∞ V a x, v x⟫_ℂ := by
    rw [g.complexificationInnerProductSpace_inner]
    simp
  have hint (u v : Cₛ^∞⟮I₀; Complexification F, fun x ↦ ℂ ⊗[ℝ] V x⟯) :=
    ContMDiffSection.integrable_inner_complexification (μ := μ) g (s := u) (t := v)
      (.inl (ContMDiffSection.isClosed_tsupport u).isCompact)
  have h := congrArg RCLike.re (hR (oneTmulLinearMap I₀ F ∞ V t) (oneTmulLinearMap I₀ F ∞ V s))
  rw [← integral_re (hint _ _), ← integral_re (hint _ _)] at h
  simp only [← hre, complexifyLinearMap_oneTmulLinearMap, realPartLinearMap_oneTmulLinearMap] at h
  exact h

/-- **The domain of the realization on real sections is the real part of `H^m(M; ℂ ⊗ V)`.** Let `Q`
be a real operator on the sections of `V` whose complexification `Q_ℂ` is an elliptic classical
pseudodifferential operator of order `m ≥ 0`; it need not be formally self-adjoint. A real section
`u ∈ L²(V, μ)` lies in the domain of the realization of `Q` on real sections exactly when `1 ⊗ u`
lies in `H^m(M; ℂ ⊗ V)`, the domain of the realization of `Q_ℂ`
(`Bundle.ContMDiffRiemannianMetric.mem_domain_complexifiedRealization_iff`). -/
theorem _root_.Bundle.ContMDiffRiemannianMetric.mem_domain_realRealization_iff
    {Q : Cₛ^∞⟮I₀; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I₀; F, V⟯}
    (hQ : complexifyLinearMap Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQe : IsSectionClassicalElliptic m (complexifyLinearMap Q))
    {u : LpSection ℝ F (WithFiberMetric g.toContinuousRiemannianMetric) 2 μ} :
    letI := fun x ↦ g.complexificationNormedAddCommGroup x
    letI := fun x ↦ g.complexificationInnerProductSpace x
    letI := g.continuousFiberNorm_complexification
    u ∈ (g.realRealization hμ he ψ t ρ hρ b hψ hρψ Q hm).domain ↔
      g.oneTmulLp μ 2 u ∈ (g.complexifiedRealization hμ he ψ t ρ hρ b hψ hρψ Q hm).domain := by
  smooth_hermitian_fibres g F V I₀
  refine ⟨fun hu ↦ LinearPMap.mem_domain_of_mem_graph
    ((g.mem_graph_realRealization_iff hμ he ψ t ρ hρ b hψ hρψ Q hm).1
      (LinearPMap.mem_graph _ ⟨u, hu⟩)), fun hu ↦ ?_⟩
  obtain ⟨P, hPQ⟩ := exists_isFormalAdjoint_of_complexifyLinearMap_mem hμ g hQ
  have hE := g.isContMDiffRiemannianBundle_rclikeToReal_complexification
  have hPQℂ := LinearMap.isFormalAdjoint_iff_forall_integral_inner_complexifyLinearMap_eq.1 hPQ
  have hP := mem_sectionClassicalPseudodifferentialOperators_of_forall_integral_inner_eq hμ hE hE hQ
    (LinearMap.isFormalAdjoint_iff_forall_integral_inner_complexifyLinearMap_eq.1 hPQ.symm)
  -- The value `v` of the realization of `Q_ℂ` at `1 ⊗ u` satisfies `⟪1 ⊗ u, P_ℂ s⟫ = ⟪v, s⟫`.
  set v := g.complexifiedRealization hμ he ψ t ρ hρ b hψ hρψ Q hm ⟨_, hu⟩
  have hv := (hQe.mem_graph_sectionChartSobolevRealization_iff_forall_inner_eq hμ he ψ t ρ hρ b hψ
    hρψ he ψ t ρ hρ b hψ hρψ hm hE hP hQ hPQℂ).1 (LinearPMap.mem_graph _ ⟨_, hu⟩)
  -- So `u` is a weak solution of `Q u = w`, where `w` is the real part of `v`: the real section
  -- representing the bounded functional `a ↦ Re ⟪v, 1 ⊗ a⟫`.
  let w := (InnerProductSpace.toDual ℝ _).symm
    (Complex.reCLM ∘L ((innerSL ℂ v).restrictScalars ℝ) ∘L (g.oneTmulLp μ 2).toContinuousLinearMap)
  refine LinearPMap.mem_domain_of_mem_graph (y := w)
    ((g.mem_graph_realRealization_iff_forall_inner_eq hμ he ψ t ρ hρ b hψ hρψ hm hQ hQe hPQ).2
      fun a ↦ ?_)
  have ha := hv (oneTmulLinearMap I₀ F ∞ V a)
  rw [complexifyLinearMap_oneTmulLinearMap, ← g.oneTmulLp_toLp, ← g.oneTmulLp_toLp,
    g.inner_oneTmulLp] at ha
  rw [InnerProductSpace.toDual_symm_apply]
  exact congrArg Complex.re ha

/-- **The realization on real sections is the only self-adjoint realization.** Under the hypotheses
of `Bundle.ContMDiffRiemannianMetric.isSelfAdjoint_realRealization`, every self-adjoint operator
`T` on the real space `L²(V, μ)` with `(s, P s)` on its graph for every smooth section `s` is the
realization of `P` on real sections. -/
theorem eq_realRealization
    (hP : complexifyLinearMap P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m (complexifyLinearMap P))
    (hPP : ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).symm.toLinearMap).IsFormalAdjoint
      ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).symm.toLinearMap) μ)
    {T : LpSection ℝ F (WithFiberMetric g.toContinuousRiemannianMetric) 2 μ →ₗ.[ℝ]
      LpSection ℝ F (WithFiberMetric g.toContinuousRiemannianMetric) 2 μ}
    (hT : IsSelfAdjoint T)
    (hTP : ∀ s, (WithFiberMetric.toLp μ 2 g.toContinuousRiemannianMetric s,
      WithFiberMetric.toLp μ 2 g.toContinuousRiemannianMetric (P s)) ∈ T.graph) :
    T = g.realRealization hμ he ψ t ρ hρ b hψ hρψ P hm := by
  refine LinearPMap.eq_of_eq_graph (Submodule.ext fun p ↦ ?_)
  have h := mem_graph_iff_mem_graph_complexifiedRealization hμ g he ψ t ρ hρ b hψ hρψ hm rfl hP hPe
    hPP hT hTP (u := p.1) (w := p.2)
  simp only [WithFiberMetric.lpSectionCongr_refl, LinearIsometryEquiv.coe_refl, id_eq] at h
  rw [h, ← g.mem_graph_realRealization_iff hμ he ψ t ρ hρ b hψ hρψ P hm]

/-- **The realization on real sections has compact resolvent.** If `P` is formally self-adjoint
for `μ` and `g` and its complexification `P_ℂ` is an elliptic classical pseudodifferential operator
of order `m > 0`, the realization of `P` on the real space `L²(V, μ)` has compact resolvent. -/
theorem _root_.Bundle.ContMDiffRiemannianMetric.hasCompactResolvent_realRealization
    (hP : complexifyLinearMap P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m (complexifyLinearMap P)) (hm₀ : 0 < m)
    (hPP : ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).symm.toLinearMap).IsFormalAdjoint
      ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).symm.toLinearMap) μ) :
    (g.realRealization hμ he ψ t ρ hρ b hψ hρψ P hm).HasCompactResolvent := by
  hermitian_fibres g F V
  exact (g.isSelfAdjoint_realRealization hμ he ψ t ρ hρ b hψ hρψ hm hP hPe
    hPP).hasCompactResolvent_of_intertwines
    (g.hasCompactResolvent_complexifiedRealization hμ he ψ t ρ hρ b hψ hρψ hm hP hPe hm₀ hPP)
    (g.oneTmulLp μ 2).toContinuousLinearMap (C := 1) (fun u ↦ by simp)
    (g.intertwines_realRealization hμ he ψ t ρ hρ b hψ hρψ P hm)


/-- **Eigenvectors of the realization on real sections are smooth eigensections.** If `P_ℂ` is an
elliptic classical pseudodifferential operator of order `m > 0` and an element `f` of the domain
of the realization `T` of `P` on real sections satisfies `T f = r f` for a real `r`, then `f` is the
class of a smooth section `u` of `V` with `P u = r u`. -/
theorem _root_.Bundle.ContMDiffRiemannianMetric.exists_toLp_eq_of_realRealization_eq_smul
    (hP : complexifyLinearMap P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m (complexifyLinearMap P)) (hm₀ : 0 < m) {r : ℝ}
    {f : (g.realRealization hμ he ψ t ρ hρ b hψ hρψ P hm).domain}
    (hf : g.realRealization hμ he ψ t ρ hρ b hψ hρψ P hm f =
      r • (f : LpSection ℝ F (WithFiberMetric g.toContinuousRiemannianMetric) 2 μ)) :
    ∃ u, P u = r • u ∧ WithFiberMetric.toLp μ 2 g.toContinuousRiemannianMetric u = f := by
  smooth_hermitian_fibres g F V I₀
  -- `1 ⊗ f` is an eigenvector of the realization `A` of `P_ℂ`, so it is a smooth eigensection `v`.
  have hg := (g.mem_graph_realRealization_iff hμ he ψ t ρ hρ b hψ hρψ P hm).1
    ((g.realRealization hμ he ψ t ρ hρ b hψ hρψ P hm).mem_graph f)
  rw [hf, map_smul, ← Complex.coe_smul] at hg
  have hd := LinearPMap.mem_domain_of_mem_graph hg
  obtain ⟨v, hPv, hv⟩ :=
    hPe.exists_toLp_eq_of_sectionChartSobolevRealization_eq_smul hμ he ψ t ρ hρ b hψ hρψ hP hm₀
      (f := ⟨_, hd⟩) ((LinearPMap.image_iff hd).2 hg).symm
  -- Its real part `u` is a smooth eigensection of `P`, whose class is `f`.
  refine ⟨realPartLinearMap I₀ F ∞ V v, ?_,
    g.toLp_realPartLinearMap_eq_of_toLp_eq_oneTmulLp hv⟩
  rw [← realPartLinearMap_complexifyLinearMap, hPv]
  ext x
  simp only [Complex.coe_smul, realPartLinearMap_apply, ContMDiffSection.coe_smul, Pi.smul_apply]
  -- The real scalar action on `ℂ ⊗ V x` installed with the Hermitian fibres is the restriction
  -- of the complex one, which agrees definitionally with the action `realPart` is linear for.
  exact map_smul (realPart (V x)) r (v x)


include hμ in
/-- **The eigensection basis of a real self-adjoint elliptic operator.** On a compact manifold
modelled on `ℝⁿ`, with a finite measure `μ` that has a smooth positive density, let `V` be a real
bundle with a smooth Riemannian metric `g`, and `P : Γ(V) → Γ(V)` a real operator, formally
self-adjoint for `μ` and `g`, whose complexification is an elliptic classical pseudodifferential
operator of order `m > 0`. Then the real space `L²(V, μ)` has a Hilbert basis consisting of the
classes of smooth sections `uₖ` of `V` with `P uₖ = λₖ uₖ` for real numbers `λₖ`, and only
finitely many of the `λₖ` lie in any bounded set. -/
theorem _root_.Bundle.ContMDiffRiemannianMetric.exists_hilbertBasis_toLp_eq
    (hP : complexifyLinearMap P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m (complexifyLinearMap P)) (hm₀ : 0 < m)
    (hPP : ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).symm.toLinearMap).IsFormalAdjoint
      ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).symm.toLinearMap) μ) :
    ∃ (s : Set (LpSection ℝ F (WithFiberMetric g.toContinuousRiemannianMetric) 2 μ))
      (B : HilbertBasis s ℝ (LpSection ℝ F (WithFiberMetric g.toContinuousRiemannianMetric) 2 μ))
      (u : s → Cₛ^∞⟮I₀; F, V⟯) (lam : s → ℝ),
      (∀ k, B k = WithFiberMetric.toLp μ 2 g.toContinuousRiemannianMetric (u k) ∧
        P (u k) = lam k • u k) ∧ Northcott fun k ↦ |lam k| := by
  -- Chart and frame data of `ℂ ⊗ V`, defining the realization of `P` on real sections, which is
  -- self-adjoint with compact resolvent.
  obtain ⟨N, c, ψ, ρ, hψ, hρ, hρψ⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (M := M)
      (F := Complexification F) (V := fun x ↦ ℂ ⊗[ℝ] V x)
  have hc (i : Fin N) := IsManifold.chart_mem_maximalAtlas (I := I₀) (n := ∞) (c i)
  have hT := g.isSelfAdjoint_realRealization hμ hc ψ _ ρ hρ (Module.finBasis ℂ _) hψ hρψ hm₀.le
    hP hPe hPP
  have hK := g.hasCompactResolvent_realRealization hμ hc ψ _ ρ hρ (Module.finBasis ℂ _) hψ hρψ
    hm₀.le hP hPe hm₀ hPP
  -- Its eigenbasis consists of smooth eigensections, and its eigenvalues are discrete.
  obtain ⟨z, hz, hRz⟩ := LinearPMap.hasCompactResolvent_def.1 hK
  obtain ⟨s, B, lam, -, hB⟩ :=
    hT.exists_hilbertBasis_forall_apply_eq_smul_of_isCompactOperator_resolvent hz (by simp) hRz
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hB
  choose hBk hBT using hB
  choose u hPu hu using fun k ↦ g.exists_toLp_eq_of_realRealization_eq_smul hμ hc ψ _ ρ hρ _ hψ
    hρψ hm₀.le hP hPe hm₀ (f := ⟨B k, hBk k⟩) (hBT k)
  refine ⟨s, B, u, lam, fun k ↦ ⟨(hu k).symm, hPu k⟩, ?_⟩
  simpa only [Real.norm_eq_abs] using
    hK.northcott_norm_of_orthonormal B.orthonormal fun k ↦ ⟨hBk k, hBT k⟩

include hμ in
/-- **The eigensection basis of a real operator of Laplace type.** On a compact manifold modelled on
`ℝⁿ`, with a finite measure `μ` that has a smooth positive density, let `V` be a real bundle with a
smooth Riemannian metric `g`, and `D : Γ(V) → Γ(V)` a real differential operator of Laplace type
(`TauCeti.IsSectionLaplaceType`), formally self-adjoint for `μ` and `g`. Then the real space
`L²(V, μ)` has a Hilbert basis consisting of the classes of smooth sections `uₖ` of `V` with
`D uₖ = λₖ uₖ` for real numbers `λₖ`, and only finitely many of the `λₖ` lie in any bounded set. -/
theorem IsSectionLaplaceType.exists_hilbertBasis_toLp_eq
    [RiemannianBundle (fun x : M ↦ TangentSpace I₀ x)]
    {D : differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; F, V⟯ 2} {c : ℝ}
    (hD : IsSectionLaplaceType D c)
    (hDD : ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).toLinearMap ∘ₗ
        (D : Cₛ^∞⟮I₀; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I₀; F, V⟯) ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).symm.toLinearMap).IsFormalAdjoint
      ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).toLinearMap ∘ₗ
        (D : Cₛ^∞⟮I₀; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I₀; F, V⟯) ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).symm.toLinearMap) μ) :
    ∃ (s : Set (LpSection ℝ F (WithFiberMetric g.toContinuousRiemannianMetric) 2 μ))
      (B : HilbertBasis s ℝ (LpSection ℝ F (WithFiberMetric g.toContinuousRiemannianMetric) 2 μ))
      (u : s → Cₛ^∞⟮I₀; F, V⟯) (lam : s → ℝ),
      (∀ k, B k = WithFiberMetric.toLp μ 2 g.toContinuousRiemannianMetric (u k) ∧
        (D : Cₛ^∞⟮I₀; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I₀; F, V⟯) (u k) = lam k • u k) ∧
        Northcott fun k ↦ |lam k| :=
  g.exists_hilbertBasis_toLp_eq hμ
    (by simpa using complexifyLinearMap_mem_sectionClassicalPseudodifferentialOperators D.property)
    hD.isSectionClassicalElliptic_complexifyLinearMap two_pos hDD

/-! ### Elliptic regularity on real sections

The regularity of the realization `A` of `P_ℂ`, `A y ∈ H^s ↔ y ∈ H^(s + m)`
(`TauCeti.IsSectionClassicalElliptic.sectionChartSobolevRealization_apply_mem_range_iff`), and the
smoothness of its solutions with smooth right-hand sides
(`TauCeti.IsSectionClassicalElliptic.exists_toLp_eq_of_sectionChartSobolevRealization_eq_toLp`),
pass to real sections through `1 ⊗ ·`: to the realization on real sections, whose graph points
`(u, w)` have `(1 ⊗ u, 1 ⊗ w)` on the graph of `A`, and to the weak solutions `u` of real
equations `Q u = w`, for which `(1 ⊗ u, 1 ⊗ w)` lies on the graph of the realization of `Q_ℂ` by
`TauCeti.mem_graph_complexifiedRealization_iff_forall_inner_eq`. The regularity of a real section
`w ∈ L²(V, μ)` is stated as the membership of `1 ⊗ w` in `H^s(M; ℂ ⊗ V)`. -/

/-- **Real smooth solutions from the realization of the complexification.** If `(1 ⊗ u, 1 ⊗ f)`,
for a real section `u ∈ L²(V, μ)` and a smooth section `f` of `V`, lies on the graph of the
realization of `P_ℂ`, an elliptic classical pseudodifferential operator of order `m ≥ 0`, then `u`
is the class of a smooth section `v` of `V` with `P v = f`. -/
private theorem exists_toLp_eq_of_mem_graph_complexifiedRealization
    (hP : complexifyLinearMap P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m (complexifyLinearMap P))
    {u : LpSection ℝ F (WithFiberMetric g.toContinuousRiemannianMetric) 2 μ}
    {f : Cₛ^∞⟮I₀; F, V⟯} :
    letI := fun x ↦ g.complexificationNormedAddCommGroup x
    letI := fun x ↦ g.complexificationInnerProductSpace x
    letI := g.continuousFiberNorm_complexification
    (g.oneTmulLp μ 2 u,
        g.oneTmulLp μ 2 (WithFiberMetric.toLp μ 2 g.toContinuousRiemannianMetric f)) ∈
        (g.complexifiedRealization hμ he ψ t ρ hρ b hψ hρψ P hm).graph →
      ∃ v, P v = f ∧ WithFiberMetric.toLp μ 2 g.toContinuousRiemannianMetric v = u := by
  smooth_hermitian_fibres g F V I₀
  intro hg
  have hd := LinearPMap.mem_domain_of_mem_graph hg
  rw [g.oneTmulLp_toLp] at hg
  -- `1 ⊗ u` is the class of a smooth section `σ` of `ℂ ⊗ V` with `P_ℂ σ = 1 ⊗ f`.
  obtain ⟨σ, hPσ, hσ⟩ := hPe.exists_toLp_eq_of_sectionChartSobolevRealization_eq_toLp hμ he ψ t
    ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ hm hP ((LinearPMap.image_iff hd).2 hg).symm
  -- Its real part `v` has `P v = Re (P_ℂ σ) = f`, and its class is `u`.
  refine ⟨realPartLinearMap I₀ F ∞ V σ, ?_,
    g.toLp_realPartLinearMap_eq_of_toLp_eq_oneTmulLp hσ⟩
  rw [← realPartLinearMap_complexifyLinearMap, hPσ, realPartLinearMap_oneTmulLinearMap]

/-- **Elliptic regularity of the realization on real sections.** Let `P` be a real operator whose
complexification `P_ℂ` is an elliptic classical pseudodifferential operator of order `m ≥ 0`, and
`T` its realization on the real space `L²(V, μ)`. For `y` in the domain of `T` and `s ≥ 0`,
`1 ⊗ T y ∈ H^s(M; ℂ ⊗ V)` if and only if `1 ⊗ y ∈ H^(s + m)(M; ℂ ⊗ V)`. -/
theorem _root_.Bundle.ContMDiffRiemannianMetric.oneTmulLp_realRealization_mem_range_iff
    (hP : complexifyLinearMap P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m (complexifyLinearMap P)) {s : ℝ} (hs : 0 ≤ s)
    (y : (g.realRealization hμ he ψ t ρ hρ b hψ hρψ P hm).domain) :
    letI := fun x ↦ g.complexificationNormedAddCommGroup x
    letI := fun x ↦ g.complexificationInnerProductSpace x
    letI := g.continuousFiberNorm_complexification
    letI : NormedSpace ℝ (Complexification F) := NormedSpace.complexToReal
    letI (x : M) : Module ℝ (ℂ ⊗[ℝ] V x) :=
      (NormedSpace.complexToReal : NormedSpace ℝ (ℂ ⊗[ℝ] V x)).toModule
    haveI : VectorBundle ℝ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) :=
      instVectorBundleRealComplexification F V
    haveI : ContMDiffVectorBundle ∞ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) I₀ :=
      instContMDiffVectorBundleComplexification
    g.oneTmulLp μ 2 (g.realRealization hμ he ψ t ρ hρ b hψ hρψ P hm y) ∈
        Set.range (sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hs) ↔
      g.oneTmulLp μ 2 (y : LpSection ℝ F (WithFiberMetric g.toContinuousRiemannianMetric) 2 μ) ∈
        Set.range
          (sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ (add_nonneg hs hm)) := by
  smooth_hermitian_fibres g F V I₀
  -- `(1 ⊗ y, 1 ⊗ T y)` lies on the graph of the realization of `P_ℂ`.
  have hg := (g.mem_graph_realRealization_iff hμ he ψ t ρ hρ b hψ hρψ P hm).1
    ((g.realRealization hμ he ψ t ρ hρ b hψ hρψ P hm).mem_graph y)
  have hd := LinearPMap.mem_domain_of_mem_graph hg
  rw [(LinearPMap.image_iff hd).2 hg]
  exact hPe.sectionChartSobolevRealization_apply_mem_range_iff hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ
    b hψ hρψ hm hP hs ⟨_, hd⟩

/-- **Smooth right-hand sides give smooth solutions on real sections.** Let `P` be a real operator
whose complexification is an elliptic classical pseudodifferential operator of order `m ≥ 0`. If
its realization on the real space `L²(V, μ)` sends `y` to the class of a smooth section `f` of `V`,
then `y` is the class of a smooth section `u` of `V` with `P u = f`. -/
theorem _root_.Bundle.ContMDiffRiemannianMetric.exists_toLp_eq_of_realRealization_eq_toLp
    (hP : complexifyLinearMap P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m (complexifyLinearMap P))
    {y : (g.realRealization hμ he ψ t ρ hρ b hψ hρψ P hm).domain} {f : Cₛ^∞⟮I₀; F, V⟯}
    (hy : g.realRealization hμ he ψ t ρ hρ b hψ hρψ P hm y =
      WithFiberMetric.toLp μ 2 g.toContinuousRiemannianMetric f) :
    ∃ u, P u = f ∧ WithFiberMetric.toLp μ 2 g.toContinuousRiemannianMetric u = y := by
  have hg := (g.mem_graph_realRealization_iff hμ he ψ t ρ hρ b hψ hρψ P hm).1
    ((g.realRealization hμ he ψ t ρ hρ b hψ hρψ P hm).mem_graph y)
  rw [hy] at hg
  exact exists_toLp_eq_of_mem_graph_complexifiedRealization hμ g he ψ t ρ hρ b hψ hρψ hm hP hPe hg

/-- **Elliptic regularity of weak solutions on real sections.** Let `P` and `Q` be real operators
on the sections of `V`, formally adjoint to each other for `μ` and `g`, such that the
complexification `Q_ℂ` is an elliptic classical pseudodifferential operator of order `m ≥ 0`
(then so is `P_ℂ`), and let `u` be a weak
solution in `L²(V, μ)` of `Q u = w`: `⟪u, P a⟫ = ⟪w, a⟫` for every smooth section `a` of `V`. For
`s ≥ 0`, `1 ⊗ w ∈ H^s(M; ℂ ⊗ V)` if and only if `1 ⊗ u ∈ H^(s + m)(M; ℂ ⊗ V)`. The space
`L²(V, μ)` may be taken for any continuous metric `G` equal to `g`. -/
theorem oneTmulLp_mem_range_sectionChartSobolevToLpSection_iff_of_forall_inner_eq
    {G : ContinuousRiemannianMetric F V} (hG : G = g.toContinuousRiemannianMetric)
    {Q : Cₛ^∞⟮I₀; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I₀; F, V⟯}
    (hQ : complexifyLinearMap Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQe : IsSectionClassicalElliptic m (complexifyLinearMap Q))
    (hPQ : ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).symm.toLinearMap).IsFormalAdjoint
      ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).toLinearMap ∘ₗ Q ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).symm.toLinearMap) μ)
    {s : ℝ} (hs : 0 ≤ s) {u w : LpSection ℝ F (WithFiberMetric G) 2 μ}
    (huw : ∀ a, ⟪u, WithFiberMetric.toLp μ 2 G (P a)⟫_ℝ = ⟪w, WithFiberMetric.toLp μ 2 G a⟫_ℝ) :
    letI := fun x ↦ g.complexificationNormedAddCommGroup x
    letI := fun x ↦ g.complexificationInnerProductSpace x
    letI := g.continuousFiberNorm_complexification
    letI : NormedSpace ℝ (Complexification F) := NormedSpace.complexToReal
    letI (x : M) : Module ℝ (ℂ ⊗[ℝ] V x) :=
      (NormedSpace.complexToReal : NormedSpace ℝ (ℂ ⊗[ℝ] V x)).toModule
    haveI : VectorBundle ℝ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) :=
      instVectorBundleRealComplexification F V
    haveI : ContMDiffVectorBundle ∞ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) I₀ :=
      instContMDiffVectorBundleComplexification
    g.oneTmulLp μ 2 (WithFiberMetric.lpSectionCongr μ 2 hG w) ∈
        Set.range (sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hs) ↔
      g.oneTmulLp μ 2 (WithFiberMetric.lpSectionCongr μ 2 hG u) ∈
        Set.range
          (sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ (add_nonneg hs hm)) := by
  smooth_hermitian_fibres g F V I₀
  -- `P_ℂ` is classical, as the formal adjoint of `Q_ℂ` for the smooth Hermitian metric of `g`.
  have hE := g.isContMDiffRiemannianBundle_rclikeToReal_complexification
  have hP := mem_sectionClassicalPseudodifferentialOperators_of_forall_integral_inner_eq hμ hE hE hQ
    (LinearMap.isFormalAdjoint_iff_forall_integral_inner_complexifyLinearMap_eq.1 hPQ.symm)
  -- `(1 ⊗ u, 1 ⊗ w)` lies on the graph of the realization of `Q_ℂ`.
  have hg := (mem_graph_complexifiedRealization_iff_forall_inner_eq hμ g he ψ t ρ hρ b hψ hρψ hm hG
    hP hQ hQe hPQ).2 huw
  have hd := LinearPMap.mem_domain_of_mem_graph hg
  rw [(LinearPMap.image_iff hd).2 hg]
  exact hQe.sectionChartSobolevRealization_apply_mem_range_iff hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ
    b hψ hρψ hm hQ hs ⟨_, hd⟩

include hμ hm in
/-- **Weak solutions of real elliptic equations with smooth right-hand sides are smooth.** Let `P`
and `Q` be real operators on the sections of `V`, formally adjoint to each other for `μ` and `g`,
such that the complexification `Q_ℂ` is an elliptic classical pseudodifferential operator of order
`m ≥ 0`. If `u ∈ L²(V, μ)` is a weak solution of `Q u = f` for a smooth section `f` of `V`,
`⟪u, P a⟫ = ⟪f, a⟫` for every smooth section `a` of `V`, then `u` is the class of a smooth section
`v` of `V` with `Q v = f`. The space `L²(V, μ)` may be taken for any continuous metric `G` equal to
`g`. -/
theorem exists_toLp_eq_of_forall_inner_eq
    {G : ContinuousRiemannianMetric F V} (hG : G = g.toContinuousRiemannianMetric)
    {Q : Cₛ^∞⟮I₀; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I₀; F, V⟯}
    (hQ : complexifyLinearMap Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQe : IsSectionClassicalElliptic m (complexifyLinearMap Q))
    (hPQ : ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).symm.toLinearMap).IsFormalAdjoint
      ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).toLinearMap ∘ₗ Q ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).symm.toLinearMap) μ)
    {u : LpSection ℝ F (WithFiberMetric G) 2 μ} {f : Cₛ^∞⟮I₀; F, V⟯}
    (huf : ∀ a, ⟪u, WithFiberMetric.toLp μ 2 G (P a)⟫_ℝ =
      ⟪WithFiberMetric.toLp μ 2 G f, WithFiberMetric.toLp μ 2 G a⟫_ℝ) :
    ∃ v, Q v = f ∧ WithFiberMetric.toLp μ 2 G v = u := by
  subst hG
  smooth_hermitian_fibres g F V I₀
  -- `P_ℂ` is classical, as the formal adjoint of `Q_ℂ` for the smooth Hermitian metric of `g`.
  have hE := g.isContMDiffRiemannianBundle_rclikeToReal_complexification
  have hP := mem_sectionClassicalPseudodifferentialOperators_of_forall_integral_inner_eq hμ hE hE hQ
    (LinearMap.isFormalAdjoint_iff_forall_integral_inner_complexifyLinearMap_eq.1 hPQ.symm)
  -- Chart and frame data of `ℂ ⊗ V`, defining the realization of `Q_ℂ`, on whose graph
  -- `(1 ⊗ u, 1 ⊗ f)` lies.
  obtain ⟨N, c, ψ, ρ, hψ, hρ, hρψ⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (M := M)
      (F := Complexification F) (V := fun x ↦ ℂ ⊗[ℝ] V x)
  have hc (i : Fin N) := IsManifold.chart_mem_maximalAtlas (I := I₀) (n := ∞) (c i)
  have hg := (mem_graph_complexifiedRealization_iff_forall_inner_eq hμ g hc ψ _ ρ hρ
    (Module.finBasis ℂ _) hψ hρψ hm rfl hP hQ hQe hPQ).2 huf
  simp only [WithFiberMetric.lpSectionCongr_refl, LinearIsometryEquiv.coe_refl, id_eq] at hg
  exact exists_toLp_eq_of_mem_graph_complexifiedRealization hμ g hc ψ _ ρ hρ _ hψ hρψ hm hQ hQe hg

end TauCeti
