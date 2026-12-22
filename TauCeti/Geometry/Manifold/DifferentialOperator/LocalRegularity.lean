/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.CoordinateDeriv
public import TauCeti.Geometry.Manifold.DifferentialOperator.Elliptic
public import TauCeti.Geometry.Manifold.DifferentialOperator.WaveFrontSet
public import TauCeti.Geometry.Manifold.VectorBundle.Section.LocalBesov
public import TauCeti.Geometry.Manifold.VectorBundle.Section.LocalHolder
public import TauCeti.Geometry.Manifold.VectorBundle.Section.LocalSobolev
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Pseudodifferential.DistributionalRegularity.DifferentialOperator
import TauCeti.Geometry.Manifold.VectorBundle.Section.ChartLocalization
import TauCeti.LinearAlgebra.Basis.Basic

/-!
# Local elliptic regularity for differential operators on bundles

Let `E` be a finite-dimensional real inner product space, `M` a manifold modelled on `E`, and
`P : Γ(V) → Γ(W)` a differential operator of order at most `r` between smooth sections of
finite-rank vector bundles, in Grothendieck's sense. Its transpose `T ↦ T ∘ P`
(`TauCeti.BundleTest.localOperatorDualCLM`) acts on functionals on bundle tests, for instance on
distributional sections of `W`. This file proves **interior elliptic regularity** for this action:
`T` is as regular near `x` as `T ∘ P`, with a gain of `r` orders.

On the Sobolev scales `H^s` and `H^{s,p}`, `1 < p < ∞`, and on the Besov scale `B^s_{p,q}`,
`1 < p ≤ ∞`, the rank of `W` is arbitrary. If vectors `u k ∈ V_x`, as many as the rank of `W`,
have images under the principal symbol `σ(P)(ξ) : V_x → W_x` (`TauCeti.sectionPrincipalSymbol`)
that are linearly independent at every covector `ξ ≠ 0` at `x`, then

`T ∘ P ∈ H^s` near `x` ⟹ `T ∈ H^(s + r)` near `x`,
`T ∘ P ∈ H^{s,p}` near `x` ⟹ `T ∈ H^{s + r,p}` near `x`, and
`T ∘ P ∈ B^s_{p,q}` near `x` ⟹ `T ∈ B^{s + r}_{p,q}` near `x`

(`TauCeti.BundleTest.IsLocallySobolevAt.of_localOperatorDualCLM_of_linearIndependent`,
`TauCeti.BundleTest.IsLocallyMemSobolevAt.of_localOperatorDualCLM_of_linearIndependent`,
`TauCeti.BundleTest.IsLocallyMemBesovAt.of_localOperatorDualCLM_of_linearIndependent`). For
`p = q = ∞` the last is regularity on the Hölder–Zygmund scale. This holds if `P` is elliptic at
`x` (`TauCeti.IsSectionEllipticAt`): `σ(P)(ξ)` is bijective at every covector `ξ ≠ 0` at `x`
(`TauCeti.IsSectionEllipticAt.isLocallySobolevAt_of_localOperatorDualCLM`,
`TauCeti.IsSectionEllipticAt.isLocallyMemSobolevAt_of_localOperatorDualCLM`,
`TauCeti.IsSectionEllipticAt.isLocallyMemBesovAt_of_localOperatorDualCLM`). Under the same
conditions, on the Hölder spaces, this gives the **local Schauder theorem**: for `0 < α < 1`,

`T ∘ P ∈ C^{k,α}` near `x` ⟹ `T ∈ C^{k + r,α}` near `x`

(`TauCeti.BundleTest.IsLocallyCkHolderAt.of_localOperatorDualCLM_of_linearIndependent`,
`TauCeti.IsSectionEllipticAt.isLocallyCkHolderAt_of_localOperatorDualCLM`), for local Hölder
regularity on bundles read in any chart and frame (`TauCeti.BundleTest.IsLocallyCkHolderAt`).
Together with the
mapping property of differential operators, an operator elliptic at every point
(`TauCeti.IsSectionElliptic`) shifts the `H^s` singular support exactly by its order:
`singsupp_s(T ∘ P) = singsupp_(s + r)(T)`
(`TauCeti.IsSectionElliptic.sobolevSingularSupport_localOperatorDualCLM`).

When `W` has rank one, the condition is that `σ(P)(ξ)` kills a fixed vector `u ∈ V_x` at no
covector `ξ ≠ 0` at `x`; for a line bundle `V` this is ellipticity of `P` at `x`. Under it, the
`H^{s,p}` and `H^s` statements specialize to
`TauCeti.BundleTest.IsLocallyMemSobolevAt.of_localOperatorDualCLM` and
`TauCeti.BundleTest.IsLocallySobolevAt.of_localOperatorDualCLM`, and the same holds on the Besov
scale `B^s_{p,q}`, `1 < p ≤ ∞` (`TauCeti.BundleTest.IsLocallyMemBesovAt.of_localOperatorDualCLM`).
If `P` is elliptic in this sense at every point, the `H^{s + r}` singular support of `T` lies in
the `H^s` singular support of `T ∘ P`
(`TauCeti.BundleTest.sobolevSingularSupport_subset_sobolevSingularSupport_localOperatorDualCLM`).

## The argument

The statements are instances of two transfer principles, for invariant notions of local
regularity `A` and `B` on `E` (`Distribution.IsInvariantLocalRegularity`).

For a line bundle `W` (`TauCeti.BundleTest.IsLocallyAt.of_localOperatorDualCLM`): if elliptic
differential operators of order at most `r` on `C^∞(E)` improve `A` to `B` by transposition, then
so do elliptic differential operators into a line bundle. Fix a chart `c` at `x` over which both
bundles are trivial, frames `tV` and `tW`, the coefficients `v` of `u` in `tV`, a basis vector
`b 0` of the model fibre of `W`, and a cutoff `χ` equal to `1` on a neighbourhood `U` of `c x`.
Over `U`, the component of `T ∘ P` along `v` is the transpose `φ ↦ S (D φ)` of the component `S`
of `T` along `b 0` by the `(b 0)*, v` entry `D` of the chart compression of `P`
(`TauCeti.BundleTest.restrictCLM_chartComponent_localOperatorDualCLM_apply`). Its principal symbol
at `c x` is read off from `σ(P)(ξ) u`
(`smoothPrincipalSymbol_sectionChartCompressionDifferentialOperators_ne_zero` in the namespace
`OpenPartialHomeomorph`), so `D` is elliptic at `c x`, and the Euclidean statement applies to `S`.
This chart argument follows the proof of microlocal elliptic regularity on bundles,
`TauCeti.BundleTest.IsMicrolocallySmoothAt.of_localOperatorDualCLM` in
`TauCeti/Geometry/Manifold/DifferentialOperator/WaveFrontSet.lean`, and shares its chart steps.
For the Besov scale this is `Distribution.IsLocallyMemBesovAt.of_mem_differentialOperators`,
which rests on the parametrix of the pseudodifferential calculus on `ℝⁿ`.

For `W` of any rank (`TauCeti.BundleTest.IsLocallyAt.of_localOperatorDualCLM_of_linearIndependent`):
if square systems of differential operators of order at most `r` on `C^∞(E)` with invertible
matrix of principal symbols improve `A` to `B`, then so do differential operators into `W`. The
components of `T ∘ P` along the coefficients `v k` of the `u k` are, over `U`,
`φ ↦ ∑ i, S i (D i k φ)` for the components `S i` of `T` along the basis vectors `b i` of the
model fibre of `W` and the `(b i)*, v k` entries `D i k` of the chart compression of `P`. At every
covector `ξ ≠ 0` read in the chart, the matrix of principal symbols of the `D i k` is that of
`σ(P)(ξ)` in the vectors `u k` and the frame of `W_x`, which is invertible since the `σ(P)(ξ) u k`
are linearly independent. Interior elliptic regularity for square systems on `ℝⁿ`
(`Distribution.IsLocallySobolevAt.of_forall_mem_differentialOperators`,
`Distribution.IsLocallyMemSobolevAt.of_forall_mem_differentialOperators`) then applies to the
`S i`; on the Besov scale this is
`Distribution.IsLocallyMemBesovAt.of_forall_mem_differentialOperators`, and on the Hölder spaces
`Distribution.IsLocallyCkHolderAt.of_forall_mem_differentialOperators`. For `P` elliptic at `x`,
the `u k` are the vectors that `σ(P)(ξ₀)` sends to a frame of
`W_x`, at one nonzero covector `ξ₀`.

All the statements except the transfer principle for line bundles are therefore for manifolds
modelled on `ℝⁿ` (`TauCeti.CoordinateSpace n`).

## Main results

* `TauCeti.BundleTest.IsLocallyAt.of_localOperatorDualCLM`,
  `TauCeti.BundleTest.IsLocallyAt.of_localOperatorDualCLM_of_linearIndependent`: the transfer
  principles, for line bundles and for bundles of any rank.
* `TauCeti.BundleTest.IsLocallySobolevAt.of_localOperatorDualCLM_of_linearIndependent`,
  `TauCeti.BundleTest.IsLocallyMemSobolevAt.of_localOperatorDualCLM_of_linearIndependent`,
  `TauCeti.BundleTest.IsLocallyMemBesovAt.of_localOperatorDualCLM_of_linearIndependent`: interior
  elliptic regularity on `H^s`, on `H^{s,p}` and on `B^s_{p,q}` for differential operators between
  bundles of any rank.
* `TauCeti.BundleTest.IsLocallyCkHolderAt.of_localOperatorDualCLM_of_linearIndependent`: the local
  Schauder theorem for differential operators between bundles of any rank.
* `TauCeti.BundleTest.IsLocallyMemSobolevAt.of_localOperatorDualCLM`,
  `TauCeti.BundleTest.IsLocallySobolevAt.of_localOperatorDualCLM`,
  `TauCeti.BundleTest.IsLocallyMemBesovAt.of_localOperatorDualCLM`: interior elliptic regularity on
  `H^{s,p}`, `H^s` and `B^s_{p,q}` for differential operators into a line bundle.
* `TauCeti.BundleTest.sobolevSingularSupport_subset_sobolevSingularSupport_localOperatorDualCLM`:
  elliptic operators shift the `H^s` singular support by their order.
* `TauCeti.IsSectionEllipticAt.isLocallySobolevAt_of_localOperatorDualCLM`,
  `TauCeti.IsSectionEllipticAt.isLocallyMemSobolevAt_of_localOperatorDualCLM`,
  `TauCeti.IsSectionEllipticAt.isLocallyMemBesovAt_of_localOperatorDualCLM`: interior elliptic
  regularity on `H^s`, on `H^{s,p}` and on `B^s_{p,q}` for elliptic differential operators between
  bundles of any rank.
* `TauCeti.IsSectionEllipticAt.isLocallyCkHolderAt_of_localOperatorDualCLM`: the local Schauder
  theorem for elliptic differential operators between bundles of any rank.
* `TauCeti.IsSectionElliptic.sobolevSingularSupport_localOperatorDualCLM`: elliptic operators
  shift the `H^s` singular support exactly by their order.

## References

* M. E. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI*, September 2008,
  Lecture I, (3.32)–(3.34) (the Zygmund spaces and the Hölder spaces), (4.6)–(4.11) (local elliptic
  regularity), and Lecture II, (3.1)–(3.8) (the `H^{s,p}` version).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985,
  §18.1 and Appendix B.1 (local Sobolev spaces on manifolds, defined chart by chart).
-/

public section

noncomputable section

open Set Function TopologicalSpace Distribution
open scoped ContDiff Manifold Distributions Topology CompactConvergenceCLM ENNReal NNReal

namespace TauCeti.BundleTest

open Bundle Bundle.Trivialization InnerProductSpace

section TransferPrinciple

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [LindelofSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle F' W] [VectorBundle ℝ F' W] [ContMDiffVectorBundle ∞ F' W 𝓘(ℝ, E)]
  {P : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, E); F', W⟯}

/-- **Local elliptic regularity for differential operators into a line bundle**, for invariant
notions of local regularity `A` and `B` on `E`. Suppose that elliptic differential operators of
order at most `r` on `C^∞(E)` improve `A` to `B` by transposition: whenever `D` is such an operator,
elliptic at `y`, and the transpose `φ ↦ S (D φ)` of a distribution `S` satisfies `A` near `y`, then
`S` satisfies `B` near `y`. Let `P : Γ(V) → Γ(W)` be a differential operator of order at most `r`
into a bundle `W` of rank one, and `u ∈ V_x` a vector killed by the principal symbol
`σ(P)(ξ) : V_x → W_x` at no covector `ξ ≠ 0` at `x`. If the transpose `T ∘ P` of a functional `T`
on the bundle tests of `W` satisfies `A` near `x`, then `T` satisfies `B` near `x`. -/
theorem IsLocallyAt.of_localOperatorDualCLM {A B : (Ω : Opens E) → 𝓓'(Ω, ℂ) → E → Prop}
    (hA : IsInvariantLocalRegularity A) (hB : IsInvariantLocalRegularity B) {r : ℕ}
    (hAB : ∀ (Ω : Opens E) (D : C^∞⟮𝓘(ℝ, E), E; ℝ⟯ →ₗ[ℝ] C^∞⟮𝓘(ℝ, E), E; ℝ⟯)
      (hD : D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), E; ℝ⟯ C^∞⟮𝓘(ℝ, E), E; ℝ⟯
        C^∞⟮𝓘(ℝ, E), E; ℝ⟯ r) (S R : 𝓓'(Ω, ℂ)) (y : E),
      (∀ (φ ψ : 𝓓(Ω, ℝ)) (f : C^∞⟮𝓘(ℝ, E), E; ℝ⟯), ⇑f = φ → ⇑ψ = D f → R φ = S ψ) →
      (∀ η : E, η ≠ 0 → smoothPrincipalSymbol 𝓘(ℝ, E) (x := y)
        BoundarylessManifold.isInteriorPoint ⟨D, hD⟩ (innerSL ℝ η : E →L[ℝ] ℝ) ≠ 0) →
      A Ω R y → B Ω S y)
    (hF' : Module.finrank ℝ F' = 1)
    (hP : P ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯
      Cₛ^∞⟮𝓘(ℝ, E); F', W⟯ r)
    {T : BundleTest 𝓘(ℝ, E) F' W →L_c[ℝ] ℝ} {x : M} {u : V x}
    (hσ : ∀ ξ : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ, ξ ≠ 0 →
      sectionPrincipalSymbol 𝓘(ℝ, E) BoundarylessManifold.isInteriorPoint ⟨P, hP⟩ ξ u ≠ 0)
    (h : IsLocallyAt A (localOperatorDualCLM P
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hP) T) x) :
    IsLocallyAt B T x := by
  -- A chart `c` of the maximal atlas at `x` over which both bundles are trivial.
  obtain ⟨c, he, hxc, hV, hW⟩ :=
    exists_mem_maximalAtlas_source_subset_baseSet 𝓘(ℝ, E) ∞ F V F' W x
  have hc := contMDiffOn_of_mem_maximalAtlas he
  have hcs := contMDiffOn_symm_of_mem_maximalAtlas he
  have hy : c x ∈ c.target := c.map_source hxc
  -- The coefficients `v` of `u` in the frame of `V`, and a basis `b 0` of the line `F'`.
  set v := (trivializationAt F V x).continuousLinearMapAt ℝ x u
  have hu : (trivializationAt F V x).symmL ℝ x v = u :=
    (trivializationAt F V x).symmL_continuousLinearMapAt (hV hxc) u
  let b := Module.finBasisOfFinrankEq ℝ F' hF'
  have hℓ : Injective (LinearMap.toContinuousLinearMap (b.coord 0)) := by
    simpa only [LinearMap.coe_toContinuousLinearMap'] using
      (b.coord_bijective_of_subsingleton 0).injective
  -- A cutoff `χ` equal to `1` on a neighbourhood `U` of `c x` in the chart target.
  obtain ⟨χ, U, hUt, hyU, hU1⟩ :=
    TestFunction.exists_opens_le_forall_eq_one (n := ⊤) (Ω := ⟨c.target, c.open_target⟩) hy
  -- The `(b 0)*, v` entry `D` of the chart compression of `P` by `χ` is elliptic at `c x`.
  let D := c.sectionChartCompressionDifferentialOperators he _ hV _ hW χ χ
    (LinearMap.toContinuousLinearMap (b.coord 0)) v r ⟨P, hP⟩
  have hD : ∀ η : E, η ≠ 0 → smoothPrincipalSymbol 𝓘(ℝ, E) (x := c x)
      BoundarylessManifold.isInteriorPoint D (innerSL ℝ η : E →L[ℝ] ℝ) ≠ 0 := fun η hη ↦ by
    -- The covector `⟪η, ·⟫ ∘ dc` is nonzero, since `dc ∘ dc⁻¹ = id` at `c x`.
    have hne : (innerSL ℝ η : E →L[ℝ] ℝ).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (c.symm (c x))) ≠ 0 :=
      mt (OpenPartialHomeomorph.MDifferentiable.comp_mfderiv_eq_zero_iff
        ⟨hc.mdifferentiableOn (by simp), hcs.mdifferentiableOn (by simp)⟩ hy).1
        fun h0 ↦ hη (by simpa using congr($h0 η))
    rw [c.left_inv hxc] at hne
    exact c.smoothPrincipalSymbol_sectionChartCompressionDifferentialOperators_ne_zero he _ hV _ hW
      hℓ hxc (by simp [hU1 _ hyU]) (by simp [hU1 _ hyU]) (hu ▸ hσ _ hne)
  -- Over `U`, the component of `T ∘ P` along `v` is the transpose of the component of `T` along
  -- `b 0` by `D`, so the Euclidean statement applies to the restrictions to `U`.
  have hS : B _ ((trivializationAt F' W x).chartComponent c hc hW T (b 0)) (c x) := by
    rw [← hB.restrictCLM_iff hUt hyU]
    exact hAB U D.val D.property _ _ (c x)
      (fun _ ψ _ hf hψ ↦ (restrictCLM_chartComponent_localOperatorDualCLM_apply hP he hV hW hUt
        hU1 v b (ψ := fun _ ↦ ψ) hf (fun i ↦ Subsingleton.elim i 0 ▸ hψ) T).trans
        (Fintype.sum_subsingleton _ 0))
      hD ((hA.restrictCLM_iff hUt hyU).2 ((isLocallyAt_iff hA _ hc hcs hV hxc).1 h v))
  -- Every component of `T` is a multiple of its component along `b 0`.
  refine (isLocallyAt_iff hB T hc hcs hW hxc).2
    (chartComponent_of_basis hB.toIsLocalRegularity b T hy fun i ↦ ?_)
  rwa [Subsingleton.elim i 0]

end TransferPrinciple

section CoordinateSpace

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [LindelofSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle F' W] [VectorBundle ℝ F' W] [ContMDiffVectorBundle ∞ F' W 𝓘(ℝ, CoordinateSpace n)]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F', W⟯} {r : ℕ}

omit [LindelofSpace M] [ContMDiffVectorBundle ∞ F' W 𝓘(ℝ, CoordinateSpace n)] in
/-- **The principal symbol matrix in a chart.** Let `P : Γ(V) → Γ(W)` be a differential operator,
`c` a chart of the maximal atlas at `x` with frames `tV` and `tW` over its source, and `u k ∈ V_x`
vectors, one for each vector `b k` of the basis `Module.finBasis` of the model fibre of `W`, whose
images under `σ(P)(ξ)` are linearly independent at every covector `ξ ≠ 0` at `x`. Then at every
nonzero covector `η` read in the chart, the matrix with entries the `b i` coordinates of `σ(P)(η)`
applied to the vectors with coefficients `v k` in the frame `tV`, for the coefficients `v k` of
the `u k`, is invertible. -/
private theorem det_ne_zero_of_linearIndependent
    (hP : P ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F', W⟯ r)
    {c : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M) {x : M} (hx : x ∈ c.source)
    {tV : Trivialization F (π F V)} [MemTrivializationAtlas tV] (hV : c.source ⊆ tV.baseSet)
    {tW : Trivialization F' (π F' W)} [MemTrivializationAtlas tW] (hW : c.source ⊆ tW.baseSet)
    {u : Fin (Module.finrank ℝ F') → V x}
    (hσ : ∀ ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ, ξ ≠ 0 →
      LinearIndependent ℝ fun k ↦ sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n)
        BoundarylessManifold.isInteriorPoint ⟨P, hP⟩ ξ (u k))
    {η : CoordinateSpace n} (hη : η ≠ 0) :
    (Matrix.of fun i k ↦
      (Module.finBasis ℝ F').coord i (tW.continuousLinearMapAt ℝ (c.symm (c x))
        (sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) (x := c.symm (c x))
          BoundarylessManifold.isInteriorPoint ⟨P, hP⟩
          ((innerSL ℝ η : CoordinateSpace n →L[ℝ] ℝ).comp
            (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) c (c.symm (c x))))
          (tV.symmL ℝ (c.symm (c x)) (tV.continuousLinearMapAt ℝ x (u k)))))).det ≠ 0 := by
  have hc := contMDiffOn_of_mem_maximalAtlas he
  have hcs := contMDiffOn_symm_of_mem_maximalAtlas he
  -- The covector `⟪η, ·⟫ ∘ dc` is nonzero, since `dc ∘ dc⁻¹ = id` at `c x`.
  have hne : (innerSL ℝ η : CoordinateSpace n →L[ℝ] ℝ).comp
      (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) c (c.symm (c x))) ≠ 0 :=
    mt (OpenPartialHomeomorph.MDifferentiable.comp_mfderiv_eq_zero_iff
      ⟨hc.mdifferentiableOn (by simp), hcs.mdifferentiableOn (by simp)⟩ (c.map_source hx)).1
      fun h0 ↦ hη (by simpa using congr($h0 η))
  rw [c.left_inv hx] at hne ⊢
  rw [Ne, ← Matrix.exists_mulVec_eq_zero_iff]
  rintro ⟨a, ha0, ha⟩
  -- The frame coordinates of `σ(P)(⟪η, ·⟫ ∘ dc) (∑ k, a k • u k)` vanish, so it vanishes.
  have h1 : tW.continuousLinearMapAt ℝ x (sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n)
      BoundarylessManifold.isInteriorPoint ⟨P, hP⟩
      ((innerSL ℝ η : CoordinateSpace n →L[ℝ] ℝ).comp
        (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) c x)) (∑ k, a k • u k)) = 0 :=
    (Module.finBasis ℝ F').ext_elem fun i ↦ by
      have hi := congrFun ha i
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply,
        fun k ↦ tV.symmL_continuousLinearMapAt (R := ℝ) (hV hx) (u k)] at hi
      simpa [map_sum, map_smul, mul_comm] using hi
  have h2 := congrArg (tW.symmL ℝ x) h1
  rw [tW.symmL_continuousLinearMapAt (R := ℝ) (hW hx), map_zero] at h2
  -- By linear independence of the `σ(P)(⟪η, ·⟫ ∘ dc) (u k)`, `a = 0`.
  refine ha0 (funext (Fintype.linearIndependent_iff.1 (hσ _ hne) a ?_))
  simpa [map_sum, map_smul] using h2

/-- **Interior elliptic regularity in a chart.** Let `A` and `B` be invariant notions of local
regularity on `ℝⁿ` such that square systems of differential operators of order at most `r`, with
invertible matrix of principal symbols, improve `A` to `B` by transposition. Let
`P : Γ(V) → Γ(W)` be a differential operator of order at most `r`, `c` a chart of the maximal atlas
at `x` with frames `tV` and `tW` over its source, and `v k` vectors of the model fibre of `V`, one
for each vector `b k` of the basis `Module.finBasis` of the model fibre of `W`, such that at every
nonzero covector `η` read in the chart the matrix with entries the `b i` coordinates of `σ(P)(η)`
applied to the vectors with coefficients `v k` is invertible. If the components of `T ∘ P` along
the `v k` satisfy `A` near `c x`, then every component of `T` satisfies `B` near `c x`: the chart
compression of `P` is a square system of differential operators which is elliptic at `c x`. -/
private theorem isLocallyAt_chartComponent_of_localOperatorDualCLM
    {A B : (Ω : Opens (CoordinateSpace n)) → 𝓓'(Ω, ℂ) → CoordinateSpace n → Prop}
    (hA : IsInvariantLocalRegularity A) (hB : IsInvariantLocalRegularity B)
    (hAB : ∀ (Ω : Opens (CoordinateSpace n))
      (D : Fin (Module.finrank ℝ F') → Fin (Module.finrank ℝ F') →
        C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯ →ₗ[ℝ]
          C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯)
      (hD : ∀ i j, D i j ∈ differentialOperators ℝ
        C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
        C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
        C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯ r)
      (S R : Fin (Module.finrank ℝ F') → 𝓓'(Ω, ℂ)) (y : CoordinateSpace n),
      (∀ j (φ : 𝓓(Ω, ℝ)) (ψ : Fin (Module.finrank ℝ F') → 𝓓(Ω, ℝ))
        (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯), ⇑f = φ →
        (∀ i, ⇑(ψ i) = D i j f) → R j φ = ∑ i, S i (ψ i)) →
      (∀ ξ, ξ ≠ 0 → (Matrix.of fun i j ↦ smoothPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) (x := y)
        BoundarylessManifold.isInteriorPoint ⟨D i j, hD i j⟩
        (innerSL ℝ ξ : CoordinateSpace n →L[ℝ] ℝ)).det ≠ 0) →
      (∀ j, A Ω (R j) y) → ∀ i, B Ω (S i) y)
    (hP : P ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F', W⟯ r)
    {c : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {tV : Trivialization F (π F V)} [MemTrivializationAtlas tV] (hV : c.source ⊆ tV.baseSet)
    {tW : Trivialization F' (π F' W)} [MemTrivializationAtlas tW] (hW : c.source ⊆ tW.baseSet)
    {T : BundleTest 𝓘(ℝ, CoordinateSpace n) F' W →L_c[ℝ] ℝ} {x : M} (hx : x ∈ c.source)
    (v : Fin (Module.finrank ℝ F') → F)
    (hσ : ∀ η : CoordinateSpace n, η ≠ 0 → (Matrix.of fun i k ↦
      (Module.finBasis ℝ F').coord i (tW.continuousLinearMapAt ℝ (c.symm (c x))
        (sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) (x := c.symm (c x))
          BoundarylessManifold.isInteriorPoint ⟨P, hP⟩
          ((innerSL ℝ η : CoordinateSpace n →L[ℝ] ℝ).comp
            (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) c (c.symm (c x))))
          (tV.symmL ℝ (c.symm (c x)) (v k))))).det ≠ 0)
    (h : ∀ k, A _ (tV.chartComponent c (contMDiffOn_of_mem_maximalAtlas he) hV
      (localOperatorDualCLM P
        (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hP) T) (v k))
      (c x))
    (w : F') : B _ (tW.chartComponent c (contMDiffOn_of_mem_maximalAtlas he) hW T w) (c x) := by
  have hc := contMDiffOn_of_mem_maximalAtlas he
  have hy : c x ∈ c.target := c.map_source hx
  let b := Module.finBasis ℝ F'
  have hloc : ∀ (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯) (x : M), (∀ᶠ y in 𝓝 x, s y = 0) →
      P s x = 0 :=
    fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hP
  -- A cutoff `χ` equal to `1` on a neighbourhood `B` of `c x` in the chart target.
  obtain ⟨χ, B', hBt, hyB, hB1⟩ :=
    TestFunction.exists_opens_le_forall_eq_one (n := ⊤) (Ω := ⟨c.target, c.open_target⟩) hy
  -- Over `B`, the component of `T ∘ P` along `v k` is `φ ↦ ∑ i, S i (D i k φ)`, for the
  -- components `S i` of `T` along `b i` and the `(b i)*, v k` entries `D i k` of the chart
  -- compression of `P`, a system whose principal symbol matrix is invertible at `c x`.
  refine chartComponent_of_basis hB.toIsLocalRegularity b T hy (fun i ↦ ?_) w
  rw [← hB.restrictCLM_iff hBt hyB]
  refine hAB B' (fun i k ↦ (c.sectionChartCompressionDifferentialOperators he tV hV tW hW χ χ
      (LinearMap.toContinuousLinearMap (b.coord i)) (v k) r ⟨P, hP⟩).val)
    (fun i k ↦ (c.sectionChartCompressionDifferentialOperators he tV hV tW hW χ χ
      (LinearMap.toContinuousLinearMap (b.coord i)) (v k) r ⟨P, hP⟩).property)
    (fun i ↦ Distribution.restrictCLM (tW.chartComponent c hc hW T (b i)))
    (fun k ↦ Distribution.restrictCLM (tV.chartComponent c hc hV
      (localOperatorDualCLM P hloc T) (v k))) (c x) (fun k φ' ψ' f hf hψ' ↦ ?_) (fun η hη ↦ ?_)
    (fun k ↦ (hA.restrictCLM_iff hBt hyB).2 (h k)) i
  · exact restrictCLM_chartComponent_localOperatorDualCLM_apply hP he hV hW hBt hB1 (v k) b hf
      hψ' T
  · convert hσ η hη using 2
    ext i k
    rw [Matrix.of_apply, Subtype.coe_eta]
    refine (c.smoothPrincipalSymbol_sectionChartCompressionDifferentialOperators he tV hV tW hW
      χ χ _ (v k) ⟨P, hP⟩ hy _).trans ?_
    rw [hB1 _ hyB, one_mul, one_mul]
    -- The two sides differ only in the type ascribed to `⟪η, ·⟫`: a functional on `ℝⁿ` in `hσ`,
    -- a covector of the tangent space at `c x` here, which is `ℝⁿ` by definition.
    rfl

/-- **Local elliptic regularity for differential operators between bundles**, for invariant
notions of local regularity `A` and `B` on `ℝⁿ`. Suppose that square systems of differential
operators of order at most `r` on `C^∞(ℝⁿ)`, with matrix of principal symbols invertible at `y`,
improve `A` to `B` by transposition: whenever `R j : φ ↦ ∑ i, S i (D i j φ)` satisfy `A` near `y`,
the `S i` satisfy `B` near `y`. Let `P : Γ(V) → Γ(W)` be a differential operator of order at most
`r`, and `u k ∈ V_x` vectors, as many as the rank of `W`, whose images under the principal symbol
`σ(P)(ξ) : V_x → W_x` are linearly independent at every covector `ξ ≠ 0` at `x`. If the transpose
`T ∘ P` of a functional `T` on the bundle tests of `W` satisfies `A` near `x`, then `T` satisfies
`B` near `x`. -/
theorem IsLocallyAt.of_localOperatorDualCLM_of_linearIndependent
    {A B : (Ω : Opens (CoordinateSpace n)) → 𝓓'(Ω, ℂ) → CoordinateSpace n → Prop}
    (hA : IsInvariantLocalRegularity A) (hB : IsInvariantLocalRegularity B)
    (hAB : ∀ (Ω : Opens (CoordinateSpace n))
      (D : Fin (Module.finrank ℝ F') → Fin (Module.finrank ℝ F') →
        C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯ →ₗ[ℝ]
          C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯)
      (hD : ∀ i j, D i j ∈ differentialOperators ℝ
        C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
        C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
        C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯ r)
      (S R : Fin (Module.finrank ℝ F') → 𝓓'(Ω, ℂ)) (y : CoordinateSpace n),
      (∀ j (φ : 𝓓(Ω, ℝ)) (ψ : Fin (Module.finrank ℝ F') → 𝓓(Ω, ℝ))
        (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯), ⇑f = φ →
        (∀ i, ⇑(ψ i) = D i j f) → R j φ = ∑ i, S i (ψ i)) →
      (∀ ξ, ξ ≠ 0 → (Matrix.of fun i j ↦ smoothPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) (x := y)
        BoundarylessManifold.isInteriorPoint ⟨D i j, hD i j⟩
        (innerSL ℝ ξ : CoordinateSpace n →L[ℝ] ℝ)).det ≠ 0) →
      (∀ j, A Ω (R j) y) → ∀ i, B Ω (S i) y)
    (hP : P ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F', W⟯ r)
    {T : BundleTest 𝓘(ℝ, CoordinateSpace n) F' W →L_c[ℝ] ℝ} {x : M}
    {u : Fin (Module.finrank ℝ F') → V x}
    (hσ : ∀ ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ, ξ ≠ 0 →
      LinearIndependent ℝ fun k ↦ sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n)
        BoundarylessManifold.isInteriorPoint ⟨P, hP⟩ ξ (u k))
    (h : IsLocallyAt A (localOperatorDualCLM P
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hP) T) x) :
    IsLocallyAt B T x := by
  -- A chart of the maximal atlas at `x` over which both bundles are trivial.
  obtain ⟨c, he, hxc, hV, hW⟩ :=
    exists_mem_maximalAtlas_source_subset_baseSet 𝓘(ℝ, CoordinateSpace n) ∞ F V F' W x
  have hc := contMDiffOn_of_mem_maximalAtlas he
  have hcs := contMDiffOn_symm_of_mem_maximalAtlas he
  exact (isLocallyAt_iff hB T hc hcs hW hxc).2
    (isLocallyAt_chartComponent_of_localOperatorDualCLM hA hB hAB hP he hV hW hxc
      (fun k ↦ (trivializationAt F V x).continuousLinearMapAt ℝ x (u k))
      (fun _ hη ↦ det_ne_zero_of_linearIndependent hP he hxc hV hW hσ hη)
      fun k ↦ (isLocallyAt_iff hA _ hc hcs hV hxc).1 h _)

/-- **Interior elliptic regularity on `H^s` for differential operators between bundles.** Let
`P : Γ(V) → Γ(W)` be a differential operator of order at most `r`, and `u k ∈ V_x` vectors, as many
as the rank of `W`, whose images under the principal symbol `σ(P)(ξ) : V_x → W_x` are linearly
independent at every covector `ξ ≠ 0` at `x`. If the transpose `T ∘ P` of a functional `T` on the
bundle tests of `W` is `H^s` near `x`, then `T` is `H^(s + r)` near `x`. In a chart and frames, `P`
is a square system of differential operators, elliptic at `x`. For `W` of rank one the condition is
that `σ(P)(ξ)` kills a fixed vector at no `ξ ≠ 0`; for `P` elliptic at `x` it holds for the
preimages of a frame of `W_x` under `σ(P)` at one nonzero covector. -/
theorem IsLocallySobolevAt.of_localOperatorDualCLM_of_linearIndependent
    (hP : P ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F', W⟯ r)
    {T : BundleTest 𝓘(ℝ, CoordinateSpace n) F' W →L_c[ℝ] ℝ} {x : M} {s : ℝ}
    {u : Fin (Module.finrank ℝ F') → V x}
    (hσ : ∀ ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ, ξ ≠ 0 →
      LinearIndependent ℝ fun k ↦ sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n)
        BoundarylessManifold.isInteriorPoint ⟨P, hP⟩ ξ (u k))
    (h : IsLocallySobolevAt s (BundleTest.localOperatorDualCLM P
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hP) T) x) :
    IsLocallySobolevAt (s + r) T x :=
  isLocallySobolevAt_def.2 <| IsLocallyAt.of_localOperatorDualCLM_of_linearIndependent
    (isInvariantLocalRegularity_isLocallySobolevAt s)
    (isInvariantLocalRegularity_isLocallySobolevAt (s + r))
    (fun _ _ hD _ _ _ hR hσ' h' i ↦
      Distribution.IsLocallySobolevAt.of_forall_mem_differentialOperators hD hR hσ' h' i)
    hP hσ (isLocallySobolevAt_def.1 h)

/-- **Interior elliptic regularity on `H^{s,p}` for differential operators between bundles.** Let
`1 < p < ∞`, let `P : Γ(V) → Γ(W)` be a differential operator of order at most `r`, and `u k ∈ V_x`
vectors, as many as the rank of `W`, whose images under the principal symbol `σ(P)(ξ) : V_x → W_x`
are linearly independent at every covector `ξ ≠ 0` at `x`. If the transpose `T ∘ P` of a functional
`T` on the bundle tests of `W` is `H^{s,p}` near `x`, then `T` is `H^{s + r,p}` near `x`. -/
theorem IsLocallyMemSobolevAt.of_localOperatorDualCLM_of_linearIndependent {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    (hP : P ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F', W⟯ r)
    {T : BundleTest 𝓘(ℝ, CoordinateSpace n) F' W →L_c[ℝ] ℝ} {x : M} {s : ℝ}
    {u : Fin (Module.finrank ℝ F') → V x}
    (hσ : ∀ ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ, ξ ≠ 0 →
      LinearIndependent ℝ fun k ↦ sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n)
        BoundarylessManifold.isInteriorPoint ⟨P, hP⟩ ξ (u k))
    (h : IsLocallyMemSobolevAt s p (localOperatorDualCLM P
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hP) T) x) :
    IsLocallyMemSobolevAt (s + r) p T x :=
  isLocallyMemSobolevAt_def.2 <| IsLocallyAt.of_localOperatorDualCLM_of_linearIndependent
    (isInvariantLocalRegularity_isLocallyMemSobolevAt s hp hp_top)
    (isInvariantLocalRegularity_isLocallyMemSobolevAt (s + r) hp hp_top)
    (fun _ _ hD _ _ _ hR hσ' h' i ↦
      Distribution.IsLocallyMemSobolevAt.of_forall_mem_differentialOperators hp hp_top hD hR hσ' h'
        i)
    hP hσ (isLocallyMemSobolevAt_def.1 h)

/-- **Interior elliptic regularity on Besov spaces for differential operators between bundles.**
Let `1 < p ≤ ∞` and `1 ≤ q ≤ ∞`, let `P : Γ(V) → Γ(W)` be a differential operator of order at most
`r`, and `u k ∈ V_x` vectors, as many as the rank of `W`, whose images under the principal symbol
`σ(P)(ξ) : V_x → W_x` are linearly independent at every covector `ξ ≠ 0` at `x`. If the transpose
`T ∘ P` of a functional `T` on the bundle tests of `W` is `B^s_{p,q}` near `x`, then `T` is
`B^{s + r}_{p,q}` near `x`. For `p = q = ∞` this is regularity on the Hölder–Zygmund scale. -/
theorem IsLocallyMemBesovAt.of_localOperatorDualCLM_of_linearIndependent
    {ρ : ContDiffBump (0 : CoordinateSpace n)} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp : 1 < p)
    (hP : P ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F', W⟯ r)
    {T : BundleTest 𝓘(ℝ, CoordinateSpace n) F' W →L_c[ℝ] ℝ} {x : M} {s : ℝ}
    {u : Fin (Module.finrank ℝ F') → V x}
    (hσ : ∀ ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ, ξ ≠ 0 →
      LinearIndependent ℝ fun k ↦ sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n)
        BoundarylessManifold.isInteriorPoint ⟨P, hP⟩ ξ (u k))
    (h : IsLocallyMemBesovAt ρ s p q (localOperatorDualCLM P
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hP) T) x) :
    IsLocallyMemBesovAt ρ (s + r) p q T x :=
  isLocallyMemBesovAt_def.2 <| IsLocallyAt.of_localOperatorDualCLM_of_linearIndependent
    (isInvariantLocalRegularity_isLocallyMemBesovAt ρ p q s)
    (isInvariantLocalRegularity_isLocallyMemBesovAt ρ p q (s + r))
    (fun _ _ hD _ _ _ hR hσ' h' i ↦
      Distribution.IsLocallyMemBesovAt.of_forall_mem_differentialOperators hp hD hR hσ' h' i)
    hP hσ (isLocallyMemBesovAt_def.1 h)

/-- **The local Schauder theorem for differential operators between bundles.** Let `0 < α < 1`,
let `P : Γ(V) → Γ(W)` be a differential operator of order at most `r`, and `u l ∈ V_x` vectors, as
many as the rank of `W`, whose images under the principal symbol `σ(P)(ξ) : V_x → W_x` are linearly
independent at every covector `ξ ≠ 0` at `x`. If the transpose `T ∘ P` of a functional `T` on the
bundle tests of `W` is `C^{k,α}` near `x`, then `T` is `C^{k + r,α}` near `x`. -/
theorem IsLocallyCkHolderAt.of_localOperatorDualCLM_of_linearIndependent {k : ℕ} {α : ℝ≥0}
    (hα0 : 0 < α) (hα1 : α < 1)
    (hP : P ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F', W⟯ r)
    {T : BundleTest 𝓘(ℝ, CoordinateSpace n) F' W →L_c[ℝ] ℝ} {x : M}
    {u : Fin (Module.finrank ℝ F') → V x}
    (hσ : ∀ ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ, ξ ≠ 0 →
      LinearIndependent ℝ fun l ↦ sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n)
        BoundarylessManifold.isInteriorPoint ⟨P, hP⟩ ξ (u l))
    (h : IsLocallyCkHolderAt k α (localOperatorDualCLM P
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hP) T) x) :
    IsLocallyCkHolderAt (k + r) α T x :=
  isLocallyCkHolderAt_def.2 <| IsLocallyAt.of_localOperatorDualCLM_of_linearIndependent
    (isInvariantLocalRegularity_isLocallyCkHolderAt k hα0 hα1)
    (isInvariantLocalRegularity_isLocallyCkHolderAt (k + r) hα0 hα1)
    (fun _ _ hD _ _ _ hR hσ' h' i ↦
      Distribution.IsLocallyCkHolderAt.of_forall_mem_differentialOperators hD hR hα0 hα1 hσ' h' i)
    hP hσ (isLocallyCkHolderAt_def.1 h)

/-- **Interior elliptic regularity on `H^{s,p}` for differential operators into a line bundle.**
Let `1 < p < ∞`, let `P : Γ(V) → Γ(W)` be a differential operator of order at most `r` into a
bundle `W` of rank one, and `u ∈ V_x` a vector killed by the principal symbol
`σ(P)(ξ) : V_x → W_x` at no covector `ξ ≠ 0` at `x`. If the transpose `T ∘ P` of a functional `T`
on the bundle tests of `W` is `H^{s,p}` near `x`, then `T` is `H^{s + r,p}` near `x`. -/
theorem IsLocallyMemSobolevAt.of_localOperatorDualCLM {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) (hF' : Module.finrank ℝ F' = 1)
    (hP : P ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F', W⟯ r)
    {T : BundleTest 𝓘(ℝ, CoordinateSpace n) F' W →L_c[ℝ] ℝ} {x : M} {u : V x} {s : ℝ}
    (hσ : ∀ ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ, ξ ≠ 0 →
      sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint
        ⟨P, hP⟩ ξ u ≠ 0)
    (h : IsLocallyMemSobolevAt s p (localOperatorDualCLM P
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hP) T) x) :
    IsLocallyMemSobolevAt (s + r) p T x :=
  have : Subsingleton (Fin (Module.finrank ℝ F')) := Fin.subsingleton_iff_le_one.2 hF'.le
  IsLocallyMemSobolevAt.of_localOperatorDualCLM_of_linearIndependent hp hp_top hP
    (u := fun _ ↦ u) (fun ξ hξ ↦ (linearIndependent_subsingleton_index_iff _).2 fun _ ↦ hσ ξ hξ) h

/-- **Interior elliptic regularity on `H^s` for differential operators into a line bundle.** Let
`P : Γ(V) → Γ(W)` be a differential operator of order at most `r` into a bundle `W` of rank one,
and `u ∈ V_x` a vector killed by the principal symbol `σ(P)(ξ) : V_x → W_x` at no covector `ξ ≠ 0`
at `x`. If the transpose `T ∘ P` of a functional `T` on the bundle tests of `W` is `H^s` near `x`,
then `T` is `H^(s + r)` near `x`. -/
theorem IsLocallySobolevAt.of_localOperatorDualCLM (hF' : Module.finrank ℝ F' = 1)
    (hP : P ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F', W⟯ r)
    {T : BundleTest 𝓘(ℝ, CoordinateSpace n) F' W →L_c[ℝ] ℝ} {x : M} {u : V x} {s : ℝ}
    (hσ : ∀ ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ, ξ ≠ 0 →
      sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint
        ⟨P, hP⟩ ξ u ≠ 0)
    (h : IsLocallySobolevAt s (BundleTest.localOperatorDualCLM P
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hP) T) x) :
    IsLocallySobolevAt (s + r) T x :=
  have : Subsingleton (Fin (Module.finrank ℝ F')) := Fin.subsingleton_iff_le_one.2 hF'.le
  IsLocallySobolevAt.of_localOperatorDualCLM_of_linearIndependent hP (u := fun _ ↦ u)
    (fun ξ hξ ↦ (linearIndependent_subsingleton_index_iff _).2 fun _ ↦ hσ ξ hξ) h

/-- **Interior elliptic regularity on Besov spaces for differential operators into a line
bundle.** Let `1 < p ≤ ∞` and `1 ≤ q ≤ ∞`, let `P : Γ(V) → Γ(W)` be a differential operator of
order at most `r` into a bundle `W` of rank one, and `u ∈ V_x` a vector killed by the principal
symbol `σ(P)(ξ) : V_x → W_x` at no covector `ξ ≠ 0` at `x`. If the transpose `T ∘ P` of a
functional `T` on the bundle tests of `W` is `B^s_{p,q}` near `x`, then `T` is `B^{s + r}_{p,q}`
near `x`. -/
theorem IsLocallyMemBesovAt.of_localOperatorDualCLM {ρ : ContDiffBump (0 : CoordinateSpace n)}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : 1 < p) (hF' : Module.finrank ℝ F' = 1)
    (hP : P ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F', W⟯ r)
    {T : BundleTest 𝓘(ℝ, CoordinateSpace n) F' W →L_c[ℝ] ℝ} {x : M} {u : V x} {s : ℝ}
    (hσ : ∀ ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ, ξ ≠ 0 →
      sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint
        ⟨P, hP⟩ ξ u ≠ 0)
    (h : IsLocallyMemBesovAt ρ s p q (localOperatorDualCLM P
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hP) T) x) :
    IsLocallyMemBesovAt ρ (s + r) p q T x :=
  isLocallyMemBesovAt_def.2 <| IsLocallyAt.of_localOperatorDualCLM
    (isInvariantLocalRegularity_isLocallyMemBesovAt ρ p q s)
    (isInvariantLocalRegularity_isLocallyMemBesovAt ρ p q (s + r))
    (fun _ _ hD _ _ _ hR hσ' ↦ IsLocallyMemBesovAt.of_mem_differentialOperators hp hD hR hσ') hF'
    hP hσ (isLocallyMemBesovAt_def.1 h)

/-- **Elliptic differential operators shift the `H^s` singular support by their order.** Let
`P : Γ(V) → Γ(W)` be a differential operator of order at most `r` into a bundle `W` of rank one,
elliptic at every point `x` in the sense that some `u ∈ V_x` is killed by the principal symbol
`σ(P)(ξ)` at no covector `ξ ≠ 0` at `x`. Then `T` is `H^(s + r)` wherever `T ∘ P` is `H^s`. -/
theorem sobolevSingularSupport_subset_sobolevSingularSupport_localOperatorDualCLM
    (hF' : Module.finrank ℝ F' = 1)
    (hP : P ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F', W⟯ r)
    (hσ : ∀ x : M, ∃ u : V x, ∀ ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ, ξ ≠ 0 →
      sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint
        ⟨P, hP⟩ ξ u ≠ 0)
    (s : ℝ) (T : BundleTest 𝓘(ℝ, CoordinateSpace n) F' W →L_c[ℝ] ℝ) :
    sobolevSingularSupport 𝓘(ℝ, CoordinateSpace n) (s + r) T ⊆
      sobolevSingularSupport 𝓘(ℝ, CoordinateSpace n) s (localOperatorDualCLM P
        (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hP) T) := by
  intro x hx
  rw [mem_sobolevSingularSupport_iff] at hx ⊢
  obtain ⟨u, hu⟩ := hσ x
  exact fun h ↦ hx (IsLocallySobolevAt.of_localOperatorDualCLM hF' hP hu h)

omit [LindelofSpace M] [ContMDiffVectorBundle ∞ F' W 𝓘(ℝ, CoordinateSpace n)] in
/-- **Frames for an elliptic operator.** If a differential operator `P : Γ(V) → Γ(W)` is elliptic at
`x`, there are vectors `u k ∈ V_x`, as many as the rank of `W`, whose images under `σ(P)(ξ)` are
linearly independent at every covector `ξ ≠ 0` at `x`: the preimages under `σ(P)` at one nonzero
covector of a frame of `W_x`. -/
private theorem exists_forall_linearIndependent_of_isSectionEllipticAt
    (hP : P ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F', W⟯ r)
    {x : M} (hσ : IsSectionEllipticAt ⟨P, hP⟩ x) :
    ∃ u : Fin (Module.finrank ℝ F') → V x,
      ∀ ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ, ξ ≠ 0 →
        LinearIndependent ℝ fun k ↦ sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n)
          BoundarylessManifold.isInteriorPoint ⟨P, hP⟩ ξ (u k) := by
  rcases subsingleton_or_nontrivial (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) with hE | hE
  · exact ⟨0, fun ξ hξ ↦ absurd (Subsingleton.elim ξ 0) hξ⟩
  obtain ⟨ξ₀, hξ₀⟩ := exists_ne (0 : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ)
  -- The frame `w` of `W_x` read off the trivialization at `x`, and its preimages `u k` at `ξ₀`.
  let w := (Module.finBasis ℝ F').map ((trivializationAt F' W x).continuousLinearEquivAt ℝ x
    (mem_baseSet_trivializationAt F' W x)).toLinearEquiv.symm
  choose u hu using fun k ↦
    (hσ.sectionPrincipalSymbol_bijective BoundarylessManifold.isInteriorPoint hξ₀).2 (w k)
  have hli : LinearIndependent ℝ u := LinearIndependent.of_comp (sectionPrincipalSymbol
    𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint ⟨P, hP⟩ ξ₀)
    (by simpa [Function.comp_def, hu] using w.linearIndependent)
  exact ⟨u, fun ξ hξ ↦ hli.map' _ (LinearMap.ker_eq_bot.2
    (hσ.sectionPrincipalSymbol_bijective BoundarylessManifold.isInteriorPoint hξ).1)⟩

/-- **Interior elliptic regularity on `H^s` for elliptic differential operators between
bundles.** Let `P : Γ(V) → Γ(W)` be a differential operator of order at most `r` which is elliptic
at `x`: its principal symbol `σ(P)(ξ) : V_x → W_x` is bijective at every covector `ξ ≠ 0` at `x`.
If the transpose `T ∘ P` of a functional `T` on the bundle tests of `W` is `H^s` near `x`, then `T`
is `H^(s + r)` near `x`. -/
theorem _root_.TauCeti.IsSectionEllipticAt.isLocallySobolevAt_of_localOperatorDualCLM
    (hP : P ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F', W⟯ r)
    {T : BundleTest 𝓘(ℝ, CoordinateSpace n) F' W →L_c[ℝ] ℝ} {x : M} {s : ℝ}
    (hσ : IsSectionEllipticAt ⟨P, hP⟩ x)
    (h : IsLocallySobolevAt s (localOperatorDualCLM P
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hP) T) x) :
    IsLocallySobolevAt (s + r) T x := by
  obtain ⟨_, hu⟩ := exists_forall_linearIndependent_of_isSectionEllipticAt hP hσ
  exact IsLocallySobolevAt.of_localOperatorDualCLM_of_linearIndependent hP hu h

/-- **Interior elliptic regularity on `H^{s,p}` for elliptic differential operators between
bundles.** Let `1 < p < ∞`, and let `P : Γ(V) → Γ(W)` be a differential operator of order at most
`r` which is elliptic at `x`: its principal symbol `σ(P)(ξ) : V_x → W_x` is bijective at every
covector `ξ ≠ 0` at `x`. If the transpose `T ∘ P` of a functional `T` on the bundle tests of `W` is
`H^{s,p}` near `x`, then `T` is `H^{s + r,p}` near `x`. -/
theorem _root_.TauCeti.IsSectionEllipticAt.isLocallyMemSobolevAt_of_localOperatorDualCLM
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    (hP : P ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F', W⟯ r)
    {T : BundleTest 𝓘(ℝ, CoordinateSpace n) F' W →L_c[ℝ] ℝ} {x : M} {s : ℝ}
    (hσ : IsSectionEllipticAt ⟨P, hP⟩ x)
    (h : IsLocallyMemSobolevAt s p (localOperatorDualCLM P
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hP) T) x) :
    IsLocallyMemSobolevAt (s + r) p T x := by
  obtain ⟨_, hu⟩ := exists_forall_linearIndependent_of_isSectionEllipticAt hP hσ
  exact IsLocallyMemSobolevAt.of_localOperatorDualCLM_of_linearIndependent hp hp_top hP hu h

/-- **Interior elliptic regularity on Besov spaces for elliptic differential operators between
bundles.** Let `1 < p ≤ ∞` and `1 ≤ q ≤ ∞`, and let `P : Γ(V) → Γ(W)` be a differential operator
of order at most `r` which is elliptic at `x`: its principal symbol `σ(P)(ξ) : V_x → W_x` is
bijective at every covector `ξ ≠ 0` at `x`. If the transpose `T ∘ P` of a functional `T` on the
bundle tests of `W` is `B^s_{p,q}` near `x`, then `T` is `B^{s + r}_{p,q}` near `x`. -/
theorem _root_.TauCeti.IsSectionEllipticAt.isLocallyMemBesovAt_of_localOperatorDualCLM
    {ρ : ContDiffBump (0 : CoordinateSpace n)} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp : 1 < p)
    (hP : P ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F', W⟯ r)
    {T : BundleTest 𝓘(ℝ, CoordinateSpace n) F' W →L_c[ℝ] ℝ} {x : M} {s : ℝ}
    (hσ : IsSectionEllipticAt ⟨P, hP⟩ x)
    (h : IsLocallyMemBesovAt ρ s p q (localOperatorDualCLM P
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hP) T) x) :
    IsLocallyMemBesovAt ρ (s + r) p q T x := by
  obtain ⟨_, hu⟩ := exists_forall_linearIndependent_of_isSectionEllipticAt hP hσ
  exact IsLocallyMemBesovAt.of_localOperatorDualCLM_of_linearIndependent hp hP hu h

/-- **The local Schauder theorem for elliptic differential operators between bundles.** Let
`0 < α < 1`, and let `P : Γ(V) → Γ(W)` be a differential operator of order at most `r` which is
elliptic at `x`: its principal symbol `σ(P)(ξ) : V_x → W_x` is bijective at every covector `ξ ≠ 0`
at `x`. If the transpose `T ∘ P` of a functional `T` on the bundle tests of `W`, for instance
`P` applied to a distributional section, is `C^{k,α}` near `x`, then `T` is `C^{k + r,α}` near
`x`. No a priori regularity of `T` is assumed. -/
theorem _root_.TauCeti.IsSectionEllipticAt.isLocallyCkHolderAt_of_localOperatorDualCLM {k : ℕ}
    {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    (hP : P ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F', W⟯ r)
    {T : BundleTest 𝓘(ℝ, CoordinateSpace n) F' W →L_c[ℝ] ℝ} {x : M}
    (hσ : IsSectionEllipticAt ⟨P, hP⟩ x)
    (h : IsLocallyCkHolderAt k α (localOperatorDualCLM P
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hP) T) x) :
    IsLocallyCkHolderAt (k + r) α T x := by
  obtain ⟨_, hu⟩ := exists_forall_linearIndependent_of_isSectionEllipticAt hP hσ
  exact IsLocallyCkHolderAt.of_localOperatorDualCLM_of_linearIndependent hα0 hα1 hP hu h

/-- **Elliptic differential operators between bundles shift the `H^s` singular support exactly by
their order.** If `P : Γ(V) → Γ(W)` is an elliptic differential operator of order at most `r`, then
for every functional `T` on the bundle tests of `W`, the transpose `T ∘ P` is `H^s` exactly where
`T` is `H^(s + r)`. -/
theorem _root_.TauCeti.IsSectionElliptic.sobolevSingularSupport_localOperatorDualCLM
    (hP : P ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F', W⟯ r)
    (hσ : IsSectionElliptic ⟨P, hP⟩) (s : ℝ)
    (T : BundleTest 𝓘(ℝ, CoordinateSpace n) F' W →L_c[ℝ] ℝ) :
    sobolevSingularSupport 𝓘(ℝ, CoordinateSpace n) s (localOperatorDualCLM P
        (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hP) T) =
      sobolevSingularSupport 𝓘(ℝ, CoordinateSpace n) (s + r) T := by
  refine subset_antisymm ?_ fun x hx ↦ ?_
  · simpa using sobolevSingularSupport_localOperatorDualCLM_subset hP (s + r) T
  · rw [mem_sobolevSingularSupport_iff] at hx ⊢
    exact fun h ↦ hx
      ((isSectionElliptic_iff.1 hσ x).isLocallySobolevAt_of_localOperatorDualCLM hP h)

end CoordinateSpace

end TauCeti.BundleTest
