/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Distribution
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Smoothing
public import TauCeti.Analysis.Pseudodifferential.ProperSupport.Besov
public import TauCeti.Analysis.Pseudodifferential.ProperSupport.BesselPotential
public import TauCeti.Analysis.Pseudodifferential.ProperSupport.LittleBesov
public import TauCeti.Geometry.Manifold.VectorBundle.Section.LocalBesov
public import TauCeti.Geometry.Manifold.VectorBundle.Section.LocalSobolev
public import TauCeti.Geometry.Manifold.VectorBundle.Section.SobolevWaveFrontSet.SingularSupport
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.LittleBesov
import TauCeti.Geometry.Manifold.IsManifold.MaximalAtlas
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Dual

/-!
# Pseudodifferential operators between bundles do not enlarge wave front sets

Let `M` be a σ-compact manifold modelled on `ℝⁿ`, let `E`, `F` be smooth complex vector bundles
over `M` with finite-dimensional model fibres, and let `P : Γ(E) → Γ(F)` be a classical
pseudodifferential operator (`TauCeti.sectionClassicalPseudodifferentialOperators`). Its transpose
`T ↦ T ∘ P` (`TauCeti.BundleTest.sectionPseudodifferentialDualCLM`) acts on the functionals on the
bundle tests of `F`, for instance on distributional sections of a bundle. This file proves that the
transpose does not enlarge the wave front sets of real- or complex-valued functionals (Hörmander
III, §18.1):

* `TauCeti.BundleTest.IsMicrolocallySmoothAt.sectionPseudodifferentialDualCLM`: if `T` is
  microlocally smooth at a nonzero covector `ξ`, then so is `T ∘ P`;
* `TauCeti.BundleTest.waveFrontSet_sectionPseudodifferentialDualCLM_subset`: `WF(T ∘ P) ⊆ WF(T)`;
* `TauCeti.BundleTest.singularSupport_sectionPseudodifferentialDualCLM_subset`: the singular
  support of `T ∘ P` lies in that of `T`.

If `P` has order `-∞` (`TauCeti.sectionSmoothingPseudodifferentialOperators`), the transpose is
smooth: `WF(T ∘ P) = ∅`
(`TauCeti.BundleTest.waveFrontSet_sectionPseudodifferentialDualCLM_eq_empty`,
`TauCeti.BundleTest.singularSupport_sectionPseudodifferentialDualCLM_eq_empty`). Conversely, if `P`
has a right parametrix `Q` modulo order `-∞`, then `T` is microlocally smooth wherever `T ∘ P` is
(`TauCeti.BundleTest.IsMicrolocallySmoothAt.of_sectionPseudodifferentialDualCLM`), since
`T = (T ∘ P) ∘ Q - T ∘ (P ∘ Q - 1)`. Elliptic operators on compact manifolds have such parametrices,
which gives microlocal elliptic regularity in
`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.WaveFrontSet`.

On the Sobolev scale the transpose loses at most the order `m` of `P`, for every real `s`:

* `TauCeti.BundleTest.IsMicrolocallySobolevAt.sectionPseudodifferentialDualCLM`: if `T` is
  microlocally `H^s` at a nonzero covector `ξ`, then `T ∘ P` is microlocally `H^{s - m}` there;
* `TauCeti.BundleTest.sobolevWaveFrontSet_sectionPseudodifferentialDualCLM_subset`:
  `WF_{s - m}(T ∘ P) ⊆ WF_s(T)`;
* `TauCeti.BundleTest.sobolevSingularSupport_sectionPseudodifferentialDualCLM_subset`: the
  `H^{s - m}` singular support of `T ∘ P` lies in the `H^s` singular support of `T`.

On real functionals the transpose loses at most `m` orders of local Besov regularity as well, for
every real `s` and all `1 ≤ p, q ≤ ∞`
(`TauCeti.BundleTest.IsLocallyMemBesovAt.sectionPseudodifferentialDualCLM`): if `T` is `B^s_{p,q}`
near `x`, then `T ∘ P` is `B^{s - m}_{p,q}` near `x`. For `p = q = ∞` this is the order shift on the
local Hölder–Zygmund spaces `𝒞^s_loc`, at every real order. The same holds on the little Besov
spaces `b^s_{p,∞}`, the closures of the Schwartz functions in `B^s_{p,∞}`
(`TauCeti.BundleTest.IsLocallyMemLittleBesovAt.sectionPseudodifferentialDualCLM`), and in particular
on the local little Hölder–Zygmund spaces `c^s_loc`.
Likewise it loses at most `m` orders of local regularity on the `Lᵖ` Bessel-potential scale
`H^{s,p}`, for every real `s` and `1 < p < ∞`
(`TauCeti.BundleTest.IsLocallyMemSobolevAt.sectionPseudodifferentialDualCLM`).

For differential operators, which are local, this is
`TauCeti.BundleTest.waveFrontSet_localOperatorDualCLM_subset`. A pseudodifferential operator is not
local, and the argument has to control the part of `P` between distant points.

## The argument

Microlocal smoothness of `T ∘ P` at `ξ ∈ T*ₓM` is read on its components in a chart `c` at `x` and
a frame of `E` (`TauCeti.BundleTest.isMicrolocallySmoothAt_iff`). For a test function `φ` supported
near `c x`, `P` sends the extension of `φ • v` to a section supported in a fixed compact set `K'`,
which may reach far from `x`. A partition of unity on `K'` splits this section into pieces, each
supported in the source of a chart `e` of the maximal atlas whose inverse agrees with that of `c`
near `c x` (`IsCompact.exists_smoothPartition_mem_maximalAtlas_eqOn_symm`); for a piece far from
`x`, the chart `e` has two components with disjoint images. Each piece is also supported where `F`
is trivialized by a frame `t'`. In `e` and `t'`, the coordinates of the piece along a real basis
`(b j)` of the model fibre of `F` are the real parts of the matrix entries of `P`
(`TauCeti.sectionEntry`) along `v` and the complex-linear extensions of the `(b j)*`, read in `e`.
These are quantizations `Op(a j) φ` of classical symbols whose kernels are supported near the
diagonal (`TauCeti.exists_hasNearDiagonalKernel_of_eq_complexChartCompression`).

So near `c x` the component of `T ∘ P` along `v` is a sum of distributions
`φ ↦ S (Re (Op(a j) φ))`, where `S` is a component of `T` in `e` and `t'`, cut off and extended by
zero to `ℝⁿ`. By the Euclidean microlocality of the transpose
(`TauCeti.Symbol.exists_forall_apply_eq_re_quantizeTestFunctionCLM_and_isMicrolocallySmoothAt`),
each of them is microlocally smooth at `(c x, η)` when `S` is. For `η` the covector `ξ` read in `c`,
this holds since `T` is microlocally smooth at `ξ` and the inverses of `e` and `c` agree near `c x`;
for a piece far from `x`, the cut-off component vanishes near `c x`. If `P` has order `-∞`, the
symbols `a j` are smoothing, and each such distribution has empty wave front set
(`TauCeti.Symbol.waveFrontSet_eq_empty_of_forall_apply_eq_re_quantizeTestFunctionCLM`).

Nothing in this argument is specific to smoothness beyond the Euclidean step: it only uses that the
regularity notions are invariant (`Distribution.IsInvariantMicrolocalRegularity`), so that they can
be read in any chart and frame and are preserved by finite sums and restriction. So it is carried
out once for a notion `Pr` of regularity of `T` and a notion `Qr` of regularity of `T ∘ P`, assuming
the Euclidean transpose turns `Pr` into `Qr`, and satisfies `Qr` everywhere for smoothing symbols.
For `Pr = Qr = C^∞` these are the Euclidean statements above; for `Pr = H^s` and `Qr = H^{s - m}`
the first is
`TauCeti.Symbol.exists_forall_apply_eq_re_quantizeTestFunctionCLM_and_isMicrolocallySobolevAt`,
and the second follows since smooth distributions are `H^{s - m}`. Local Besov regularity is such a
notion too, which does not depend on the covector
(`Distribution.isInvariantMicrolocalRegularity_isLocallyMemBesovAt`); its Euclidean step is
`TauCeti.Symbol.exists_forall_apply_eq_re_quantizeTestFunctionCLM_and_isLocallyMemBesovAt`. The
same holds for local `H^{s,p}` regularity, `1 < p < ∞`
(`Distribution.isInvariantMicrolocalRegularity_isLocallyMemSobolevAt`), whose Euclidean step is
`TauCeti.Symbol.exists_forall_apply_eq_re_quantizeTestFunctionCLM_and_isLocallyMemSobolevAt`. In
dimension `0`, where there is no nonzero covector, every distribution on the model space is
smooth, hence `B^{s - m}_{p,q}` and `H^{s - m,p}`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985, §18.1
  (pseudodifferential operators on manifolds and between sections of vector bundles, and the wave
  front sets of their values).
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I,
  Proposition 7.3, (3.32)–(3.34) (the Zygmund spaces) and §8.
* H. Triebel, *Theory of Function Spaces II*, Birkhäuser, 1992, §7.2 (Besov spaces on manifolds).
-/

public section

noncomputable section

open Bundle Set Filter Function TopologicalSpace ContMDiffSection Complex InnerProductSpace
open scoped ContDiff Manifold Distributions SchwartzMap CompactConvergenceCLM Topology ENNReal

namespace TauCeti

variable {n : ℕ}

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (F x)]
  [∀ x, TopologicalSpace (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m : ℝ}
  {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedAlgebra 𝕜 ℂ] [IsScalarTower ℝ 𝕜 ℂ]

namespace BundleTest

open Bundle.Trivialization

/-- The hypothesis of the chart argument below on a pair of notions of microlocal regularity: for
every scalar symbol `a` of order `m` whose quantization has kernel supported near the diagonal and
every distribution `S` on `ℝⁿ`, the transpose `φ ↦ S (Re (Op(a) φ))` is a distribution which
satisfies `Qr` at every nonzero covector at which `S` satisfies `Pr`, and at every nonzero covector
if `a` is smoothing. -/
private def TransposeTransfers (m : ℝ)
    (Pr Qr : (Ω : Opens (CoordinateSpace n)) → 𝓓'(Ω, ℂ) → CoordinateSpace n →
      CoordinateSpace n → Prop) : Prop :=
  ∀ {R : ℝ} (a : Symbol n ℂ ℂ m) (ha : a.HasNearDiagonalKernel R)
    (S : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)), ∃ D : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ),
      (∀ φ, D φ = S (TestFunction.postcompCLM (𝕜 := ℝ) Complex.reCLM
        (Symbol.quantizeTestFunctionCLM ha
          (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ)))) ∧
      ∀ y η, η ≠ 0 → Pr ⊤ S y η ∨ a.IsSmoothing → Qr ⊤ D y η

/-- **One piece of `P` read in a frame.** Let `ρ'` be a smooth function supported in the source of
a chart `e'` over which `F` is trivialized by `t'`, where `e'` agrees with a chart `e`, and let `Φ`
and `θ` be cutoffs equal to `1` on the support of `ρ'` read through `e` and `e'`. If the section
`s₀` is `f • ρ tE⁻¹ v`, with `f` the pullback of `w` through `e` by the cutoff `Ψ`, then the bundle
test `ρ' · P s₀` is the extension through `e'` and `t'` of the test function whose coordinate along
the basis vector `b j` is the real part of the quantization of the symbol `a j` of the matrix entry
of `P` along `v` and the complex-linear extension of the coordinate functional `(b j)*`, applied to
`w`. -/
private theorem smulLeftCLM_eq_sum_chartTestCLM [SigmaCompactSpace M]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {tE : Trivialization V (π V E)} [MemTrivializationAtlas tE]
    {ρ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hρ : tsupport ρ ⊆ tE.baseSet) (v : V)
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {Φ Ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)}
    {t' : Trivialization W (π W F)} [MemTrivializationAtlas t']
    {ρ' : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hρ' : tsupport ρ' ⊆ t'.baseSet)
    {e' : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (he't : e'.source ⊆ t'.baseSet) (he'e : e'.source ⊆ e.source) (hee' : EqOn e' e e'.source)
    (hρ'e' : tsupport ρ' ⊆ e'.source) (hΦ : ∀ p ∈ tsupport ρ', Φ (e p) = 1)
    {θ : CoordinateSpace n → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hθs : tsupport θ ∩ (⊤ : Opens (CoordinateSpace n)) ⊆ e'.target)
    (hθ1 : ∀ p ∈ tsupport ρ', θ (e' p) = 1)
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ W) {a : ι → ClassicalSymbol n ℂ ℂ m}
    {R : ι → ℝ} (hR : ∀ j, (a j).toSymbol.HasNearDiagonalKernel (R j))
    (ha : ∀ j (u : 𝓢(CoordinateSpace n, ℂ)) y,
      quantizeSchwartzValue (a j).toSymbol.coefficient u y =
      e.complexChartCompression he Φ Ψ (sectionEntry tE ρ hρ v t' ρ' hρ'
        (StrongDual.extendRCLike (𝕜 := ℂ) (b.coord j).toContinuousLinearMap) P)
        (ContMDiffMap.ofContDiff u (u.smooth ⊤)) y)
    {s₀ : BundleTest 𝓘(ℝ, CoordinateSpace n) V E} {w : 𝓓((⊤ : Opens (CoordinateSpace n)), ℂ)}
    (hs : ((ofCompactlySupported _ V E).symm s₀).val =
      e.complexCutoffPullback he Ψ (ContMDiffMap.ofContDiff
        (w.hasCompactSupport.toSchwartzMap w.contDiff)
        ((w.hasCompactSupport.toSchwartzMap w.contDiff).smooth ⊤)) •
        tE.cutoffFrameSection ρ hρ v) :
    smulLeftCLM ρ' (sectionPseudodifferentialCLM P hP s₀) =
      ∑ j, t'.chartTestCLM e' (contMDiffOn_of_mem_maximalAtlas he') he't
        (TestFunction.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ (b j))
          (TestFunction.cutoffCLM hθ hθs (TestFunction.postcompCLM (𝕜 := ℝ) reCLM
            (Symbol.quantizeTestFunctionCLM (hR j) w)))) := by
  refine BundleTest.ext fun p ↦ ?_
  rw [smulLeftCLM_apply, sectionPseudodifferentialCLM_apply, sum_apply]
  by_cases hp : p ∈ e'.source
  · simp only [chartTestCLM_apply_of_mem _ _ _ _ _ hp, TestFunction.postcompCLM_apply,
      Function.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      TestFunction.cutoffCLM_apply, Symbol.quantizeTestFunctionCLM_apply, ha,
      OpenPartialHomeomorph.complexChartCompression_apply, ← map_sum]
    rw [hee' hp, e.left_inv (he'e hp)]
    by_cases hρ'p : ρ' p = 0
    · simp [hρ'p]
    have hpρ' : p ∈ tsupport ρ' := subset_tsupport _ hρ'p
    have hθp : θ (e p) = 1 := hee' hp ▸ hθ1 p hpρ'
    have hre (f : StrongDual ℝ W) (y : W) : (StrongDual.extendRCLike (𝕜 := ℂ) f y).re = f y := by
      rw [← RCLike.re_to_complex, StrongDual.re_extendRCLike_apply]
    -- The coordinates of `ρ' p • P s p` in the frame `t'` are the real parts of the entries.
    have hcoord (j : ι) : θ (e p) • reCLM (Φ (e p) • sectionEntry tE ρ hρ v t' ρ' hρ'
        (StrongDual.extendRCLike (𝕜 := ℂ) (b.coord j).toContinuousLinearMap) P
        (e.complexCutoffPullback he Ψ (ContMDiffMap.ofContDiff
          (w.hasCompactSupport.toSchwartzMap w.contDiff)
          ((w.hasCompactSupport.toSchwartzMap w.contDiff).smooth ⊤))) p) =
        b.repr (t'.continuousLinearMapAt ℝ p (ρ' p • P (((ofCompactlySupported _ V E).symm
          s₀).val) p)) j := by
      -- The complex and real frame readings of `F` at `p` agree.
      simp [hθp, hΦ p hpρ', sectionEntry_apply, ← hs, hre,
        t'.continuousLinearMapAt_apply_of_mem ℂ (hρ' hpρ'),
        ← t'.continuousLinearMapAt_apply_of_mem ℝ (hρ' hpρ')]
    simp_rw [hcoord, b.sum_repr, t'.symmL_continuousLinearMapAt (he't hp)]
  · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hp (hρ'e' h), zero_smul]
    exact (Finset.sum_eq_zero fun j _ ↦ chartTestCLM_apply_of_notMem _ _ _ _ _ hp).symm

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [FiniteDimensional ℂ V]
  [∀ x, IsScalarTower ℝ ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (F x)] in
/-- **The chart symbols of the entries of `P` along a basis.** For cutoffs `Φ`, `Ψ` in a chart `e`,
the matrix entries of `P` along `v` and the complex-linear extensions of the coordinates `(b j)*` of
a real basis of the model fibre of `F` are quantizations of classical symbols `a j` in `e`, which
are smoothing if `P` has order `-∞`. -/
private theorem exists_symbol_sectionEntry_coord
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (tE : Trivialization V (π V E)) [MemTrivializationAtlas tE]
    {ρ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hρ : tsupport ρ ⊆ tE.baseSet) (v : V)
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (Φ Ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
    {ρ' : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hρ' : tsupport ρ' ⊆ t'.baseSet)
    {ι : Type*} (b : Module.Basis ι ℝ W) :
    ∃ a : ι → ClassicalSymbol n ℂ ℂ m,
      (∀ j (u : 𝓢(CoordinateSpace n, ℂ)) y,
        quantizeSchwartzValue (a j).toSymbol.coefficient u y =
          e.complexChartCompression he Φ Ψ (sectionEntry tE ρ hρ v t' ρ' hρ'
            (StrongDual.extendRCLike (𝕜 := ℂ) (b.coord j).toContinuousLinearMap) P)
            (ContMDiffMap.ofContDiff u (u.smooth ⊤)) y) ∧
      (P ∈ sectionSmoothingPseudodifferentialOperators → ∀ j, (a j).toSymbol.IsSmoothing) := by
  choose a ha using fun j ↦ (mem_classicalPseudodifferentialOperators_iff.1
    ((mem_sectionClassicalPseudodifferentialOperators_iff.1 hP).2 tE ρ hρ v t' ρ' hρ'
      (StrongDual.extendRCLike (𝕜 := ℂ) (b.coord j).toContinuousLinearMap))).2 e he Φ Ψ
  exact ⟨a, ha, fun hPs j ↦ isSmoothing_of_eq_complexChartCompression
    ((mem_sectionSmoothingPseudodifferentialOperators_iff_sectionEntry.1 hPs).2 tE ρ hρ v t' ρ'
      hρ' (StrongDual.extendRCLike (𝕜 := ℂ) (b.coord j).toContinuousLinearMap)) he (ha j)⟩

/-- **One piece of the transpose in a chart.** Let `c` be a chart over which `E` is trivialized by
`tE`, `χ` a cutoff on its target, `e` a chart whose inverse agrees with that of `c` on the support
of `χ`, and `ρ'` a compactly supported smooth function supported in the source of `e` and in the
base set of a trivialization `t'` of `F`. Then `φ ↦ T (ρ' · P (φ • v))`, on the test functions `φ`
on which `χ` is `1`, the extension being through `c` and `tE`, is given by a distribution `D` on
`ℝⁿ`. Let `Pr` and `Qr` be invariant notions of microlocal regularity such that the Euclidean
transpose `φ ↦ S (Re (Op(a) φ))` of a properly supported symbol of order `m` satisfies `Qr` wherever
`S` satisfies `Pr` or `a` is smoothing (`htr`). If `T` satisfies `Pr` at a nonzero covector `ξ` at
a point `x` of the chart source near whose image the inverses of `e` and `c` agree, or if `P` has
order `-∞`, then `D` satisfies `Qr` at `c x` in the direction of `ξ` read in the chart `c`. -/
private theorem exists_forall_apply_smulLeftCLM_eq_and_isMicrolocallyAt [SigmaCompactSpace M]
    {Pr Qr : (Ω : Opens (CoordinateSpace n)) → 𝓓'(Ω, ℂ) → CoordinateSpace n →
      CoordinateSpace n → Prop}
    (hPr : Distribution.IsInvariantMicrolocalRegularity Pr)
    (hQr : Distribution.IsInvariantMicrolocalRegularity Qr) (htr : TransposeTransfers m Pr Qr)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {c : OpenPartialHomeomorph M (CoordinateSpace n)}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {tE : Trivialization V (π V E)} [MemTrivializationAtlas tE] (hcE : c.source ⊆ tE.baseSet)
    (v : V) (χ : 𝓓(⟨c.target, c.open_target⟩, ℝ)) {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (hχe : tsupport χ ⊆ e.target) (heq : EqOn e.symm c.symm (tsupport χ))
    (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
    {ρ' : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hρ'c : IsCompact (tsupport ρ'))
    (hρ'e : tsupport ρ' ⊆ e.source) (hρ't : tsupport ρ' ⊆ t'.baseSet)
    (T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] 𝕜) :
    ∃ D : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ),
      (∀ φ : 𝓓(⟨c.target, c.open_target⟩, ℝ), (∀ y ∈ tsupport φ, χ y = 1) →
        algebraMap 𝕜 ℂ (T (smulLeftCLM ρ' (sectionPseudodifferentialCLM P hP (tE.chartTestCLM c
          (contMDiffOn_of_mem_maximalAtlas hc) hcE
          (TestFunction.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ v) φ))))) =
          D (TestFunction.monoCLM ℝ φ)) ∧
      ∀ x ∈ c.source, e.symm =ᶠ[𝓝 (c x)] c.symm →
        ∀ ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ, ξ ≠ 0 →
          IsMicrolocallyAt Pr T x ξ ∨ P ∈ sectionSmoothingPseudodifferentialOperators →
            Qr ⊤ D (c x) ((toDual ℝ (CoordinateSpace n)).symm
              (ξ ∘L mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) c.symm (c x))) := by
  -- A cutoff `ρ` on `M` for the frame of `E`, equal to `1` over the support of `χ`.
  obtain ⟨ρ, hρs, hρ1⟩ := c.exists_tsupport_subset_source_and_eq_one hc χ χ
  have hρ : tsupport ρ ⊆ tE.baseSet := hρs.trans hcE
  -- The cutoff `χ` read on the target of `e`.
  let Ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ) := ⟨χ, χ.contDiff, χ.hasCompactSupport, hχe⟩
  -- The chart `e` restricted to the base set of `t'`, and cutoffs equal to `1` over `ρ'`.
  set e' := e.restr t'.baseSet
  have he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M :=
    restr_mem_maximalAtlas _ he t'.open_baseSet
  have he's : e'.source = e.source ∩ t'.baseSet := e.restr_source' _ t'.open_baseSet
  have he't : e'.source ⊆ t'.baseSet := he's ▸ inter_subset_right
  have hρ'e' : tsupport ρ' ⊆ e'.source := he's ▸ subset_inter hρ'e hρ't
  obtain ⟨Φ, hΦ1⟩ := OpenPartialHomeomorph.exists_testFunction_forall_mem_eq_one hρ'c hρ'e
  obtain ⟨θ, hθ1⟩ := OpenPartialHomeomorph.exists_testFunction_forall_mem_eq_one hρ'c hρ'e'
  have hθs : tsupport θ ∩ (⊤ : Opens (CoordinateSpace n)) ⊆ e'.target :=
    inter_subset_left.trans θ.tsupport_subset
  -- The entries of `P` along `v` and the complex-linear extensions of a real basis of `W`.
  let b := Module.finBasis ℝ W
  obtain ⟨a, ha, has⟩ := exists_symbol_sectionEntry_coord hP tE hρ v he Φ Ψ t' hρ't b
  choose R hR using fun j ↦ exists_hasNearDiagonalKernel_of_eq_complexChartCompression he (ha j)
  -- The components of `T` in `e'` and `t'`, cut off by `θ` and extended by zero to `ℝⁿ`.
  let S (j : Fin (Module.finrank ℝ W)) := Distribution.cutoffCLM θ.contDiff hθs
    (t'.chartComponent e' (contMDiffOn_of_mem_maximalAtlas he') he't T (b j))
  choose D hD hDm using fun j ↦ htr (a j).toSymbol (hR j) (S j)
  refine ⟨∑ j, D j, fun φ hφ ↦ ?_, fun x hx hsymm ξ hξ h ↦ ?_⟩
  · set w := TestFunction.postcompCLM (𝕜 := ℝ) ofRealCLM
      (TestFunction.monoCLM ℝ φ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℝ))
    -- The extension of `φ v` is the pullback of `φ` through `e` times `ρ tE⁻¹ v`.
    have hs := tE.chartTestSection_postcompCLM_toSpanSingleton hc hcE χ hφ
      (u := w.hasCompactSupport.toSchwartzMap w.contDiff) (fun z _ ↦ by simp [w]) v ρ hρ
      fun y hy ↦ hρ1 y (Or.inl hy)
    rw [← val_symm_chartTestCLM, c.complexCutoffPullback_congr hc he (ψ' := Ψ) rfl heq.symm] at hs
    rw [smulLeftCLM_eq_sum_chartTestCLM hP hρ v he hρ't he' he't (he's ▸ inter_subset_left)
      (fun p _ ↦ by simp [e']) hρ'e' hΦ1 θ.contDiff hθs hθ1 b hR ha hs, map_sum, map_sum,
      _root_.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hD j]
    simp [S, chartComponent_apply, w]
  · have hη := (OpenPartialHomeomorph.toDual_symm_comp_mfderiv_symm_eq_zero_iff c
      (contMDiffOn_of_mem_maximalAtlas hc) (contMDiffOn_symm_of_mem_maximalAtlas hc) hx).not.2 hξ
    -- For `P` of order `-∞`, each piece is the transpose of a smoothing operator.
    refine hQr.sum trivial fun j _ ↦ hDm j _ _ hη (h.imp (fun h ↦ ?_) fun hPs ↦ has hPs j)
    -- Each cut-off component satisfies `Pr` at `ξ` read in the chart `c`.
    have hsymm' : e'.symm =ᶠ[𝓝 (c x)] c.symm := by simpa [e'] using hsymm
    exact h.cutoffCLM_chartComponent hPr (contMDiffOn_of_mem_maximalAtlas he')
      (contMDiffOn_symm_of_mem_maximalAtlas he') he't θ.contDiff hθs (b j) hx hsymm'

/-- **The transpose in a chart as a sum of pieces.** Let `c` be a chart over which `E` is
trivialized by `tE`, `χ` a cutoff on its target equal to `1` on an open set `B`, and `g k` finitely
many smooth functions adding up to `1` on a set `K'` containing the supports of the values of `P` on
the sections supported in `c⁻¹(supp χ)`. If each piece `φ ↦ T (g k · P (φ • v))`, the extension
being through `c` and `tE`, is given on the test functions on which `χ` is `1` by a distribution
`D k` on `ℝⁿ`, then over `B` the component of `T ∘ P` along `v` in `c` and `tE` is the sum of the
`D k`. -/
private theorem restrictCLM_chartComponent_sectionPseudodifferentialDualCLM_eq_sum
    [SigmaCompactSpace M] (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {c : OpenPartialHomeomorph M (CoordinateSpace n)}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {tE : Trivialization V (π V E)} [MemTrivializationAtlas tE] (hcE : c.source ⊆ tE.baseSet)
    (v : V) {χ : 𝓓(⟨c.target, c.open_target⟩, ℝ)} {B : Opens (CoordinateSpace n)}
    (hBt : B ≤ ⟨c.target, c.open_target⟩) (hB1 : ∀ y ∈ B, χ y = 1) {K' : Set M}
    (hK' : ∀ s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, s.tsupport ⊆ c.symm '' tsupport χ →
      (P s).tsupport ⊆ K')
    {κ : Type*} [Fintype κ] {g : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
    (hg : ∀ p ∈ K', ∑ k, g k p = 1) {T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] 𝕜}
    {D : κ → 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)}
    (hD : ∀ k (φ : 𝓓(⟨c.target, c.open_target⟩, ℝ)), (∀ y ∈ tsupport φ, χ y = 1) →
      algebraMap 𝕜 ℂ (T (smulLeftCLM (g k) (sectionPseudodifferentialCLM P hP (tE.chartTestCLM c
        (contMDiffOn_of_mem_maximalAtlas hc) hcE
        (TestFunction.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ v) φ))))) =
        D k (TestFunction.monoCLM ℝ φ)) :
    (Distribution.restrictCLM (tE.chartComponent c (contMDiffOn_of_mem_maximalAtlas hc) hcE
      (sectionPseudodifferentialDualCLM P hP T) v) : 𝓓'(B, ℂ)) =
      Distribution.restrictCLM (∑ k, D k) := by
  ext φ'
  rw [Distribution.restrictCLM_apply, Distribution.restrictCLM_apply, chartComponent_apply,
    sectionPseudodifferentialDualCLM_apply]
  set φ : 𝓓(⟨c.target, c.open_target⟩, ℝ) := TestFunction.monoCLM ℝ φ'
  have hφχ (y) (hy : y ∈ tsupport φ) : χ y = 1 :=
    hB1 y (φ'.tsupport_subset (by simpa [φ, hBt] using hy))
  set Φ₀ := sectionPseudodifferentialCLM P hP (tE.chartTestCLM c
    (contMDiffOn_of_mem_maximalAtlas hc) hcE
    (TestFunction.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ v) φ))
  -- `Φ₀` is supported in `K'`, where the pieces add up to `1`.
  have hΦ₀ : closure {p | Φ₀ p ≠ 0} ⊆ K' := by
    have hs : ((ofCompactlySupported _ V E).symm (tE.chartTestCLM c
        (contMDiffOn_of_mem_maximalAtlas hc) hcE (TestFunction.postcompCLM
          (ContinuousLinearMap.toSpanSingleton ℝ v) φ))).val.tsupport ⊆ c.symm '' tsupport χ := by
      rw [val_symm_chartTestCLM, tsupport_chartTestSection]
      refine image_mono ((TestFunction.tsupport_postcompCLM_subset _ φ).trans fun y hy ↦ ?_)
      exact subset_tsupport _ (by rw [mem_support, hφχ y hy]; exact one_ne_zero)
    have hΦ₀p (p : M) : Φ₀ p = P ((ofCompactlySupported _ V E).symm (tE.chartTestCLM c
        (contMDiffOn_of_mem_maximalAtlas hc) hcE (TestFunction.postcompCLM
          (ContinuousLinearMap.toSpanSingleton ℝ v) φ))).val p :=
      sectionPseudodifferentialCLM_apply hP _ p
    simp_rw [hΦ₀p, ← ContMDiffSection.tsupport_def]
    exact hK' _ hs
  rw [← sum_smulLeftCLM_eq_self Finset.univ (s := Φ₀) (χ := g) fun p hp ↦ hg p (hΦ₀ hp), map_sum,
    map_sum, _root_.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hD k φ hφχ]
  congr 1
  ext z
  simp [φ, hBt]

/-- **The transpose of `P` transfers microlocal regularity.** Let `Pr` and `Qr` be invariant
notions of microlocal regularity such that the Euclidean transpose `φ ↦ S (Re (Op(a) φ))` of a
properly supported symbol of order `m` satisfies `Qr` wherever `S` satisfies `Pr` or `a` is
smoothing. If a functional `T` on the bundle tests of `F` satisfies `Pr` at a nonzero covector `ξ`,
or if `P` has order `-∞`, then the transpose `T ∘ P` by a classical pseudodifferential operator
`P : Γ(E) → Γ(F)` of order `m` satisfies `Qr` there. -/
private theorem IsMicrolocallyAt.sectionPseudodifferentialDualCLM [SigmaCompactSpace M]
    {Pr Qr : (Ω : Opens (CoordinateSpace n)) → 𝓓'(Ω, ℂ) → CoordinateSpace n →
      CoordinateSpace n → Prop}
    (hPr : Distribution.IsInvariantMicrolocalRegularity Pr)
    (hQr : Distribution.IsInvariantMicrolocalRegularity Qr) (htr : TransposeTransfers m Pr Qr)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] 𝕜} {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0)
    (h : IsMicrolocallyAt Pr T x ξ ∨ P ∈ sectionSmoothingPseudodifferentialOperators) :
    IsMicrolocallyAt Qr (sectionPseudodifferentialDualCLM P hP T) x ξ := by
  classical
  -- The model space is nontrivial, since it carries the nonzero covector `ξ`.
  have : Nontrivial (CoordinateSpace n) := nontrivial_of_covector_ne_zero hξ
  -- A chart `c` at `x` over which `E` is trivial, and a cutoff `χ` equal to `1` near `c x`.
  obtain ⟨c, hc, hxc, hcE, -⟩ :=
    exists_mem_maximalAtlas_source_subset_baseSet 𝓘(ℝ, CoordinateSpace n) ∞ V E W F x
  refine (isMicrolocallyAt_iff hQr _ (contMDiffOn_of_mem_maximalAtlas hc)
    (contMDiffOn_symm_of_mem_maximalAtlas hc) hcE hxc ξ).2 fun v ↦ ?_
  obtain ⟨χ, B, hBt, hyB, hB1⟩ := TestFunction.exists_opens_le_forall_eq_one (n := ⊤)
    (Ω := ⟨c.target, c.open_target⟩) (c.map_source hxc)
  -- `P` sends the chart tests supported in the support of `χ` to sections supported in `K'`.
  have hK : IsCompact (c.symm '' tsupport χ) := χ.hasCompactSupport.isCompact.image_of_continuousOn
    (c.continuousOn_symm.mono χ.tsupport_subset)
  obtain ⟨K', hK'c, hK', -⟩ := isSectionProperlySupported_iff.1
    (mem_sectionClassicalPseudodifferentialOperators_iff.1 hP).1 _ hK
  -- Charts `e i` agreeing with `c` over the support of `χ`, with a partition of unity `ρ i` on
  -- `K'`, and a partition of unity `τ k` on `K'` subordinate to trivializations of `F`.
  obtain ⟨ι, _, ρ, e, hρ1, he⟩ := hK'c.exists_smoothPartition_mem_maximalAtlas_eqOn_symm hc
    χ.hasCompactSupport.isCompact χ.tsupport_subset
  choose he hρc hρe hχe heq using he
  obtain ⟨N, τ, p, hτ, hτ1⟩ := hK'c.exists_finite_smooth_sum_eq_one_subordinate
    𝓘(ℝ, CoordinateSpace n) (U := fun p ↦ (trivializationAt W F p).baseSet)
    (fun p ↦ (trivializationAt W F p).open_baseSet)
    fun q _ ↦ mem_iUnion.2 ⟨q, FiberBundle.mem_baseSet_trivializationAt' q⟩
  -- The pieces `T (ρ i τ k · P (φ • v))`.
  choose D hD hDm using fun q : ι × Fin N ↦
    exists_forall_apply_smulLeftCLM_eq_and_isMicrolocallyAt hPr hQr htr hP hc hcE v χ
      (he q.1) (hχe q.1) (heq q.1) (trivializationAt W F (p q.2)) (ρ' := ρ q.1 * τ q.2)
      ((hρc q.1).of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_left)
      (tsupport_mul_subset_left.trans (hρe q.1)) (tsupport_mul_subset_right.trans (hτ q.2)) T
  -- Near `c x`, the component of `T ∘ P` along `v` is the sum of the pieces.
  have hsum := restrictCLM_chartComponent_sectionPseudodifferentialDualCLM_eq_sum hP hc hcE v hBt
    hB1 hK' (g := fun q : ι × Fin N ↦ ρ q.1 * τ q.2) (fun p hp ↦ by
      simp only [ContMDiffMap.coe_mul, Pi.mul_apply, Fintype.sum_prod_type, ← Finset.mul_sum,
        hρ1 p hp, hτ1 p hp, mul_one]) (T := T) hD
  refine (hQr.restrictCLM_iff hBt hyB _).1 ?_
  rw [hsum]
  refine (hQr.restrictCLM_iff le_top hyB _).2 ?_
  have hsymm (i : ι) : (e i).symm =ᶠ[𝓝 (c x)] c.symm :=
    Filter.eventually_of_mem (B.isOpen.mem_nhds hyB) fun y hy ↦ heq i (subset_tsupport _ (by
      rw [mem_support, hB1 y hy]
      exact one_ne_zero))
  exact hQr.sum trivial fun q _ ↦ hDm q x hxc (hsymm q.1) ξ hξ h

/-- The transpose `T ∘ P` by a classical pseudodifferential operator `P : Γ(E) → Γ(F)` is
microlocally smooth at a nonzero covector `ξ` if `T` is, or if `P` has order `-∞`. -/
private theorem isMicrolocallySmoothAt_sectionPseudodifferentialDualCLM_of_or [SigmaCompactSpace M]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] 𝕜} {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0)
    (h : IsMicrolocallySmoothAt T x ξ ∨ P ∈ sectionSmoothingPseudodifferentialOperators) :
    IsMicrolocallySmoothAt (sectionPseudodifferentialDualCLM P hP T) x ξ :=
  isMicrolocallySmoothAt_def.2 <| IsMicrolocallyAt.sectionPseudodifferentialDualCLM
    Distribution.isInvariantMicrolocalRegularity_isMicrolocallySmoothAt
    Distribution.isInvariantMicrolocalRegularity_isMicrolocallySmoothAt (fun _ ha S ↦
      let ⟨D, hD, hDm⟩ :=
        Symbol.exists_forall_apply_eq_re_quantizeTestFunctionCLM_and_isMicrolocallySmoothAt ha S
      -- For a smoothing symbol, the transpose has empty wave front set.
      ⟨D, hD, fun y η hη h ↦ h.elim (hDm y η hη) fun has ↦
        Distribution.isMicrolocallySmoothAt_of_notMem_waveFrontSet trivial hη
          ((Symbol.waveFrontSet_eq_empty_of_forall_apply_eq_re_quantizeTestFunctionCLM ha has
            hD).symm ▸ notMem_empty _)⟩)
    hP hξ (h.imp isMicrolocallySmoothAt_def.1 id)

/-- **Pseudodifferential operators do not enlarge wave front sets** (Hörmander III, §18.1). If a
functional `T` on the bundle tests of `F` is microlocally smooth at a nonzero covector `ξ`, then so
is its transpose `T ∘ P` by a classical pseudodifferential operator `P : Γ(E) → Γ(F)`. -/
theorem IsMicrolocallySmoothAt.sectionPseudodifferentialDualCLM [SigmaCompactSpace M]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] 𝕜} {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0)
    (h : IsMicrolocallySmoothAt T x ξ) :
    IsMicrolocallySmoothAt (sectionPseudodifferentialDualCLM P hP T) x ξ :=
  isMicrolocallySmoothAt_sectionPseudodifferentialDualCLM_of_or hP hξ (.inl h)

/-- **Pseudodifferential operators do not enlarge wave front sets** (Hörmander III, §18.1). The
wave front set of the transpose `T ∘ P` of a functional `T` on the bundle tests of `F` by a
classical pseudodifferential operator `P : Γ(E) → Γ(F)` lies in the wave front set of `T`. -/
theorem waveFrontSet_sectionPseudodifferentialDualCLM_subset [SigmaCompactSpace M]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] 𝕜) :
    waveFrontSet 𝓘(ℝ, CoordinateSpace n) (sectionPseudodifferentialDualCLM P hP T) ⊆
      waveFrontSet 𝓘(ℝ, CoordinateSpace n) T :=
  fun _ hp ↦ mem_waveFrontSet_iff.2 ⟨(mem_waveFrontSet_iff.1 hp).1, fun h ↦
    (mem_waveFrontSet_iff.1 hp).2
      (h.sectionPseudodifferentialDualCLM hP (mem_waveFrontSet_iff.1 hp).1)⟩

/-- **Pseudolocality on bundles.** The singular support of the transpose `T ∘ P` of a functional
`T` on the bundle tests of `F` by a classical pseudodifferential operator `P : Γ(E) → Γ(F)` lies in
the singular support of `T`. -/
theorem singularSupport_sectionPseudodifferentialDualCLM_subset [SigmaCompactSpace M]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] 𝕜) :
    singularSupport 𝓘(ℝ, CoordinateSpace n) (sectionPseudodifferentialDualCLM P hP T) ⊆
      singularSupport 𝓘(ℝ, CoordinateSpace n) T := by
  rw [← proj_image_waveFrontSet, ← proj_image_waveFrontSet]
  exact image_mono (waveFrontSet_sectionPseudodifferentialDualCLM_subset hP T)

/-- **The transpose of an operator of order `-∞` is smooth.** If `P : Γ(E) → Γ(F)` has order
`-∞`, then for every functional `T` on the bundle tests of `F`, for instance a distributional
section, the transpose `T ∘ P` has empty wave front set. -/
theorem waveFrontSet_sectionPseudodifferentialDualCLM_eq_empty [SigmaCompactSpace M]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPs : P ∈ sectionSmoothingPseudodifferentialOperators)
    (T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] 𝕜) :
    waveFrontSet 𝓘(ℝ, CoordinateSpace n) (sectionPseudodifferentialDualCLM P hP T) = ∅ :=
  eq_empty_iff_forall_notMem.2 fun _ hp ↦ (mem_waveFrontSet_iff.1 hp).2
    (isMicrolocallySmoothAt_sectionPseudodifferentialDualCLM_of_or hP
      (mem_waveFrontSet_iff.1 hp).1 (.inr hPs))

/-- **The transpose of an operator of order `-∞` is smooth.** If `P : Γ(E) → Γ(F)` has order
`-∞`, then for every functional `T` on the bundle tests of `F` the transpose `T ∘ P` has empty
singular support. -/
theorem singularSupport_sectionPseudodifferentialDualCLM_eq_empty [SigmaCompactSpace M]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPs : P ∈ sectionSmoothingPseudodifferentialOperators)
    (T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] 𝕜) :
    singularSupport 𝓘(ℝ, CoordinateSpace n) (sectionPseudodifferentialDualCLM P hP T) = ∅ :=
  singularSupport_eq_empty_iff_waveFrontSet_eq_empty.2
    (waveFrontSet_sectionPseudodifferentialDualCLM_eq_empty hP hPs T)

/-- **Microlocal regularity from a right parametrix.** Let `P : Γ(E) → Γ(F)` be a classical
pseudodifferential operator with a right parametrix modulo order `-∞`: a classical
pseudodifferential operator `Q : Γ(F) → Γ(E)` such that `P ∘ Q - 1` has order `-∞`. If the
transpose `T ∘ P` of a functional `T` on the bundle tests of `F` is microlocally smooth at a nonzero
covector `ξ`, then so is `T`. Indeed `T = (T ∘ P) ∘ Q - T ∘ (P ∘ Q - 1)`, where `Q` does not
enlarge wave front sets and the transpose by an operator of order `-∞` is smooth. -/
theorem IsMicrolocallySmoothAt.of_sectionPseudodifferentialDualCLM [SigmaCompactSpace M]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) {m' : ℝ}
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m')
    (hPQ : P ∘ₗ Q - LinearMap.id ∈ sectionSmoothingPseudodifferentialOperators)
    {T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] 𝕜} {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0)
    (h : IsMicrolocallySmoothAt (BundleTest.sectionPseudodifferentialDualCLM P hP T) x ξ) :
    IsMicrolocallySmoothAt T x ξ := by
  have hR : P ∘ₗ Q - LinearMap.id ∈ sectionClassicalPseudodifferentialOperators 0 :=
    sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators _ hPQ
  -- `T = (T ∘ P) ∘ Q - T ∘ (P ∘ Q - 1)`.
  rw [eq_sectionPseudodifferentialDualCLM_comp_sub hP hQ hR T, sub_eq_add_neg,
    ← neg_one_smul 𝕜 (BundleTest.sectionPseudodifferentialDualCLM _ hR T)]
  exact (h.sectionPseudodifferentialDualCLM hQ hξ).add
    ((isMicrolocallySmoothAt_sectionPseudodifferentialDualCLM_of_or hR hξ (.inr hPQ)).smul _)

/-! ### The order shift of the `H^s` wave front set -/

/-- **Microlocal Sobolev mapping of pseudodifferential operators between bundles** (Hörmander III,
§18.1). If a functional `T` on the bundle tests of `F` is microlocally `H^s` at a nonzero covector
`ξ`, then its transpose `T ∘ P` by a classical pseudodifferential operator `P : Γ(E) → Γ(F)` of
order `m` is microlocally `H^{s - m}` there. -/
theorem IsMicrolocallySobolevAt.sectionPseudodifferentialDualCLM [SigmaCompactSpace M]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) {s : ℝ}
    {T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] 𝕜} {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0)
    (h : IsMicrolocallySobolevAt s T x ξ) :
    IsMicrolocallySobolevAt (s - m) (sectionPseudodifferentialDualCLM P hP T) x ξ :=
  isMicrolocallySobolevAt_def.2 <| IsMicrolocallyAt.sectionPseudodifferentialDualCLM
    (Distribution.isInvariantMicrolocalRegularity_isMicrolocallySobolevAt s)
    (Distribution.isInvariantMicrolocalRegularity_isMicrolocallySobolevAt (s - m)) (fun _ ha S ↦
      let ⟨D, hD, hDs⟩ :=
        Symbol.exists_forall_apply_eq_re_quantizeTestFunctionCLM_and_isMicrolocallySobolevAt ha S
      -- For a smoothing symbol, the transpose is smooth, hence `H^{s - m}`.
      ⟨D, hD, fun y η hη h ↦ h.elim (hDs s y η) fun has ↦
        (Distribution.isMicrolocallySmoothAt_of_notMem_waveFrontSet trivial hη
          ((Symbol.waveFrontSet_eq_empty_of_forall_apply_eq_re_quantizeTestFunctionCLM ha has
            hD).symm ▸ notMem_empty _)).isMicrolocallySobolevAt _⟩)
    hP hξ (.inl (isMicrolocallySobolevAt_def.1 h))

/-- **The order shift of the `H^s` wave front set on bundles** (Hörmander III, §18.1). The
`H^{s - m}` wave front set of the transpose `T ∘ P` of a functional `T` on the bundle tests of `F`
by a classical pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m` lies in the `H^s` wave
front set of `T`: `WF_{s - m}(T ∘ P) ⊆ WF_s(T)`. -/
theorem sobolevWaveFrontSet_sectionPseudodifferentialDualCLM_subset [SigmaCompactSpace M]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (s : ℝ)
    (T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] 𝕜) :
    sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) (s - m)
        (sectionPseudodifferentialDualCLM P hP T) ⊆
      sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) s T :=
  fun _ hp ↦ mem_sobolevWaveFrontSet_iff.2 ⟨(mem_sobolevWaveFrontSet_iff.1 hp).1, fun h ↦
    (mem_sobolevWaveFrontSet_iff.1 hp).2
      (h.sectionPseudodifferentialDualCLM hP (mem_sobolevWaveFrontSet_iff.1 hp).1)⟩

/-- **The order shift of the `H^s` singular support on bundles.** The transpose `T ∘ P` of a
functional `T` on the bundle tests of `F` by a classical pseudodifferential operator
`P : Γ(E) → Γ(F)` of order `m` is `H^{s - m}` near every point near which `T` is `H^s`:
`singsupp_{s - m}(T ∘ P) ⊆ singsupp_s(T)`. -/
theorem sobolevSingularSupport_sectionPseudodifferentialDualCLM_subset [SigmaCompactSpace M]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (s : ℝ)
    (T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] 𝕜) :
    sobolevSingularSupport 𝓘(ℝ, CoordinateSpace n) (s - m)
        (sectionPseudodifferentialDualCLM P hP T) ⊆
      sobolevSingularSupport 𝓘(ℝ, CoordinateSpace n) s T := by
  rw [← proj_image_sobolevWaveFrontSet, ← proj_image_sobolevWaveFrontSet]
  exact image_mono (sobolevWaveFrontSet_sectionPseudodifferentialDualCLM_subset hP s T)

/-! ### The order shift of local regularity -/

/-- **The transpose of `P` transfers local regularity.** Let `Pr` and `Qr` be notions of local
regularity which are invariant when read as microlocal notions ignoring the covector, such that
`Qr` holds near every point outside the singular support, and the Euclidean transpose
`φ ↦ S (Re (Op(a) φ))` of a properly supported symbol of order `m` satisfies `Qr` wherever `S`
satisfies `Pr`. If a functional `T` on the bundle tests of `F` satisfies `Pr` near `x`, then the
transpose `T ∘ P` by a classical pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m`
satisfies `Qr` near `x`. -/
private theorem IsLocallyAt.sectionPseudodifferentialDualCLM [SigmaCompactSpace M]
    {Pr Qr : (Ω : Opens (CoordinateSpace n)) → 𝓓'(Ω, ℂ) → CoordinateSpace n → Prop}
    (hPr : Distribution.IsInvariantMicrolocalRegularity fun Ω S y (_ : CoordinateSpace n) ↦
      Pr Ω S y)
    (hQr : Distribution.IsInvariantMicrolocalRegularity fun Ω S y (_ : CoordinateSpace n) ↦
      Qr Ω S y)
    (hQs : ∀ {Ω : Opens (CoordinateSpace n)} {S : 𝓓'(Ω, ℂ)} {y : CoordinateSpace n}, y ∈ Ω →
      y ∉ S.singularSupport → Qr Ω S y)
    (htr : ∀ {R : ℝ} (a : Symbol n ℂ ℂ m) (ha : a.HasNearDiagonalKernel R)
      (S : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)), ∃ D : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ),
        (∀ φ, D φ = S (TestFunction.postcompCLM (𝕜 := ℝ) Complex.reCLM
          (Symbol.quantizeTestFunctionCLM ha
            (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ)))) ∧
        ∀ y, Pr ⊤ S y → Qr ⊤ D y)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] ℝ} {x : M} (h : IsLocallyAt Pr T x) :
    IsLocallyAt Qr (sectionPseudodifferentialDualCLM P hP T) x := by
  rcases subsingleton_or_nontrivial (CoordinateSpace n) with hn | hn
  · -- In dimension `0` every distribution on the model space is smooth.
    obtain ⟨c, hc, hxc, hcE, -⟩ :=
      exists_mem_maximalAtlas_source_subset_baseSet 𝓘(ℝ, CoordinateSpace n) ∞ V E W F x
    refine IsLocallyAt.intro _ (contMDiffOn_of_mem_maximalAtlas hc)
      (contMDiffOn_symm_of_mem_maximalAtlas hc) hcE hxc fun v ↦ hQs (c.map_source hxc) ?_
    exact (Distribution.notMem_singularSupport_iff_forall_isMicrolocallySmoothAt
      (c.map_source hxc)).2 fun ξ hξ ↦ (hξ (Subsingleton.elim ξ 0)).elim
  -- In positive dimension, local regularity is read as a microlocal notion at a nonzero covector
  -- `ξ`, on which it does not depend.
  obtain ⟨u, hu⟩ := exists_ne (0 : CoordinateSpace n)
  have hξ : (innerSL ℝ u : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) ≠ 0 :=
    fun h ↦ hu (by simpa using congrArg (· u) h)
  refine isMicrolocallyAt_iff_isLocallyAt.1 (IsMicrolocallyAt.sectionPseudodifferentialDualCLM hPr
    hQr (fun a ha S ↦ ?_) hP hξ (.inl (isMicrolocallyAt_iff_isLocallyAt.2 h)))
  -- For a smoothing symbol, the Euclidean transpose is smooth.
  obtain ⟨D, hD, hDs⟩ := htr a ha S
  refine ⟨D, hD, fun y _ _ h ↦ h.elim (hDs y) fun has ↦ hQs trivial ?_⟩
  rw [Distribution.singularSupport_eq_empty_iff_waveFrontSet_eq_empty.2
    (Symbol.waveFrontSet_eq_empty_of_forall_apply_eq_re_quantizeTestFunctionCLM ha has hD)]
  exact notMem_empty _

/-- **Local Besov mapping of pseudodifferential operators between bundles.** If a functional `T`
on the bundle tests of `F` is `B^s_{p,q}` near a point `x`, then its transpose `T ∘ P` by a
classical pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m` is `B^{s - m}_{p,q}` near
`x`, for all `1 ≤ p, q ≤ ∞`. For `p = q = ∞` this is the order shift on the local Hölder–Zygmund
spaces: `T ∈ 𝒞^s` near `x` implies `T ∘ P ∈ 𝒞^{s - m}` near `x`. -/
theorem IsLocallyMemBesovAt.sectionPseudodifferentialDualCLM [SigmaCompactSpace M]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {φ : ContDiffBump (0 : CoordinateSpace n)} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] ℝ} {x : M}
    (h : IsLocallyMemBesovAt φ s p q T x) :
    IsLocallyMemBesovAt φ (s - m) p q (sectionPseudodifferentialDualCLM P hP T) x :=
  isLocallyMemBesovAt_def.2 <| IsLocallyAt.sectionPseudodifferentialDualCLM
    (Distribution.isInvariantMicrolocalRegularity_isLocallyMemBesovAt φ p q s)
    (Distribution.isInvariantMicrolocalRegularity_isLocallyMemBesovAt φ p q (s - m))
    Distribution.isLocallyMemBesovAt_of_notMem_singularSupport (fun _ ha S ↦
      let ⟨D, hD, hDs⟩ :=
        Symbol.exists_forall_apply_eq_re_quantizeTestFunctionCLM_and_isLocallyMemBesovAt ha S
      ⟨D, hD, hDs φ s p q⟩)
    hP (isLocallyMemBesovAt_def.1 h)

/-- **Local little Besov mapping of pseudodifferential operators between bundles.** If a functional
`T` on the bundle tests of `F` is `b^s_{p,∞}` near a point `x`, then its transpose `T ∘ P` by a
classical pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m` is `b^{s - m}_{p,∞}` near
`x`, for all `1 ≤ p ≤ ∞`. For `p = ∞` this is the order shift on the local little Hölder–Zygmund
spaces: `T ∈ c^s` near `x` implies `T ∘ P ∈ c^{s - m}` near `x`. -/
theorem IsLocallyMemLittleBesovAt.sectionPseudodifferentialDualCLM [SigmaCompactSpace M]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {φ : ContDiffBump (0 : CoordinateSpace n)} {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] ℝ} {x : M}
    (h : IsLocallyMemLittleBesovAt φ s p T x) :
    IsLocallyMemLittleBesovAt φ (s - m) p (sectionPseudodifferentialDualCLM P hP T) x :=
  isLocallyMemLittleBesovAt_def.2 <| IsLocallyAt.sectionPseudodifferentialDualCLM
    (Distribution.isInvariantMicrolocalRegularity_isLocallyMemLittleBesovAt φ p s)
    (Distribution.isInvariantMicrolocalRegularity_isLocallyMemLittleBesovAt φ p (s - m))
    Distribution.isLocallyMemLittleBesovAt_of_notMem_singularSupport (fun _ ha S ↦
      let ⟨D, hD, hDs⟩ :=
        Symbol.exists_forall_apply_eq_re_quantizeTestFunctionCLM_and_isLocallyMemLittleBesovAt ha S
      ⟨D, hD, hDs φ s p⟩)
    hP (isLocallyMemLittleBesovAt_def.1 h)

/-! ### The order shift of local `H^{s,p}` regularity -/

/-- **Local `H^{s,p}` mapping of pseudodifferential operators between bundles.** Let
`1 < p < ∞`. If a functional `T` on the bundle tests of `F` is `H^{s,p}` near a point `x`, then its
transpose `T ∘ P` by a classical pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m` is
`H^{s - m,p}` near `x`. -/
theorem IsLocallyMemSobolevAt.sectionPseudodifferentialDualCLM [SigmaCompactSpace M]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    {T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] ℝ} {x : M}
    (h : IsLocallyMemSobolevAt s p T x) :
    IsLocallyMemSobolevAt (s - m) p (sectionPseudodifferentialDualCLM P hP T) x :=
  isLocallyMemSobolevAt_def.2 <| IsLocallyAt.sectionPseudodifferentialDualCLM
    (Distribution.isInvariantMicrolocalRegularity_isLocallyMemSobolevAt s hp hp_top)
    (Distribution.isInvariantMicrolocalRegularity_isLocallyMemSobolevAt (s - m) hp hp_top)
    Distribution.isLocallyMemSobolevAt_of_notMem_singularSupport (fun _ ha S ↦
      let ⟨D, hD, hDs⟩ :=
        Symbol.exists_forall_apply_eq_re_quantizeTestFunctionCLM_and_isLocallyMemSobolevAt ha S
      ⟨D, hD, hDs s p hp hp_top⟩)
    hP (isLocallyMemSobolevAt_def.1 h)

end BundleTest

end TauCeti
