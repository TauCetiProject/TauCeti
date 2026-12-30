/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.WaveFrontSet.ChangeOfVariables
public import TauCeti.Analysis.Distribution.WaveFrontSet.SingularSupport
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Section.ChartComponent
public import TauCeti.Geometry.Manifold.VectorBundle.Section.MicrolocalRegularity
public import TauCeti.Geometry.Manifold.VectorBundle.Section.SmulLeft
public import TauCeti.Topology.VectorBundle.ZeroSection
import TauCeti.Analysis.Distribution.WaveFrontSet.Localization
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import TauCeti.Geometry.Manifold.VectorBundle.Section.ChartLocalization
import TauCeti.Topology.VectorBundle.Trivialization

/-!
# The wave front set of a functional on bundle tests

Let `V → M` be a smooth real vector bundle over a smooth manifold modelled on a
finite-dimensional real inner product space `E`, and let `T` be a continuous real-linear functional
on the bundle tests `TauCeti.BundleTest I F V`, with real or complex values, for instance a
distributional section of a bundle (`TauCeti.BundleDistribution`). In a smooth chart `c` with smooth
inverse and a bundle frame `t` over its source, `T` has a local representative on the chart target
(`Bundle.Trivialization.chartDistributionCLM`). Its **component along** `v : F`
(`Bundle.Trivialization.chartComponent`, in
`TauCeti.Geometry.Manifold.VectorBundle.Section.ChartComponent`) is the complex distribution
`φ ↦ T (φ • v)` on the chart target, the test function `φ • v` being extended to a bundle test
through the chart and the frame. As for vector-valued distributions
(`Distribution.vectorWaveFrontSet`), `T` is microlocally smooth in the chart at `(y, η)` when all
these components are.

Microlocal smoothness is an invariant notion of microlocal regularity
(`Distribution.isInvariantMicrolocalRegularity_isMicrolocallySmoothAt`), so this notion does not
depend on the chart or the frame: for two charts `c`, `c'` with frames `t`, `t'`, and a point
`y = c' x` with `x` in both chart sources,

`S'_v` is microlocally smooth at `(y, Dκ(y)ᵀ η)` for all `v` if and only if
`S_v` is microlocally smooth at `(κ y, η)` for all `v`,

where `S_v` and `S'_v` are the components in `(t, c)` and in `(t', c')`, and `κ = c ∘ c'⁻¹` is the
chart transition (`Bundle.Trivialization.forall_chartComponent_microlocal_iff`).

So covectors transform by the transpose of the derivative of the transition, and on a manifold
without boundary microlocal smoothness of `T` at a covector `ξ ∈ T*ₓM` is well defined: it is
microlocal smoothness of the components in any chart `c` at `x`, at `c x` in the direction of the
covector `ξ ∘ D(c⁻¹)(c x)` read in the chart (`TauCeti.BundleTest.IsMicrolocallySmoothAt`,
`TauCeti.BundleTest.isMicrolocallySmoothAt_iff`). The **wave front set** of `T`
(`TauCeti.BundleTest.waveFrontSet`) is the set of nonzero covectors of the cotangent bundle
`TauCeti.CotangentBundle I M` at which `T` is not microlocally smooth.

Multiplying `T` by a smooth function `f` multiplies its local representatives by `f` read in the
chart, so the Euclidean behaviour of the wave front set under smooth multiplication carries over:
on a manifold without boundary `WF(f T)` lies in `WF(T)` over the support of `f`, and in general
it agrees with `WF(T)` where `f ≠ 0`.

## The argument

Microlocal smoothness of `T` is `TauCeti.BundleTest.IsMicrolocallyAt` for
`Distribution.IsMicrolocallySmoothAt`, and its wave front set is the singular set
`TauCeti.BundleTest.microlocalSingularSet` for it. Their chart and frame independence, conicity,
linearity, openness and behaviour under smooth multiplication are the general facts about invariant
notions of microlocal regularity on bundles (`TauCeti.BundleTest.isMicrolocallyAt_iff`,
`TauCeti.BundleTest.isOpen_diff_microlocalSingularSet`,
`TauCeti.BundleTest.microlocalSingularSet_smulLeftDualCLM_subset`).

## Main declarations

* `TauCeti.BundleTest.IsMicrolocallySmoothAt`: microlocal smoothness of `T` at a covector of `M`,
  with its defining property `TauCeti.BundleTest.isMicrolocallySmoothAt_def`, and
  `TauCeti.BundleTest.isMicrolocallySmoothAt_iff`, its characterization in every chart and frame.
* `TauCeti.BundleTest.IsMicrolocallyAt.cutoffCLM_chartComponent`: a component of `T` in a chart
  whose inverse agrees with that of `c` near `c x`, cut off and extended by zero, satisfies an
  invariant notion of microlocal regularity at `c x` in the direction of every covector at `x`
  where `T` does.
* `TauCeti.BundleTest.waveFrontSet`: the wave front set of `T`, a subset of the cotangent bundle,
  with its defining property `TauCeti.BundleTest.waveFrontSet_eq_microlocalSingularSet`, empty
  for `T = 0` on a manifold without boundary (`TauCeti.BundleTest.waveFrontSet_zero`).
* `TauCeti.BundleTest.mem_waveFrontSet_or_of_mem_chartComponent`: a covector read in a chart as a
  wave front covector of a component of `T`, or as a zero covector over its support, is a wave
  front covector of `T` or a zero covector over the support of `T`.
* `TauCeti.BundleTest.mk_smul_mem_waveFrontSet_iff`: the wave front set is conic.
* `TauCeti.BundleTest.isMicrolocallySmoothAt_neg_iff`,
  `TauCeti.BundleTest.mk_neg_mem_waveFrontSet_iff`: the wave front set of a real functional is
  symmetric under `ξ ↦ -ξ`, since its components are real distributions and complex conjugation
  reflects the wave front set of a distribution (`Distribution.waveFrontSet_conj`). That of a
  complex functional need not be.
* `TauCeti.BundleTest.waveFrontSet_add_subset`, `TauCeti.BundleTest.waveFrontSet_smul`: the wave
  front set of a sum lies in the union, and nonzero scalar multiples do not change it. Nor does
  adding a functional with empty wave front set
  (`TauCeti.BundleTest.waveFrontSet_eq_of_waveFrontSet_sub_eq_empty`).
* `TauCeti.BundleTest.isMicrolocallySmoothAt_of_notMem_dsupport`,
  `TauCeti.BundleTest.waveFrontSet_subset_dsupport`: on a manifold without boundary, `T` is
  microlocally smooth over every point outside its support, so the wave front set lies over the
  support of `T`.
* `TauCeti.BundleTest.waveFrontSet_subset_of_isMicrolocallySmoothAt`: a pointwise transfer of
  microlocal smoothness along linear maps `A x : T_x M → T_{f x} N`, such as `D f(x)`, bounds the
  wave front set by `{(x, η ∘ A x) | (f x, η) ∈ WF(T)}`; pullbacks of distributions use it.
* `TauCeti.BundleTest.singularSupport`: the singular support of `T`, the points near which `T` is
  not smooth, read in a chart and a frame; on a manifold with boundary it contains every boundary
  point. It does not depend on the chart and the frame
  (`TauCeti.BundleTest.notMem_singularSupport_iff`), and it is closed
  (`TauCeti.BundleTest.isClosed_singularSupport`).
* `TauCeti.BundleTest.proj_image_waveFrontSet`: on a manifold without boundary, the projection of
  the wave front set to `M` is the singular support, which lies in the support
  (`TauCeti.BundleTest.singularSupport_subset_dsupport`).
* `TauCeti.BundleTest.waveFrontSet_delta`: the point mass `δ_x ℓ` with `ℓ ≠ 0` has wave front set
  the nonzero covectors at `x`, so its singular support is `{x}` in positive dimension
  (`TauCeti.BundleTest.singularSupport_delta`).
* `TauCeti.BundleTest.isOpen_setOf_isMicrolocallySmoothAt`: microlocal smoothness is an open
  condition on the cotangent bundle, so the wave front set is closed in the complement of the
  zero section (`TauCeti.BundleTest.isOpen_diff_waveFrontSet`).
* `TauCeti.BundleTest.waveFrontSet_smulLeftDualCLM_subset`,
  `TauCeti.BundleTest.mem_waveFrontSet_smulLeftDualCLM_iff`: the wave front set of a smooth
  multiple `f T` (`TauCeti.BundleTest.smulLeftDualCLM`) lies in that of `T` over the support of
  `f` on a manifold without boundary, with equality over the points where `f` does not vanish.
* `Bundle.Trivialization.forall_isMicrolocallySmoothAt_chartComponent_iff`: for a bundle with
  fibre `ℂ`, every component of `T` is microlocally smooth at `(y, η)` exactly when the complex
  component `S₁ - i Sᵢ` (`Bundle.Trivialization.complexChartComponent`) is microlocally smooth at
  `(y, η)` and at `(y, -η)`.

## Singular support

`T` is smooth near `x` when, in a chart `c` at `x` and a frame, all components of its local
representative are smooth functions near `c x` (`Distribution.singularSupport`). As for the wave
front set, this is meant for a manifold without boundary: at a boundary point there is no chart
into `E`, so every boundary point lies in the singular support. The Euclidean
theorem that a distribution is smooth near a point exactly when it is microlocally smooth at that
point in every nonzero direction
(`Distribution.notMem_singularSupport_iff_forall_isMicrolocallySmoothAt`) turns this into
microlocal smoothness of `T` at every nonzero covector at `x`, since the differential of the
inverse chart identifies the covectors at `x` with the vectors of `E`. The latter condition does
not mention the chart, which gives the independence of the chart and the frame, and the
projection theorem.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §8.2 (the wave front set on a manifold, after Theorem 8.2.4) and §8.1 (the
  wave front set of a vector-valued distribution).
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI*, Lecture I, §7.
-/

public section

noncomputable section

open Set Filter Function TopologicalSpace Complex Distribution ContinuousLinearMap
open scoped Manifold ContDiff Distributions Topology InnerProduct CompactConvergenceCLM

/-! ### Microlocal smoothness on the manifold -/

namespace TauCeti.BundleTest

open Bundle Bundle.Trivialization InnerProductSpace

variable {E H M F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [IsManifold I ∞ M]
  {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedAlgebra 𝕜 ℂ] [IsScalarTower ℝ 𝕜 ℂ]

/-- A real or complex functional `T` on bundle tests is **microlocally smooth** at a covector `ξ` at
`x` if, in some smooth chart `c` at `x` with smooth inverse and some frame `t` over its source,
every component of the local representative of `T` is microlocally smooth at `c x` in the direction
of the covector `ξ ∘ D(c⁻¹)(c x)` read in the chart, identified with a vector of `E` through the
inner product. The chart and the frame do not matter
(`TauCeti.BundleTest.isMicrolocallySmoothAt_iff`).

The notion is meant for a boundaryless model `I`, where such charts exist at every point. At a
boundary point of a manifold with boundary there is no chart into `E`, and `T` is never
microlocally smooth there. -/
def IsMicrolocallySmoothAt (T : BundleTest I F V →L_c[ℝ] 𝕜) (x : M)
    (ξ : TangentSpace I x →L[ℝ] ℝ) : Prop :=
  IsMicrolocallyAt (fun _ S y η ↦ S.IsMicrolocallySmoothAt y η) T x ξ

/-- Microlocal smoothness is `TauCeti.BundleTest.IsMicrolocallyAt` for
`Distribution.IsMicrolocallySmoothAt`. -/
theorem isMicrolocallySmoothAt_def {T : BundleTest I F V →L_c[ℝ] 𝕜} {x : M}
    {ξ : TangentSpace I x →L[ℝ] ℝ} :
    IsMicrolocallySmoothAt T x ξ ↔
      IsMicrolocallyAt (fun _ S y η ↦ S.IsMicrolocallySmoothAt y η) T x ξ :=
  Iff.rfl

/-- **Microlocal smoothness in any chart and frame.** For a smooth chart `c` at `x` with smooth
inverse and a frame `t` over its source, `T` is microlocally smooth at the covector `ξ` at `x`
exactly when every component of its local representative in `(t, c)` is microlocally smooth at
`c x` in the direction of `ξ` read in the chart. -/
theorem isMicrolocallySmoothAt_iff (T : BundleTest I F V →L_c[ℝ] 𝕜)
    {t : Trivialization F (π F V)} [MemTrivializationAtlas t] {c : OpenPartialHomeomorph M E}
    (hc : ContMDiffOn I 𝓘(ℝ, E) ∞ c c.source) (hcs : ContMDiffOn 𝓘(ℝ, E) I ∞ c.symm c.target)
    (hct : c.source ⊆ t.baseSet) {x : M} (hx : x ∈ c.source) (ξ : TangentSpace I x →L[ℝ] ℝ) :
    IsMicrolocallySmoothAt T x ξ ↔
      ∀ v, (t.chartComponent c hc hct T v).IsMicrolocallySmoothAt (c x)
        ((toDual ℝ E).symm (ξ ∘L mfderiv 𝓘(ℝ, E) I c.symm (c x))) :=
  isMicrolocallyAt_iff isInvariantMicrolocalRegularity_isMicrolocallySmoothAt T hc hcs hct hx ξ

/-- **A cut-off chart component near a regular covector.** Let `P` be an invariant notion of
microlocal regularity, `e` a smooth chart with smooth inverse over which `V` is trivialized by `t`,
whose inverse agrees with that of a chart `c` near `c x`, and `θ` a cutoff supported in the target
of `e`. If `T` satisfies `P` at the covector `ξ` at `x`, then the component of `T` along `w` in `e`
and `t`, cut off by `θ` and extended by zero to `E`, satisfies `P` at `c x` in the direction of `ξ`
read in the chart `c`. If `c x` is not in the target of `e`, it is not in the support of the cut-off
component. -/
theorem IsMicrolocallyAt.cutoffCLM_chartComponent
    {P : (Ω : Opens E) → 𝓓'(Ω, ℂ) → E → E → Prop} (hP : IsInvariantMicrolocalRegularity P)
    {T : BundleTest I F V →L_c[ℝ] 𝕜}
    {c e : OpenPartialHomeomorph M E} (he : ContMDiffOn I 𝓘(ℝ, E) ∞ e e.source)
    (hes : ContMDiffOn 𝓘(ℝ, E) I ∞ e.symm e.target) {t : Trivialization F (π F V)}
    [MemTrivializationAtlas t] (het : e.source ⊆ t.baseSet) {θ : E → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hθs : tsupport θ ∩ (⊤ : Opens E) ⊆ e.target) (w : F) {x : M} (hx : x ∈ c.source)
    (hsymm : e.symm =ᶠ[𝓝 (c x)] c.symm) {ξ : TangentSpace I x →L[ℝ] ℝ}
    (h : IsMicrolocallyAt P T x ξ) :
    P ⊤ (Distribution.cutoffCLM hθ hθs (t.chartComponent e he het T w)) (c x)
      ((toDual ℝ E).symm (ξ ∘L mfderiv 𝓘(ℝ, E) I c.symm (c x))) := by
  set S := t.chartComponent e he het T w
  by_cases hy : c x ∈ e.target
  · -- The point `x` lies in the source of `e`, which reads it at `c x`.
    have hxe : e.symm (c x) = x := hsymm.self_of_nhds.trans (c.left_inv hx)
    have hxs : x ∈ e.source := hxe ▸ e.map_target hy
    have hex : e x = c x := by
      have := e.right_inv hy
      rwa [hxe] at this
    have hT := (isMicrolocallyAt_iff hP T he hes het hxs ξ).1 h w
    have hd : mfderiv 𝓘(ℝ, E) I e.symm (e x) = mfderiv 𝓘(ℝ, E) I c.symm (c x) := by
      rw [hex]
      exact hsymm.mfderiv_eq
    rw [hd, hex] at hT
    -- Over the target of `e`, the cut-off component is `θ S`.
    have hres : (Distribution.restrictCLM (Distribution.cutoffCLM hθ hθs S) :
        𝓓'(⟨e.target, e.open_target⟩, ℂ)) = Distribution.smulLeftCLM _ _ ⊤ θ S := by
      ext φ
      rw [Distribution.restrictCLM_apply, Distribution.cutoffCLM_apply,
        Distribution.smulLeftCLM_apply_apply]
      congr 1
      ext z
      simp [hθ]
    rw [← hP.restrictCLM_iff (Ω' := ⟨e.target, e.open_target⟩) le_top hy, hres]
    exact hP.smulLeftCLM hθ hT
  · refine hP.of_notMem_dsupport trivial (fun hd ↦ hy ?_) _
    exact hθs ⟨(Distribution.dsupport_cutoffCLM_subset_inter hθ hθs S hd).1, trivial⟩

variable (I) in
/-- The **wave front set** of a functional `T` on bundle tests, for instance a distributional
section of a bundle: the nonzero covectors of `M` at which `T` is not microlocally smooth. -/
def waveFrontSet (T : BundleTest I F V →L_c[ℝ] 𝕜) : Set (CotangentBundle I M) :=
  microlocalSingularSet I (fun _ S y η ↦ S.IsMicrolocallySmoothAt y η) T

variable (I) in
/-- The wave front set is `TauCeti.BundleTest.microlocalSingularSet` for
`Distribution.IsMicrolocallySmoothAt`. -/
theorem waveFrontSet_eq_microlocalSingularSet (T : BundleTest I F V →L_c[ℝ] 𝕜) :
    waveFrontSet I T = microlocalSingularSet I (fun _ S y η ↦ S.IsMicrolocallySmoothAt y η) T :=
  (rfl)

@[simp]
theorem mem_waveFrontSet_iff {T : BundleTest I F V →L_c[ℝ] 𝕜} {p : CotangentBundle I M} :
    p ∈ waveFrontSet I T ↔ p.snd ≠ 0 ∧ ¬ IsMicrolocallySmoothAt T p.proj p.snd :=
  mem_microlocalSingularSet_iff

/-- A map with surjective differential satisfies the wave front hypothesis for every
continuous real linear functional on bundle tests. Every wave front covector is nonzero
and stays nonzero under pullback by a surjective differential. -/
theorem comp_mfderiv_ne_zero_of_surjective
    {D A X : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace A] {J : ModelWithCorners ℝ D A} [TopologicalSpace X] [ChartedSpace A X]
    {T : BundleTest I F V →L_c[ℝ] 𝕜} {f : X → M}
    (hf : ∀ x, Function.Surjective (mfderiv J I f x)) :
    ∀ p ∈ waveFrontSet I T, ∀ x, f x = p.proj → p.snd ∘L mfderiv J I f x ≠ 0 := by
  rintro ⟨y, η⟩ hp x rfl
  exact (hf x).clm_comp_ne_zero (mem_waveFrontSet_iff.mp hp).1

/-- On a manifold without boundary, the zero functional has empty wave front set. -/
@[simp]
theorem waveFrontSet_zero [I.Boundaryless] : waveFrontSet I (0 : BundleTest I F V →L_c[ℝ] 𝕜) = ∅ :=
  microlocalSingularSet_zero isInvariantMicrolocalRegularity_isMicrolocallySmoothAt

/-- **Wave front covectors of the chart components.** Let `c` be a smooth chart with smooth inverse
and `t` a frame over its source. If a covector `ξ` at a point `x` of the chart source, read in the
chart, is a wave front covector of the component of `T` along some `v`, or a zero covector over the
support of that component, then `ξ` is a wave front covector of `T`, or `ξ = 0` and `x` lies in the
support of `T`. -/
theorem mem_waveFrontSet_or_of_mem_chartComponent {T : BundleTest I F V →L_c[ℝ] 𝕜}
    {t : Trivialization F (π F V)} [MemTrivializationAtlas t] {c : OpenPartialHomeomorph M E}
    (hc : ContMDiffOn I 𝓘(ℝ, E) ∞ c c.source) (hcs : ContMDiffOn 𝓘(ℝ, E) I ∞ c.symm c.target)
    (hct : c.source ⊆ t.baseSet) {x : M} (hx : x ∈ c.source) {ξ : TangentSpace I x →L[ℝ] ℝ}
    {v : F}
    (h : (c x, (toDual ℝ E).symm (ξ ∘L mfderiv 𝓘(ℝ, E) I c.symm (c x))) ∈
      (t.chartComponent c hc hct T v).waveFrontSet ∪
        Distribution.dsupport (t.chartComponent c hc hct T v) ×ˢ {0}) :
    TotalSpace.mk x ξ ∈ waveFrontSet I T ∨ (ξ = 0 ∧ x ∈ BundleTest.dsupport T) := by
  rcases h with h | ⟨hS, h0⟩
  · obtain ⟨-, hne, hns⟩ := Distribution.mem_waveFrontSet_iff.1 h
    exact Or.inl (BundleTest.mem_waveFrontSet_iff.2 ⟨mt (c.toDual_symm_comp_mfderiv_symm_eq_zero_iff
      hc hcs hx).2 hne, fun hs ↦ hns ((isMicrolocallySmoothAt_iff T hc hcs hct hx ξ).1 hs v)⟩)
  · refine Or.inr ⟨(c.toDual_symm_comp_mfderiv_symm_eq_zero_iff hc hcs hx).1 h0, ?_⟩
    simpa [c.left_inv hx] using
      t.dsupport_chartComponent_inter_target_subset c hc hct T v ⟨hS, c.map_source hx⟩

/-! ### Conicity and linearity -/

/-- Microlocal smoothness on the manifold depends only on the ray through the covector. -/
theorem isMicrolocallySmoothAt_smul_iff {T : BundleTest I F V →L_c[ℝ] 𝕜} {x : M}
    {ξ : TangentSpace I x →L[ℝ] ℝ} {r : ℝ} (hr : 0 < r) :
    IsMicrolocallySmoothAt T x (r • ξ) ↔ IsMicrolocallySmoothAt T x ξ :=
  isMicrolocallyAt_smul_iff isInvariantMicrolocalRegularity_isMicrolocallySmoothAt hr

/-- The wave front set is conic: it is invariant under positive scaling of the covectors. -/
theorem mk_smul_mem_waveFrontSet_iff {T : BundleTest I F V →L_c[ℝ] 𝕜} {x : M}
    {ξ : TangentSpace I x →L[ℝ] ℝ} {r : ℝ} (hr : 0 < r) :
    TotalSpace.mk x (r • ξ) ∈ waveFrontSet I T ↔ TotalSpace.mk x ξ ∈ waveFrontSet I T :=
  mk_smul_mem_microlocalSingularSet_iff isInvariantMicrolocalRegularity_isMicrolocallySmoothAt hr

/-- A real functional is microlocally smooth at `-ξ` exactly when it is microlocally smooth at `ξ`:
its components are real distributions, and conjugation reflects microlocal smoothness in the
frequency variable (`Distribution.isMicrolocallySmoothAt_conj_iff`). -/
@[simp]
theorem isMicrolocallySmoothAt_neg_iff {T : BundleTest I F V →L_c[ℝ] ℝ} {x : M}
    {ξ : TangentSpace I x →L[ℝ] ℝ} :
    IsMicrolocallySmoothAt T x (-ξ) ↔ IsMicrolocallySmoothAt T x ξ :=
  isMicrolocallyAt_neg_iff fun _ _ _ _ ↦ Distribution.isMicrolocallySmoothAt_conj_iff

/-- **The wave front set of a real functional is symmetric**: it contains `-ξ` exactly when it
contains `ξ`. With `TauCeti.BundleTest.mk_smul_mem_waveFrontSet_iff`, it is invariant under every
nonzero real scaling of the covectors. -/
theorem mk_neg_mem_waveFrontSet_iff {T : BundleTest I F V →L_c[ℝ] ℝ} {x : M}
    {ξ : TangentSpace I x →L[ℝ] ℝ} :
    TotalSpace.mk x (-ξ) ∈ waveFrontSet I T ↔ TotalSpace.mk x ξ ∈ waveFrontSet I T :=
  mk_neg_mem_microlocalSingularSet_iff fun _ _ _ _ ↦ Distribution.isMicrolocallySmoothAt_conj_iff

/-- The sum of two functionals microlocally smooth at a covector is microlocally smooth there. -/
theorem IsMicrolocallySmoothAt.add {S T : BundleTest I F V →L_c[ℝ] 𝕜} {x : M}
    {ξ : TangentSpace I x →L[ℝ] ℝ} (hS : IsMicrolocallySmoothAt S x ξ)
    (hT : IsMicrolocallySmoothAt T x ξ) : IsMicrolocallySmoothAt (S + T) x ξ :=
  IsMicrolocallyAt.add isInvariantMicrolocalRegularity_isMicrolocallySmoothAt hS hT

/-- A scalar multiple of a functional microlocally smooth at a covector is microlocally smooth
there. -/
theorem IsMicrolocallySmoothAt.smul {T : BundleTest I F V →L_c[ℝ] 𝕜} {x : M}
    {ξ : TangentSpace I x →L[ℝ] ℝ} (h : IsMicrolocallySmoothAt T x ξ) (a : 𝕜) :
    IsMicrolocallySmoothAt (a • T) x ξ :=
  IsMicrolocallyAt.smul isInvariantMicrolocalRegularity_isMicrolocallySmoothAt h a

/-- On a manifold without boundary, the zero functional is microlocally smooth at every
covector. -/
theorem isMicrolocallySmoothAt_zero [I.Boundaryless] (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) :
    IsMicrolocallySmoothAt (0 : BundleTest I F V →L_c[ℝ] 𝕜) x ξ :=
  isMicrolocallyAt_zero _ isInvariantMicrolocalRegularity_isMicrolocallySmoothAt x ξ

/-- On a manifold without boundary, a finite sum of functionals microlocally smooth at a covector
is microlocally smooth there. -/
theorem IsMicrolocallySmoothAt.sum [I.Boundaryless] {ι : Type*} (s : Finset ι)
    {T : ι → BundleTest I F V →L_c[ℝ] 𝕜} {x : M} {ξ : TangentSpace I x →L[ℝ] ℝ}
    (h : ∀ i ∈ s, IsMicrolocallySmoothAt (T i) x ξ) :
    IsMicrolocallySmoothAt (∑ i ∈ s, T i) x ξ :=
  Finset.sum_induction _ (fun S ↦ IsMicrolocallySmoothAt S x ξ) (fun _ _ ↦ .add)
    (isMicrolocallySmoothAt_zero x ξ) h

/-- On a manifold without boundary, the wave front set of a finite sum lies in the union of the
wave front sets of its terms. -/
theorem waveFrontSet_sum_subset [I.Boundaryless] {ι : Type*} (s : Finset ι)
    (T : ι → BundleTest I F V →L_c[ℝ] 𝕜) :
    waveFrontSet I (∑ i ∈ s, T i) ⊆ ⋃ i ∈ s, waveFrontSet I (T i) := by
  intro p hp
  obtain ⟨hne, hns⟩ := mem_waveFrontSet_iff.1 hp
  by_contra hcon
  refine hns (IsMicrolocallySmoothAt.sum s fun i hi ↦ by_contra fun h ↦ hcon ?_)
  exact mem_iUnion₂.2 ⟨i, hi, mem_waveFrontSet_iff.2 ⟨hne, h⟩⟩

/-- The wave front set of a sum lies in the union of the wave front sets. -/
theorem waveFrontSet_add_subset (S T : BundleTest I F V →L_c[ℝ] 𝕜) :
    waveFrontSet I (S + T) ⊆ waveFrontSet I S ∪ waveFrontSet I T :=
  microlocalSingularSet_add_subset isInvariantMicrolocalRegularity_isMicrolocallySmoothAt S T

/-- A scalar multiple of `T` has wave front set contained in that of `T`. -/
theorem waveFrontSet_smul_subset (a : 𝕜) (T : BundleTest I F V →L_c[ℝ] 𝕜) :
    waveFrontSet I (a • T) ⊆ waveFrontSet I T :=
  microlocalSingularSet_smul_subset isInvariantMicrolocalRegularity_isMicrolocallySmoothAt a T

/-- A nonzero scalar multiple of `T` has the same wave front set as `T`. -/
@[simp]
theorem waveFrontSet_smul {a : 𝕜} (ha : a ≠ 0) (T : BundleTest I F V →L_c[ℝ] 𝕜) :
    waveFrontSet I (a • T) = waveFrontSet I T :=
  microlocalSingularSet_smul isInvariantMicrolocalRegularity_isMicrolocallySmoothAt ha T

/-- The negative of `T` has the same wave front set as `T`. -/
@[simp]
theorem waveFrontSet_neg (T : BundleTest I F V →L_c[ℝ] 𝕜) :
    waveFrontSet I (-T) = waveFrontSet I T :=
  microlocalSingularSet_neg isInvariantMicrolocalRegularity_isMicrolocallySmoothAt T

/-- The wave front set of a difference lies in the union of the wave front sets. -/
theorem waveFrontSet_sub_subset (S T : BundleTest I F V →L_c[ℝ] 𝕜) :
    waveFrontSet I (S - T) ⊆ waveFrontSet I S ∪ waveFrontSet I T :=
  microlocalSingularSet_sub_subset isInvariantMicrolocalRegularity_isMicrolocallySmoothAt S T

/-- Functionals whose difference has empty wave front set have the same wave front set. -/
theorem waveFrontSet_eq_of_waveFrontSet_sub_eq_empty {S T : BundleTest I F V →L_c[ℝ] 𝕜}
    (h : waveFrontSet I (S - T) = ∅) : waveFrontSet I S = waveFrontSet I T := by
  have h₁ := waveFrontSet_add_subset (S - T) T
  have h₂ := waveFrontSet_sub_subset S (S - T)
  rw [sub_add_cancel, h, empty_union] at h₁
  rw [sub_sub_cancel, h, union_empty] at h₂
  exact h₁.antisymm h₂

/-- On a manifold without boundary, a functional is microlocally smooth at every covector over a
point outside its support. -/
theorem isMicrolocallySmoothAt_of_notMem_dsupport [I.Boundaryless]
    {T : BundleTest I F V →L_c[ℝ] 𝕜} {x : M} (hx : x ∉ dsupport T)
    (ξ : TangentSpace I x →L[ℝ] ℝ) : IsMicrolocallySmoothAt T x ξ := by
  obtain ⟨c, hc, hcs, hct, hxc⟩ := exists_chart_source_subset_baseSet F I V (n := ∞) x
  refine (isMicrolocallySmoothAt_iff T hc hcs hct hxc ξ).2 fun v ↦
    Distribution.isMicrolocallySmoothAt_of_notMem_dsupport (c.map_source hxc) (fun h ↦ hx ?_) _
  simpa [c.left_inv hxc] using (trivializationAt F V x).dsupport_chartComponent_inter_target_subset
    c hc hct T v ⟨h, c.map_source hxc⟩

/-- On a manifold without boundary, the wave front set lies over the support of the functional. -/
theorem waveFrontSet_subset_dsupport [I.Boundaryless] (T : BundleTest I F V →L_c[ℝ] 𝕜) :
    waveFrontSet I T ⊆ TotalSpace.proj ⁻¹' dsupport T :=
  fun p hp ↦ by_contra fun h ↦
    (mem_waveFrontSet_iff.1 hp).2 (isMicrolocallySmoothAt_of_notMem_dsupport h p.snd)

section Pullback

variable {E' H' N F' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
  [FiniteDimensional ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N] [T2Space N]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {W : N → Type*} [∀ y, AddCommGroup (W y)] [∀ y, Module ℝ (W y)]
  [∀ y, TopologicalSpace (W y)] [TopologicalSpace (TotalSpace F' W)]
  [FiberBundle F' W] [VectorBundle ℝ F' W]
  [ContMDiffVectorBundle ∞ F' W J] [IsManifold J ∞ N]
  {𝕜' : Type*} [NormedField 𝕜'] [NormedAlgebra ℝ 𝕜'] [NormedAlgebra 𝕜' ℂ] [IsScalarTower ℝ 𝕜' ℂ]

/-- **Wave front sets of pullbacks.** Let `f : M → N` come with linear maps
`A x : T_x M → T_{f x} N`, for instance `D f(x)`. If `S` is microlocally smooth at every nonzero
covector `ξ` at `x` such that `T` is microlocally smooth at `f x` at every `η` with
`η ∘ A x = ξ`, then every covector of the wave front set of `S` at `x` is `η ∘ A x` for some
`(f x, η)` in the wave front set of `T`. -/
theorem waveFrontSet_subset_of_isMicrolocallySmoothAt {S : BundleTest I F V →L_c[ℝ] 𝕜}
    {T : BundleTest J F' W →L_c[ℝ] 𝕜'} {f : M → N}
    {A : ∀ x, TangentSpace I x →L[ℝ] TangentSpace J (f x)}
    (h : ∀ x (ξ : TangentSpace I x →L[ℝ] ℝ), ξ ≠ 0 →
      (∀ η : TangentSpace J (f x) →L[ℝ] ℝ, η ∘L A x = ξ → IsMicrolocallySmoothAt T (f x) η) →
        IsMicrolocallySmoothAt S x ξ) :
    waveFrontSet I S ⊆ {p | ∃ η : TangentSpace J (f p.proj) →L[ℝ] ℝ,
      TotalSpace.mk (f p.proj) η ∈ waveFrontSet J T ∧ η ∘L A p.proj = p.snd} := by
  intro p hp
  obtain ⟨hne, hns⟩ := mem_waveFrontSet_iff.1 hp
  by_contra hcon
  refine hns (h _ _ hne fun η hη ↦ ?_)
  by_contra hη'
  refine hcon ⟨η, mem_waveFrontSet_iff.2 ⟨fun h0 ↦ hne ?_, hη'⟩, hη⟩
  rw [← hη, show η = 0 by simpa using h0, ContinuousLinearMap.zero_comp]

end Pullback

/-- **Microlocal smoothness is an open condition.** The covectors at which a functional on
bundle tests is microlocally smooth form an open subset of the cotangent bundle. -/
theorem isOpen_setOf_isMicrolocallySmoothAt (T : BundleTest I F V →L_c[ℝ] 𝕜) :
    IsOpen {p : CotangentBundle I M | IsMicrolocallySmoothAt T p.proj p.snd} :=
  isOpen_setOf_isMicrolocallyAt isInvariantMicrolocalRegularity_isMicrolocallySmoothAt T

/-! ### The singular support and the projection of the wave front set -/

section SingularSupport

variable [MeasurableSpace E] [BorelSpace E]

variable (I) in
/-- The **singular support** of a functional `T` on bundle tests: the points `x` near which
`T` is not smooth, that is, such that in no smooth chart `c` at `x` with smooth inverse and frame
`t` over its source are all the components of the local representative of `T` smooth functions
near `c x`. The chart and the frame do not matter (`TauCeti.BundleTest.notMem_singularSupport_iff`),
and on a manifold without boundary the singular support is the projection of the wave front set
(`TauCeti.BundleTest.proj_image_waveFrontSet`).

The notion is meant for a boundaryless model `I`, where such charts exist at every point. At a
boundary point of a manifold with boundary there is no chart into `E`, so every boundary point lies
in the singular support, even for `T = 0`. -/
def singularSupport (T : BundleTest I F V →L_c[ℝ] 𝕜) : Set M :=
  {x | ¬ ∃ (t : Trivialization F (π F V)) (_ : MemTrivializationAtlas t)
    (c : OpenPartialHomeomorph M E) (hc : ContMDiffOn I 𝓘(ℝ, E) ∞ c c.source)
    (_ : ContMDiffOn 𝓘(ℝ, E) I ∞ c.symm c.target) (hct : c.source ⊆ t.baseSet), x ∈ c.source ∧
    ∀ v, c x ∉ Distribution.singularSupport (t.chartComponent c hc hct T v)}

theorem mem_singularSupport_iff {T : BundleTest I F V →L_c[ℝ] 𝕜} {x : M} :
    x ∈ singularSupport I T ↔ ¬ ∃ (t : Trivialization F (π F V)) (_ : MemTrivializationAtlas t)
      (c : OpenPartialHomeomorph M E) (hc : ContMDiffOn I 𝓘(ℝ, E) ∞ c c.source)
      (_ : ContMDiffOn 𝓘(ℝ, E) I ∞ c.symm c.target) (hct : c.source ⊆ t.baseSet),
      x ∈ c.source ∧ ∀ v, c x ∉ Distribution.singularSupport (t.chartComponent c hc hct T v) :=
  Iff.rfl

/-- In a smooth chart `c` at `x` with smooth inverse and a frame `t` over its source, all
components of the local representative of `T` are smooth near `c x` exactly when `T` is
microlocally smooth at every nonzero covector at `x`. -/
private theorem forall_notMem_singularSupport_chartComponent_iff
    (T : BundleTest I F V →L_c[ℝ] 𝕜) {t : Trivialization F (π F V)} [MemTrivializationAtlas t]
    {c : OpenPartialHomeomorph M E} (hc : ContMDiffOn I 𝓘(ℝ, E) ∞ c c.source)
    (hcs : ContMDiffOn 𝓘(ℝ, E) I ∞ c.symm c.target) (hct : c.source ⊆ t.baseSet) {x : M}
    (hx : x ∈ c.source) :
    (∀ v, c x ∉ Distribution.singularSupport (t.chartComponent c hc hct T v)) ↔
      ∀ ξ : TangentSpace I x →L[ℝ] ℝ, ξ ≠ 0 → IsMicrolocallySmoothAt T x ξ := by
  have hcx : c x ∈ (⟨c.target, c.open_target⟩ : Opens E) := c.map_source hx
  exact (forall_congr' fun v ↦
    Distribution.notMem_singularSupport_iff_forall_isMicrolocallySmoothAt hcx).trans
      (forall_chartComponent_iff_forall_isMicrolocallyAt
        isInvariantMicrolocalRegularity_isMicrolocallySmoothAt T hc hcs hct hx)

/-- **The singular support in any chart and frame.** For a smooth chart `c` at `x` with smooth
inverse and a frame `t` over its source, `x` lies outside the singular support of `T` exactly when
every component of the local representative of `T` in `(t, c)` is a smooth function near `c x`. -/
theorem notMem_singularSupport_iff (T : BundleTest I F V →L_c[ℝ] 𝕜)
    {t : Trivialization F (π F V)} [MemTrivializationAtlas t] {c : OpenPartialHomeomorph M E}
    (hc : ContMDiffOn I 𝓘(ℝ, E) ∞ c c.source) (hcs : ContMDiffOn 𝓘(ℝ, E) I ∞ c.symm c.target)
    (hct : c.source ⊆ t.baseSet) {x : M} (hx : x ∈ c.source) :
    x ∉ singularSupport I T ↔
      ∀ v, c x ∉ Distribution.singularSupport (t.chartComponent c hc hct T v) := by
  rw [mem_singularSupport_iff, not_not]
  refine ⟨fun ⟨t₀, _, c₀, hc₀, hcs₀, hct₀, hx₀, h₀⟩ ↦ ?_, fun h ↦ ⟨t, inferInstance, c, hc, hcs,
    hct, hx, h⟩⟩
  exact (forall_notMem_singularSupport_chartComponent_iff T hc hcs hct hx).2
    ((forall_notMem_singularSupport_chartComponent_iff T hc₀ hcs₀ hct₀ hx₀).1 h₀)

/-- Microlocal smoothness at the zero covector is equivalent to smoothness near the base point.
The forward implication uses that every ray meets each open cone containing zero. -/
theorem isMicrolocallySmoothAt_zero_iff_notMem_singularSupport
    {T : BundleTest I F V →L_c[ℝ] 𝕜} {x : M} :
    IsMicrolocallySmoothAt T x 0 ↔ x ∉ singularSupport I T := by
  constructor
  · intro h0
    obtain ⟨t, ht, c, hc, hcs, hct, hx, -⟩ :=
      isMicrolocallyAt_def.1 (isMicrolocallySmoothAt_def.1 h0)
    refine (notMem_singularSupport_iff T hc hcs hct hx).2
      ((forall_notMem_singularSupport_chartComponent_iff T hc hcs hct hx).2 fun ξ _ ↦ ?_)
    have hξ : Continuous fun r : ℝ ↦ (TotalSpace.mk x (r • ξ) : CotangentBundle I M) :=
      (FiberBundle.continuous_totalSpaceMk _ _ _).comp (continuous_id.smul continuous_const)
    have hu := (isOpen_setOf_isMicrolocallySmoothAt T).preimage hξ
    have hu0 := hu.mem_nhds (x := 0) (by simpa using h0)
    obtain ⟨r, hr, hr'⟩ := Filter.nonempty_of_mem (inter_mem_nhdsWithin (Ioi 0) hu0)
    exact (isMicrolocallySmoothAt_smul_iff hr).1 hr'
  · intro hs
    obtain ⟨t, ht, c, hc, hcs, hct, hx, hv⟩ := not_not.1 (mem_singularSupport_iff.not.1 hs)
    refine (isMicrolocallySmoothAt_iff T hc hcs hct hx 0).2 fun v ↦ ?_
    have hcx : c x ∈ (⟨c.target, c.open_target⟩ : Opens E) := c.map_source hx
    obtain ⟨U, hU, hxU, u, hu, hTu⟩ := (Distribution.notMem_singularSupport_iff hcx).1 (hv v)
    exact Distribution.isMicrolocallySmoothAt_of_apply_eq_integral hU hu hTu hxU hcx _

/-- On a manifold without boundary, `T` is smooth near `x` exactly when it is microlocally smooth
at every nonzero covector at `x`. -/
theorem notMem_singularSupport_iff_forall_isMicrolocallySmoothAt [I.Boundaryless]
    {T : BundleTest I F V →L_c[ℝ] 𝕜} {x : M} :
    x ∉ singularSupport I T ↔
      ∀ ξ : TangentSpace I x →L[ℝ] ℝ, ξ ≠ 0 → IsMicrolocallySmoothAt T x ξ := by
  obtain ⟨c, hc, hcs, hct, hx⟩ := exists_chart_source_subset_baseSet F I V (n := ∞) x
  rw [notMem_singularSupport_iff T hc hcs hct hx]
  exact forall_notMem_singularSupport_chartComponent_iff T hc hcs hct hx

/-- **The projection of the wave front set is the singular support** (Hörmander I, §8.2). -/
theorem proj_image_waveFrontSet [I.Boundaryless] (T : BundleTest I F V →L_c[ℝ] 𝕜) :
    TotalSpace.proj '' waveFrontSet I T = singularSupport I T :=
  proj_image_microlocalSingularSet fun _ ↦ notMem_singularSupport_iff_forall_isMicrolocallySmoothAt

/-- On a manifold without boundary, a functional has empty singular support exactly when it has
empty wave front set. -/
theorem singularSupport_eq_empty_iff_waveFrontSet_eq_empty [I.Boundaryless]
    {T : BundleTest I F V →L_c[ℝ] 𝕜} : singularSupport I T = ∅ ↔ waveFrontSet I T = ∅ := by
  rw [← proj_image_waveFrontSet, image_eq_empty]

/-- On a manifold without boundary, the singular support lies in the support. -/
theorem singularSupport_subset_dsupport [I.Boundaryless] (T : BundleTest I F V →L_c[ℝ] 𝕜) :
    singularSupport I T ⊆ dsupport T := by
  rw [← proj_image_waveFrontSet, image_subset_iff]
  exact waveFrontSet_subset_dsupport T

/-- The singular support is closed. -/
theorem isClosed_singularSupport (T : BundleTest I F V →L_c[ℝ] 𝕜) :
    IsClosed (singularSupport I T) := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx ↦ ?_)
  rw [mem_compl_iff, mem_singularSupport_iff, not_not] at hx
  obtain ⟨t, _, c, hc, hcs, hct, hxc, h⟩ := hx
  set b := Module.finBasis ℝ F
  -- Near `c x` the finitely many components along a basis are smooth, hence so are all
  -- components, which are combinations of these.
  have hU : ∀ i, c.source ∩ c ⁻¹' ((c.target : Set E) \
      Distribution.singularSupport (t.chartComponent c hc hct T (b i))) ∈ 𝓝 x := fun i ↦
    (c.continuousOn.isOpen_inter_preimage c.open_source
      (Distribution.isOpen_diff_singularSupport _)).mem_nhds ⟨hxc, c.map_source hxc, h (b i)⟩
  filter_upwards [Filter.iInter_mem.2 hU, c.open_source.mem_nhds hxc] with y hy hyc
  refine fun hys ↦ hys ⟨t, inferInstance, c, hc, hcs, hct, hyc, fun v hv ↦ ?_⟩
  rw [t.chartComponent_eq_sum c hc hct b] at hv
  obtain ⟨i, -, hi⟩ := mem_iUnion₂.1 (Distribution.singularSupport_sum_subset _ _ hv)
  exact (mem_iInter.1 hy i).2.2 (Distribution.singularSupport_smul_subset _ _ hi)

/-- On a manifold without boundary, the zero functional has empty singular support. -/
@[simp]
theorem singularSupport_zero [I.Boundaryless] :
    singularSupport I (0 : BundleTest I F V →L_c[ℝ] 𝕜) = ∅ := by
  simp [singularSupport_eq_empty_iff_waveFrontSet_eq_empty]

/-- The singular support of a sum lies in the union of the singular supports. -/
theorem singularSupport_add_subset (S T : BundleTest I F V →L_c[ℝ] 𝕜) :
    singularSupport I (S + T) ⊆ singularSupport I S ∪ singularSupport I T := by
  refine fun x hx ↦ by_contra fun h ↦ ?_
  rw [mem_union, not_or] at h
  obtain ⟨t, _, c, hc, hcs, hct, hxc, hS⟩ := not_not.1 (mem_singularSupport_iff.not.1 h.1)
  have hT := (notMem_singularSupport_iff T hc hcs hct hxc).1 h.2
  refine (notMem_singularSupport_iff (S + T) hc hcs hct hxc).2 (fun v hv ↦ ?_) hx
  rw [chartComponent_add] at hv
  exact (Distribution.singularSupport_add_subset _ _ hv).elim (hS v) (hT v)

/-- A scalar multiple of `T` has singular support contained in that of `T`. -/
theorem singularSupport_smul_subset (a : 𝕜) (T : BundleTest I F V →L_c[ℝ] 𝕜) :
    singularSupport I (a • T) ⊆ singularSupport I T := by
  refine fun x hx ↦ by_contra fun h ↦ ?_
  obtain ⟨t, _, c, hc, hcs, hct, hxc, hT⟩ := not_not.1 (mem_singularSupport_iff.not.1 h)
  refine (notMem_singularSupport_iff (a • T) hc hcs hct hxc).2 (fun v hv ↦ ?_) hx
  rw [chartComponent_smul] at hv
  exact hT v (Distribution.singularSupport_smul_subset _ _ hv)

/-- A nonzero scalar multiple of `T` has the same singular support as `T`. -/
@[simp]
theorem singularSupport_smul {a : 𝕜} (ha : a ≠ 0) (T : BundleTest I F V →L_c[ℝ] 𝕜) :
    singularSupport I (a • T) = singularSupport I T := by
  refine (singularSupport_smul_subset a T).antisymm ?_
  simpa [smul_smul, inv_mul_cancel₀ ha] using singularSupport_smul_subset a⁻¹ (a • T)

/-- The negative of `T` has the same singular support as `T`. -/
@[simp]
theorem singularSupport_neg (T : BundleTest I F V →L_c[ℝ] 𝕜) :
    singularSupport I (-T) = singularSupport I T := by
  rw [← neg_one_smul 𝕜 T, singularSupport_smul (neg_ne_zero.2 one_ne_zero)]

/-- The singular support of a difference lies in the union of the singular supports. -/
theorem singularSupport_sub_subset (S T : BundleTest I F V →L_c[ℝ] 𝕜) :
    singularSupport I (S - T) ⊆ singularSupport I S ∪ singularSupport I T := by
  simpa [sub_eq_add_neg] using singularSupport_add_subset S (-T)

end SingularSupport

/-! ### Point masses -/

/-- **The wave front set of a point mass.** On a manifold without boundary, the point mass
`δ_x ℓ : s ↦ ℓ (s x)` with a nonzero covector `ℓ` on the fibre `V x` has wave front set the
nonzero covectors of `M` at `x`. -/
theorem waveFrontSet_delta [I.Boundaryless] {x : M} {ℓ : V x →L[ℝ] 𝕜} (hℓ : ℓ ≠ 0) :
    waveFrontSet I (delta (I := I) (F := F) x ℓ) = {p | p.proj = x ∧ p.snd ≠ 0} := by
  ext ⟨y, ξ⟩
  simp only [mem_waveFrontSet_iff, mem_ofPred_eq]
  obtain ⟨c, hc, hcs, hct, hy⟩ := exists_chart_source_subset_baseSet F I V (n := ∞) y
  rw [isMicrolocallySmoothAt_iff _ hc hcs hct hy]
  -- A nonzero covector at `y` is read in the chart as a nonzero vector.
  have hne {ξ : TangentSpace I y →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
      (toDual ℝ E).symm (ξ ∘L mfderiv 𝓘(ℝ, E) I c.symm (c y)) ≠ 0 :=
    mt (c.toDual_symm_comp_mfderiv_symm_eq_zero_iff hc hcs hy).1 hξ
  refine ⟨fun ⟨hξ, hT⟩ ↦ ⟨by_contra fun hyx ↦ hT fun v ↦ ?_, hξ⟩, ?_⟩
  · -- Away from `x`, every component is microlocally smooth at `c y`.
    by_cases hx : x ∈ c.source
    · rw [chartComponent_delta_of_mem _ _ _ _ hx]
      refine not_not.1 fun h ↦ ?_
      have hmem := Distribution.waveFrontSet_smul_subset _ _ (Distribution.mem_waveFrontSet_iff.2
        ⟨c.map_source hy, hne hξ, h⟩)
      rw [Distribution.waveFrontSet_delta (c.map_source hx)] at hmem
      exact hyx (c.injOn hy hx hmem.1)
    · rw [chartComponent_delta_of_notMem _ _ _ _ hx]
      exact Distribution.isMicrolocallySmoothAt_zero (c.map_source hy) _
  · -- At `x`, the component along a vector `v` with `ℓ (t⁻¹ v) ≠ 0` is a nonzero multiple of the
    -- point mass at `c x`.
    rintro ⟨rfl, hξ⟩
    refine ⟨hξ, fun h ↦ ?_⟩
    obtain ⟨w, hw⟩ := DFunLike.ne_iff.1 hℓ
    set t := trivializationAt F V y
    have hv := h (t.continuousLinearMapAt ℝ y w)
    rw [chartComponent_delta_of_mem _ _ _ _ hy,
      t.symmL_continuousLinearMapAt (hct hy)] at hv
    have hmem : (c y, (toDual ℝ E).symm (ξ ∘L mfderiv 𝓘(ℝ, E) I c.symm (c y))) ∈
        (algebraMap 𝕜 ℂ (ℓ w) • mapCLM ofRealCLM
          (Distribution.delta (c y) : 𝓓'(⟨c.target, c.open_target⟩, ℝ))).waveFrontSet := by
      rw [Distribution.waveFrontSet_smul ((map_ne_zero _).2 hw),
        Distribution.waveFrontSet_delta (c.map_source hy)]
      exact ⟨rfl, hne hξ⟩
    exact (Distribution.mem_waveFrontSet_iff.1 hmem).2.2 hv

/-- On a manifold without boundary of positive dimension, the point mass `δ_x ℓ` with a nonzero
covector `ℓ` on the fibre `V x` has singular support `{x}`. -/
theorem singularSupport_delta [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [Nontrivial E]
    {x : M} {ℓ : V x →L[ℝ] 𝕜} (hℓ : ℓ ≠ 0) :
    singularSupport I (delta (I := I) (F := F) x ℓ) = {x} := by
  rw [← proj_image_waveFrontSet, waveFrontSet_delta hℓ]
  obtain ⟨w, hw⟩ := exists_ne (0 : E)
  refine subset_antisymm (fun _ ⟨p, hp, h⟩ ↦ h ▸ hp.1) (singleton_subset_iff.2
    ⟨⟨x, toDual ℝ E w⟩, ⟨rfl, ?_⟩, rfl⟩)
  exact fun h0 ↦ hw ((toDual ℝ E).map_eq_zero_iff.1 h0)

/-! ### Closedness of the wave front set -/

/-- **The wave front set is closed** in the complement of the zero section of the cotangent
bundle. -/
theorem isOpen_diff_waveFrontSet (T : BundleTest I F V →L_c[ℝ] 𝕜) :
    IsOpen (zeroSectionCompl (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) \
      waveFrontSet I T) :=
  isOpen_diff_microlocalSingularSet isInvariantMicrolocalRegularity_isMicrolocallySmoothAt T

/-! ### Multiplication by smooth functions -/

section SmulLeft

/-- A smooth multiple `f T` of a functional microlocally smooth at a covector `ξ` is microlocally
smooth at `ξ`. -/
theorem IsMicrolocallySmoothAt.smulLeftDualCLM {T : BundleTest I F V →L_c[ℝ] 𝕜} {x : M}
    {ξ : TangentSpace I x →L[ℝ] ℝ} (h : IsMicrolocallySmoothAt T x ξ) (f : C^∞⟮I, M; ℝ⟯) :
    IsMicrolocallySmoothAt (smulLeftDualCLM f T) x ξ :=
  IsMicrolocallyAt.smulLeftDualCLM isInvariantMicrolocalRegularity_isMicrolocallySmoothAt h f

/-- Where `f` does not vanish, a smooth multiple `f T` is microlocally smooth exactly where `T`
is. -/
theorem isMicrolocallySmoothAt_smulLeftDualCLM_iff {T : BundleTest I F V →L_c[ℝ] 𝕜} {x : M}
    {ξ : TangentSpace I x →L[ℝ] ℝ} {f : C^∞⟮I, M; ℝ⟯} (hfx : f x ≠ 0) :
    IsMicrolocallySmoothAt (smulLeftDualCLM f T) x ξ ↔ IsMicrolocallySmoothAt T x ξ :=
  isMicrolocallyAt_smulLeftDualCLM_iff isInvariantMicrolocalRegularity_isMicrolocallySmoothAt hfx

/-- On a manifold without boundary, a smooth multiple `f T` is microlocally smooth at every
covector at a point outside the support of `f`. -/
theorem isMicrolocallySmoothAt_smulLeftDualCLM_of_notMem_tsupport [I.Boundaryless]
    (T : BundleTest I F V →L_c[ℝ] 𝕜) {f : C^∞⟮I, M; ℝ⟯} {x : M} (hx : x ∉ tsupport f)
    (ξ : TangentSpace I x →L[ℝ] ℝ) :
    IsMicrolocallySmoothAt (smulLeftDualCLM f T) x ξ :=
  isMicrolocallyAt_smulLeftDualCLM_of_notMem_tsupport _
    isInvariantMicrolocalRegularity_isMicrolocallySmoothAt T hx ξ

/-- **Smooth multiplication** (Hörmander I, §8.1 and §8.2). On a manifold without boundary, the
wave front set of a smooth multiple `f T` lies in the wave front set of `T`, over the support of
`f`. -/
theorem waveFrontSet_smulLeftDualCLM_subset [I.Boundaryless] (f : C^∞⟮I, M; ℝ⟯)
    (T : BundleTest I F V →L_c[ℝ] 𝕜) :
    waveFrontSet I (smulLeftDualCLM f T) ⊆ waveFrontSet I T ∩ {p | p.proj ∈ tsupport f} :=
  microlocalSingularSet_smulLeftDualCLM_subset
    isInvariantMicrolocalRegularity_isMicrolocallySmoothAt f T

/-- Over the points where `f` does not vanish, a smooth multiple `f T` has the same wave front set
as `T`. -/
theorem mem_waveFrontSet_smulLeftDualCLM_iff {T : BundleTest I F V →L_c[ℝ] 𝕜}
    {f : C^∞⟮I, M; ℝ⟯} {p : CotangentBundle I M} (hf : f p.proj ≠ 0) :
    p ∈ waveFrontSet I (smulLeftDualCLM f T) ↔ p ∈ waveFrontSet I T :=
  mem_microlocalSingularSet_smulLeftDualCLM_iff
    isInvariantMicrolocalRegularity_isMicrolocallySmoothAt hf

/-- Multiplying by a smooth function that vanishes nowhere over the wave front set does not change
the wave front set. -/
theorem waveFrontSet_smulLeftDualCLM_of_forall_mem_ne_zero {f : C^∞⟮I, M; ℝ⟯}
    (T : BundleTest I F V →L_c[ℝ] 𝕜) (hf : ∀ p ∈ waveFrontSet I T, f p.proj ≠ 0) :
    waveFrontSet I (smulLeftDualCLM f T) = waveFrontSet I T :=
  microlocalSingularSet_smulLeftDualCLM_of_forall_mem_ne_zero
    isInvariantMicrolocalRegularity_isMicrolocallySmoothAt T hf

/-- Multiplying by a smooth function that vanishes nowhere does not change the wave front set. -/
theorem waveFrontSet_smulLeftDualCLM_of_ne_zero {f : C^∞⟮I, M; ℝ⟯}
    (T : BundleTest I F V →L_c[ℝ] 𝕜) (hf : ∀ x, f x ≠ 0) :
    waveFrontSet I (smulLeftDualCLM f T) = waveFrontSet I T :=
  microlocalSingularSet_smulLeftDualCLM_of_ne_zero
    isInvariantMicrolocalRegularity_isMicrolocallySmoothAt T hf

end SmulLeft

end TauCeti.BundleTest

/-! ### Components of a functional on a bundle with fibre `ℂ` -/

namespace Bundle.Trivialization

open TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace ℂ V)]
  [FiberBundle ℂ V] [VectorBundle ℝ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V I] [IsManifold I ∞ M]
  {t : Trivialization ℂ (π ℂ V)} [MemTrivializationAtlas t] {c : OpenPartialHomeomorph M E}
  {hc : ContMDiffOn I 𝓘(ℝ, E) ∞ c c.source} {hct : c.source ⊆ t.baseSet}

/-- Every component of a real functional `T` in a chart and a frame of a bundle with fibre `ℂ` is
microlocally smooth at `(y, η)` exactly when its complex component `S₁ - i Sᵢ` is microlocally
smooth at `(y, η)` and at `(y, -η)`: the components are real, and complex conjugation reflects
covectors. -/
theorem forall_isMicrolocallySmoothAt_chartComponent_iff {T : BundleTest I ℂ V →L_c[ℝ] ℝ}
    {y η : E} :
    (∀ v, (t.chartComponent c hc hct T v).IsMicrolocallySmoothAt y η) ↔
      (t.complexChartComponent c hc hct T).IsMicrolocallySmoothAt y η ∧
        (t.complexChartComponent c hc hct T).IsMicrolocallySmoothAt y (-η) := by
  constructor
  · intro h
    have h' (v : ℂ) : (t.chartComponent c hc hct T v).IsMicrolocallySmoothAt y (-η) := by
      rw [← isMicrolocallySmoothAt_conj_iff, mapCLM_conj_chartComponent _ _ _ _ (by simp)]
      exact h v
    rw [complexChartComponent_def]
    exact ⟨(h 1).add ((h Complex.I).smul _), (h' 1).add ((h' Complex.I).smul _)⟩
  · rintro ⟨h, h'⟩ v
    rw [chartComponent_eq_mapCLM_smul_complexChartComponent, mapCLM_ofRealCLM_comp_reCLM]
    refine ((h.smul v).add ?_).smul _
    rw [isMicrolocallySmoothAt_conj_iff]
    exact h'.smul v

end Bundle.Trivialization
