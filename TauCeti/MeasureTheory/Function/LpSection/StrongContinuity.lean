/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.LpSection.BundleMap
public import TauCeti.MeasureTheory.Function.LpSection.Dense
import TauCeti.Topology.VectorBundle.Riemannian.Hermitian.Convergence

/-!
# Strong continuity of transport along continuous families of bundle maps

Let `E → M` and `E' → N` be vector bundles with continuous fibre norms, and let
`A g y : E (ψ g y) →ₗᵢ[𝕜] E' y` be a family of isometric bundle maps, depending on a parameter `g`
in a topological space `G`, each covering a measure-preserving map `ψ g : (N, ν) → (M, μ)`.
Transport along `A g` is a linear isometry `U g : Lᵖ(E, μ) → Lᵖ(E', ν)`,
`(U g s)(y) = A g y (s (ψ g y))` (`TauCeti.LpSection.compBundleMapₗᵢ`). This file proves that it
depends continuously on `g` in the strong operator topology, for `p < ∞`, when the family varies
continuously: `(f, g) ↦ U g f` is jointly continuous
(`TauCeti.LpSection.continuous_compBundleMapₗᵢ`), so in particular every orbit `g ↦ U g f` is
continuous (`TauCeti.LpSection.continuous_compBundleMapₗᵢ_apply`).

The base `M` is a finite-dimensional manifold and `E` a smooth bundle, so that compactly supported
smooth sections are dense in `Lᵖ(E, μ)` (`TauCeti.LpSection.denseRange_ofCompactlySupported`). The
base `N` is compact and `ν` finite. The continuity of the family is asked in the form in which it is
used and in which a continuous group action supplies it: transporting a continuous section `s` of
`E` gives a continuous family of vectors `(g, y) ↦ A g y (s (ψ g y)) ∈ E' y`.

For a topological group `G` acting continuously on a smooth bundle over a compact manifold,
preserving a finite measure and a continuous Hermitian metric, the operators `U g` are the
unitaries of the `L²`-section action, and this is its strong continuity. The restriction `p < ∞`
is needed: for the translations of the circle `ℝ / ℤ` acting on the trivial line, the indicator
function of an arc moves at constant distance `1` in `L^∞` under every nonzero translation small
enough.

## The argument

Each `U g` is an isometry, so the maps `f ↦ U g f` are uniformly Lipschitz, and joint continuity
follows from continuity of the orbits `g ↦ U g s` of a dense set of `s`
(`continuous_prod_of_dense_continuous_lipschitzWith`), the compactly supported smooth sections.
This is the argument of Mathlib's `MeasureTheory.Lp.compMeasurePreserving_continuous` for
composition of functions with measure-preserving maps, whose dense set is the simple functions.
For a compactly supported smooth `s`, the transports `(g, y) ↦ A g y (s (ψ g y))` form a jointly
continuous family of sections over the compact `N`, and the classes of such a family are continuous
in `Lᵖ` (`TauCeti.LpSection.continuous_of_ae_eq`): it converges uniformly in the fibre norm
(`Continuous.eventually_forall_norm_sub_lt`), and a uniform bound gives an `Lᵖ` bound since `ν` is
finite (`TauCeti.LpSection.norm_le_of_ae_bound`).

## Main results

* `TauCeti.LpSection.continuous_of_ae_eq`: the classes of a jointly continuous family of sections
  over a compact base form a continuous family in `Lᵖ`.
* `TauCeti.LpSection.continuous_compBundleMapₗᵢ`: joint continuity of `(f, g) ↦ U g f`.
* `TauCeti.LpSection.continuous_compBundleMapₗᵢ_apply`: strong continuity, `g ↦ U g f` is
  continuous for every `f`.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968), §2
  and §6 (the action of a compact group on the sections of an equivariant bundle).
-/

public section

noncomputable section

open Bundle MeasureTheory Set Filter Topology
open scoped ENNReal Manifold ContDiff

namespace TauCeti.LpSection

section Continuity

variable {𝕜 B F : Type*} [RCLike 𝕜] [TopologicalSpace B] [CompactSpace B] [MeasurableSpace B]
  [OpensMeasurableSpace B] [SecondCountableTopology B] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace 𝕜 (E x)] [FiberBundle F E] [VectorBundle 𝕜 F E] [ContinuousFiberNorm F E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure B} [IsFiniteMeasure μ] {G : Type*} [TopologicalSpace G]

/-- **The classes of a jointly continuous family of sections are continuous in `Lᵖ`.** Over a
compact base with a finite measure, if `(g, x) ↦ f g x` is jointly continuous as a map into the
total space and `u g` is the class of `f g` in `Lᵖ(E, μ)`, then `g ↦ u g` is continuous. -/
theorem continuous_of_ae_eq {f : G → ∀ x, E x}
    (hf : Continuous fun q : G × B ↦ TotalSpace.mk' F q.2 (f q.1 q.2))
    {u : G → LpSection 𝕜 F E p μ} (hu : ∀ g, ∀ᵐ x ∂μ, u g x = f g x) : Continuous u := by
  refine continuous_iff_continuousAt.2 fun g₀ ↦ Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  set C : ℝ := ((measureUnivNNReal μ ^ p.toReal⁻¹ : NNReal) : ℝ)
  have hε' : 0 < ε / (C + 1) := div_pos hε (by positivity)
  filter_upwards [hf.eventually_forall_norm_sub_lt 𝕜 g₀ hε'] with g hg
  rw [dist_eq_norm]
  calc ‖u g - u g₀‖ ≤ C * (ε / (C + 1)) := by
        refine norm_le_of_ae_bound _ hε'.le ?_
        filter_upwards [coeFn_sub (u g) (u g₀), hu g, hu g₀] with x h₁ h₂ h₃
        rw [h₁, h₂, h₃]
        exact (hg x).le
    _ < ε := by
        rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
        nlinarith

end Continuity

variable {𝕜 M N F F' EM HM : Type*} [RCLike 𝕜]
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F] [FiniteDimensional 𝕜 F]
  {E : M → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace 𝕜 (E x)] [∀ x, Module ℝ (E x)] [FiberBundle F E] [VectorBundle 𝕜 F E]
  [VectorBundle ℝ F E] [ContMDiffVectorBundle ∞ F E I] [ContinuousFiberNorm F E]
  [TopologicalSpace N] [CompactSpace N] [MeasurableSpace N] [OpensMeasurableSpace N]
  [SecondCountableTopology N]
  [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {E' : N → Type*} [TopologicalSpace (TotalSpace F' E')] [∀ y, NormedAddCommGroup (E' y)]
  [∀ y, NormedSpace 𝕜 (E' y)] [FiberBundle F' E'] [VectorBundle 𝕜 F' E']
  [ContinuousFiberNorm F' E']
  {μ : Measure M} {ν : Measure N} [IsFiniteMeasure ν]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {G : Type*} [TopologicalSpace G] {ψ : G → N → M} (hψ : ∀ g, MeasurePreserving (ψ g) ν μ)
  {A : ∀ g y, E (ψ g y) →ₗᵢ[𝕜] E' y}
  (hA : ∀ g, IsContinuousBundleMap 𝕜 F F' (ψ g) fun y ↦ (A g y).toContinuousLinearMap)

variable (I) in
include I hψ in
/-- **Joint continuity of transport along a continuous family of bundle maps.** Let
`A g y : E (ψ g y) →ₗᵢ[𝕜] E' y` be isometric bundle maps continuous in charts, covering
measure-preserving maps `ψ g` from `(N, ν)` to `(M, μ)`, for `g` in a topological space `G`, with
`N` compact and `ν` finite. If transporting any continuous section `s` of `E` gives a continuous
family of vectors `(g, y) ↦ A g y (s (ψ g y))`, then for `p < ∞` the transport
`(f, g) ↦ (y ↦ A g y (f (ψ g y)))` is jointly continuous from `Lᵖ(E, μ) × G` to `Lᵖ(E', ν)`. -/
theorem continuous_compBundleMapₗᵢ (hp : p ≠ ⊤)
    (hcont : ∀ s : ∀ x, E x, Continuous (fun x ↦ TotalSpace.mk' F x (s x)) →
      Continuous fun q : G × N ↦ TotalSpace.mk' F' q.2 (A q.1 q.2 (s (ψ q.1 q.2)))) :
    Continuous fun q : LpSection 𝕜 F E p μ × G ↦
      compBundleMapₗᵢ p (hψ q.2) (A q.2) (hA q.2) q.1 := by
  refine continuous_iff_continuousAt.2 fun q ↦ ?_
  -- `μ` is the image of the finite measure `ν` under `ψ q.2`, hence finite.
  have : IsFiniteMeasure μ := (hψ q.2).map_eq ▸ ν.isFiniteMeasure_map (ψ q.2)
  refine Continuous.continuousAt ?_
  refine continuous_prod_of_dense_continuous_lipschitzWith _ 1
    (denseRange_ofCompactlySupported (I := I) hp) ?_ fun g ↦
      (compBundleMapₗᵢ p (hψ g) (A g) (hA g)).isometry.lipschitzWith
  rintro _ ⟨s, rfl⟩
  have hfs : ∀ᵐ x ∂μ, ofCompactlySupported 𝕜 I p μ s x = s.val x := coeFn_ofCompactlySupported s
  refine continuous_of_ae_eq (f := fun g y ↦ A g y (s.val (ψ g y)))
    (hcont s.val s.val.contMDiff.continuous) fun g ↦ ?_
  filter_upwards [coeFn_compBundleMapₗᵢ (p := p) (hψ g) (hA g) (ofCompactlySupported 𝕜 I p μ s),
    (hψ g).quasiMeasurePreserving.ae hfs] with y h₁ h₂
  rw [h₁, h₂]

variable (I) in
include I hψ in
/-- **Strong continuity of transport along a continuous family of bundle maps.** Under the
hypotheses of `TauCeti.LpSection.continuous_compBundleMapₗᵢ`, for `p < ∞` the transport of every
`f ∈ Lᵖ(E, μ)` along `A g` depends continuously on `g`. For a topological group acting
continuously on a smooth bundle over a compact manifold, preserving a finite measure and a
Hermitian metric, this is the strong continuity of the induced unitary action on `L²` sections. -/
theorem continuous_compBundleMapₗᵢ_apply (hp : p ≠ ⊤)
    (hcont : ∀ s : ∀ x, E x, Continuous (fun x ↦ TotalSpace.mk' F x (s x)) →
      Continuous fun q : G × N ↦ TotalSpace.mk' F' q.2 (A q.1 q.2 (s (ψ q.1 q.2))))
    (f : LpSection 𝕜 F E p μ) :
    Continuous fun g ↦ compBundleMapₗᵢ p (hψ g) (A g) (hA g) f :=
  (continuous_compBundleMapₗᵢ I hψ hA hp hcont).comp (continuous_const.prodMk continuous_id)

end TauCeti.LpSection
