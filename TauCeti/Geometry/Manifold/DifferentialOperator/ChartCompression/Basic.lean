/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.TestFunction
public import TauCeti.Geometry.Manifold.Algebra.ComplexSmoothFunctions
public import TauCeti.Geometry.Manifold.DifferentialOperator.PrincipalSymbol.Basic
public import TauCeti.Geometry.Manifold.PullbackGroupoid
import TauCeti.Algebra.GroupWithZero.Indicator
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Geometry.Manifold.ContMDiff.Chart.Cutoff
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension
import TauCeti.Geometry.Manifold.IsManifold.MaximalAtlas
import TauCeti.Geometry.Manifold.MFDeriv.Localized
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Geometry.Manifold.PartitionOfUnity.Square
import TauCeti.Geometry.Manifold.VectorBundle.Section.TestFunction
import TauCeti.Topology.OpenPartialHomeomorph.Basic

/-!
# Differential operators on a manifold, compressed to a chart

Let `M` be a manifold modelled on a real normed space `E`, and let `e` be a chart of its maximal
smooth atlas. An operator `D` on the smooth functions `C^∞(M)` is read in the chart through two
cutoffs `φ` and `ψ` with compact supports in the chart target: its **chart compression** is the
operator

`f ↦ φ · (D ((ψ f) ∘ e)) ∘ e⁻¹`

on the smooth functions `C^∞(E)` (`OpenPartialHomeomorph.chartCompression`). Here `(ψ f) ∘ e` is
extended by zero outside the chart source (`OpenPartialHomeomorph.cutoffPullback`), and
`φ · (h ∘ e⁻¹)` vanishes outside the chart target (`OpenPartialHomeomorph.cutoffPushforward`).
Compressions are how an operator on a manifold is described in local coordinates: an operator on
`M` is pseudodifferential when all its chart compressions are quantizations of symbols modulo
smoothing operators (Hörmander III, §18.1), and a differential operator is identified with the
quantization of its polynomial symbol in every chart.

This file shows that compression preserves Grothendieck's differential operators
(`TauCeti.differentialOperators`, defined by iterated commutators with multiplication operators,
with no continuity assumed) and computes their principal symbols:

* `OpenPartialHomeomorph.chartCompression_mem_differentialOperators`: the chart compression of a
  differential operator of order at most `m` on `C^∞(M)` is a differential operator of order at
  most `m` on `C^∞(E)`. Indeed, if a cutoff `χ` equals `1` near the supports of `φ` and `ψ`, then
  multiplication by `g ∈ C^∞(E)` is intertwined by the pullback and the pushforward with
  multiplication by `(χ g) ∘ e`, so the commutator of the compression with `g` is the compression
  of the commutator of `D` with `(χ g) ∘ e`
  (`OpenPartialHomeomorph.smulCommutator_pow_chartCompression`,
  `TauCeti.comp_comp_mem_differentialOperators`).
* `OpenPartialHomeomorph.smoothPrincipalSymbol_chartCompressionDifferentialOperators`: at a point
  `x` of the chart target, the principal symbol of the compression at a covector `η` is
  `φ(x) ψ(x) σ(D)(e⁻¹ x)(η ∘ de)`: the principal symbol transforms as a function on the cotangent
  bundle, multiplied by the cutoffs.
* `OpenPartialHomeomorph.complexChartCompression_conj`: for a diffeomorphism `Φ : M → N`, the chart
  compression in a chart `e` of `M` of the transport `f ↦ (D (f ∘ Φ⁻¹)) ∘ Φ` of an operator `D` on
  `N` is the chart compression of `D` in the chart `e ∘ Φ⁻¹` of `N`, by the same cutoffs.
* `OpenPartialHomeomorph.complexChartCompression_intrinsicConj`: the chart compression of the
  conjugate `f ↦ conj (D (conj f))` of an operator is the conjugate of its chart compression,
  since the cutoffs are real.

## Main definitions

* `OpenPartialHomeomorph.cutoffPullback`: `f ↦ (ψ f) ∘ e`, extended by zero, as a linear map
  `C^∞(E) → C^∞(M)`.
* `OpenPartialHomeomorph.cutoffPushforward`: `h ↦ φ · (h ∘ e⁻¹)`, as a linear map
  `C^∞(M) → C^∞(E)`.
* `OpenPartialHomeomorph.chartCompression`: the chart compression of an operator on `C^∞(M)`.
* `OpenPartialHomeomorph.chartCompressionDifferentialOperators`: the chart compression of
  differential operators of order at most `m`.
* `OpenPartialHomeomorph.complexCutoffPullback`, `OpenPartialHomeomorph.complexCutoffPushforward`
  and `OpenPartialHomeomorph.complexChartCompression`: the same constructions for complex-linear
  operators on complex-valued smooth functions, through which pseudodifferential operators on `M`
  are read in charts.

## Main results

* `IsCompact.exists_sum_cutoffPullback_eq_one`: a compact set has finitely many cutoffs in preferred
  charts whose pullbacks sum to `1` on it, through which operators on `M` are assembled from
  operators in charts.
* `IsCompact.exists_sum_cutoffPullback_eq_one_of_mem_source`: the same for prescribed charts around
  every point of the compact set, with supports in prescribed neighbourhoods.
* `IsCompact.exists_sum_cutoffPullback_eq_one_and_nested_cutoffs`: the same in charts of a family
  covering the compact set, together with two further cutoffs in each chart, each equal to `1` near
  the support of the previous one.
* `TauCeti.compactSpace_of_forall_sum_cutoffPullback_eq_one`: conversely, a manifold with finitely
  many chart cutoffs whose pullbacks sum to `1` everywhere is compact.
* `TauCeti.exists_mem_tsupport_of_sum_cutoffPullback_eq_one`: a point at which finitely many chart
  cutoff pullbacks sum to `1` lies over the support of one of the cutoffs.
* `TauCeti.exists_locallyFinite_finsum_sq_cutoffPullback_eq_one`: a Hausdorff σ-compact manifold
  has a locally finite family of cutoffs in preferred charts whose pullbacks have squares summing
  to `1` everywhere, through which operators on a noncompact manifold are assembled symmetrically.
* `TauCeti.exists_locallyFinite_finsum_sq_cutoffPullback_eq_one_and_eq_one_on_tsupport`: the
  same in charts of the maximal atlas, together with cutoffs equal to `1` on the supports of the
  square partition.
* `TauCeti.exists_locallyFinite_finsum_cutoffPullback_eq_one`: a Hausdorff σ-compact manifold has
  cutoffs in preferred charts whose pullbacks sum to `1` everywhere, inside open sets of the chart
  targets whose chart preimages form a locally finite family, so that cutoffs equal to `1` near
  their supports can be chosen with locally finite supports too.
* `TauCeti.exists_locallyFinite_finsum_cutoffPullback_eq_one_of_mem_source`,
  `TauCeti.exists_locallyFinite_finsum_sq_cutoffPullback_eq_one_of_mem_source`: the same, and its
  square counterpart, for prescribed charts around every point.
* `TauCeti.exists_locallyFinite_finsum_complexCutoffPullback_eq_one_of_mem_source`: prescribed
  charts around every point carry cutoffs `φᵢ` whose complex pullbacks add up to `1` and cutoffs
  `ψᵢ` equal to `1` near their supports, with locally finite chart preimages, as patched
  quantizations of pseudodifferential operators need.
* `TauCeti.exists_sum_complexCutoffPullback_eq_one`: on a compact manifold, prescribed charts
  around every point carry finitely many cutoffs whose pullbacks are nonnegative and add up to `1`.
* `TauCeti.exists_forall_apply_eq_sum_complexCutoffPullback_mul_apply_mul`: on a compact manifold,
  every complex-linear operator `P` is a finite sum `∑ᵢⱼ φᵢⱼ P ψᵢⱼ` of compressions by cutoffs in
  charts of the maximal atlas, the same charts and cutoffs serving for every `P`.
* `OpenPartialHomeomorph.complexChartCompression_congr`: two charts with the same inverse on the
  supports of the cutoffs give the same chart compressions.
* `OpenPartialHomeomorph.complexChartCompression_mulLeft_comp_of_eqOn_one`: multiplying an operator
  on the left by a function equal to `1` on the support of the output cutoff does not change its
  chart compression.
* `OpenPartialHomeomorph.complexChartCompression_comp_apply`: the compression of a composition
  `A ∘ B` is the compression of `A` after that of `B`, through a cutoff equal to `1` where the
  outputs of `B` live.

## References

* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, §8.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1.
* R. Melrose, *Introduction to Microlocal Analysis*, §5.3.
* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer,
  1993, §19.
-/

public section

noncomputable section

open Set Filter Topology TauCeti
open scoped ContDiff Manifold Distributions

namespace OpenPartialHomeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [T2Space M]
  {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)

include he

/-! ### Pulling back and pushing forward through a chart -/

/-- **Pulling a function on a chart back to the manifold.** For a cutoff `ψ` with compact support
in the target of the chart `e`, the smooth function on `M` equal to `(ψ f) ∘ e` on the chart source
and to `0` elsewhere, as a linear map `C^∞(E) → C^∞(M)` in `f`. -/
def cutoffPullback (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) :
    C^∞⟮𝓘(ℝ, E), E; ℝ⟯ →ₗ[ℝ] C^∞⟮𝓘(ℝ, E), M; ℝ⟯ where
  toFun f := ⟨e.source.indicator ((fun y ↦ ψ y * f y) ∘ e),
    -- The extended chart `e.extend 𝓘(ℝ, E)` is `e` by definition.
    e.contMDiff_indicator_comp_extend he
      (ψ.contDiff.mul (contMDiff_iff_contDiff.1 f.contMDiff)) ψ.hasCompactSupport.mul_right
      (by rw [extend_target', modelWithCornersSelf_coe, image_id]
          exact tsupport_mul_subset_left.trans ψ.tsupport_subset)⟩
  map_add' f g := by
    ext x
    -- The anonymous constructor elaborates to a bare subtype, so `ContMDiffMap.coe_add` cannot
    -- rewrite it; `change` unfolds the coercions of `⟨u, _⟩` to `u` and of sums to pointwise sums.
    change e.source.indicator ((fun y ↦ ψ y * (f + g) y) ∘ e) x =
      e.source.indicator ((fun y ↦ ψ y * f y) ∘ e) x +
        e.source.indicator ((fun y ↦ ψ y * g y) ∘ e) x
    by_cases hx : x ∈ e.source <;> simp [hx, mul_add]
  map_smul' c f := by
    ext x
    -- As for `map_add'`, with scalar multiples evaluated pointwise.
    change e.source.indicator ((fun y ↦ ψ y * (c • f) y) ∘ e) x =
      c * e.source.indicator ((fun y ↦ ψ y * f y) ∘ e) x
    by_cases hx : x ∈ e.source <;> simp [hx, mul_left_comm]

theorem cutoffPullback_apply_of_mem (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (f : C^∞⟮𝓘(ℝ, E), E; ℝ⟯) {x : M} (hx : x ∈ e.source) :
    e.cutoffPullback he ψ f x = ψ (e x) * f (e x) :=
  indicator_of_mem hx _

theorem cutoffPullback_apply_of_notMem (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (f : C^∞⟮𝓘(ℝ, E), E; ℝ⟯) {x : M} (hx : x ∉ e.source) :
    e.cutoffPullback he ψ f x = 0 :=
  indicator_of_notMem hx _

/-- On the chart source, the pullback of the constant function `1` is the cutoff read through the
chart. -/
@[simp]
theorem cutoffPullback_one_apply_of_mem (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) {x : M}
    (hx : x ∈ e.source) : e.cutoffPullback he ψ 1 x = ψ (e x) := by
  rw [cutoffPullback_apply_of_mem he _ _ hx, ContMDiffMap.coe_one, Pi.one_apply, mul_one]

/-- The pullback `(ψ f) ∘ e` is supported in the image of the support of `ψ` under the inverse of
the chart. -/
theorem tsupport_cutoffPullback_subset (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (f : C^∞⟮𝓘(ℝ, E), E; ℝ⟯) : tsupport (e.cutoffPullback he ψ f) ⊆ e.symm '' tsupport ψ :=
  e.tsupport_subset_symm_image_tsupport ψ
    (fun x hx h ↦ by rw [cutoffPullback_apply_of_mem he _ _ hx, h, zero_mul])
    fun _ hx ↦ cutoffPullback_apply_of_notMem he _ _ hx

/-- The pullback `ψ ∘ e` of a cutoff, extended by `0`, is supported exactly in the image of the
support of `ψ` under the inverse of the chart. -/
@[simp]
theorem tsupport_cutoffPullback_one (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) :
    tsupport (e.cutoffPullback he ψ 1) = e.symm '' tsupport ψ := by
  refine subset_antisymm (e.tsupport_cutoffPullback_subset he ψ 1) ?_
  rintro _ ⟨y, hy, rfl⟩
  -- `e⁻¹` is continuous on the chart target and maps the support of `ψ` into that of `ψ ∘ e`.
  refine closure_mono ?_ ((e.continuousAt_symm (ψ.tsupport_subset hy)).continuousWithinAt
    |>.mem_closure_image hy)
  rintro _ ⟨z, hz, rfl⟩
  have hzt : z ∈ e.target := ψ.tsupport_subset (subset_tsupport _ hz)
  rwa [Function.mem_support, cutoffPullback_one_apply_of_mem he _ (e.map_target hzt),
    e.right_inv hzt]

/-- **A function equal to `1` over two tests.** For tests `φ` and `ψ` of any orders with compact
supports in the target of the chart `e`, some smooth function `ρ` on `M`, supported in the chart
source, equals `1` at `e⁻¹ y` for every `y` in the supports of `φ` and `ψ`. Such a `ρ` turns a
trivialization over the chart source into cut-off frames which are frames over these supports. -/
theorem exists_tsupport_subset_source_and_eq_one {F G : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {m n : ℕ∞}
    (φ : 𝓓^{m}(⟨e.target, e.open_target⟩, F)) (ψ : 𝓓^{n}(⟨e.target, e.open_target⟩, G)) :
    ∃ ρ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯, tsupport ρ ⊆ e.source ∧
      ∀ y ∈ tsupport φ ∪ tsupport ψ, ρ (e.symm y) = 1 := by
  obtain ⟨χ, hχ⟩ :=
    TestFunction.exists_eventually_eq_one_nhdsSet_tsupport_union (n := ⊤) φ ψ
  refine ⟨e.cutoffPullback he χ 1, ?_, fun y hy ↦ ?_⟩
  · rw [tsupport_cutoffPullback_one]
    rintro _ ⟨y, hy, rfl⟩
    exact e.map_target (χ.tsupport_subset hy)
  · have hyt : y ∈ e.target := (union_subset φ.tsupport_subset ψ.tsupport_subset) hy
    rw [cutoffPullback_one_apply_of_mem he _ (e.map_target hyt), e.right_inv hyt]
    exact hχ.self_of_nhdsSet y hy

omit he [ChartedSpace E M] [T2Space M] in
/-- **A chart cutoff equal to `1` over a compact set.** For a compact subset `K` of the source of
the chart `e`, some cutoff `Φ` with compact support in the chart target equals `1` at `e p` for
every `p ∈ K`. -/
theorem exists_testFunction_forall_mem_eq_one [FiniteDimensional ℝ E] {K : Set M}
    (hK : IsCompact K) (hKe : K ⊆ e.source) :
    ∃ Φ : 𝓓(⟨e.target, e.open_target⟩, ℝ), ∀ p ∈ K, Φ (e p) = 1 := by
  obtain ⟨Φ, hΦ1, -⟩ := TestFunction.exists_eventually_eq_one (n := ⊤)
    (Ω := ⟨e.target, e.open_target⟩) (hK.image_of_continuousOn (e.continuousOn.mono hKe))
    (image_subset_iff.2 fun p hp ↦ e.map_source (hKe hp))
  exact ⟨Φ, fun p hp ↦ hΦ1.self_of_nhdsSet _ (mem_image_of_mem _ hp)⟩

/-- **Pushing a function on the manifold forward to a chart.** For a cutoff `φ` with compact
support in the target of the chart `e`, the smooth function `φ · (h ∘ e⁻¹)` on `E`, which vanishes
outside the chart target, as a linear map `C^∞(M) → C^∞(E)` in `h`. -/
def cutoffPushforward (φ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) :
    C^∞⟮𝓘(ℝ, E), M; ℝ⟯ →ₗ[ℝ] C^∞⟮𝓘(ℝ, E), E; ℝ⟯ where
  toFun h := ⟨fun y ↦ φ y * h (e.symm y), by
    simpa only [smul_eq_mul, Function.comp_apply] using
      ContMDiffOn.contMDiff_smul_of_tsupport_subset
        (h.contMDiff.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)) e.open_target
        φ.contDiff.contMDiff.contMDiffOn φ.tsupport_subset⟩
  map_add' g h := by
    ext y
    -- As for `cutoffPullback`, `change` unfolds the coercions of the anonymous constructors.
    change φ y * (g + h) (e.symm y) = φ y * g (e.symm y) + φ y * h (e.symm y)
    rw [ContMDiffMap.coe_add, Pi.add_apply, mul_add]
  map_smul' c h := by
    ext y
    change φ y * (c • h) (e.symm y) = c * (φ y * h (e.symm y))
    rw [ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm]

omit [T2Space M] in
@[simp]
theorem cutoffPushforward_apply (φ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (h : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (y : E) :
    e.cutoffPushforward he φ h y = φ y * h (e.symm y) :=
  (rfl)

omit [T2Space M] in
/-- The pushforward `φ · (h ∘ e⁻¹)` is smooth as a function on `E`. -/
theorem contDiff_cutoffPushforward (φ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (h : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) : ContDiff ℝ ∞ (e.cutoffPushforward he φ h : E → ℝ) :=
  contMDiff_iff_contDiff.1 (e.cutoffPushforward he φ h).contMDiff

omit [T2Space M] in
/-- The pushforward `φ · (h ∘ e⁻¹)` has compact support, contained in that of `φ`. -/
theorem hasCompactSupport_cutoffPushforward (φ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (h : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) : HasCompactSupport (e.cutoffPushforward he φ h : E → ℝ) :=
  funext (e.cutoffPushforward_apply he φ h) ▸ φ.hasCompactSupport.mul_right

/-- Near a point `x` of the chart source such that the cutoff `θ` is `1` near `e x`, the pullback
`(θ g) ∘ e` is `g ∘ e`. -/
theorem cutoffPullback_eventuallyEq {θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} {x : M}
    (hx : x ∈ e.source) (hθ : (θ : E → ℝ) =ᶠ[𝓝 (e x)] 1) (g : C^∞⟮𝓘(ℝ, E), E; ℝ⟯) :
    (e.cutoffPullback he θ g : M → ℝ) =ᶠ[𝓝 x] (g : E → ℝ) ∘ e := by
  filter_upwards [e.open_source.mem_nhds hx, (e.continuousAt hx).eventually hθ] with x' hx' hθx'
  rw [cutoffPullback_apply_of_mem he _ _ hx', Function.comp_apply, hθx', Pi.one_apply, one_mul]

/-- Near a point `y` of the chart target such that the cutoff `θ` is `1` near `y`, the pullback
`(θ g) ∘ e` read through the chart is `g`. -/
theorem cutoffPullback_comp_symm_eventuallyEq {θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} {y : E}
    (hy : y ∈ e.target) (hθ : (θ : E → ℝ) =ᶠ[𝓝 y] 1) (g : C^∞⟮𝓘(ℝ, E), E; ℝ⟯) :
    (e.cutoffPullback he θ g : M → ℝ) ∘ e.symm =ᶠ[𝓝 y] g := by
  filter_upwards [e.open_target.mem_nhds hy, hθ] with z hz hθz
  rw [Function.comp_apply, cutoffPullback_apply_of_mem he _ _ (e.map_target hz), e.right_inv hz,
    hθz, Pi.one_apply, one_mul]

omit [T2Space M] in
/-- Near a point `y` such that the cutoff `θ` is `1` near `y`, the pushforward `θ · (h ∘ e⁻¹)` is
`h ∘ e⁻¹`. -/
theorem cutoffPushforward_eventuallyEq {θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} {y : E}
    (hθ : (θ : E → ℝ) =ᶠ[𝓝 y] 1) (h : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) :
    (e.cutoffPushforward he θ h : E → ℝ) =ᶠ[𝓝 y] (h : M → ℝ) ∘ e.symm := by
  filter_upwards [hθ] with z hz
  rw [cutoffPushforward_apply, hz, Pi.one_apply, one_mul, Function.comp_apply]

/-- **Functions supported in a chart are cutoffs.** A smooth function `g` on `M` with compact
support in the chart source is the pullback `ρ ∘ e`, extended by `0`, of a cutoff `ρ` with compact
support in the chart target. This turns a partition of unity subordinate to chart sources into
cutoffs in the charts. -/
theorem exists_cutoffPullback_one_eq {g : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    (hgc : HasCompactSupport g) (hg : tsupport g ⊆ e.source) :
    ∃ ρ : 𝓓(⟨e.target, e.open_target⟩, ℝ), e.cutoffPullback he ρ 1 = g := by
  obtain ⟨ρ, -, hρ⟩ :=
    exists_testFunction_apply_eq (contMDiffOn_symm_of_mem_maximalAtlas he) hgc hg
  refine ⟨ρ, ?_⟩
  ext p
  by_cases hp : p ∈ e.source
  · rw [cutoffPullback_one_apply_of_mem he _ hp, hρ p hp]
  · rw [cutoffPullback_apply_of_notMem he _ _ hp,
      image_eq_zero_of_notMem_tsupport fun h ↦ hp (hg h)]

/-- **A cutoff around a chart region.** Given a test `ψ` of any order on the chart target
and a neighbourhood `O` of `e⁻¹(supp ψ)`, there is a smooth function `ρ` on `M` supported in `O`
and equal to `1` on `e⁻¹(supp ψ)`. For instance, `O` may be the base set of a trivialization
of a vector bundle, over which `ρ` cuts off its frames. -/
theorem exists_tsupport_subset_eq_one {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ∞} (ψ : 𝓓^{n}(⟨e.target, e.open_target⟩, F)) {O : Set M}
    (hO : O ∈ 𝓝ˢ (e.symm '' tsupport ψ)) :
    ∃ ρ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯, tsupport ρ ⊆ O ∧ ∀ y ∈ tsupport ψ, ρ (e.symm y) = 1 := by
  have hψO := subset_interior_iff_mem_nhdsSet.2 hO
  obtain ⟨χ, -, hχ, hχO⟩ := ψ.exists_cutoff_of_mem_nhdsSet_tsupport (n := ⊤)
    ((e.isOpen_inter_preimage_symm isOpen_interior).mem_nhdsSet.2 fun y hy ↦
      ⟨ψ.tsupport_subset hy, hψO (mem_image_of_mem _ hy)⟩)
  refine ⟨e.cutoffPullback he χ 1, (e.tsupport_cutoffPullback_subset he χ 1).trans
    (image_subset_iff.2 fun _ hy ↦ (interior_subset (s := O)) (subset_of_mem_nhdsSet hχO hy).2),
    fun y hy ↦ ?_⟩
  have hyt : y ∈ e.target := ψ.tsupport_subset hy
  rw [cutoffPullback_one_apply_of_mem he _ (e.map_target hyt), e.right_inv hyt]
  exact hχ.self_of_nhdsSet y hy

omit he [ChartedSpace E M] [T2Space M] in
/-- The cutoffs `φ ψ` are supported in the chart target, so they can only be jointly nonzero
there. -/
theorem mem_target_of_mul_ne_zero {φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} {y : E}
    (h : φ y * ψ y ≠ 0) : y ∈ e.target :=
  φ.tsupport_subset (subset_tsupport _ (left_ne_zero_of_mul h))

omit he [ChartedSpace E M] [T2Space M] in
/-- The points where the cutoffs `φ ψ` do not vanish and which the inverse chart maps into an open
set `s` of `M` form an open set. -/
theorem isOpen_setOf_mul_ne_zero_and_symm_mem (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    {s : Set M} (hs : IsOpen s) : IsOpen {y | φ y * ψ y ≠ 0 ∧ e.symm y ∈ s} :=
  isOpen_iff_mem_nhds.2 fun _ ⟨hyφψ, hys⟩ ↦
    ((φ.contDiff.continuous.mul ψ.contDiff.continuous).continuousAt.eventually_ne hyφψ).and
      ((e.continuousAt_symm (mem_target_of_mul_ne_zero hyφψ)).eventually (hs.mem_nhds hys))

/-! ### Chart compressions -/

/-- The **chart compression** of an operator `D` on the smooth functions on `M` by cutoffs `φ`
and `ψ` with compact supports in the target of the chart `e`: the operator
`f ↦ φ · (D ((ψ f) ∘ e)) ∘ e⁻¹` on the smooth functions on `E`, linear in `D`. It reads `D` in
the chart, localized on the left by `φ` and on the right by `ψ`. -/
def chartCompression (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) :
    (C^∞⟮𝓘(ℝ, E), M; ℝ⟯ →ₗ[ℝ] C^∞⟮𝓘(ℝ, E), M; ℝ⟯) →ₗ[ℝ]
      C^∞⟮𝓘(ℝ, E), E; ℝ⟯ →ₗ[ℝ] C^∞⟮𝓘(ℝ, E), E; ℝ⟯ where
  toFun D := e.cutoffPushforward he φ ∘ₗ D ∘ₗ e.cutoffPullback he ψ
  map_add' D₁ D₂ := by rw [LinearMap.add_comp, LinearMap.comp_add]
  map_smul' c D := by
    rw [LinearMap.smul_comp, LinearMap.comp_smul, RingHom.id_apply]

theorem chartCompression_def (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (D : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ →ₗ[ℝ] C^∞⟮𝓘(ℝ, E), M; ℝ⟯) :
    e.chartCompression he φ ψ D = e.cutoffPushforward he φ ∘ₗ D ∘ₗ e.cutoffPullback he ψ :=
  (rfl)

@[simp]
theorem chartCompression_apply (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (D : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ →ₗ[ℝ] C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (f : C^∞⟮𝓘(ℝ, E), E; ℝ⟯) (y : E) :
    e.chartCompression he φ ψ D f y = φ y * D (e.cutoffPullback he ψ f) (e.symm y) :=
  (rfl)

section Intertwining

variable {φ ψ χ : 𝓓(⟨e.target, e.open_target⟩, ℝ)}

/-- Pulling back by `ψ` intertwines multiplication by `g` with multiplication by the pullback of
`g` by a cutoff `χ` equal to `1` on the support of `ψ`. -/
theorem cutoffPullback_mul (hχ : tsupport ψ ⊆ χ ⁻¹' {1}) (g f : C^∞⟮𝓘(ℝ, E), E; ℝ⟯) :
    e.cutoffPullback he ψ (g * f) = e.cutoffPullback he χ g * e.cutoffPullback he ψ f := by
  ext x
  by_cases hx : x ∈ e.source
  · simp only [ContMDiffMap.coe_mul, Pi.mul_apply, cutoffPullback_apply_of_mem he _ _ hx]
    by_cases hψ : ψ (e x) = 0
    · simp [hψ]
    · rw [show χ (e x) = 1 from hχ (subset_tsupport _ hψ)]
      ring
  · simp [cutoffPullback_apply_of_notMem he _ _ hx]

/-- A cutoff `χ` equal to `1` on the support of `ψ` absorbs `ψ`, both read on `M` through the
chart: `ψ(e x) χ(e x) = ψ(e x)`. -/
theorem cutoffPullback_one_mul_cutoffPullback_one_of_tsupport_subset
    (hχ : tsupport ψ ⊆ χ ⁻¹' {1}) (x : M) :
    e.cutoffPullback he ψ 1 x * e.cutoffPullback he χ 1 x = e.cutoffPullback he ψ 1 x := by
  rw [mul_comm, ← Pi.mul_apply, ← ContMDiffMap.coe_mul, ← cutoffPullback_mul he hχ, mul_one]

/-- Pushing forward by `φ` intertwines multiplication by the pullback of `g` by a cutoff `χ` equal
to `1` on the support of `φ` with multiplication by `g`. -/
theorem cutoffPushforward_mul (hχ : tsupport φ ⊆ χ ⁻¹' {1}) (g : C^∞⟮𝓘(ℝ, E), E; ℝ⟯)
    (h : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) :
    e.cutoffPushforward he φ (e.cutoffPullback he χ g * h) = g * e.cutoffPushforward he φ h := by
  ext y
  simp only [cutoffPushforward_apply, ContMDiffMap.coe_mul, Pi.mul_apply]
  by_cases hφ : φ y = 0
  · simp [hφ]
  · have hy : y ∈ e.target := φ.tsupport_subset (subset_tsupport _ hφ)
    rw [cutoffPullback_apply_of_mem he _ _ (e.map_target hy), e.right_inv hy,
      show χ y = 1 from hχ (subset_tsupport _ hφ)]
    ring

/-- Pulling back by `ψ` and pushing forward by `φ` intertwine multiplication by `g` with
multiplication by the pullback of `g` by a cutoff `χ` equal to `1` on the supports of `φ` and
`ψ`. -/
private theorem smul_intertwining (hχ : tsupport φ ∪ tsupport ψ ⊆ χ ⁻¹' {1})
    (g : C^∞⟮𝓘(ℝ, E), E; ℝ⟯) :
    (∀ f, e.cutoffPullback he ψ (g • f) = e.cutoffPullback he χ g • e.cutoffPullback he ψ f) ∧
      ∀ h, e.cutoffPushforward he φ (e.cutoffPullback he χ g • h) =
        g • e.cutoffPushforward he φ h :=
  ⟨fun f ↦ by simpa only [smul_eq_mul] using
      cutoffPullback_mul he (subset_union_right.trans hχ) g f,
    fun h ↦ by simpa only [smul_eq_mul] using
      cutoffPushforward_mul he (subset_union_left.trans hχ) g h⟩

/-- The iterated commutator of a chart compression with `g` is the chart compression of the
iterated commutator with the pullback of `g` by a cutoff `χ` equal to `1` on the supports of `φ`
and `ψ`. -/
theorem smulCommutator_pow_chartCompression (hχ : tsupport φ ∪ tsupport ψ ⊆ χ ⁻¹' {1})
    (g : C^∞⟮𝓘(ℝ, E), E; ℝ⟯) (D : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ →ₗ[ℝ] C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (k : ℕ) :
    (smulCommutator ℝ g ^ k) (e.chartCompression he φ ψ D) =
      e.chartCompression he φ ψ ((smulCommutator ℝ (e.cutoffPullback he χ g) ^ k) D) :=
  smulCommutator_pow_comp_comp (smul_intertwining he hχ g).1 (smul_intertwining he hχ g).2 D k

end Intertwining

/-- **Chart compressions of differential operators.** The chart compression of a differential
operator of order at most `m` on `C^∞(M)` is a differential operator of order at most `m` on
`C^∞(E)`. -/
theorem chartCompression_mem_differentialOperators
    (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) {D : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ →ₗ[ℝ] C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    {m : ℕ} (hD : D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ C^∞⟮𝓘(ℝ, E), M; ℝ⟯
      C^∞⟮𝓘(ℝ, E), M; ℝ⟯ m) :
    e.chartCompression he φ ψ D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), E; ℝ⟯
      C^∞⟮𝓘(ℝ, E), E; ℝ⟯ C^∞⟮𝓘(ℝ, E), E; ℝ⟯ m := by
  obtain ⟨χ, hχ⟩ :=
    TestFunction.exists_eventually_eq_one_nhdsSet_tsupport_union (n := ⊤) φ ψ
  exact comp_comp_mem_differentialOperators
    (fun g ↦ ⟨_, smul_intertwining he hχ.self_of_nhdsSet g⟩) hD

/-- The chart compression of differential operators of order at most `m` on `C^∞(M)`, as a linear
map to the differential operators of order at most `m` on `C^∞(E)`. -/
def chartCompressionDifferentialOperators
    (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (m : ℕ) :
    differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ m →ₗ[ℝ]
      differentialOperators ℝ C^∞⟮𝓘(ℝ, E), E; ℝ⟯ C^∞⟮𝓘(ℝ, E), E; ℝ⟯ C^∞⟮𝓘(ℝ, E), E; ℝ⟯ m :=
  (e.chartCompression he φ ψ).restrict fun _ ↦ e.chartCompression_mem_differentialOperators he φ ψ

@[simp]
theorem coe_chartCompressionDifferentialOperators
    (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) {m : ℕ}
    (D : differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ m) :
    (e.chartCompressionDifferentialOperators he φ ψ m D :
        C^∞⟮𝓘(ℝ, E), E; ℝ⟯ →ₗ[ℝ] C^∞⟮𝓘(ℝ, E), E; ℝ⟯) =
      e.chartCompression he φ ψ D :=
  (rfl)

theorem chartCompressionDifferentialOperators_apply
    (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) {m : ℕ}
    (D : differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ m)
    (f : C^∞⟮𝓘(ℝ, E), E; ℝ⟯) (y : E) :
    (e.chartCompressionDifferentialOperators he φ ψ m D).val f y =
      φ y * D.val (e.cutoffPullback he ψ f) (e.symm y) :=
  (rfl)

/-! ### The principal symbol of a chart compression -/

section PrincipalSymbol

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- Near a point `e⁻¹ x` at which the cutoff `χ` is `1` near `x`, the pullback of `g` by `χ` is
`g ∘ e`, so its differential is the differential of `g` composed with that of the chart. -/
theorem mvfderiv_cutoffPullback {χ : 𝓓(⟨e.target, e.open_target⟩, ℝ)}
    (g : C^∞⟮𝓘(ℝ, E), E; ℝ⟯) {x : E} (hx : x ∈ e.target) (hχ : ∀ᶠ y in 𝓝 x, χ y = 1) :
    mvfderiv 𝓘(ℝ, E) (e.cutoffPullback he χ g) (e.symm x) =
      (mvfderiv 𝓘(ℝ, E) g x).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (e.symm x)) := by
  have hxs : e.symm x ∈ e.source := e.map_target hx
  have hev := e.cutoffPullback_eventuallyEq he hxs (by rwa [e.right_inv hx]) g
  ext v
  rw [hev.mvfderiv_eq, mvfderiv_comp_apply_of_eq _
    (g.contMDiff.mdifferentiable (by simp)).mdifferentiableAt
    ((contMDiffAt_of_mem_maximalAtlas he hxs).mdifferentiableAt (by simp)) (e.right_inv hx)]
  rfl

/-- **The principal symbol of a chart compression.** At a point `x` of the chart target, the
principal symbol of the chart compression of `D` by `φ` and `ψ` at a covector `η` is `φ(x) ψ(x)`
times the principal symbol of `D` at `e⁻¹ x`, at the covector `η ∘ de` obtained by composing with
the differential of the chart. -/
theorem smoothPrincipalSymbol_chartCompressionDifferentialOperators
    (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) {m : ℕ}
    (D : differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ m)
    {x : E} (hx : x ∈ e.target) (η : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) :
    smoothPrincipalSymbol 𝓘(ℝ, E) BoundarylessManifold.isInteriorPoint
        (e.chartCompressionDifferentialOperators he φ ψ m D) η =
      φ x * ψ x * smoothPrincipalSymbol 𝓘(ℝ, E) (x := e.symm x)
        BoundarylessManifold.isInteriorPoint D (η.comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (e.symm x))) := by
  obtain ⟨χ, hχ⟩ :=
    TestFunction.exists_eventually_eq_one_nhdsSet_tsupport_union (n := ⊤) φ ψ
  obtain ⟨g, -, rfl⟩ := exists_contMDiffMap_mvfderiv_eq (I := 𝓘(ℝ, E)) x (0 : ℝ) η
  -- The `m`-fold commutator of the compression with `g` is the compression of the `m`-fold
  -- commutator `Q` of `D` with the pullback of `g`, an operator of order zero.
  set Q := (smulCommutator ℝ (e.cutoffPullback he χ g) ^ m)
    (D : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ →ₗ[ℝ] C^∞⟮𝓘(ℝ, E), M; ℝ⟯) with hQ
  have hQ0 := mem_differentialOperators_zero_iff.1 <|
    smulCommutator_pow_mem_differentialOperators (m := 0) (j := m)
      (by rw [zero_add]; exact D.property) (e.cutoffPullback he χ g)
  have hQ1 : Q (e.cutoffPullback he ψ 1) = e.cutoffPullback he ψ 1 * Q 1 := by
    simpa using hQ0 (e.cutoffPullback he ψ 1) 1
  rw [smoothPrincipalSymbol_mvfderiv, coe_chartCompressionDifferentialOperators,
    smulCommutator_pow_chartCompression he hχ.self_of_nhdsSet, ← hQ]
  by_cases hφ : φ x = 0
  · simp [hφ]
  · rw [← mvfderiv_cutoffPullback he g hx
        (hχ.filter_mono (nhds_le_nhdsSet (subset_union_left (subset_tsupport _ hφ)))),
      smoothPrincipalSymbol_mvfderiv, ← hQ]
    simp only [chartCompression_apply, hQ1, ContMDiffMap.coe_mul, Pi.mul_apply,
      cutoffPullback_apply_of_mem he _ _ (e.map_target hx), e.right_inv hx, ContMDiffMap.coe_one,
      Pi.one_apply, mul_one]
    ring

end PrincipalSymbol

/-! ### Complex-valued functions

Operators with complex symbols, such as pseudodifferential operators, act on complex-valued smooth
functions. Their chart compressions use the same real cutoffs, acting on complex values by real
scalar multiplication, and are complex-linear in the operator and in the function. -/

section Complex

/-- **Pulling a complex-valued function on a chart back to the manifold.** For a cutoff `ψ` with
compact support in the target of the chart `e`, the smooth complex-valued function on `M` equal to
`(ψ f) ∘ e` on the chart source and to `0` elsewhere, as a complex-linear map in `f`: the
complexification of `cutoffPullback`. -/
def complexCutoffPullback (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) :
    C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℂ), ℂ⟯ :=
  ContMDiffMap.complexifyLinearMap (e.cutoffPullback he ψ)

/-- The real part of the complex pullback is the pullback of the real part. -/
@[simp]
theorem complexCutoffPullback_re (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (f : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, ℂ), ℂ⟯) :
    (e.complexCutoffPullback he ψ f).re = e.cutoffPullback he ψ f.re := by
  ext x
  simp [complexCutoffPullback]

/-- The imaginary part of the complex pullback is the pullback of the imaginary part. -/
@[simp]
theorem complexCutoffPullback_im (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (f : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, ℂ), ℂ⟯) :
    (e.complexCutoffPullback he ψ f).im = e.cutoffPullback he ψ f.im := by
  ext x
  simp [complexCutoffPullback]

theorem complexCutoffPullback_apply_of_mem (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (f : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, ℂ), ℂ⟯) {x : M} (hx : x ∈ e.source) :
    e.complexCutoffPullback he ψ f x = ψ (e x) • f (e x) := by
  apply Complex.ext <;> simp [complexCutoffPullback, cutoffPullback_apply_of_mem he _ _ hx]

theorem complexCutoffPullback_apply_of_notMem (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (f : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, ℂ), ℂ⟯) {x : M} (hx : x ∉ e.source) :
    e.complexCutoffPullback he ψ f x = 0 := by
  simp [complexCutoffPullback, cutoffPullback_apply_of_notMem he _ _ hx]

/-- On the chart source, the complex pullback `(ψ f) ∘ e` multiplied by `g` only sees `f` on the
points of the support of `ψ` read on `M` inside the support of `g`: if `f = ψ₁ • F` for a function
`ψ₁` equal to `1` there, then `g · (ψ f) ∘ e = g · (ψ F) ∘ e`. -/
theorem mul_complexCutoffPullback_apply_of_eq_smul (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    {g : M → ℂ} {ψ₁ : E → ℝ} (hψ₁ : EqOn ψ₁ 1 (tsupport ψ ∩ e.symm ⁻¹' tsupport g))
    {f : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, ℂ), ℂ⟯} {F : E → ℂ} (hf : ∀ y, f y = ψ₁ y • F y) {x : M}
    (hx : x ∈ e.source) :
    g x * e.complexCutoffPullback he ψ f x = g x * (ψ (e x) • F (e x)) := by
  rw [complexCutoffPullback_apply_of_mem he _ _ hx, hf, smul_comm (ψ (e x)), mul_smul_comm]
  refine smul_eq_right_of_ne_zero_imp_eq_one fun h ↦ hψ₁ ⟨subset_tsupport _
    (left_ne_zero_of_smul (right_ne_zero_of_mul h)), ?_⟩
  rw [mem_preimage, e.left_inv hx]
  exact subset_tsupport _ (left_ne_zero_of_mul h)

/-- The complex pullback of the constant `1` by a cutoff is the real pullback of `1`, read as a
complex number. -/
theorem complexCutoffPullback_one_apply (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (x : M) :
    e.complexCutoffPullback he ψ 1 x = (e.cutoffPullback he ψ 1 x : ℂ) := by
  by_cases hx : x ∈ e.source
  · simp [complexCutoffPullback_apply_of_mem he _ _ hx, cutoffPullback_apply_of_mem he _ _ hx]
  · simp [complexCutoffPullback_apply_of_notMem he _ _ hx, cutoffPullback_apply_of_notMem he _ _ hx]

/-- A cutoff `χ` equal to `1` on the support of `ψ` absorbs `ψ`, both read on `M` through the
chart: the complex counterpart of `cutoffPullback_one_mul_cutoffPullback_one_of_tsupport_subset`. -/
theorem complexCutoffPullback_one_mul_complexCutoffPullback_one_of_tsupport_subset
    {ψ χ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hχ : tsupport ψ ⊆ χ ⁻¹' {1}) :
    e.complexCutoffPullback he ψ 1 * e.complexCutoffPullback he χ 1 =
      e.complexCutoffPullback he ψ 1 := by
  ext x
  simp only [ContMDiffMap.coe_mul, Pi.mul_apply, complexCutoffPullback_one_apply,
    ← Complex.ofReal_mul, cutoffPullback_one_mul_cutoffPullback_one_of_tsupport_subset he hχ]

/-- A cutoff `χ` equal to `1` on the support of `ψ` is absorbed by `ψ`, both read on `M` through the
chart: `ψ · (χ f) ∘ e = (ψ f) ∘ e`. -/
theorem complexCutoffPullback_one_mul_complexCutoffPullback_of_tsupport_subset
    {ψ χ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hχ : tsupport ψ ⊆ χ ⁻¹' {1})
    (f : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, ℂ), ℂ⟯) :
    e.complexCutoffPullback he ψ 1 * e.complexCutoffPullback he χ f =
      e.complexCutoffPullback he ψ f := by
  ext p
  by_cases hp : p ∈ e.source
  · simp only [ContMDiffMap.coe_mul, Pi.mul_apply, complexCutoffPullback_apply_of_mem he _ _ hp,
      ContMDiffMap.coe_one, Pi.one_apply, smul_one_mul, smul_smul]
    rw [mul_comm, mul_eq_right_of_ne_zero_imp_eq_one fun h ↦ hχ (subset_tsupport _ h)]
  · simp [complexCutoffPullback_apply_of_notMem he _ _ hp]

/-- The complex pullback `(ψ f) ∘ e` is supported in the image under the inverse of the chart of
the common support of `ψ` and `f`, a compact subset of the chart target. -/
theorem tsupport_complexCutoffPullback_subset_inter (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (f : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, ℂ), ℂ⟯) :
    tsupport (e.complexCutoffPullback he ψ f) ⊆ e.symm '' (tsupport ψ ∩ tsupport f) := by
  have hK : IsCompact (tsupport ψ ∩ tsupport f) :=
    ψ.hasCompactSupport.isCompact.inter_right (isClosed_tsupport f)
  refine closure_minimal (fun x hx ↦ ?_) (hK.image_of_continuousOn
    (e.continuousOn_symm.mono (inter_subset_left.trans ψ.tsupport_subset))).isClosed
  have hxs : x ∈ e.source := by_contra fun h ↦ hx (complexCutoffPullback_apply_of_notMem he _ _ h)
  rw [Function.mem_support, complexCutoffPullback_apply_of_mem he _ _ hxs] at hx
  exact ⟨e x, ⟨subset_tsupport _ (left_ne_zero_of_smul hx),
    subset_tsupport _ (right_ne_zero_of_smul hx)⟩, e.left_inv hxs⟩

/-- The complex pullback `(ψ f) ∘ e` is supported in the image of the support of `ψ` under the
inverse of the chart. -/
theorem tsupport_complexCutoffPullback_subset (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (f : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, ℂ), ℂ⟯) :
    tsupport (e.complexCutoffPullback he ψ f) ⊆ e.symm '' tsupport ψ :=
  (tsupport_complexCutoffPullback_subset_inter he ψ f).trans (image_mono inter_subset_left)

/-- The complex pullback `(ψ f) ∘ e` has compact support. -/
theorem hasCompactSupport_complexCutoffPullback (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (f : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, ℂ), ℂ⟯) : HasCompactSupport (e.complexCutoffPullback he ψ f) :=
  (e.isCompact_symm_image_tsupport ψ).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_complexCutoffPullback_subset he ψ f)

/-- If a cutoff `χ` in a chart `e` is `1` near the support of a cutoff `ρ`, then on `M` the
supports of `ρ` and of `1 - χ`, read through the chart, are disjoint. -/
theorem disjoint_tsupport_complexCutoffPullback_one_sub {ρ χ : 𝓓(⟨e.target, e.open_target⟩, ℝ)}
    (hχ : ∀ᶠ y in 𝓝ˢ (tsupport ρ), χ y = 1) :
    Disjoint (tsupport (e.complexCutoffPullback he ρ 1))
      (tsupport ⇑((1 : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℂ), ℂ⟯) - e.complexCutoffPullback he χ 1)) := by
  -- `χ = 1` on an open set `N ⊇ supp ρ`, so `1 - χ` vanishes on the open set `e⁻¹(N ∩ target)`.
  obtain ⟨N, hN, hρN, hNχ⟩ := mem_nhdsSet_iff_exists.1 hχ
  have hO : IsOpen (e.symm '' (N ∩ e.target)) :=
    e.symm.isOpen_image_of_subset_source (hN.inter e.open_target) inter_subset_right
  refine Disjoint.mono_left ((tsupport_complexCutoffPullback_subset he ρ 1).trans
      (image_mono (subset_inter hρN ρ.tsupport_subset))) (disjoint_compl_right.mono_right ?_)
  refine closure_minimal (fun q hq hqO ↦ hq ?_) hO.isClosed_compl
  obtain ⟨y, ⟨hyN, hyt⟩, rfl⟩ := hqO
  have hχy : χ y = 1 := hNχ hyN
  simp [complexCutoffPullback_apply_of_mem he _ _ (e.map_target hyt), e.right_inv hyt, hχy]

/-- **Pushing a complex-valued function on the manifold forward to a chart.** For a cutoff `φ`
with compact support in the target of the chart `e`, the smooth complex-valued function
`φ · (h ∘ e⁻¹)` on `E`, which vanishes outside the chart target, as a complex-linear map in
`h`: the complexification of `cutoffPushforward`. -/
def complexCutoffPushforward (φ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) :
    C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, ℂ), ℂ⟯ :=
  ContMDiffMap.complexifyLinearMap (e.cutoffPushforward he φ)

omit [T2Space M] in
@[simp]
theorem complexCutoffPushforward_apply (φ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (h : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℂ), ℂ⟯) (y : E) :
    e.complexCutoffPushforward he φ h y = φ y • h (e.symm y) := by
  apply Complex.ext <;> simp [complexCutoffPushforward]

/-- The **chart compression** of a complex-linear operator `D` on the complex-valued smooth
functions on `M` by cutoffs `φ` and `ψ` with compact supports in the target of the chart `e`: the
operator `f ↦ φ · (D ((ψ f) ∘ e)) ∘ e⁻¹` on the complex-valued smooth functions on `E`, linear in
`D`. -/
def complexChartCompression (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) :
    (C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℂ), ℂ⟯) →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, ℂ), ℂ⟯ where
  toFun D := e.complexCutoffPushforward he φ ∘ₗ D ∘ₗ e.complexCutoffPullback he ψ
  map_add' D₁ D₂ := by rw [LinearMap.add_comp, LinearMap.comp_add]
  map_smul' c D := by
    rw [LinearMap.smul_comp, LinearMap.comp_smul, RingHom.id_apply]

/-- The chart compression of `D` is `D` between the pullback by `ψ` and the pushforward by `φ`. -/
theorem complexChartCompression_def (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (D : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    e.complexChartCompression he φ ψ D =
      e.complexCutoffPushforward he φ ∘ₗ D ∘ₗ e.complexCutoffPullback he ψ :=
  LinearMap.ext fun _ ↦ rfl

@[simp]
theorem complexChartCompression_apply (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (D : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℂ), ℂ⟯)
    (f : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, ℂ), ℂ⟯) (y : E) :
    e.complexChartCompression he φ ψ D f y = φ y • D (e.complexCutoffPullback he ψ f) (e.symm y) :=
  e.complexCutoffPushforward_apply he φ _ y

/-- Multiplying an operator `D` on the left by a smooth function `g` does not change its chart
compression by `φ` and `ψ` when `g = 1` on the support of `φ`, read on `M`. -/
theorem complexChartCompression_mulLeft_comp_of_eqOn_one {φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)}
    {g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℂ), ℂ⟯} (hg : EqOn g 1 (e.symm '' tsupport φ))
    (D : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    e.complexChartCompression he φ ψ (LinearMap.mulLeft ℂ g ∘ₗ D) =
      e.complexChartCompression he φ ψ D := by
  refine LinearMap.ext fun f ↦ ContMDiffMap.ext fun y ↦ ?_
  rw [complexChartCompression_apply, complexChartCompression_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, ContMDiffMap.coe_mul, Pi.mul_apply]
  by_cases hy : y ∈ tsupport φ
  · rw [hg (mem_image_of_mem _ hy), Pi.one_apply, one_mul]
  · rw [image_eq_zero_of_notMem_tsupport hy, zero_smul, zero_smul]

/-- Multiplying an operator `D` on the left by a cutoff `θ` read on `M` does not change its chart
compression by `φ` and `ψ` when `θ = 1` on the support of `φ`. -/
theorem complexChartCompression_mulLeft_comp_of_eq_one {φ ψ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)}
    (hθ : ∀ y ∈ tsupport φ, θ y = 1)
    (D : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    e.complexChartCompression he φ ψ
        (LinearMap.mulLeft ℂ (e.complexCutoffPullback he θ 1) ∘ₗ D) =
      e.complexChartCompression he φ ψ D := by
  refine complexChartCompression_mulLeft_comp_of_eqOn_one he (forall_mem_image.2 fun y hy ↦ ?_) D
  have hyt : y ∈ e.target := φ.tsupport_subset hy
  simp [complexCutoffPullback_apply_of_mem he _ _ (e.map_target hyt), e.right_inv hyt, hθ y hy]

/-- Localizing an operator `D` by cutoffs `φ` and `ψ` read on `M`, as `u ↦ φ · D (ψ u)`, turns its
chart compression by cutoffs `φ₀` and `ψ₀` equal to `1` on the supports of `φ` and `ψ` into its
chart compression by `φ` and `ψ`. -/
theorem complexChartCompression_mulLeft_comp_comp_mulLeft_of_eq_one
    {φ ψ φ₀ ψ₀ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hφ₀ : ∀ y ∈ tsupport φ, φ₀ y = 1)
    (hψ₀ : ∀ y ∈ tsupport ψ, ψ₀ y = 1)
    (D : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    e.complexChartCompression he φ₀ ψ₀ (LinearMap.mulLeft ℂ (e.complexCutoffPullback he φ 1) ∘ₗ
        D ∘ₗ LinearMap.mulLeft ℂ (e.complexCutoffPullback he ψ 1)) =
      e.complexChartCompression he φ ψ D := by
  ext f y
  simp only [complexChartCompression_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    complexCutoffPullback_one_mul_complexCutoffPullback_of_tsupport_subset he hψ₀,
    ContMDiffMap.coe_mul, Pi.mul_apply]
  by_cases hy : y ∈ e.target
  · rw [complexCutoffPullback_apply_of_mem he _ _ (e.map_target hy), e.right_inv hy,
      ContMDiffMap.coe_one, Pi.one_apply, smul_one_mul, smul_smul,
      mul_eq_right_of_ne_zero_imp_eq_one fun h ↦ hφ₀ y (subset_tsupport _ h)]
  · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hy (φ.tsupport_subset h),
      image_eq_zero_of_notMem_tsupport fun h ↦ hy (φ₀.tsupport_subset h), zero_smul, zero_smul]

/-- The chart compression of the complexification of a real-linear operator `D` on the
real-valued smooth functions on `M` is the complexification of the chart compression of `D`. -/
theorem complexChartCompression_complexifyLinearMap (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (D : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ →ₗ[ℝ] C^∞⟮𝓘(ℝ, E), M; ℝ⟯) :
    e.complexChartCompression he φ ψ (ContMDiffMap.complexifyLinearMap D) =
      ContMDiffMap.complexifyLinearMap (e.chartCompression he φ ψ D) := by
  ext f y
  apply Complex.ext <;> simp

/-- The chart compression commutes with complex conjugation of operators, `D ↦ conj ∘ D ∘ conj`:
the cutoffs are real, so pulling back and pushing forward through them commutes with conjugation. -/
theorem complexChartCompression_intrinsicConj (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (D : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    e.complexChartCompression he φ ψ (ContMDiffMap.intrinsicConj D) =
      ContMDiffMap.intrinsicConj (e.complexChartCompression he φ ψ D) := by
  simp only [complexChartCompression, complexCutoffPushforward, complexCutoffPullback,
    LinearMap.coe_mk, AddHom.coe_mk, ContMDiffMap.intrinsicConj_comp,
    ContMDiffMap.intrinsicConj_complexifyLinearMap]

section Diffeomorph

variable {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]

/-- **Chart compressions under a diffeomorphism.** Transport an operator `D` on the complex-valued
smooth functions on `N` to `M` along a diffeomorphism `Φ : M → N`, by conjugation with the pullback
`f ↦ f ∘ Φ`. Its chart compression in a chart `e` of `M` is the chart compression of `D`, by the
same cutoffs, in the chart `e ∘ Φ⁻¹` of `N`, which has the same target as `e`. -/
theorem complexChartCompression_conj (Φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ N)
    (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (D : C^∞⟮𝓘(ℝ, E), N; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] C^∞⟮𝓘(ℝ, E), N; 𝓘(ℝ, ℂ), ℂ⟯) :
    e.complexChartCompression he φ ψ (Φ.compRightComplexAlgEquiv.toLinearEquiv.conj D) =
      (Φ.symm.toHomeomorph.transOpenPartialHomeomorph e).complexChartCompression
        (Φ.symm.transOpenPartialHomeomorph_mem_maximalAtlas le_rfl he) φ ψ D := by
  have he' := Φ.symm.transOpenPartialHomeomorph_mem_maximalAtlas le_rfl he
  -- Pulling back through `e` and then along `Φ⁻¹` is pulling back through `e ∘ Φ⁻¹`. The cutoff
  -- `ψ` lives on `e.target`, which is the target of `e ∘ Φ⁻¹` only up to unfolding, so the two
  -- pullbacks are compared by explicit terms rather than by rewriting.
  have hpull (f : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, ℂ), ℂ⟯) :
      Φ.compRightComplexAlgEquiv.symm (e.complexCutoffPullback he ψ f) =
        (Φ.symm.toHomeomorph.transOpenPartialHomeomorph e).complexCutoffPullback he' ψ f := by
    ext z
    by_cases hz : Φ.symm z ∈ e.source
    · exact ((Φ.compRightComplexAlgEquiv_symm_apply _ z).trans
        (complexCutoffPullback_apply_of_mem he ψ f hz)).trans
          (complexCutoffPullback_apply_of_mem he' ψ f hz).symm
    · exact ((Φ.compRightComplexAlgEquiv_symm_apply _ z).trans
        (complexCutoffPullback_apply_of_notMem he ψ f hz)).trans
          (complexCutoffPullback_apply_of_notMem he' ψ f hz).symm
  ext f y
  refine (complexChartCompression_apply he φ ψ _ f y).trans
    (Eq.trans ?_ (complexChartCompression_apply he' φ ψ D f y).symm)
  rw [LinearEquiv.conj_apply_apply, AlgEquiv.toLinearEquiv_apply,
    Diffeomorph.compRightComplexAlgEquiv_apply]
  exact congrArg₂ (fun g z ↦ φ y • D g z) (hpull f) (by simp)

end Diffeomorph

/-! ### Changing the chart and composing -/

/-- **Changing the chart of a pullback.** If two charts have the same inverse on the support of
the cutoff `ψ`, read as a test function on both chart targets, then pulling back through either
chart gives the same function on `M`. -/
theorem complexCutoffPullback_congr {e' : OpenPartialHomeomorph M E}
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) {ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)}
    {ψ' : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)} (hψ : (ψ : E → ℝ) = ψ')
    (h : EqOn e.symm e'.symm (tsupport ψ)) :
    e.complexCutoffPullback he ψ = e'.complexCutoffPullback he' ψ' := by
  have hts : tsupport (ψ : E → ℝ) = tsupport ψ' := by rw [hψ]
  have h₁ : tsupport ψ ⊆ e'.target := hts ▸ ψ'.tsupport_subset
  have h₂ : tsupport ψ' ⊆ e.target := hts ▸ ψ.tsupport_subset
  have h' : EqOn e'.symm e.symm (tsupport ψ') := hts ▸ h.symm
  ext f x
  by_cases hx : x ∈ e.source ∧ e x ∈ tsupport ψ
  · obtain ⟨hx', hex⟩ := mem_source_and_apply_eq_of_eqOn_symm h₁ h hx.1 hx.2
    rw [complexCutoffPullback_apply_of_mem he _ _ hx.1,
      complexCutoffPullback_apply_of_mem he' _ _ hx', hex, hψ]
  by_cases hx' : x ∈ e'.source ∧ e' x ∈ tsupport ψ'
  · obtain ⟨hxe, hex⟩ := mem_source_and_apply_eq_of_eqOn_symm h₂ h' hx'.1 hx'.2
    exact absurd ⟨hxe, hex ▸ hts ▸ hx'.2⟩ hx
  -- Away from the chart preimages of the supports, both pullbacks vanish.
  have hzero : ∀ {e'' : OpenPartialHomeomorph M E}
      (he'' : e'' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) (χ : 𝓓(⟨e''.target, e''.open_target⟩, ℝ)),
      ¬(x ∈ e''.source ∧ e'' x ∈ tsupport χ) → e''.complexCutoffPullback he'' χ f x = 0 := by
    intro e'' he'' χ hχ
    by_cases hxs : x ∈ e''.source
    · rw [complexCutoffPullback_apply_of_mem he'' _ _ hxs,
        image_eq_zero_of_notMem_tsupport fun h ↦ hχ ⟨hxs, h⟩, zero_smul]
    · exact complexCutoffPullback_apply_of_notMem he'' _ _ hxs
  rw [hzero he ψ hx, hzero he' ψ' hx']

/-- **Changing the chart of a real pullback.** If two charts have the same inverse on the support
of the cutoff `ψ`, read as a test function on both chart targets, then pulling a real-valued
function back through either chart gives the same function on `M`: the real part of
`complexCutoffPullback_congr`. -/
theorem cutoffPullback_congr {e' : OpenPartialHomeomorph M E}
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) {ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)}
    {ψ' : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)} (hψ : (ψ : E → ℝ) = ψ')
    (h : EqOn e.symm e'.symm (tsupport ψ)) :
    e.cutoffPullback he ψ = e'.cutoffPullback he' ψ' := by
  ext f : 1
  rw [← ContMDiffMap.ofReal_re f, ← complexCutoffPullback_re, ← complexCutoffPullback_re,
    complexCutoffPullback_congr he he' hψ h]

omit [T2Space M] in
/-- **Changing the chart of a pushforward.** If two charts have the same inverse on the support of
the cutoff `φ`, read as a test function on both chart targets, then pushing forward through either
chart gives the same function. -/
theorem complexCutoffPushforward_congr {e' : OpenPartialHomeomorph M E}
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) {φ : 𝓓(⟨e.target, e.open_target⟩, ℝ)}
    {φ' : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)} (hφ : (φ : E → ℝ) = φ')
    (h : EqOn e.symm e'.symm (tsupport φ)) :
    e.complexCutoffPushforward he φ = e'.complexCutoffPushforward he' φ' := by
  ext g y
  rw [complexCutoffPushforward_apply, complexCutoffPushforward_apply, ← hφ]
  by_cases hy : φ y = 0
  · simp [hy]
  · rw [h (subset_tsupport _ hy)]

/-- **Changing the chart of a chart compression.** If two charts have the same inverse on the
supports of the cutoffs `φ` and `ψ`, read as test functions on both chart targets, the chart
compressions of every operator in the two charts agree. -/
theorem complexChartCompression_congr {e' : OpenPartialHomeomorph M E}
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) {φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)}
    {φ' ψ' : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)} (hφ : (φ : E → ℝ) = φ')
    (hψ : (ψ : E → ℝ) = ψ') (h : EqOn e.symm e'.symm (tsupport φ ∪ tsupport ψ)) :
    e.complexChartCompression he φ ψ = e'.complexChartCompression he' φ' ψ' := by
  ext D : 1
  rw [complexChartCompression_def, complexChartCompression_def,
    complexCutoffPushforward_congr he he' hφ (h.mono subset_union_left),
    complexCutoffPullback_congr he he' hψ (h.mono subset_union_right)]

/-- Pushing a function forward by a cutoff `χ` and pulling it back by `χ` again gives the function
back when it is supported in the chart source, at points where `χ` equals `1`. -/
theorem complexCutoffPullback_complexCutoffPushforward (χ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    {g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℂ), ℂ⟯} (hg : ∀ x, g x ≠ 0 → x ∈ e.source ∧ χ (e x) = 1) :
    e.complexCutoffPullback he χ (e.complexCutoffPushforward he χ g) = g := by
  ext x
  by_cases hx : x ∈ e.source
  · rw [complexCutoffPullback_apply_of_mem he _ _ hx, complexCutoffPushforward_apply,
      e.left_inv hx]
    by_cases hgx : g x = 0
    · simp [hgx]
    · simp [(hg x hgx).2]
  · rw [complexCutoffPullback_apply_of_notMem he _ _ hx]
    by_contra hgx
    exact hx (hg x (Ne.symm hgx)).1

/-- **Chart compressions of a composition.** If a cutoff `χ` equals `1` at the chart images of
the points where `B` applied to the pullback of `f` does not vanish, which all lie in the chart
source, the compression of `A ∘ B` by `φ` and `ψ` applied to `f` is the compression of `A` by `φ`
and `χ` applied to the compression of `B` by `χ` and `ψ` applied to `f`. -/
theorem complexChartCompression_comp_apply (φ ψ χ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (A B : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℂ), ℂ⟯)
    {f : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, ℂ), ℂ⟯}
    (hB : ∀ x, B (e.complexCutoffPullback he ψ f) x ≠ 0 → x ∈ e.source ∧ χ (e x) = 1) :
    e.complexChartCompression he φ ψ (A ∘ₗ B) f =
      e.complexChartCompression he φ χ A (e.complexChartCompression he χ ψ B f) := by
  simp only [complexChartCompression_def, LinearMap.comp_apply,
    complexCutoffPullback_complexCutoffPushforward he χ hB]

end Complex

end OpenPartialHomeomorph

/-! ### Chart cutoffs summing to one -/

section ChartPartition

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- **Subordinate cutoffs in prescribed charts summing to one on a compact set.** Let `K` be a
compact set of a Hausdorff manifold modelled on a finite-dimensional space, `U x` a neighbourhood
of each `x ∈ K`, and `e` an assignment of a chart `eₓ` of the maximal atlas to every point `x` of
the manifold, with `x` in the source of `eₓ` for each `x ∈ K`. There are finitely many points
`cᵢ ∈ K` and cutoffs `ρᵢ` with compact supports in the targets of the charts `e_{cᵢ}` such that the
functions `ρᵢ ∘ e_{cᵢ}`, extended by `0` off the chart sources
(`OpenPartialHomeomorph.cutoffPullback`), add up to `1` on `K`, and the support
`e_{cᵢ}⁻¹(supp ρᵢ)` of the `i`-th one lies in `U cᵢ`. Unlike
`IsCompact.exists_sum_cutoffPullback_eq_one_of_mem_nhds`, the charts are given, for instance the
charts of a covering atlas. -/
theorem IsCompact.exists_sum_cutoffPullback_eq_one_of_mem_source {K : Set M} (hK : IsCompact K)
    (e : M → OpenPartialHomeomorph M E) (he : ∀ x, e x ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    (hmem : ∀ x ∈ K, x ∈ (e x).source) {U : M → Set M} (hU : ∀ x ∈ K, U x ∈ 𝓝 x) :
    ∃ (N : ℕ) (c : Fin N → M) (ρ : ∀ i, 𝓓(⟨(e (c i)).target, (e (c i)).open_target⟩, ℝ)),
      (∀ i, c i ∈ K ∧ (e (c i)).symm '' tsupport (ρ i) ⊆ U (c i)) ∧
        ∀ y ∈ K, ∑ i, (e (c i)).cutoffPullback (he (c i)) (ρ i) 1 y = 1 := by
  obtain ⟨ι, _, fs, hfs⟩ := hK.exists_smoothBumpCovering_isSubordinate 𝓘(ℝ, E)
    (U := fun x ↦ U x ∩ (e x).source)
    fun x hx ↦ inter_mem (hU x hx) ((e x).open_source.mem_nhds (hmem x hx))
  set f := fs.toSmoothPartitionOfUnity
  -- The partition function `fᵢ` is supported in the compact support of the bump function at `cᵢ`,
  -- which lies in `U cᵢ` and in the source of the chart `e_{cᵢ}`.
  have hf (i : ι) : tsupport (f i) ⊆ tsupport (fs i) :=
    closure_mono (fs.support_toSmoothPartitionOfUnity_subset i)
  -- In the chart `e_{cᵢ}`, `fᵢ` is the pullback of a cutoff `ρᵢ`.
  choose ρ hρ using fun i ↦ (e (fs.c i)).exists_cutoffPullback_one_eq (he (fs.c i))
    ((fs i).hasCompactSupport.isCompact.of_isClosed_subset (isClosed_tsupport _) (hf i))
    ((hf i).trans ((hfs i).trans inter_subset_right))
  -- Index the finitely many charts by `Fin N`.
  set σ := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun j ↦ fs.c (σ.symm j), fun j ↦ ρ (σ.symm j),
    fun j ↦ ⟨fs.c_mem' (σ.symm j), ?_⟩, fun y hy ↦ ?_⟩
  · -- The support of `ρᵢ ∘ e_{cᵢ}` is that of `fᵢ`, inside the support of the bump function.
    rw [← OpenPartialHomeomorph.tsupport_cutoffPullback_one (he _), hρ (σ.symm j)]
    exact (hf _).trans ((hfs _).trans inter_subset_left)
  rw [← f.sum_eq_one hy, finsum_eq_sum_of_fintype, ← σ.symm.sum_comp]
  exact Finset.sum_congr rfl fun j _ ↦ DFunLike.congr_fun (hρ (σ.symm j)) y

/-- **Nested cutoffs in the charts of a cover, summing to one on a compact set.** Let `K` be a
compact set of a Hausdorff manifold modelled on a finite-dimensional space, covered by the sources
of charts `eᵢ` of the maximal atlas. There are finitely many indices `jₖ` and cutoffs `ρₖ`, `χₖ`,
`χ'ₖ` with compact supports in the targets of the charts `e_{jₖ}` such that the functions
`ρₖ ∘ e_{jₖ}`, extended by `0` off the chart sources (`OpenPartialHomeomorph.cutoffPullback`), add
up to `1` on `K`, `χₖ = 1` near the support of `ρₖ`, and `χ'ₖ = 1` near the support of `χₖ`. These
are the cutoffs which reduce statements about operators on `M` to the charts of one atlas. -/
theorem IsCompact.exists_sum_cutoffPullback_eq_one_and_nested_cutoffs {K : Set M}
    (hK : IsCompact K) {ι : Type*} {e : ι → OpenPartialHomeomorph M E}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    (hcover : ∀ x ∈ K, ∃ i, x ∈ (e i).source) :
    ∃ (N : ℕ) (j : Fin N → ι)
      (ρ χ χ' : ∀ k, 𝓓(⟨(e (j k)).target, (e (j k)).open_target⟩, ℝ)),
      (∀ x ∈ K, ∑ k, (e (j k)).cutoffPullback (he (j k)) (ρ k) 1 x = 1) ∧
        (∀ k, ∀ᶠ y in 𝓝ˢ (tsupport (ρ k)), χ k y = 1) ∧
          ∀ k, ∀ᶠ y in 𝓝ˢ (tsupport (χ k)), χ' k y = 1 := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, Fin.elim0, fun k ↦ k.elim0, fun k ↦ k.elim0, fun k ↦ k.elim0, by simp,
      fun k ↦ k.elim0, fun k ↦ k.elim0⟩
  -- Off `K`, any chart will do.
  have hc (x : M) : ∃ i, x ∈ K → x ∈ (e i).source := by
    by_cases hx : x ∈ K
    · exact (hcover x hx).imp fun _ h _ ↦ h
    · exact ⟨(hcover x₀ hx₀).choose, fun h ↦ absurd h hx⟩
  choose c hc using hc
  obtain ⟨N, p, ρ, -, hρ⟩ := hK.exists_sum_cutoffPullback_eq_one_of_mem_source (fun x ↦ e (c x))
    (fun x ↦ he (c x)) hc (U := fun _ ↦ univ) fun _ _ ↦ univ_mem
  obtain ⟨χ, χ', -, hχ, hχ', -⟩ := TestFunction.exists_nested_cutoffs (n := ⊤) ρ
  exact ⟨N, fun k ↦ c (p k), ρ, χ, χ', hρ, hχ, hχ'⟩

/-- **Subordinate chart cutoffs summing to one on a compact set.** Let `K` be a compact set of a
Hausdorff manifold modelled on a finite-dimensional space and `U x` a neighbourhood of each
`x ∈ K`. There are finitely many points `cᵢ ∈ K` and cutoffs `ρᵢ` with compact supports in the
targets of the preferred charts at the `cᵢ` such that the functions `ρᵢ ∘ chartAt cᵢ`, extended by
`0` off the chart sources (`OpenPartialHomeomorph.cutoffPullback`), add up to `1` on `K`, and the
support `(chartAt cᵢ)⁻¹(supp ρᵢ)` of the `i`-th one lies in `U cᵢ`. Taking for `U x` the base set
of a trivialization at `x` gives charts in which a vector bundle is trivial. -/
theorem IsCompact.exists_sum_cutoffPullback_eq_one_of_mem_nhds {K : Set M} (hK : IsCompact K)
    {U : M → Set M} (hU : ∀ x ∈ K, U x ∈ 𝓝 x) :
    ∃ (N : ℕ) (c : Fin N → M)
      (ρ : ∀ i, 𝓓(⟨(chartAt E (c i)).target, (chartAt E (c i)).open_target⟩, ℝ)),
      (∀ i, c i ∈ K ∧ (chartAt E (c i)).symm '' tsupport (ρ i) ⊆ U (c i)) ∧
        ∀ y ∈ K, ∑ i, (chartAt E (c i)).cutoffPullback (IsManifold.chart_mem_maximalAtlas (c i))
          (ρ i) 1 y = 1 :=
  hK.exists_sum_cutoffPullback_eq_one_of_mem_source (chartAt E) IsManifold.chart_mem_maximalAtlas
    (fun x _ ↦ mem_chart_source E x) hU

/-- **Chart cutoffs summing to one on a compact set.** A compact set `K` of a Hausdorff manifold
modelled on a finite-dimensional space has finitely many points `cᵢ` and cutoffs `ρᵢ` with compact
supports in the targets of the preferred charts at the `cᵢ` such that the functions
`ρᵢ ∘ chartAt cᵢ`, extended by `0` off the chart sources (`OpenPartialHomeomorph.cutoffPullback`),
add up to `1` on `K`. These are the cutoffs through which operators on `M` are assembled from
operators in charts. -/
theorem IsCompact.exists_sum_cutoffPullback_eq_one {K : Set M} (hK : IsCompact K) :
    ∃ (N : ℕ) (c : Fin N → M)
      (ρ : ∀ i, 𝓓(⟨(chartAt E (c i)).target, (chartAt E (c i)).open_target⟩, ℝ)),
      ∀ y ∈ K, ∑ i, (chartAt E (c i)).cutoffPullback (IsManifold.chart_mem_maximalAtlas (c i))
        (ρ i) 1 y = 1 := by
  obtain ⟨N, c, ρ, -, hρ⟩ := hK.exists_sum_cutoffPullback_eq_one_of_mem_nhds (E := E)
    (U := fun _ ↦ univ) fun _ _ ↦ univ_mem
  exact ⟨N, c, ρ, hρ⟩

namespace TauCeti

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- If the chart cutoffs `χᵢ`, read on `M` as `χᵢ ∘ eᵢ` extended by `0`, have locally finite
supports, then only finitely many of them are nonzero at a given point. -/
theorem finite_support_cutoffPullback {ι : Type*} {e : ι → OpenPartialHomeomorph M E}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    {χ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
    (hS : LocallyFinite fun i ↦ (e i).symm '' tsupport (χ i)) (x : M) :
    (Function.support fun i ↦ (e i).cutoffPullback (he i) (χ i) 1 x).Finite :=
  (hS.point_finite x).subset fun i hi ↦
    ((e i).tsupport_cutoffPullback_one (he i) (χ i)).subset (subset_tsupport _ hi)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- **Chart cutoffs summing to one force compactness.** If finitely many cutoffs `ψᵢ` in charts
`eᵢ`, read on `M` as `ψᵢ ∘ eᵢ` extended by `0`, add up to `1` at every point, then `M` is compact:
it is covered by the compact sets `eᵢ⁻¹(supp ψᵢ)`. -/
theorem compactSpace_of_forall_sum_cutoffPullback_eq_one {ι : Type*} [Fintype ι]
    {e : ι → OpenPartialHomeomorph M E} (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1) : CompactSpace M := by
  refine ⟨(isCompact_iUnion fun i ↦ (e i).isCompact_symm_image_tsupport (ψ i)).of_isClosed_subset
    isClosed_univ fun x _ ↦ ?_⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ)
    (f := fun i ↦ (e i).cutoffPullback (he i) (ψ i) 1 x) (by rw [hψ x]; exact one_ne_zero)
  exact mem_iUnion.2 ⟨i, OpenPartialHomeomorph.tsupport_cutoffPullback_subset (he i) (ψ i) 1
    (subset_tsupport _ hi)⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- **A point lies over the support of a chart cutoff.** If finitely many cutoffs `ψᵢ` in charts
`eᵢ`, read on `M` as `ψᵢ ∘ eᵢ` extended by `0`, add up to `1` at a point `x`, then `x` lies in the
source of some `eᵢ` and `eᵢ x` lies in the support of `ψᵢ`. -/
theorem exists_mem_tsupport_of_sum_cutoffPullback_eq_one {ι : Type*} [Fintype ι]
    {e : ι → OpenPartialHomeomorph M E} (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)} {x : M}
    (hψ : ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1) :
    ∃ i, x ∈ (e i).source ∧ e i x ∈ tsupport (ψ i) := by
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hψ]; exact one_ne_zero)
  have hx : x ∈ (e i).source := by
    by_contra hx
    exact hi ((e i).cutoffPullback_apply_of_notMem (he i) _ _ hx)
  rw [(e i).cutoffPullback_one_apply_of_mem (he i) _ hx] at hi
  exact ⟨i, hx, subset_tsupport _ hi⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- Complex pullbacks of chart cutoffs add up to the sum of the real pullbacks, read as a complex
number. The sums are `finsum`s, so no finiteness of the family is needed. -/
theorem finsum_complexCutoffPullback_one_apply {ι : Type*} {e : ι → OpenPartialHomeomorph M E}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)) (x : M) :
    ∑ᶠ i, (e i).complexCutoffPullback (he i) (ψ i) 1 x =
      ((∑ᶠ i, (e i).cutoffPullback (he i) (ψ i) 1 x : ℝ) : ℂ) := by
  simp only [OpenPartialHomeomorph.complexCutoffPullback_one_apply]
  exact (Complex.ofRealHom.toAddMonoidHom.map_finsum_of_injective Complex.ofReal_injective _).symm

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- Powers of complex pullbacks of chart cutoffs add up to the sum of the powers of the real
pullbacks, read as a complex number. The sums are `finsum`s, so no finiteness of the family is
needed. -/
theorem finsum_complexCutoffPullback_one_pow_apply {ι : Type*}
    {e : ι → OpenPartialHomeomorph M E} (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)) (k : ℕ) (x : M) :
    ∑ᶠ i, (e i).complexCutoffPullback (he i) (ψ i) 1 x ^ k =
      ((∑ᶠ i, (e i).cutoffPullback (he i) (ψ i) 1 x ^ k : ℝ) : ℂ) := by
  simp only [OpenPartialHomeomorph.complexCutoffPullback_one_apply, ← Complex.ofReal_pow]
  exact (Complex.ofRealHom.toAddMonoidHom.map_finsum_of_injective Complex.ofReal_injective _).symm

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- **Chart cutoffs adding up to one cover the manifold.** If the complex pullbacks of chart cutoffs
`ψᵢ` add up to `1` at every point, then the chart sources cover `M`: at each point some `ψᵢ ∘ eᵢ` is
nonzero, so the point lies in the source of `eᵢ`. -/
theorem exists_mem_source_of_finsum_complexCutoffPullback_eq_one {ι : Type*}
    {e : ι → OpenPartialHomeomorph M E} (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
    (hψ : ∀ x, ∑ᶠ i, (e i).complexCutoffPullback (he i) (ψ i) 1 x = 1) (x : M) :
    ∃ i, x ∈ (e i).source := by
  by_contra! hx
  have h0 (i : ι) : (e i).complexCutoffPullback (he i) (ψ i) 1 x = 0 :=
    (e i).complexCutoffPullback_apply_of_notMem (he i) _ _ (hx i)
  simpa [finsum_eq_zero_of_forall_eq_zero h0] using hψ x

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- If finitely many chart cutoffs `ψᵢ`, read on `M` as `ψᵢ ∘ eᵢ` extended by `0`, add up to `1`
at every point, then so do their complex pullbacks: `∑ᵢ ψᵢ ∘ eᵢ = 1` as complex-valued smooth
functions on `M`. -/
theorem sum_complexCutoffPullback_one_eq_one {ι : Type*} [Fintype ι]
    {e : ι → OpenPartialHomeomorph M E} (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1) :
    ∑ i, (e i).complexCutoffPullback (he i) (ψ i) 1 = 1 := by
  ext x
  simp [OpenPartialHomeomorph.complexCutoffPullback_one_apply, ← Complex.ofReal_sum, hψ x]

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- Smooth functions `gᵢ` supported in the supports of the bump functions of a bump covering
subordinate to the sources of prescribed charts `eₓ` are pullbacks of cutoffs `ρᵢ` in the charts at
the centres `cᵢ`, inside open sets `Wᵢ` of the chart targets whose chart preimages form a locally
finite family. -/
private theorem exists_cutoffPullback_one_eq_of_smoothBumpCovering {ι : Type u}
    (e : M → OpenPartialHomeomorph M E) (he : ∀ x, e x ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    (fs : SmoothBumpCovering ι 𝓘(ℝ, E) M univ) (hfs : fs.IsSubordinate fun x ↦ (e x).source)
    (g : ι → C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (hg : ∀ i, tsupport (g i) ⊆ Function.support (fs i)) :
    ∃ (ρ : ∀ i, 𝓓(⟨(e (fs.c i)).target, (e (fs.c i)).open_target⟩, ℝ)) (W : ι → Set E),
      (∀ i, IsOpen (W i) ∧ tsupport (ρ i) ⊆ W i ∧ W i ⊆ (e (fs.c i)).target) ∧
        (LocallyFinite fun i ↦ (e (fs.c i)).symm '' W i) ∧
        ∀ i, (e (fs.c i)).cutoffPullback (he (fs.c i)) (ρ i) 1 = g i := by
  have hfsU (i : ι) : Function.support (fs i) ⊆ (e (fs.c i)).source :=
    (subset_tsupport _).trans (hfs i)
  choose ρ hρ using fun i ↦ (e (fs.c i)).exists_cutoffPullback_one_eq (he (fs.c i))
    ((fs i).hasCompactSupport.mono' ((subset_tsupport _).trans ((hg i).trans (subset_tsupport _))))
    ((hg i).trans (hfsU i))
  refine ⟨ρ, fun i ↦ e (fs.c i) '' Function.support (fs i), fun i ↦ ⟨?_, ?_, ?_⟩,
    fs.locallyFinite.subset fun i ↦
      ((e (fs.c i)).symm_image_image_of_subset_source (hfsU i)).subset, hρ⟩
  · exact (e (fs.c i)).isOpen_image_of_subset_source (fs i).isOpen_support (hfsU i)
  · -- `tsupport ρᵢ` is the chart image of `tsupport gᵢ = e_{cᵢ}⁻¹(tsupport ρᵢ)`.
    intro z hz
    have hzt := (ρ i).tsupport_subset hz
    refine ⟨(e (fs.c i)).symm z, hg i ?_, (e (fs.c i)).right_inv hzt⟩
    rw [← hρ i, OpenPartialHomeomorph.tsupport_cutoffPullback_one]
    exact mem_image_of_mem _ hz
  · exact (image_mono (hfsU i)).trans (e (fs.c i)).image_source_eq_target.subset

/-- **Chart cutoffs in prescribed charts summing to one, with locally finite envelopes.** Let `M`
be a Hausdorff σ-compact manifold modelled on a finite-dimensional space, and let each point `x`
lie in the source of a chart `eₓ` of the maximal atlas. There are points `cᵢ` and cutoffs `ρᵢ`
with compact supports in the targets of the charts `e_{cᵢ}`, such that the functions
`ρᵢ ∘ e_{cᵢ}`, extended by `0` off the chart sources (`OpenPartialHomeomorph.cutoffPullback`), add
up to `1` everywhere, together with open sets `Wᵢ` of the chart targets containing the supports of
the `ρᵢ` whose chart preimages `e_{cᵢ}⁻¹(Wᵢ)` form a locally finite family. Cutoffs chosen inside
the `Wᵢ`, such as cutoffs equal to `1` near the supports of the `ρᵢ`, then have locally finite
supports on `M` as well. Unlike `TauCeti.exists_locallyFinite_finsum_cutoffPullback_eq_one`, the
charts are given, for instance charts whose sources lie in the base sets of trivializations of
vector bundles. -/
theorem exists_locallyFinite_finsum_cutoffPullback_eq_one_of_mem_source [SigmaCompactSpace M]
    (e : M → OpenPartialHomeomorph M E) (he : ∀ x, e x ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    (hmem : ∀ x, x ∈ (e x).source) :
    ∃ (ι : Type u) (c : ι → M) (ρ : ∀ i, 𝓓(⟨(e (c i)).target, (e (c i)).open_target⟩, ℝ))
      (W : ι → Set E),
      (∀ i, IsOpen (W i) ∧ tsupport (ρ i) ⊆ W i ∧ W i ⊆ (e (c i)).target) ∧
        (LocallyFinite fun i ↦ (e (c i)).symm '' W i) ∧
        ∀ y, ∑ᶠ i, (e (c i)).cutoffPullback (he (c i)) (ρ i) 1 y = 1 := by
  obtain ⟨ι, fs, hfs⟩ := SmoothBumpCovering.exists_isSubordinate 𝓘(ℝ, E)
    (isClosed_univ : IsClosed (univ : Set M)) (U := fun x ↦ (e x).source)
    fun x _ ↦ (e x).open_source.mem_nhds (hmem x)
  -- A partition of unity `fᵢ` subordinate to the open supports of the bump functions `fsᵢ`, which
  -- form a locally finite family and have compact closures in the chart sources.
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E) isClosed_univ
    (fun i ↦ Function.support (fs i)) (fun i ↦ (fs i).isOpen_support)
    fun x _ ↦ mem_iUnion.2 ⟨_, fs.mem_support_ind x (mem_univ x)⟩
  obtain ⟨ρ, W, hW, hWf, hρ⟩ :=
    exists_cutoffPullback_one_eq_of_smoothBumpCovering e he fs hfs (fun i ↦ f i) hf
  refine ⟨ι, fs.c, ρ, W, hW, hWf, fun y ↦ ?_⟩
  simp_rw [hρ]
  exact f.sum_eq_one (mem_univ y)

/-- **Chart cutoffs in prescribed charts whose squares sum to one, with locally finite
envelopes.** Let `M` be a Hausdorff σ-compact manifold modelled on a finite-dimensional space, and
let each point `x` lie in the source of a chart `eₓ` of the maximal atlas. There are points `cᵢ`
and cutoffs `ρᵢ` with compact supports in the targets of the charts `e_{cᵢ}`, such that the squares
of the functions `ρᵢ ∘ e_{cᵢ}`, extended by `0` off the chart sources
(`OpenPartialHomeomorph.cutoffPullback`), add up to `1` everywhere, together with open sets `Wᵢ` of
the chart targets containing the supports of the `ρᵢ` whose chart preimages `e_{cᵢ}⁻¹(Wᵢ)` form a
locally finite family. This is the square counterpart of
`TauCeti.exists_locallyFinite_finsum_cutoffPullback_eq_one_of_mem_source`, and the counterpart of
`TauCeti.exists_locallyFinite_finsum_sq_cutoffPullback_eq_one` for prescribed charts. -/
theorem exists_locallyFinite_finsum_sq_cutoffPullback_eq_one_of_mem_source [SigmaCompactSpace M]
    (e : M → OpenPartialHomeomorph M E) (he : ∀ x, e x ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    (hmem : ∀ x, x ∈ (e x).source) :
    ∃ (ι : Type u) (c : ι → M) (ρ : ∀ i, 𝓓(⟨(e (c i)).target, (e (c i)).open_target⟩, ℝ))
      (W : ι → Set E),
      (∀ i, IsOpen (W i) ∧ tsupport (ρ i) ⊆ W i ∧ W i ⊆ (e (c i)).target) ∧
        (LocallyFinite fun i ↦ (e (c i)).symm '' W i) ∧
        ∀ y, ∑ᶠ i, (e (c i)).cutoffPullback (he (c i)) (ρ i) 1 y ^ 2 = 1 := by
  obtain ⟨ι, fs, hfs⟩ := SmoothBumpCovering.exists_isSubordinate 𝓘(ℝ, E)
    (isClosed_univ : IsClosed (univ : Set M)) (U := fun x ↦ (e x).source)
    fun x _ ↦ (e x).open_source.mem_nhds (hmem x)
  -- Normalize a partition of unity `fᵢ` subordinate to the open supports of the bump functions
  -- `fsᵢ` to a square partition `gᵢ`, with the same supports.
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E) isClosed_univ
    (fun i ↦ Function.support (fs i)) (fun i ↦ (fs i).isOpen_support)
    fun x _ ↦ mem_iUnion.2 ⟨_, fs.mem_support_ind x (mem_univ x)⟩
  obtain ⟨ρ, W, hW, hWf, hρ⟩ := exists_cutoffPullback_one_eq_of_smoothBumpCovering e he fs hfs
    f.sqrtNormalized fun i ↦ (f.tsupport_sqrtNormalized i).trans_subset (hf i)
  refine ⟨ι, fs.c, ρ, W, hW, hWf, fun y ↦ ?_⟩
  simp_rw [hρ]
  exact f.sum_sq_sqrtNormalized_eq_one (mem_univ y)

/-- **Chart cutoffs whose squares sum to one.** A Hausdorff σ-compact manifold modelled on a
finite-dimensional space has points `cᵢ` and cutoffs `χᵢ` with compact supports in the targets of
the preferred charts at the `cᵢ`, such that the chart preimages `(chartAt cᵢ)⁻¹(supp χᵢ)` form a
locally finite family and the squares of the functions `χᵢ ∘ chartAt cᵢ`, extended by `0` off the
chart sources (`OpenPartialHomeomorph.cutoffPullback`), add up to `1` everywhere. Such cutoffs
glue operators `Pᵢ` in the charts symmetrically, as `∑ᵢ χᵢ Pᵢ χᵢ`. -/
theorem exists_locallyFinite_finsum_sq_cutoffPullback_eq_one [SigmaCompactSpace M] :
    ∃ (ι : Type u) (c : ι → M)
      (χ : ∀ i, 𝓓(⟨(chartAt E (c i)).target, (chartAt E (c i)).open_target⟩, ℝ)),
      (LocallyFinite fun i ↦ (chartAt E (c i)).symm '' tsupport (χ i)) ∧
        ∀ y, ∑ᶠ i, (chartAt E (c i)).cutoffPullback (IsManifold.chart_mem_maximalAtlas (c i))
          (χ i) 1 y ^ 2 = 1 := by
  obtain ⟨ι, c, χ, W, hW, hWf, h⟩ :=
    exists_locallyFinite_finsum_sq_cutoffPullback_eq_one_of_mem_source (M := M) (chartAt E)
      IsManifold.chart_mem_maximalAtlas (mem_chart_source E)
  exact ⟨ι, c, χ, hWf.subset fun i ↦ image_mono (hW i).2.1, h⟩

variable (E M) in
/-- **Chart cutoffs with square sum `1`, and cutoffs equal to `1` on their supports.** On a
Hausdorff σ-compact manifold modelled on a finite-dimensional space there are charts `eᵢ` of the
maximal atlas, cutoffs `χᵢ` with locally finite supports whose squares, read on `M`, add up to `1`,
and cutoffs `θᵢ` equal to `1` on the support of `χᵢ`. This strengthens
`TauCeti.exists_locallyFinite_finsum_sq_cutoffPullback_eq_one` by the cutoffs `θᵢ`. -/
theorem exists_locallyFinite_finsum_sq_cutoffPullback_eq_one_and_eq_one_on_tsupport
    [SigmaCompactSpace M] :
    ∃ (ι : Type u) (e : ι → OpenPartialHomeomorph M E)
      (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
      (χ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)),
      (LocallyFinite fun i ↦ (e i).symm '' tsupport (χ i)) ∧
        (∀ i, ∀ y ∈ tsupport (χ i), θ i y = 1) ∧
        ∀ y, ∑ᶠ i, (e i).cutoffPullback (he i) (χ i) 1 y ^ 2 = 1 := by
  obtain ⟨ι, c, χ, hχ, hsq⟩ :=
    exists_locallyFinite_finsum_sq_cutoffPullback_eq_one (E := E) (M := M)
  choose θ hθ using fun i ↦ TestFunction.exists_eventually_eq_one
    (Ω := ⟨(chartAt E (c i)).target, (chartAt E (c i)).open_target⟩) (n := ⊤)
    (χ i).hasCompactSupport.isCompact (χ i).tsupport_subset
  exact ⟨ι, fun i ↦ chartAt E (c i), fun i ↦ IsManifold.chart_mem_maximalAtlas (c i), χ, θ, hχ,
    fun i y hy ↦ (hθ i).1.self_of_nhdsSet y hy, hsq⟩

/-- **Cutoffs for patched quantizations in prescribed charts.** Let `M` be σ-compact, with every
point `x` in the source of a chart `eₓ` of the maximal atlas. There are points `cᵢ` and cutoffs
`φᵢ`, `ψᵢ` in the targets of the charts `e_{cᵢ}` such that the pullbacks of the `φᵢ` add up to `1`,
each `ψᵢ` is equal to `1` near the support of `φᵢ`, and the chart preimages of their supports form a
locally finite family. -/
theorem exists_locallyFinite_finsum_complexCutoffPullback_eq_one_of_mem_source
    [SigmaCompactSpace M] (e : M → OpenPartialHomeomorph M E)
    (he : ∀ x, e x ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) (hx : ∀ x, x ∈ (e x).source) :
    ∃ (κ : Type u) (c : κ → M) (φ ψ : ∀ i, 𝓓(⟨(e (c i)).target, (e (c i)).open_target⟩, ℝ)),
      (LocallyFinite fun i ↦ (e (c i)).symm '' (tsupport (φ i) ∪ tsupport (ψ i))) ∧
        (∀ x, ∑ᶠ i, (e (c i)).complexCutoffPullback (he (c i)) (φ i) 1 x = 1) ∧
        ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (φ i)), ψ i y = 1 := by
  -- A partition of unity `φᵢ` in the charts, inside open sets `Wᵢ` with locally finite preimages.
  obtain ⟨κ, c, φ, W, hW, hWf, hφ⟩ :=
    exists_locallyFinite_finsum_cutoffPullback_eq_one_of_mem_source e he hx
  -- Cutoffs `ψᵢ` equal to `1` near the supports of the `φᵢ`, supported in the `Wᵢ`.
  choose ψ _ hψ hψW using fun i ↦
    (φ i).exists_cutoff_of_mem_nhdsSet_tsupport (n := ⊤) ((hW i).1.mem_nhdsSet.2 (hW i).2.1)
  refine ⟨κ, c, φ, ψ, hWf.subset fun i ↦ image_mono
    (union_subset (hW i).2.1 (subset_of_mem_nhdsSet (hψW i))),
    fun x ↦ ?_, hψ⟩
  rw [finsum_complexCutoffPullback_one_apply (fun i ↦ he (c i)), hφ x, Complex.ofReal_one]

/-- **Chart cutoffs summing to one, with locally finite envelopes.** A Hausdorff σ-compact manifold
modelled on a finite-dimensional space has points `cᵢ` and cutoffs `ρᵢ` with compact supports in
the targets of the preferred charts at the `cᵢ`, such that the functions `ρᵢ ∘ chartAt cᵢ`, extended
by `0` off the chart sources (`OpenPartialHomeomorph.cutoffPullback`), add up to `1` everywhere,
together with open sets `Wᵢ` of the chart targets containing the supports of the `ρᵢ` whose chart
preimages `(chartAt cᵢ)⁻¹(Wᵢ)` form a locally finite family. Cutoffs chosen inside the `Wᵢ`, such
as cutoffs equal to `1` near the supports of the `ρᵢ`, then have locally finite supports on `M`
as well. -/
theorem exists_locallyFinite_finsum_cutoffPullback_eq_one [SigmaCompactSpace M] :
    ∃ (ι : Type u) (c : ι → M)
      (ρ : ∀ i, 𝓓(⟨(chartAt E (c i)).target, (chartAt E (c i)).open_target⟩, ℝ))
      (W : ι → Set E),
      (∀ i, IsOpen (W i) ∧ tsupport (ρ i) ⊆ W i ∧ W i ⊆ (chartAt E (c i)).target) ∧
        (LocallyFinite fun i ↦ (chartAt E (c i)).symm '' W i) ∧
        ∀ y, ∑ᶠ i, (chartAt E (c i)).cutoffPullback (IsManifold.chart_mem_maximalAtlas (c i))
          (ρ i) 1 y = 1 :=
  exists_locallyFinite_finsum_cutoffPullback_eq_one_of_mem_source (chartAt E)
    IsManifold.chart_mem_maximalAtlas (mem_chart_source E)

/-- **Cutoffs in prescribed charts summing to one on a compact manifold.** If `M` is compact and
each point `x` lies in the source of a chart `eₓ` of the maximal atlas, there are finitely many
points `x` and cutoffs `ρₓ` with compact supports in the targets of the `eₓ` whose pullbacks
`ρₓ ∘ eₓ`, extended by `0` off the chart sources
(`OpenPartialHomeomorph.complexCutoffPullback`), are nonnegative and add up to `1`. Unlike
`IsCompact.exists_sum_cutoffPullback_eq_one`, the charts are given, for instance the preferred
charts restricted to the base sets of trivializations of vector bundles. -/
theorem exists_sum_complexCutoffPullback_eq_one [CompactSpace M]
    (e : M → OpenPartialHomeomorph M E) (he : ∀ x, e x ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    (hmem : ∀ x, x ∈ (e x).source) :
    ∃ (s : Finset M) (ρ : ∀ x, 𝓓(⟨(e x).target, (e x).open_target⟩, ℝ)),
      (∀ x p, 0 ≤ (e x).cutoffPullback (he x) (ρ x) 1 p) ∧
        ∑ x ∈ s, (e x).complexCutoffPullback (he x) (ρ x) 1 = 1 := by
  -- A smooth partition of unity `f` subordinate to the chart sources; on the compact space `M`
  -- only the finitely many `x ∈ s` have `f x ≠ 0`, and each `f x` is the pullback of a cutoff.
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E) isClosed_univ
    (fun x ↦ (e x).source) (fun x ↦ (e x).open_source) fun x _ ↦ mem_iUnion.2 ⟨x, hmem x⟩
  have hs := f.locallyFinite.finite_nonempty_of_compact
  choose ρ hρ using fun x ↦ (e x).exists_cutoffPullback_one_eq (he x)
    (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _)) (hf x)
  refine ⟨hs.toFinset, ρ, fun x p ↦ hρ x ▸ f.nonneg x p, ?_⟩
  ext p
  have hsum : ∑ x ∈ hs.toFinset, f x p = 1 :=
    f.sum_finsupport' p (mem_univ p) fun x hx ↦ hs.mem_toFinset.2 ⟨p, (f.mem_finsupport p).1 hx⟩
  simp only [ContMDiffMap.coe_sum, Finset.sum_apply,
    OpenPartialHomeomorph.complexCutoffPullback_one_apply, hρ, ContMDiffMap.coe_one, Pi.one_apply]
  exact_mod_cast hsum

/-- **Cutoffs in prescribed charts whose squares sum to one on a compact manifold.** If `M` is
compact and each point `x` lies in the source of a chart `eₓ` of the maximal atlas, there are
finitely many points `x` and cutoffs `ρₓ` with compact supports in the targets of the `eₓ` whose
pullbacks `ρₓ ∘ eₓ`, extended by `0` off the chart sources
(`OpenPartialHomeomorph.complexCutoffPullback`), have squares adding up to `1`. This is the square
counterpart of `TauCeti.exists_sum_complexCutoffPullback_eq_one`. -/
theorem exists_sum_sq_complexCutoffPullback_eq_one [CompactSpace M]
    (e : M → OpenPartialHomeomorph M E) (he : ∀ x, e x ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    (hmem : ∀ x, x ∈ (e x).source) :
    ∃ (s : Finset M) (ρ : ∀ x, 𝓓(⟨(e x).target, (e x).open_target⟩, ℝ)),
      ∑ x ∈ s, (e x).complexCutoffPullback (he x) (ρ x) 1 ^ 2 = 1 := by
  -- Normalize a smooth partition of unity `f` subordinate to the chart sources to a square
  -- partition `g`, with the same supports; on the compact space `M` only the finitely many
  -- `x ∈ s` have `g x ≠ 0`, and each `g x` is the pullback of a cutoff.
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E) isClosed_univ
    (fun x ↦ (e x).source) (fun x ↦ (e x).open_source) fun x _ ↦ mem_iUnion.2 ⟨x, hmem x⟩
  set g := f.sqrtNormalized
  have hs := f.locallyFinite.finite_nonempty_of_compact
  choose ρ hρ using fun x ↦ (e x).exists_cutoffPullback_one_eq (he x)
    (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _))
    (hf.tsupport_sqrtNormalized_subset x)
  refine ⟨hs.toFinset, ρ, ?_⟩
  ext p
  have hsum : ∑ x ∈ hs.toFinset, g x p ^ 2 = 1 := by
    rw [← f.sum_sq_sqrtNormalized_eq_one (mem_univ p)]
    refine (finsum_eq_sum_of_support_subset _ fun x hx ↦ hs.mem_toFinset.2 ⟨p, ?_⟩).symm
    simpa [g] using hx
  simp only [ContMDiffMap.coe_sum, ContMDiffMap.coe_pow, Finset.sum_apply, Pi.pow_apply,
    OpenPartialHomeomorph.complexCutoffPullback_one_apply, hρ, ContMDiffMap.coe_one, Pi.one_apply]
  exact_mod_cast hsum

end TauCeti

end ChartPartition

/-! ### Splitting an operator into chart pieces -/

namespace TauCeti

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [T2Space M]
  [IsManifold 𝓘(ℝ, E) ∞ M]

/-- **Splitting operators into chart pieces.** On a nonempty compact manifold modelled on a
nontrivial finite-dimensional space there are finitely many charts `e'ᵢⱼ` of the maximal atlas, with
cutoffs `φᵢⱼ` and `ψᵢⱼ` in their targets, such that every complex-linear operator `P` on the smooth
functions is `P = ∑ᵢⱼ φᵢⱼ P ψᵢⱼ`, the cutoffs being read on `M` through the charts. -/
theorem exists_forall_apply_eq_sum_complexCutoffPullback_mul_apply_mul [CompactSpace M]
    [Nonempty M] :
    ∃ (ι : Type u) (_ : Fintype ι) (κ : ι → Type u) (_ : ∀ i, Fintype (κ i))
      (e' : ∀ i, κ i → OpenPartialHomeomorph M E)
      (he' : ∀ i j, e' i j ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
      (φ ψ : ∀ i j, 𝓓(⟨(e' i j).target, (e' i j).open_target⟩, ℝ)),
      ∀ (P : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℂ), ℂ⟯) (u) (x : M),
        P u x = ∑ i, ∑ j, (e' i j).complexCutoffPullback (he' i j) (φ i j) 1 x *
          P ((e' i j).complexCutoffPullback (he' i j) (ψ i j) 1 * u) x := by
  classical
  -- A partition of unity `ρᵢ` on `M`, each `ρᵢ` supported in the source of a chart `eᵢ`.
  obtain ⟨ι, _, ρ, e, hρ1, he⟩ :=
    (isCompact_univ : IsCompact (univ : Set M)).exists_smoothPartition_mem_maximalAtlas_eqOn_symm
      (IsManifold.chart_mem_maximalAtlas (Classical.arbitrary M))
      (isCompact_empty (X := E)) (empty_subset _)
  choose he hρc hρe _ _ using he
  -- For each `i`, a partition of unity `σᵢⱼ` on `M`, with `σᵢⱼ` supported in the source of a chart
  -- `e'ᵢⱼ` that agrees with `eᵢ` on `eᵢ(supp ρᵢ)`. So `ρᵢ` is supported in that source too.
  choose κ _ σ e' hσ1 he' using fun i ↦
    (isCompact_univ : IsCompact (univ : Set M)).exists_smoothPartition_mem_maximalAtlas_eqOn_symm
      (he i) ((hρc i).image_of_continuousOn ((e i).continuousOn.mono (hρe i)))
      (image_subset_iff.2 fun p hp ↦ (e i).map_source (hρe i hp))
  choose he' hσc hσE hCE hEe using he'
  have hρE (i : ι) (j : κ i) : tsupport (ρ i) ⊆ (e' i j).source := fun p hp ↦ by
    rw [← (e i).left_inv (hρe i hp), ← hEe i j (mem_image_of_mem _ hp)]
    exact (e' i j).map_target (hCE i j (mem_image_of_mem _ hp))
  -- The functions `ρᵢ` and `σᵢⱼ` are cutoffs `φᵢⱼ` and `ψᵢⱼ` in the chart `e'ᵢⱼ`, read on `M`.
  choose φ hφ using fun i j ↦ (e' i j).exists_cutoffPullback_one_eq (he' i j) (hρc i) (hρE i j)
  choose ψ hψ using fun i j ↦ (e' i j).exists_cutoffPullback_one_eq (he' i j) (hσc i j) (hσE i j)
  refine ⟨ι, inferInstance, κ, inferInstance, e', he', φ, ψ, fun P u x ↦ ?_⟩
  -- `P u = ∑ᵢ ρᵢ P u = ∑ᵢ ∑ⱼ ρᵢ P (σᵢⱼ u)`.
  calc P u x = ∑ i, (ρ i x : ℂ) * P u x := by
        rw [← Finset.sum_mul, ← Complex.ofReal_sum, hρ1 x (mem_univ x), Complex.ofReal_one,
          one_mul]
    _ = _ := Finset.sum_congr rfl fun i _ ↦ by
        have hu : u = ∑ j, (e' i j).complexCutoffPullback (he' i j) (ψ i j) 1 * u := by
          ext p
          simp only [ContMDiffMap.coe_sum, ContMDiffMap.coe_mul, Finset.sum_apply, Pi.mul_apply,
            OpenPartialHomeomorph.complexCutoffPullback_one_apply, hψ, ← Finset.sum_mul,
            ← Complex.ofReal_sum, hσ1 i p (mem_univ p), Complex.ofReal_one, one_mul]
        conv_lhs => rw [hu]
        rw [map_sum, ContMDiffMap.coe_sum, Finset.sum_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [OpenPartialHomeomorph.complexCutoffPullback_one_apply, hφ]

end TauCeti
