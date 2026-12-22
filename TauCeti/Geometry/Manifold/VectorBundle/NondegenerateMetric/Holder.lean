/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiff.Holder
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.OpensModelSpace
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Trivialization
import TauCeti.Analysis.Holder.Jet.Bounds
import TauCeti.Geometry.Manifold.ContMDiff.Holder.ChartRange
import TauCeti.Geometry.Manifold.ContMDiff.Holder.Opens
import TauCeti.Topology.MetricSpace.Holder

/-!
# Local Hölder classes of nondegenerate metrics

A nondegenerate metric `g` on a manifold, of any signature, is of class `C^{n,α}_loc` when, near
every point `x`, its representative in the preferred chart at `x` is `C^n` with `α`-Hölder `n`-th
derivative. The manifold may have boundary or corners and may be modelled on any real normed
space, so the derivatives are taken within the range of the model with corners.

The definition `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsLocallyCkHolder` asks that the
metric read in the tangent-bundle trivialization at `x` be `C^{n,α}` at `x` in the sense of
`TauCeti.ContMDiffHolderAt`, so that it carries the `C^n` regularity and can be used to raise the
regularity of a metric known to be, say, only continuous. When `n` is at most the order `k` of the
metric this is a condition on the `n`-th derivative alone: `iteratedFDerivWithin ℝ n` of the chart
metric within `range I` is `α`-Hölder on `K ∩ range I`, for some neighbourhood `K` of the chart
point (`isLocallyCkHolderAt_iff_exists_mem_nhds`).

For `α ≤ 1` the class does not depend on charts. A change of chart composes the coefficients of the
metric with a smooth map and multiplies them twice by a smooth field of linear maps, and both
operations preserve `C^{n,α}`. So the condition at `x` may be tested in any trivialization of the
tangent-bundle atlas (`isLocallyCkHolderAt_iff_inTrivialization`), in the preferred chart at any
point whose chart contains `x` (`isLocallyCkHolderAt_iff_exists_mem_nhds_of_mem_source`), and in any
chart of the atlas (`isLocallyCkHolderAt_iff_exists_mem_nhds_of_mem_atlas`).

The bound `α ≤ 1` is needed: for `n = 0` and `α > 1` the condition in one chart says that the
coefficients are locally constant there, which a nonlinear change of chart destroys.

## Main definitions

* `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsLocallyCkHolderAt`: the metric is `C^{n,α}` near
  a point.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsLocallyCkHolder`: the metric is `C^{n,α}_loc`.

## Main results

* `isLocallyCkHolderAt_iff_exists_mem_nhds_of_mem_atlas` and
  `isLocallyCkHolder_iff_forall_mem_atlas`: independence of the chart;
  `isLocallyCkHolder_of_forall_exists_mem_atlas`: one chart around each point suffices.
* `isLocallyCkHolderAt_one_iff_exists_holderOnWith_fderivWithin_chartMetric`: for `k ≥ 1`, the
  metric is `C^{1,α}` near `x` exactly when the derivative of its chart metric within `range I` is
  `α`-Hölder near the chart point of `x`, in any chart around `x`.
* `isLocallyCkHolderAt_of_contMDiffAt` and `isLocallyCkHolder_of_succ_le`: a metric of class
  `C^{n+1}` is `C^{n,α}_loc`, for `α ≤ 1`.
* `IsLocallyCkHolderAt.contMDiffAt` and `IsLocallyCkHolder.contMDiff`: a metric of class
  `C^{n,α}_loc` is of class `C^n`.
* `IsLocallyCkHolder.of_le`: the classes decrease in `n + α`.
* `isLocallyCkHolderAt_ofContDiffOn_iff` and `isLocallyCkHolder_ofContDiffOn_iff`: a metric on an
  open subset of a normed space is `C^{n,α}` near a point, or `C^{n,α}_loc`, exactly when its field
  of coefficients is.
-/

public section

noncomputable section

open Bundle FiberBundle Filter Set
open scoped ContDiff Manifold NNReal Topology

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ∞ω}
  (g : ContMDiffNondegenerateMetric (I := I) (M := M) k) {n : ℕ} {α : ℝ≥0} {x : M}

variable (t : Trivialization E (TotalSpace.proj : TangentBundle I M → M))

/-! ### Metrics of class `C^{n,α}` near a point -/

/-- The metric `g` is of class `C^{n,α}` near `x`: read in the preferred trivialization of the
tangent bundle at `x`, it is `C^{n,α}` at `x`. For `n ≤ k` this says that the `n`-th derivative of
the chart metric at `x`, within the range of the model with corners, is `α`-Hölder near the chart
point (`isLocallyCkHolderAt_iff_exists_mem_nhds`). It is meant for `0 < α ≤ 1`; then the choice of
chart does not matter (`isLocallyCkHolderAt_iff_exists_mem_nhds_of_mem_atlas`). -/
def IsLocallyCkHolderAt (n : ℕ) (α : ℝ≥0) (x : M) : Prop :=
  ContMDiffHolderAt I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) n α (g.inCoordinates x) x

/-- The metric `g` is of class `C^{n,α}_loc`: it is of class `C^{n,α}` near every point. -/
def IsLocallyCkHolder (n : ℕ) (α : ℝ≥0) : Prop :=
  ∀ x, g.IsLocallyCkHolderAt n α x

theorem isLocallyCkHolderAt_def :
    g.IsLocallyCkHolderAt n α x ↔
      ContMDiffHolderAt I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) n α (g.inCoordinates x) x :=
  Iff.rfl

theorem isLocallyCkHolder_iff : g.IsLocallyCkHolder n α ↔ ∀ x, g.IsLocallyCkHolderAt n α x :=
  Iff.rfl

/-- Lowering the recorded regularity of a metric does not change its Hölder classes. -/
@[simp]
theorem isLocallyCkHolderAt_ofLE {l : ℕ∞ω} (hlk : l ≤ k) :
    (g.ofLE hlk).IsLocallyCkHolderAt n α x ↔ g.IsLocallyCkHolderAt n α x := by
  rw [isLocallyCkHolderAt_def, isLocallyCkHolderAt_def, inCoordinates_ofLE]

/-- Lowering the recorded regularity of a metric does not change its Hölder classes. -/
@[simp]
theorem isLocallyCkHolder_ofLE {l : ℕ∞ω} (hlk : l ≤ k) :
    (g.ofLE hlk).IsLocallyCkHolder n α ↔ g.IsLocallyCkHolder n α :=
  forall_congr' fun _ ↦ g.isLocallyCkHolderAt_ofLE hlk

variable {g}

/-- A metric of class `C^{n,α}_loc` is `C^{n,α}` near every point. -/
theorem IsLocallyCkHolder.isLocallyCkHolderAt (h : g.IsLocallyCkHolder n α) (x : M) :
    g.IsLocallyCkHolderAt n α x :=
  h x

/-- A metric of class `C^{n,α}` near `x` is of class `C^{j,β}` near `x` when `j ≤ n`, `β ≤ 1` and
`j + β ≤ n + α`. -/
theorem IsLocallyCkHolderAt.of_le (h : g.IsLocallyCkHolderAt n α x) {j : ℕ} {β : ℝ≥0} (hj : j ≤ n)
    (hβ : β ≤ 1) (horder : (j : ℝ≥0) + β ≤ n + α) : g.IsLocallyCkHolderAt j β x :=
  ContMDiffHolderAt.of_le h hj hβ horder

/-- A metric of class `C^{n,α}_loc` is of class `C^{j,β}_loc` when `j ≤ n`, `β ≤ 1` and
`j + β ≤ n + α`. -/
theorem IsLocallyCkHolder.of_le (h : g.IsLocallyCkHolder n α) {j : ℕ} {β : ℝ≥0} (hj : j ≤ n)
    (hβ : β ≤ 1) (horder : (j : ℝ≥0) + β ≤ n + α) : g.IsLocallyCkHolder j β :=
  fun x ↦ (h x).of_le hj hβ horder

/-- **`C^{n,α}` implies `C^n`.** A metric that is `C^{n,α}` near `x` is of class `C^n` at `x`,
whatever its recorded regularity. -/
theorem IsLocallyCkHolderAt.contMDiffAt (h : g.IsLocallyCkHolderAt n α x) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (g y)) x := by
  rw [Bundle.contMDiffAt_section_iff]
  exact (ContMDiffHolderAt.contMDiffAt h).congr_of_eventuallyEq
    (.of_forall fun y ↦ g.snd_trivializationAt_apply x y)

/-- **`C^{n,α}_loc` implies `C^n`.** A metric of class `C^{n,α}_loc` is of class `C^n`, whatever its
recorded regularity. -/
theorem IsLocallyCkHolder.contMDiff (h : g.IsLocallyCkHolder n α) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (g y)) :=
  fun x ↦ (h x).contMDiffAt

variable (g)

/-- **`C^{n+1}` implies `C^{n,α}`.** For `α ≤ 1`, a metric that is of class `C^{n+1}` at `x`,
whatever its recorded regularity, is `C^{n,α}` near `x`. -/
theorem isLocallyCkHolderAt_of_contMDiffAt (hα : α ≤ 1)
    (h : ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) (n + 1 : ℕ)
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (g y)) x) :
    g.IsLocallyCkHolderAt n α x := by
  rw [Bundle.contMDiffAt_section_iff] at h
  have h' : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) (n + 1 : ℕ) (g.inCoordinates x) x :=
    h.congr_of_eventuallyEq (.of_forall fun y ↦ (g.snd_trivializationAt_apply x y).symm)
  exact h'.contMDiffHolderAt_one.of_exponent_le hα

/-- **`C^{n+1}` implies `C^{n,α}_loc`.** For `α ≤ 1`, a metric of class `C^k` with `n + 1 ≤ k` is of
class `C^{n,α}_loc`. -/
theorem isLocallyCkHolder_of_succ_le (hn : ((n + 1 : ℕ) : ℕ∞ω) ≤ k) (hα : α ≤ 1) :
    g.IsLocallyCkHolder n α :=
  fun x ↦ g.isLocallyCkHolderAt_of_contMDiffAt hα ((g.contMDiff x).of_le hn)

/-! ### Tests in charts and independence of the chart -/

/-- **The Hölder condition in the preferred chart.** For `n ≤ k`, the metric is `C^{n,α}` near `x`
exactly when the `n`-th derivative within `range I` of the chart metric at `x` is `α`-Hölder on
`K ∩ range I`, for some neighbourhood `K` of the chart point. This holds for every `α`. -/
theorem isLocallyCkHolderAt_iff_exists_mem_nhds (hn : (n : ℕ∞ω) ≤ k) :
    g.IsLocallyCkHolderAt n α x ↔ ∃ K ∈ 𝓝 (extChartAt I x x), ∃ C : ℝ≥0,
      HolderOnWith C α (iteratedFDerivWithin ℝ n (g.chartMetric x) (range I)) (K ∩ range I) := by
  have hrep : writtenInExtChartAt I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) x (g.inCoordinates x) =
      g.chartMetric x := by
    funext z
    simp only [chartMetric_def, mfld_simps]
  have hreg : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) n (g.inCoordinates x) x :=
    (g.contMDiffAt_inTrivialization_of_le (trivializationAt E (TangentSpace I) x) hn
      (mem_baseSet_trivializationAt E (TangentSpace I) x)).congr_of_eventuallyEq
      (g.inCoordinates_eventuallyEq_inTrivialization x)
  rw [isLocallyCkHolderAt_def, contMDiffHolderAt_iff_exists_mem_nhds hreg, hrep]

variable (x) in
/-- **Independence of the trivialization.** For `α ≤ 1`, the metric is `C^{n,α}` near `x` exactly
when it is so read in any trivialization of the tangent-bundle atlas whose base set contains
`x`. -/
theorem isLocallyCkHolderAt_iff_inTrivialization [MemTrivializationAtlas t] (hα : α ≤ 1)
    (hx : x ∈ t.baseSet) :
    g.IsLocallyCkHolderAt n α x ↔
      ContMDiffHolderAt I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) n α (g.inTrivialization t) x := by
  -- The metric read in `t₁` is the congruence of the metric read in `t₂` by the coordinate change.
  have key (t₁ t₂ : Trivialization E (TotalSpace.proj : TangentBundle I M → M))
      [MemTrivializationAtlas t₁] [MemTrivializationAtlas t₂] (h₁ : x ∈ t₁.baseSet)
      (h₂ : x ∈ t₂.baseSet)
      (h : ContMDiffHolderAt I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) n α (g.inTrivialization t₂) x) :
      ContMDiffHolderAt I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) n α (g.inTrivialization t₁) x := by
    have hc : ContMDiffHolderAt I 𝓘(ℝ, E →L[ℝ] E) n α
        (fun y ↦ (t₁.coordChangeL ℝ t₂ y : E →L[ℝ] E)) x :=
      (contMDiffAt_coordChangeL (n := ((n + 1 : ℕ) : ℕ∞ω)) h₁ h₂).contMDiffHolderAt_one
        |>.of_exponent_le hα
    refine (h.bilinearComp hα hc hc).congr_of_eventuallyEq ?_
    filter_upwards [t₁.open_baseSet.mem_nhds h₁, t₂.open_baseSet.mem_nhds h₂] with y hy₁ hy₂
    exact g.inTrivialization_eq_bilinearComp t₂ t₁ ⟨hy₁, hy₂⟩
  have hx' := mem_baseSet_trivializationAt E (TangentSpace I) x
  rw [isLocallyCkHolderAt_def,
    contMDiffHolderAt_congr (g.inCoordinates_eventuallyEq_inTrivialization x)]
  exact ⟨key t _ hx hx', key _ t hx' hx⟩

/-- **Independence of the chart.** For `n ≤ k` and `α ≤ 1`, the metric is `C^{n,α}` near `x` exactly
when, in any chart `e` of the atlas around `x`, the `n`-th derivative within `range I` of the metric
read in `e` is `α`-Hölder on `K ∩ range I`, for some neighbourhood `K` of the chart point. -/
theorem isLocallyCkHolderAt_iff_exists_mem_nhds_of_mem_atlas (hn : (n : ℕ∞ω) ≤ k) (hα : α ≤ 1)
    (e : atlas H M) (hx : x ∈ e.val.source) :
    g.IsLocallyCkHolderAt n α x ↔ ∃ K ∈ 𝓝 (e.val.extend I x), ∃ C : ℝ≥0,
      HolderOnWith C α (iteratedFDerivWithin ℝ n (g.atlasChartMetric e) (range I))
        (K ∩ range I) := by
  have hx' : x ∈ (tangentTrivialization I e).baseSet := by rwa [baseSet_tangentTrivialization]
  have he : e.val ∈ IsManifold.maximalAtlas I ((n + 1 : ℕ) : ℕ∞ω) M :=
    IsManifold.subset_maximalAtlas e.property
  have hrep : g.atlasChartMetric e =
      g.inTrivialization (tangentTrivialization I e) ∘ (e.val.extend I).symm :=
    funext fun z ↦ g.atlasChartMetric_def e z
  rw [g.isLocallyCkHolderAt_iff_inTrivialization x (tangentTrivialization I e) hα hx',
    contMDiffHolderAt_iff_exists_mem_nhds_of_mem_maximalAtlas hα
      (g.contMDiffAt_inTrivialization_of_le _ hn hx') he hx, hrep]

/-- For `n ≤ k` and `α ≤ 1`, the metric is `C^{n,α}` near `x` exactly when the `n`-th derivative
within `range I` of the chart metric at `a` is `α`-Hölder on `K ∩ range I` for some neighbourhood
`K` of the chart point of `x`, for any `a` whose preferred chart contains `x`. -/
theorem isLocallyCkHolderAt_iff_exists_mem_nhds_of_mem_source (hn : (n : ℕ∞ω) ≤ k) (hα : α ≤ 1)
    {a : M} (hx : x ∈ (extChartAt I a).source) :
    g.IsLocallyCkHolderAt n α x ↔ ∃ K ∈ 𝓝 (extChartAt I a x), ∃ C : ℝ≥0,
      HolderOnWith C α (iteratedFDerivWithin ℝ n (g.chartMetric a) (range I)) (K ∩ range I) := by
  -- On the chart target, a neighbourhood of the chart point within `range I`, the two readings
  -- of the metric agree, hence so do their derivatives near the chart point.
  have heq : g.atlasChartMetric (achart H a) =ᶠ[𝓝[range I] extChartAt I a x] g.chartMetric a :=
    Filter.eventually_of_mem (extChartAt_target_mem_nhdsWithin' hx) fun _ hz ↦
      g.atlasChartMetric_achart a hz
  obtain ⟨U, hU, hUeq⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
    (heq.iteratedFDerivWithin (𝕜 := ℝ) (n := n))
  rw [g.isLocallyCkHolderAt_iff_exists_mem_nhds_of_mem_atlas hn hα (achart H a)
    (by simpa only [extChartAt_source, achart_val] using hx)]
  constructor
  · rintro ⟨K, hK, C, hC⟩
    exact ⟨K ∩ U, inter_mem hK hU, C, (hC.mono (inter_subset_inter_left _ inter_subset_left)).congr
      fun z hz ↦ hUeq ⟨hz.1.2, hz.2⟩⟩
  · rintro ⟨K, hK, C, hC⟩
    exact ⟨K ∩ U, inter_mem hK hU, C, (hC.mono (inter_subset_inter_left _ inter_subset_left)).congr
      fun z hz ↦ (hUeq ⟨hz.1.2, hz.2⟩).symm⟩

section FirstDerivative

-- Cache the canonical bilinear-space instances locally: synthesizing the metric on the operator
-- space where the derivative of the chart metric lives fails otherwise.
/-- The canonical normed additive group on metric bilinear forms, cached for the first derivative
of the chart metric. -/
local instance chartMetricBilinearNormedAddCommGroup :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

/-- The canonical real normed space on metric bilinear forms, cached for the first derivative of
the chart metric. -/
local instance chartMetricBilinearNormedSpace :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

/-- **The `C^{1,α}` condition in a chart.** For a metric of class `C^k` with `k ≥ 1`, and `α ≤ 1`,
the metric is `C^{1,α}` near `x` exactly when the derivative within `range I` of the chart metric
at `a` is `α`-Hölder on a neighbourhood of the chart point of `x` within `range I`, for any `a`
whose preferred chart contains `x`. This is the order-one case of
`isLocallyCkHolderAt_iff_exists_mem_nhds_of_mem_source`. -/
theorem isLocallyCkHolderAt_one_iff_exists_holderOnWith_fderivWithin_chartMetric (hk : 1 ≤ k)
    (hα : α ≤ 1) {a : M} (hx : x ∈ (extChartAt I a).source) :
    g.IsLocallyCkHolderAt 1 α x ↔ ∃ C : ℝ≥0, ∃ t ∈ 𝓝[range I] extChartAt I a x,
      HolderOnWith C α (fderivWithin ℝ (g.chartMetric a) (range I)) t := by
  -- Within `range I`, the first iterated derivative is the derivative, up to an isometry.
  have key {C : ℝ≥0} {t : Set E} (ht : t ⊆ range I) :
      HolderOnWith C α (iteratedFDerivWithin ℝ 1 (g.chartMetric a) (range I)) t ↔
        HolderOnWith C α (fderivWithin ℝ (g.chartMetric a) (range I)) t :=
    (holderOnWith_iteratedFDerivWithin_succ_iff (j := 0) I.uniqueDiffOn ht).trans
      holderOnWith_iteratedFDerivWithin_zero_iff
  rw [g.isLocallyCkHolderAt_iff_exists_mem_nhds_of_mem_source (by exact_mod_cast hk) hα hx]
  constructor
  · rintro ⟨K, hK, C, hC⟩
    exact ⟨C, K ∩ range I, inter_mem (mem_nhdsWithin_of_mem_nhds hK) self_mem_nhdsWithin,
      (key inter_subset_right).1 hC⟩
  · rintro ⟨C, t, ht, hC⟩
    obtain ⟨K, hK, hKt⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 ht
    exact ⟨K, hK, C, (key inter_subset_right).2 (hC.mono hKt)⟩

end FirstDerivative

/-- **`C^{n,α}_loc` in every chart.** For `n ≤ k` and `α ≤ 1`, a metric of class `C^{n,α}_loc`
satisfies the Hölder condition in every chart of the atlas, at every point of its source. -/
theorem isLocallyCkHolder_iff_forall_mem_atlas (hn : (n : ℕ∞ω) ≤ k) (hα : α ≤ 1) :
    g.IsLocallyCkHolder n α ↔ ∀ e : atlas H M, ∀ x ∈ e.val.source,
      ∃ K ∈ 𝓝 (e.val.extend I x), ∃ C : ℝ≥0,
        HolderOnWith C α (iteratedFDerivWithin ℝ n (g.atlasChartMetric e) (range I))
          (K ∩ range I) :=
  ⟨fun h e _ hx ↦ (g.isLocallyCkHolderAt_iff_exists_mem_nhds_of_mem_atlas hn hα e hx).1 (h _),
    fun h x ↦ (g.isLocallyCkHolderAt_iff_exists_mem_nhds_of_mem_atlas hn hα (achart H x)
      (mem_chart_source H x)).2 (h _ x (mem_chart_source H x))⟩

/-- **One chart around each point suffices.** For `n ≤ k` and `α ≤ 1`, a metric is of class
`C^{n,α}_loc` as soon as the Hölder condition holds at each point in one chart of the atlas around
it. -/
theorem isLocallyCkHolder_of_forall_exists_mem_atlas (hn : (n : ℕ∞ω) ≤ k) (hα : α ≤ 1)
    (h : ∀ x : M, ∃ e : atlas H M, x ∈ e.val.source ∧ ∃ K ∈ 𝓝 (e.val.extend I x), ∃ C : ℝ≥0,
      HolderOnWith C α (iteratedFDerivWithin ℝ n (g.atlasChartMetric e) (range I))
        (K ∩ range I)) :
    g.IsLocallyCkHolder n α := fun x ↦ by
  obtain ⟨e, hx, hK⟩ := h x
  exact (g.isLocallyCkHolderAt_iff_exists_mem_nhds_of_mem_atlas hn hα e hx).2 hK

/-! ### Metrics given by their coefficients on an open set -/

/-- The metric `ofContDiffOn U b` is `C^{n,α}` near `x ∈ U` exactly when its field `b` of
coefficients is `C^{n,α}` at `x`. -/
theorem isLocallyCkHolderAt_ofContDiffOn_iff (U : TopologicalSpace.Opens E)
    (b : E → E →L[ℝ] E →L[ℝ] ℝ) (hb : ContDiffOn ℝ k b U)
    (hsymm : ∀ x ∈ U, (b x).toBilinForm.IsSymm)
    (hnd : ∀ x ∈ U, (b x).toBilinForm.Nondegenerate) (x : U) :
    (ofContDiffOn U b hb hsymm hnd).IsLocallyCkHolderAt n α x ↔
      ContMDiffHolderAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) n α b x := by
  have hread : (ofContDiffOn U b hb hsymm hnd).inCoordinates x = b ∘ (Subtype.val : U → E) :=
    funext fun y ↦ inCoordinates_ofContDiffOn U b hb hsymm hnd x y
  rw [isLocallyCkHolderAt_def, hread, contMDiffHolderAt_comp_subtypeVal_iff]

/-- The metric `ofContDiffOn U b` is `C^{n,α}_loc` exactly when its field `b` of coefficients is
`C^{n,α}` on `U`. -/
theorem isLocallyCkHolder_ofContDiffOn_iff (U : TopologicalSpace.Opens E)
    (b : E → E →L[ℝ] E →L[ℝ] ℝ) (hb : ContDiffOn ℝ k b U)
    (hsymm : ∀ x ∈ U, (b x).toBilinForm.IsSymm)
    (hnd : ∀ x ∈ U, (b x).toBilinForm.Nondegenerate) :
    (ofContDiffOn U b hb hsymm hnd).IsLocallyCkHolder n α ↔
      ContMDiffHolderOn 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) n α b U := by
  simp only [isLocallyCkHolder_iff, isLocallyCkHolderAt_ofContDiffOn_iff, contMDiffHolderOn_iff,
    Subtype.forall, SetLike.mem_coe]

end TauCeti.Manifold.ContMDiffNondegenerateMetric
