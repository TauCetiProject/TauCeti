/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.PreciseRepresentative
public import TauCeti.Analysis.Holder.Normed
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.Mollification.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Convex.Topology
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.Analysis.Convex.Measure
import TauCeti.Data.ENNReal.Inv
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.MeasureTheory.Function.Campanato
import TauCeti.MeasureTheory.Function.LpSeminorm.Const
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.Topology.MetricSpace.Holder

/-!
# Lipschitz and Hölder representatives on convex domains

The precise representative of a real `W^{1,p}` function, for any exponent `1 ≤ p ≤ ∞`, whose weak
gradient is essentially bounded by `M` on an open subset `V` of its domain is `M`-Lipschitz on each
convex subset of `V` (`TauCeti.W1p.lipschitzOnWith_preciseRepresentative_of_ae_norm_gradient_le`).
The value need not be bounded, and neither boundedness of the domain nor boundary regularity is
needed. For a `W^{1,∞}` function this gives a Lipschitz bound on each convex subset of the domain,
with the essential supremum of the weak gradient over the whole domain as a uniform constant; when
the domain itself is convex, no smaller constant works on all of it. In particular the whole-space
representative has this bound. On an arbitrary open domain the representative is therefore locally
Lipschitz, and by Rademacher's theorem its classical directional derivatives, which exist almost
everywhere, are the components of the weak gradient.

The proof mollifies on a neighborhood of each segment, without assuming that smooth functions are
dense in the `W^{1,∞}` norm. On an open convex set, for each fixed segment the mollifications with
a sufficiently small bump radius change by at most `M` times its length between its endpoints, and
the mollifications converge almost everywhere, so there the precise representative agrees almost
everywhere with an `M`-Lipschitz function, and hence equals it. Every segment of a convex subset of
`V` has an open convex neighborhood in `V`, which gives the general case. This is how a weak
solution of an elliptic equation whose gradient is known to be locally bounded, for instance Hölder
continuous, is shown to be locally Lipschitz. If the weak gradient is essentially bounded on the
`ρ`-thickening of a set `S` inside the domain, then the precise representative of the value is
Hölder on the `ρ / 2`-thickening with every exponent at most one
(`TauCeti.W1p.exists_holderOnWith_preciseRepresentative_of_ae_norm_gradient_le`). Boundedness on the
`ρ / 2`-thickening is derived in the proof from `u ∈ Lᵖ` and the local Lipschitz estimate.
On a convex domain, bounded or not, a weak gradient essentially bounded by `M` gives `u` a
representative that is `M`-Lipschitz on the closure
(`TauCeti.W1p.exists_lipschitzOnWith_closure_ae_eq_of_ae_norm_gradient_le`). If the domain is also
bounded, this representative is `α`-Hölder on the closure for every `α ≤ 1`
(`TauCeti.W1p.exists_holderOnWith_closure_ae_eq_of_ae_norm_gradient_le`); so does a weak gradient
continuous up to the boundary (`TauCeti.W1p.exists_holderOnWith_closure_ae_eq_of_gradient_ae_eq`).

For `p` above the dimension `n`, **Morrey's inequality holds up to the boundary of a bounded
convex domain** `Ω`: the precise representative of `u ∈ W^{1,p}(Ω)` is Hölder continuous
on all of `Ω` with exponent `1 - n / p` and constant `C ‖∇u‖_{Lᵖ(Ω)}`, and it extends to a Hölder
function on `closure Ω`. The constant `C = TauCeti.W1p.convexMorreyConst μ p (diam Ω / ρ)` is
explicit: if `Ω` contains a ball of radius `ρ`, it depends only on `n`, `p`, the measure of the unit
ball and the ratio `diam Ω / ρ`. Averaging the Hölder bound over `Ω` bounds the representative by
`|Ω| ^ (-1 / p) ‖u‖_{Lᵖ(Ω)} + C (diam Ω) ^ (1 - n / p) ‖∇u‖_{Lᵖ(Ω)}`, so Morrey's embedding
`W^{1,p}(Ω) → C^{0,1-n/p}(closure Ω)` is a bounded linear map with an explicit bound, obtained
without an extension operator. For `p = ∞` the Lipschitz bound above has the sharp constant. The
proof is Campanato's. A convex set
containing a ball `B(z, ρ)` fills a fixed fraction of every ball `B(x, r)` centred in it with
`r ≤ 2 diam Ω` (`Convex.ofReal_div_pow_mul_addHaar_closedBall_le_addHaar_closedBall_inter`), and
`B(x, r) ∩ Ω` is convex, so the Poincaré–Wirtinger inequality
`TauCeti.W1p.eLpNorm_value_sub_setAverage_le_of_convex` together with Hölder's inequality bounds
the mean oscillation of `u` there by a multiple of `r ^ (1 - n / p)`. Campanato's theorem on sets
with the measure density property,
`TauCeti.MeasureTheory.holderOnWith_preciseRepresentative_restrict_of_setAverage_norm_sub_le`,
then gives the Hölder bound.

## Main declarations

* `TauCeti.W1p.lipschitzOnWith_preciseRepresentative_of_ae_norm_gradient_le`: the Lipschitz
  bound for `W^{1,p}` functions on convex subsets of an open set where the gradient is essentially
  bounded.
* `TauCeti.W1p.lipschitzOnWith_preciseRepresentative_of_convex`: the Lipschitz bound for
  `W^{1,∞}` on convex subsets of the domain, with the essential supremum of the weak gradient as a
  uniform constant.
* `TauCeti.W1p.dist_preciseRepresentative_le_of_segment_subset`: along a path of three segments
  in the domain, the representative varies by at most `M` times the length of the path.
* `TauCeti.W1p.locallyLipschitzOn_preciseRepresentative`,
  `TauCeti.W1p.lineDeriv_preciseRepresentative_ae_eq`: on any open domain the `W^{1,∞}`
  representative is locally Lipschitz, with classical directional derivatives a.e. equal to the
  components of the weak gradient.
* `TauCeti.W1p.exists_holderOnWith_preciseRepresentative_of_ae_norm_gradient_le`: Hölder bounds
  on thickenings from an essential bound on the weak gradient.
* `TauCeti.W1p.exists_lipschitzOnWith_closure_ae_eq_of_ae_norm_gradient_le`: on a convex domain, a
  gradient essentially bounded by `M` gives a representative `M`-Lipschitz up to the boundary.
* `TauCeti.W1p.exists_holderOnWith_closure_ae_eq_of_ae_norm_gradient_le`: on a bounded convex
  domain, an essentially bounded gradient gives a representative Hölder up to the boundary.
* `TauCeti.W1p.exists_holderOnWith_closure_ae_eq_of_gradient_ae_eq`: the same when the gradient
  agrees almost everywhere with a field continuous up to the boundary.
* `TauCeti.W1p.convexMorreyConst`: the constant of Morrey's inequality on a bounded convex domain.
* `TauCeti.W1p.holderOnWith_preciseRepresentative_of_convex`: Morrey's inequality on a bounded
  convex domain, for the precise representative.
* `TauCeti.W1p.exists_holderOnWith_closure_ae_eq_of_convex`: a representative Hölder continuous
  on the closure of a bounded convex domain.
* `TauCeti.W1p.abs_preciseRepresentative_le_of_convex`: the supremum bound.
* `TauCeti.W1p.exists_morreyEmbeddingL_of_convex`: Morrey's embedding
  `W^{1,p}(Ω) →L[ℝ] C^{0,1-n/p}(closure Ω)` with its norm bound.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §5.8.2.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 7.17 and Lemma 7.16.
* S. Campanato, *Proprietà di hölderianità di alcune classi di funzioni*, Ann. Scuola Norm. Sup.
  Pisa (3) 17 (1963), 175–188.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace Set Metric Filter TauCeti.MeasureTheory
open scoped Topology Convolution ENNReal NNReal InnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}

private theorem W1p.memLp_indicator_preciseRepresentative {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : W1p μ Ω p) :
    MemLp ((Ω : Set E).indicator (preciseRepresentative μ (W1p.value u))) p μ := by
  apply (memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet).2
  exact (Lp.memLp (W1p.value u)).ae_eq (W1p.ae_eq_preciseRepresentative u)

private theorem W1p.norm_fderiv_convolution_indicator_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : W1p μ Ω p) {M : ℝ≥0} (hM : ∀ᵐ x ∂μ.restrict Ω, ‖W1p.gradient u x‖ ≤ M)
    (ρ : ContDiffBump (0 : E)) {z : E}
    (hz : ∀ y ∈ tsupport (ρ.normed μ), z - y ∈ Ω) :
    ‖fderiv ℝ (ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ]
      ((Ω : Set E).indicator (preciseRepresentative μ (W1p.value u)))) z‖ ≤ M := by
  let f := (Ω : Set E).indicator (preciseRepresentative μ (W1p.value u))
  let G := (Ω : Set E).indicator (fun x ↦ innerSL ℝ (W1p.gradient u x))
  have hf := W1p.memLp_indicator_preciseRepresentative u
  have hG₀ : MemLp (fun x ↦ innerSL ℝ (W1p.gradient u x)) p (μ.restrict Ω) :=
    (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).comp_memLp' (Lp.memLp (W1p.gradient u))
  have hG : MemLp G p μ := by
    exact (memLp_indicator_iff_restrict (f := fun x ↦ innerSL ℝ (W1p.gradient u x))
      Ω.isOpen.measurableSet.nullMeasurableSet).2 hG₀
  have hweak : HasWeakFDerivOn μ Ω f G := by
    exact ((W1p.hasWeakFDerivOn u).congr_ae (W1p.ae_eq_preciseRepresentative u)).indicator
  have hbound : ∀ᵐ x ∂μ, ‖G x‖ ≤ M := by
    filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).1 hM] with x hx
    by_cases hxΩ : x ∈ Ω
    · simpa [G, hxΩ] using hx hxΩ
    · simp [G, hxΩ]
  rw [← convolution_flip, hweak.fderiv_convolution_right (hf.locallyIntegrable Fact.out)
    (hG.locallyIntegrable Fact.out) _ ρ.contDiff_normed ρ.hasCompactSupport_normed z hz,
    convolution_flip]
  exact ρ.norm_normed_convolution_le hbound z

/-- Mollifying with a bump of radius at most `δ`, where the closed `δ`-thickening of the segment
`[x, y]` lies in the domain, gives values at `x` and `y` at distance at most `M * dist x y`, where
`M` bounds the weak gradient almost everywhere. -/
private theorem W1p.dist_convolution_indicator_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W1p μ Ω p)
    {M : ℝ≥0} (hM : ∀ᵐ x ∂μ.restrict Ω, ‖W1p.gradient u x‖ ≤ M) {x y : E} {δ : ℝ}
    (hδ : cthickening δ (segment ℝ x y) ⊆ Ω) (ρ : ContDiffBump (0 : E)) (hρ : ρ.rOut ≤ δ) :
    dist ((ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ]
        ((Ω : Set E).indicator (preciseRepresentative μ (W1p.value u)))) x)
      ((ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ]
        ((Ω : Set E).indicator (preciseRepresentative μ (W1p.value u)))) y) ≤ M * dist x y := by
  rw [dist_eq_norm, dist_eq_norm]
  apply (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
  · intro z _
    exact (ρ.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      ρ.contDiff_normed ((W1p.memLp_indicator_preciseRepresentative u).locallyIntegrable Fact.out)
        (n := ⊤)).differentiable (by simp) z
  · intro z hz
    refine W1p.norm_fderiv_convolution_indicator_le u hM ρ fun v hv ↦ hδ ?_
    apply mem_cthickening_of_dist_le _ z δ _ hz
    rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
    rw [ρ.tsupport_normed_eq, mem_closedBall, dist_zero_right] at hv
    exact hv.trans hρ
  · exact right_mem_segment ℝ x y
  · exact left_mem_segment ℝ x y

/-- The case of `W1p.lipschitzOnWith_preciseRepresentative_of_ae_norm_gradient_le` where the
convex set is the open set `V` itself. -/
private theorem W1p.lipschitzOnWith_preciseRepresentative_of_isOpen_convex {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (u : W1p μ Ω p) {V : Opens E} (hV : V ≤ Ω) (hVc : Convex ℝ (V : Set E))
    {M : ℝ≥0} (hM : ∀ᵐ x ∂μ.restrict V, ‖W1p.gradient u x‖ ≤ M) :
    LipschitzOnWith M (preciseRepresentative μ (W1p.value u)) V := by
  -- Pass to the restriction `w` of `u` to `V`, and mollify it.
  set w := W1p.restrictL hV u
  have hgM : ∀ᵐ x ∂μ.restrict V, ‖W1p.gradient w x‖ ≤ M := by
    filter_upwards [W1p.gradient_restrictL_ae hV u, hM] with x hx hxM
    rwa [hx]
  let f := (V : Set E).indicator (preciseRepresentative μ (W1p.value w))
  have hf : LocallyIntegrable f μ :=
    (W1p.memLp_indicator_preciseRepresentative w).locallyIntegrable Fact.out
  let ρ : ℕ → ContDiffBump (0 : E) := ContDiffBump.shrinking one_pos
  have hρ := ContDiffBump.tendsto_rOut_shrinking (c := (0 : E)) one_pos
  let T := {x | Tendsto (fun n ↦ ((ρ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x)
    atTop (𝓝 (f x))}
  have hT : ∀ᵐ x ∂μ, x ∈ T :=
    ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2) hρ
      (Eventually.of_forall fun n ↦ (ContDiffBump.rOut_shrinking_eq_two_mul_rIn one_pos n).le) hf
  -- At the points of `V` where the mollifications converge, `f` is `M`-Lipschitz.
  have hfT : LipschitzOnWith M f ((V : Set E) ∩ T) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    obtain ⟨δ, hδ, hδV⟩ := (isCompact_segment ℝ x y).exists_cthickening_subset_open V.isOpen
      (hVc.segment_subset hx.1 hy.1)
    have hle : ∀ᶠ n in atTop,
        dist (((ρ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x)
          (((ρ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) y) ≤ M * dist x y := by
      filter_upwards [hρ.eventually (ge_mem_nhds hδ)] with n hn
      exact W1p.dist_convolution_indicator_le w hgM hδV (ρ n) hn
    exact le_of_tendsto (hx.2.dist hy.2) hle
  -- So `u` agrees almost everywhere on `V` with an `M`-Lipschitz function `g`.
  obtain ⟨g, hg, hfg⟩ := hfT.extend_real
  have hug : W1p.value u =ᵐ[μ.restrict V] g := by
    filter_upwards [W1p.value_restrictL_ae hV u, W1p.ae_eq_preciseRepresentative w,
      ae_restrict_mem V.isOpen.measurableSet, ae_restrict_of_ae hT] with x h₁ h₂ hxV hxT
    rw [← h₁, h₂, ← hfg ⟨hxV, hxT⟩]
    exact (indicator_of_mem hxV _).symm
  have heq := eqOn_preciseRepresentative_of_continuousOn V.isOpen
    ((W1p.hasWeakFDerivOn u).locallyIntegrableOn.mono_set hV) hug hg.continuous.continuousOn
  intro x hx y hy
  rw [heq hx, heq hy]
  exact hg.edist_le_mul x y

/-- A Sobolev function whose weak gradient is essentially bounded by `M` on an open subset `V` of
its domain has a precise representative that is `M`-Lipschitz on each convex subset of `V`. Here
`1 ≤ p ≤ ∞` is any exponent of the Sobolev space, and the value need not be bounded. -/
theorem W1p.lipschitzOnWith_preciseRepresentative_of_ae_norm_gradient_le {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (u : W1p μ Ω p) {V : Opens E} (hV : V ≤ Ω) {s : Set E} (hs : Convex ℝ s)
    (hsV : s ⊆ V) {M : ℝ≥0} (hM : ∀ᵐ x ∂μ.restrict V, ‖W1p.gradient u x‖ ≤ M) :
    LipschitzOnWith M (preciseRepresentative μ (W1p.value u)) s := by
  -- Apply the open convex case on a thickening of each segment of `s` inside `V`.
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  obtain ⟨δ, hδ, hδV⟩ := (isCompact_segment ℝ x y).exists_cthickening_subset_open V.isOpen
    ((hs.segment_subset hx hy).trans hsV)
  let W : Opens E := ⟨thickening δ (segment ℝ x y), isOpen_thickening⟩
  have hWV : (W : Set E) ⊆ V := (thickening_subset_cthickening _ _).trans hδV
  have hxy : segment ℝ x y ⊆ W := self_subset_thickening hδ _
  exact (W1p.lipschitzOnWith_preciseRepresentative_of_isOpen_convex u (hWV.trans hV)
    ((convex_segment x y).thickening δ) (ae_restrict_of_ae_restrict_of_subset hWV hM)).dist_le_mul
    x (hxy (left_mem_segment ℝ x y)) y (hxy (right_mem_segment ℝ x y))

/-- On any convex subset of its open domain the precise representative of a `W^{1,∞}`
class is Lipschitz, with constant the essential supremum of its weak gradient over the whole
domain. -/
theorem W1p.lipschitzOnWith_preciseRepresentative_of_convex (u : W1p μ Ω ∞)
    {s : Set E} (hs : Convex ℝ s) (hsΩ : s ⊆ Ω) :
    LipschitzOnWith ‖W1p.gradient u‖₊ (preciseRepresentative μ (W1p.value u)) s :=
  W1p.lipschitzOnWith_preciseRepresentative_of_ae_norm_gradient_le u le_rfl hs hsΩ
    (Lp.ae_norm_le_norm_top _)

/-- Along a path of three segments in `Ω`, the precise representative of a Sobolev function whose
weak gradient is essentially bounded by `M` on `Ω` varies by at most `M` times the length of the
path. -/
theorem W1p.dist_preciseRepresentative_le_of_segment_subset {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : W1p μ Ω p) {M : ℝ≥0} (hM : ∀ᵐ x ∂μ.restrict Ω, ‖W1p.gradient u x‖ ≤ M) {x a b y : E}
    (hxa : segment ℝ x a ⊆ Ω) (hab : segment ℝ a b ⊆ Ω) (hby : segment ℝ b y ⊆ Ω) :
    dist (preciseRepresentative μ (W1p.value u) x) (preciseRepresentative μ (W1p.value u) y) ≤
      M * (dist x a + dist a b + dist b y) := by
  set ū := preciseRepresentative μ (W1p.value u)
  have hseg {c d : E} (hcd : segment ℝ c d ⊆ Ω) : dist (ū c) (ū d) ≤ M * dist c d :=
    (W1p.lipschitzOnWith_preciseRepresentative_of_ae_norm_gradient_le u le_rfl
      (convex_segment c d) hcd hM).dist_le_mul c (left_mem_segment ℝ c d) d
      (right_mem_segment ℝ c d)
  calc dist (ū x) (ū y) ≤ dist (ū x) (ū a) + dist (ū a) (ū b) + dist (ū b) (ū y) :=
        dist_triangle4 _ _ _ _
    _ ≤ M * dist x a + M * dist a b + M * dist b y := by
        gcongr <;> exact hseg ‹_›
    _ = _ := by ring

/-- On the whole space the precise representative of a `W^{1,∞}` class is globally
Lipschitz with constant at most the essential supremum of its weak gradient. -/
theorem W1p.lipschitzWith_preciseRepresentative (u : W1p μ ⊤ ∞) :
    LipschitzWith ‖W1p.gradient u‖₊ (preciseRepresentative μ (W1p.value u)) := by
  rw [← lipschitzOnWith_univ]
  exact W1p.lipschitzOnWith_preciseRepresentative_of_convex u convex_univ subset_rfl

/-- A Sobolev function whose weak gradient is essentially bounded on the `ρ`-thickening of a set
`S` inside its domain has a precise representative that is Hölder on the `ρ / 2`-thickening with
every exponent `γ ≤ 1`. -/
theorem W1p.exists_holderOnWith_preciseRepresentative_of_ae_norm_gradient_le {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (u : W1p μ Ω p) {S : Set E} {ρ : ℝ} (hρS : thickening ρ S ⊆ Ω) {M : ℝ≥0}
    (hg : ∀ᵐ x ∂μ.restrict (thickening ρ S), ‖W1p.gradient u x‖ ≤ M)
    {γ : NNReal} (hγ : γ ≤ 1) :
    ∃ C : NNReal,
      HolderOnWith C γ (preciseRepresentative μ (W1p.value u)) (thickening (ρ / 2) S) := by
  rcases le_or_gt ρ 0 with hρ | hρ
  · rw [thickening_of_nonpos (by linarith)]
    exact ⟨0, holderOnWith_empty _ _ _⟩
  have hball : ∀ x ∈ thickening (ρ / 2) S, ball x (ρ / 2) ⊆ thickening ρ S := fun x hx =>
    (ball_subset_thickening hx _).trans
      ((thickening_thickening_subset _ _ _).trans (by rw [add_halves]))
  -- On each such ball, the gradient of `u` is essentially bounded.
  have hlip : ∀ x ∈ thickening (ρ / 2) S,
      LipschitzOnWith M (preciseRepresentative μ (W1p.value u)) (ball x (ρ / 2)) := by
    intro x hx
    exact W1p.lipschitzOnWith_preciseRepresentative_of_ae_norm_gradient_le u
      (V := ⟨ball x (ρ / 2), isOpen_ball⟩) ((hball x hx).trans hρS) (convex_ball x _) subset_rfl
      (ae_restrict_of_ae_restrict_of_subset (hball x hx) hg)
  -- Since the value lies in `Lᵖ`, the precise representative is bounded on the thickening.
  obtain ⟨B, hv⟩ : ∃ B : ℝ, ∀ x ∈ thickening (ρ / 2) S,
      ‖preciseRepresentative μ (W1p.value u) x‖ ≤ B := by
    refine ⟨M * (ρ / 2) + ‖W1p.value u‖ /
      (μ (ball (0 : E) (ρ / 2))).toReal ^ (1 / p.toReal), fun x hx => ?_⟩
    have hxΩ : ball x (ρ / 2) ⊆ (Ω : Set E) := (hball x hx).trans hρS
    have hosc : ∀ᵐ y ∂μ.restrict (ball x (ρ / 2)),
        dist (preciseRepresentative μ (W1p.value u) x) (W1p.value u y) ≤ M * (ρ / 2) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hxΩ (W1p.ae_eq_preciseRepresentative u),
        ae_restrict_mem measurableSet_ball] with y hy hyB
      rw [hy]
      exact ((hlip x hx).dist_le_mul x (mem_ball_self (by positivity)) y hyB).trans
        (mul_le_mul_of_nonneg_left (mem_ball'.1 hyB).le M.coe_nonneg)
    have hle := norm_le_add_toReal_eLpNorm_div_of_ae_dist_le
      (zero_lt_one.trans_le Fact.out).ne'
      (Measure.restrict_eq_zero.not.2 (measure_ball_pos μ x (by positivity)).ne')
      (Lp.eLpNorm_restrict_ne_top (W1p.value u) hxΩ) hosc
    rw [Measure.restrict_apply_univ, Measure.addHaar_ball_center] at hle
    exact hle.trans (by gcongr; exact W1p.toReal_eLpNorm_value_le_norm u hxΩ)
  have hρ2 : ((ρ / 2).toNNReal : ℝ) = ρ / 2 := Real.coe_toNNReal _ (by positivity)
  refine ⟨_, HolderOnWith.of_le_of_dist_le (K := M) (D := (2 * B).toNNReal)
    (δ := (ρ / 2).toNNReal) (β := 1) (fun x hx y _ hxy => ?_) (fun x hx y hy => ?_) hγ
    (by rw [← NNReal.coe_pos, hρ2]; positivity)⟩
  · rw [hρ2] at hxy
    rw [NNReal.coe_one, Real.rpow_one]
    exact (hlip x hx).dist_le_mul x (mem_ball_self (by positivity)) y
      (mem_ball_comm.1 (mem_ball.2 hxy))
  · linarith [Real.le_coe_toNNReal (2 * B), hv x hx, hv y hy, dist_le_norm_add_norm
      (preciseRepresentative μ (W1p.value u) x) (preciseRepresentative μ (W1p.value u) y)]

/-- A Sobolev function whose weak gradient is essentially bounded on the `ρ`-thickening, `ρ > 0`,
of a bounded measurable set `S` inside its domain is essentially bounded on `S`, so its value and
its weak gradient lie in every `L^q` on `S`. -/
theorem W1p.memLp_value_and_memLp_gradient_of_ae_norm_gradient_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : W1p μ Ω p) {S : Set E} (hSm : MeasurableSet S) (hSb : Bornology.IsBounded S) {ρ : ℝ}
    (hρ : 0 < ρ) (hρS : thickening ρ S ⊆ Ω) {M : ℝ≥0}
    (hg : ∀ᵐ x ∂μ.restrict (thickening ρ S), ‖W1p.gradient u x‖ ≤ M) (q : ℝ≥0∞) :
    MemLp (W1p.value u) q (μ.restrict S) ∧ MemLp (W1p.gradient u) q (μ.restrict S) := by
  have hSΩ : S ⊆ Ω := (self_subset_thickening hρ S).trans hρS
  have : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.2 hSb.measure_lt_top.ne
  have hle : μ.restrict S ≤ μ.restrict Ω := Measure.restrict_mono hSΩ le_rfl
  refine ⟨?_, MemLp.of_bound ((Lp.aestronglyMeasurable _).mono_measure hle) M
    (ae_restrict_of_ae_restrict_of_subset (self_subset_thickening hρ S) hg)⟩
  -- The precise representative of the value is Lipschitz, hence bounded, on `S`.
  obtain ⟨C, hC⟩ := W1p.exists_holderOnWith_preciseRepresentative_of_ae_norm_gradient_le u hρS hg
    (γ := 1) le_rfl
  obtain ⟨B, hB⟩ :=
    ((hC.mono (self_subset_thickening (half_pos hρ) S)).isBounded_image hSb).exists_norm_le
  refine MemLp.of_bound ((Lp.aestronglyMeasurable _).mono_measure hle) B ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hSΩ (W1p.ae_eq_preciseRepresentative u),
    ae_restrict_mem hSm] with x hx hxS
  rw [hx]
  exact hB _ (mem_image_of_mem _ hxS)

/-- **A bounded gradient gives a Lipschitz function up to the boundary.** On an open convex set
`Ω`, bounded or not, an element of `W^{1,p}(Ω)` whose weak gradient is essentially bounded by `M`
agrees almost everywhere with a function that is `M`-Lipschitz on `closure Ω`: the precise
representative is `M`-Lipschitz on `Ω`, and it extends to the closure. -/
theorem W1p.exists_lipschitzOnWith_closure_ae_eq_of_ae_norm_gradient_le {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hconv : Convex ℝ (Ω : Set E)) (u : W1p μ Ω p) {M : ℝ≥0}
    (hM : ∀ᵐ x ∂μ.restrict Ω, ‖W1p.gradient u x‖ ≤ M) :
    ∃ g : E → ℝ, LipschitzOnWith M g (closure (Ω : Set E)) ∧
      (W1p.value u : E → ℝ) =ᵐ[μ.restrict Ω] g := by
  obtain ⟨g, hgeq, hgH⟩ := (W1p.lipschitzOnWith_preciseRepresentative_of_ae_norm_gradient_le u
    le_rfl hconv subset_rfl hM).holderOnWith.exists_eqOn_holderOnWith_closure one_pos
  refine ⟨g, holderOnWith_one.1 hgH, ?_⟩
  filter_upwards [W1p.ae_eq_preciseRepresentative u, ae_restrict_mem Ω.isOpen.measurableSet]
    with x h hx
  rw [h, hgeq hx]

/-- **A bounded gradient gives a Hölder function up to the boundary.** On a bounded open convex
set `Ω`, an element of `W^{1,p}(Ω)` whose weak gradient is essentially bounded agrees almost
everywhere with a function that is `α`-Hölder on `closure Ω` for any `α ≤ 1`: the Lipschitz
representative of `W1p.exists_lipschitzOnWith_closure_ae_eq_of_ae_norm_gradient_le` is bounded on
the compact closure. -/
theorem W1p.exists_holderOnWith_closure_ae_eq_of_ae_norm_gradient_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {α : ℝ≥0} (hα1 : α ≤ 1) (hconv : Convex ℝ (Ω : Set E))
    (hb : Bornology.IsBounded (Ω : Set E)) (u : W1p μ Ω p) {M : ℝ≥0}
    (hM : ∀ᵐ x ∂μ.restrict Ω, ‖W1p.gradient u x‖ ≤ M) :
    ∃ g : E → ℝ, (∃ C : ℝ≥0, HolderOnWith C α g (closure (Ω : Set E))) ∧
      (W1p.value u : E → ℝ) =ᵐ[μ.restrict Ω] g := by
  obtain ⟨g, hgL, hg⟩ :=
    W1p.exists_lipschitzOnWith_closure_ae_eq_of_ae_norm_gradient_le hconv u hM
  obtain ⟨Mg, hMg⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hgL.continuousOn
  exact ⟨g, ⟨_, hgL.holderOnWith_of_norm_le (M := Mg.toNNReal)
    (fun x hx => (hMg x hx).trans (Real.le_coe_toNNReal Mg)) hα1⟩, hg⟩

/-- **A gradient continuous up to the boundary gives a Hölder function up to the boundary.** On a
bounded open convex set `Ω`, an element of `W^{1,p}(Ω)` whose weak gradient agrees almost
everywhere with a field continuous on `closure Ω` agrees almost everywhere with a function that is
`α`-Hölder on `closure Ω` for any `α ≤ 1`: the field is bounded on the compact closure, so the weak
gradient is essentially bounded. -/
theorem W1p.exists_holderOnWith_closure_ae_eq_of_gradient_ae_eq {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {α : ℝ≥0} (hα1 : α ≤ 1) (hconv : Convex ℝ (Ω : Set E))
    (hb : Bornology.IsBounded (Ω : Set E)) (u : W1p μ Ω p) {G : E → E}
    (hG : ContinuousOn G (closure (Ω : Set E)))
    (hGae : (W1p.gradient u : E → E) =ᵐ[μ.restrict Ω] G) :
    ∃ g : E → ℝ, (∃ C : ℝ≥0, HolderOnWith C α g (closure (Ω : Set E))) ∧
      (W1p.value u : E → ℝ) =ᵐ[μ.restrict Ω] g := by
  obtain ⟨M, hM⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hG
  refine W1p.exists_holderOnWith_closure_ae_eq_of_ae_norm_gradient_le hα1 hconv hb u
    (M := M.toNNReal) ?_
  filter_upwards [hGae, ae_restrict_mem Ω.isOpen.measurableSet] with x h hx
  exact h ▸ (hM x (subset_closure hx)).trans (Real.le_coe_toNNReal M)

/-- The precise representative of a `W^{1,∞}` class is locally Lipschitz on its open domain: it
is Lipschitz on every ball contained in the domain. -/
theorem W1p.locallyLipschitzOn_preciseRepresentative (u : W1p μ Ω ∞) :
    LocallyLipschitzOn (Ω : Set E) (preciseRepresentative μ (W1p.value u)) := fun x hx ↦ by
  obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.1 Ω.isOpen x hx
  exact ⟨_, ball x r, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr),
    W1p.lipschitzOnWith_preciseRepresentative_of_convex u (convex_ball x r) hrΩ⟩

/-- Almost everywhere on its domain, the classical directional derivative of the precise
representative of a `W^{1,∞}` class is the corresponding component of the weak gradient. -/
theorem W1p.lineDeriv_preciseRepresentative_ae_eq (u : W1p μ Ω ∞) (v : E) :
    (fun x ↦ lineDeriv ℝ (preciseRepresentative μ (W1p.value u)) x v) =ᵐ[μ.restrict Ω]
      fun x ↦ ⟪W1p.gradient u x, v⟫_ℝ := by
  have hll := W1p.locallyLipschitzOn_preciseRepresentative u
  -- Both functions are weak derivatives of the precise representative.
  have h₁ : HasWeakLineDerivOn μ Ω (preciseRepresentative μ (W1p.value u))
      (fun x ↦ lineDeriv ℝ (preciseRepresentative μ (W1p.value u)) x v) v :=
    hll.hasWeakLineDerivOn ((hll.ae_differentiableAt_of_mem Ω.isOpen).mono fun _ hx hxΩ ↦
      (hx hxΩ).lineDifferentiableAt.hasLineDerivAt)
  have h₂ := ((W1p.hasWeakFDerivOn u).hasWeakLineDerivOn v).congr_ae
    (W1p.ae_eq_preciseRepresentative u)
  filter_upwards [h₁.ae_eq h₂] with x hx
  rw [hx, innerSL_apply_apply]

/-! ### Morrey's inequality on bounded convex domains -/

section Morrey

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Mean oscillation on balls about the points of a convex domain.** If `Ω` is convex and fills
at least the fraction `c > 0` of `closedBall x r`, then the mean oscillation of `u ∈ W^{1,p}(Ω)`
on `closedBall x r ∩ Ω` is at most `C ‖∇u‖_{Lᵖ(Ω)} r ^ (1 - n / p)`, where `n` is the dimension
and `C = 2 ^ (n + 1) ω (c ω) ^ (-(1 + 1 / p))` with `ω` the measure of the unit ball. -/
private theorem W1p.setAverage_closedBall_norm_sub_le_of_convex
    (hconv : Convex ℝ (Ω : Set E)) (u : W1p μ Ω p) {x : E} {r c : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hdens : ENNReal.ofReal c * μ (closedBall x r) ≤ μ (closedBall x r ∩ Ω)) :
    ⨍ y in closedBall x r,
        ‖W1p.value u y - ⨍ z in closedBall x r, W1p.value u z ∂μ.restrict Ω‖ ∂μ.restrict Ω ≤
      2 ^ (Module.finrank ℝ E + 1) * μ.real (ball (0 : E) 1) *
        (c * μ.real (ball (0 : E) 1)) ^ (-(1 + 1 / p.toReal)) * ‖W1p.gradient u‖ *
          r ^ (1 - Module.finrank ℝ E / p.toReal) := by
  set e : ℝ := -(1 + 1 / p.toReal)
  let W : Opens E := ⟨ball x r ∩ Ω, isOpen_ball.inter Ω.isOpen⟩
  have hWΩ : W ≤ Ω := SetLike.coe_subset_coe.mp inter_subset_right
  have hWb : Bornology.IsBounded (W : Set E) := isBounded_ball.subset inter_subset_left
  have hω : 0 < μ.real (ball (0 : E) 1) := Metric.measureReal_ball_pos μ 0 one_pos
  -- Averages over `closedBall x r` for `μ.restrict Ω` are averages over `W = ball x r ∩ Ω`.
  have hWae : (closedBall x r ∩ Ω : Set E) =ᵐ[μ] (W : Set E) :=
    ae_eq_set_inter (Measure.addHaar_closedBall_ae_eq_ball_of_ne_zero μ x r hr.ne')
      (Filter.EventuallyEqSet.rfl : (Ω : Set E) =ᵐ[μ] Ω)
  -- The measure of `W` is at least `c ω rⁿ`, where `ω` is the measure of the unit ball.
  have hpos : 0 < c * μ.real (ball (0 : E) 1) * r ^ Module.finrank ℝ E := by positivity
  have hm : c * μ.real (ball (0 : E) 1) * r ^ Module.finrank ℝ E ≤ μ.real W := by
    have hμW : μ.restrict Ω (closedBall x r) = μ W := by
      rw [Measure.restrict_apply measurableSet_closedBall, measure_congr hWae]
    have hω₁ := measureReal_congr (μ.addHaar_closedBall_ae_eq_ball_of_ne_zero 0 1 one_ne_zero)
    have h := Measure.ofReal_mul_rpow_mul_le_addHaar_restrict_closedBall μ x (c := c.toNNReal) hr
      (by rwa [ENNReal.ofNNReal_toNNReal])
    rw [hμW, ← ofReal_measureReal hWb.measure_lt_top.ne,
      ENNReal.ofReal_le_ofReal_iff measureReal_nonneg] at h
    refine Eq.trans_le ?_ h
    rw [Real.coe_toNNReal _ hc.le, Real.rpow_natCast, hω₁]
    ring
  have hW0 : μ W ≠ 0 := fun h ↦
    (hpos.trans_le hm).ne' ((measureReal_eq_zero_iff hWb.measure_lt_top.ne).2 h)
  -- Pass to the restriction of `u` to `W`.
  have hval := W1p.value_restrictL_ae hWΩ u
  have hosc : ⨍ y in W, ‖W1p.value u y - ⨍ z in W, W1p.value u z ∂μ‖ ∂μ =
      ⨍ y in W, ‖W1p.value (W1p.restrictL hWΩ u) y -
        ⨍ z in W, W1p.value (W1p.restrictL hWΩ u) z ∂μ‖ ∂μ := by
    rw [average_congr hval]
    exact average_congr (hval.mono fun y hy ↦ by simp only [hy])
  have hexp : r ^ (1 - Module.finrank ℝ E / p.toReal) =
      r ^ (Module.finrank ℝ E + 1) * r ^ ((Module.finrank ℝ E : ℝ) * e) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hr]
    push_cast [e]
    ring_nf
  rw [Measure.restrict_restrict measurableSet_closedBall, Measure.restrict_congr_set hWae, hosc]
  refine (W1p.setAverage_norm_sub_setAverage_le_of_convex ((convex_ball x r).inter hconv)
    hWb hW0 _).trans ?_
  calc μ.real (ball (0 : E) 1) * diam (W : Set E) ^ (Module.finrank ℝ E + 1) * μ.real W ^ e *
        ‖W1p.gradient (W1p.restrictL hWΩ u)‖
      ≤ μ.real (ball (0 : E) 1) * (2 * r) ^ (Module.finrank ℝ E + 1) *
          (c * μ.real (ball (0 : E) 1) * r ^ Module.finrank ℝ E) ^ e * ‖W1p.gradient u‖ := by
        gcongr _ * ?_ ^ _ * ?_ * ?_
        · exact (diam_mono inter_subset_left isBounded_ball).trans (diam_ball hr.le)
        · exact Real.rpow_le_rpow_of_nonpos hpos hm (neg_nonpos.2 (by positivity))
        · exact W1p.norm_gradient_restrictL_le hWΩ u
    _ = 2 ^ (Module.finrank ℝ E + 1) * μ.real (ball (0 : E) 1) *
          (c * μ.real (ball (0 : E) 1)) ^ e * ‖W1p.gradient u‖ *
            r ^ (1 - Module.finrank ℝ E / p.toReal) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul hr.le,
          mul_pow, hexp]
        ring

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] [Fact (1 ≤ p)] in
variable (μ) in
/-- **The constant of Morrey's inequality on a bounded convex domain.** Let `n` be the dimension,
`n < p ≤ ∞`, `α = 1 - n / p` and `ω = μ(B(0, 1))`. For `D ≥ 0` the constant is
`2 ^ (2 n + 2 + α) (2 D + 1) ^ (n (2 + 1 / p)) / ((1 - 2 ^ (-α)) ω ^ (1 / p))`, read with
`1 / ∞ = 0`. If a convex domain `Ω` contains a ball of radius `ρ`, then with `D = diam Ω / ρ` it
bounds the `α`-Hölder constant of `u ∈ W^{1,p}(Ω)` by `‖∇u‖_{Lᵖ(Ω)}`
(`TauCeti.W1p.holderOnWith_preciseRepresentative_of_convex`). It depends on `Ω` only through the
ratio `D`, which is invariant under dilations, as is the estimate itself. -/
def W1p.convexMorreyConst (p : ℝ≥0∞) (D : ℝ) : ℝ :=
  2 ^ (2 * Module.finrank ℝ E + 2 + (1 - Module.finrank ℝ E / p.toReal) : ℝ) *
      (2 * D + 1) ^ (Module.finrank ℝ E * (2 + 1 / p.toReal) : ℝ) /
    ((1 - 2 ^ (-(1 - Module.finrank ℝ E / p.toReal) : ℝ)) *
      μ.real (ball (0 : E) 1) ^ (1 / p.toReal))

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] [Fact (1 ≤ p)] in
variable (μ) in
/-- The defining formula of `TauCeti.W1p.convexMorreyConst`. -/
theorem W1p.convexMorreyConst_def (p : ℝ≥0∞) (D : ℝ) :
    W1p.convexMorreyConst μ p D =
      2 ^ (2 * Module.finrank ℝ E + 2 + (1 - Module.finrank ℝ E / p.toReal) : ℝ) *
          (2 * D + 1) ^ (Module.finrank ℝ E * (2 + 1 / p.toReal) : ℝ) /
        ((1 - 2 ^ (-(1 - Module.finrank ℝ E / p.toReal) : ℝ)) *
          μ.real (ball (0 : E) 1) ^ (1 / p.toReal)) :=
  (rfl)

omit [BorelSpace E] [Fact (1 ≤ p)] in
/-- The constant of Morrey's inequality on a bounded convex domain is positive. -/
theorem W1p.convexMorreyConst_pos (hp : (Module.finrank ℝ E : ℝ≥0∞) < p) {D : ℝ} (hD : 0 ≤ D) :
    0 < W1p.convexMorreyConst μ p D := by
  have hα : 0 < 1 - Module.finrank ℝ E / p.toReal := by
    have h := ENNReal.toNNReal_one_sub_div_pos hp
    rwa [← NNReal.coe_pos, ENNReal.coe_toNNReal_eq_toReal, ENNReal.toReal_one_sub_div hp.le,
      ENNReal.toReal_natCast] at h
  have h2 : (2 : ℝ) ^ (-(1 - Module.finrank ℝ E / p.toReal)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 hα)
  have hω : 0 < μ.real (ball (0 : E) 1) := Metric.measureReal_ball_pos μ 0 one_pos
  rw [W1p.convexMorreyConst_def]
  have : 0 < 1 - (2 : ℝ) ^ (-(1 - Module.finrank ℝ E / p.toReal)) := by linarith
  positivity

omit [BorelSpace E] [Fact (1 ≤ p)] in
/-- The constant of Campanato's theorem for the density `(2 D + 1) ^ (-n)`, times the
mean-oscillation constant of `TauCeti.W1p.setAverage_closedBall_norm_sub_le_of_convex` for that
density, is `TauCeti.W1p.convexMorreyConst μ p D`. -/
private theorem W1p.mul_eq_convexMorreyConst (hp : (Module.finrank ℝ E : ℝ≥0∞) < p) {D : ℝ}
    (hD : 0 ≤ D) :
    2 * 2 ^ (1 - Module.finrank ℝ E / p.toReal) *
        (2 ^ Module.finrank ℝ E / (((2 * D + 1) ^ Module.finrank ℝ E)⁻¹ *
          (1 - 2 ^ (-(1 - Module.finrank ℝ E / p.toReal))))) *
      (2 ^ (Module.finrank ℝ E + 1) * μ.real (ball (0 : E) 1) *
        (((2 * D + 1) ^ Module.finrank ℝ E)⁻¹ * μ.real (ball (0 : E) 1)) ^
          (-(1 + 1 / p.toReal))) =
      W1p.convexMorreyConst μ p D := by
  set n := Module.finrank ℝ E
  set α := 1 - n / p.toReal with hαd
  set q := 1 / p.toReal with hqd
  set ω := μ.real (ball (0 : E) 1) with hωd
  set t := 2 * D + 1 with htd
  have ht : 0 < t := by positivity
  have hω : 0 < ω := Metric.measureReal_ball_pos μ 0 one_pos
  have h1 : (t ^ n)⁻¹ ^ (-(1 + q)) = t ^ n * (t ^ n) ^ q := by
    rw [Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv,
      Real.rpow_add (by positivity), Real.rpow_one]
  have h2 : ω ^ (-(1 + q)) = (ω * ω ^ q)⁻¹ := by
    rw [Real.rpow_neg hω.le, Real.rpow_add hω, Real.rpow_one]
  have h3 : (2 : ℝ) ^ ((2 * n + 2 + α : ℝ)) = 2 ^ (2 * n + 2) * 2 ^ α := by
    rw [Real.rpow_add two_pos, ← Real.rpow_natCast]
    push_cast
    ring_nf
  have h4 : t ^ ((n : ℝ) * (2 + q)) = t ^ (2 * n) * (t ^ n) ^ q := by
    rw [mul_add, Real.rpow_add ht, Real.rpow_natCast_mul ht.le n q]
    congr 1
    rw [← Real.rpow_natCast]
    push_cast
    ring_nf
  have h2α : 1 - (2 : ℝ) ^ (-α) ≠ 0 := by
    have hα : 0 < α := by
      have h := ENNReal.toNNReal_one_sub_div_pos hp
      rwa [← NNReal.coe_pos, ENNReal.coe_toNNReal_eq_toReal, ENNReal.toReal_one_sub_div hp.le,
        ENNReal.toReal_natCast] at h
    linarith [Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 hα)]
  rw [W1p.convexMorreyConst_def, ← hαd, ← hqd, ← hωd, ← htd, h3, h4,
    Real.mul_rpow (by positivity) hω.le, h1, h2]
  field_simp
  ring

/-- **Morrey's inequality on a bounded convex domain.** Let `Ω` be a bounded convex open subset
of a finite-dimensional real inner product space of dimension `n`, containing the ball of radius
`ρ > 0` about `z`, and let `n < p ≤ ∞`. The precise representative of every `u ∈ W^{1,p}(Ω)`,
which agrees with `u` almost everywhere on `Ω` (`TauCeti.W1p.ae_eq_preciseRepresentative`), is
Hölder continuous on all of `Ω` with exponent `1 - n / p` and constant `C ‖∇u‖_{Lᵖ(Ω)}`, where
`C = TauCeti.W1p.convexMorreyConst μ p (diam Ω / ρ)` depends only on `n`, `p`, the measure of the
unit ball and the ratio `diam Ω / ρ`.

Unlike the interior estimate `TauCeti.W1p.exists_holderOnWith_preciseRepresentative`, the bound
holds up to the boundary. The proof is Campanato's: convexity gives the measure density property
(`Convex.ofReal_div_pow_mul_addHaar_closedBall_le_addHaar_closedBall_inter`), and the
Poincaré–Wirtinger inequality on the convex sets `ball x r ∩ Ω` bounds the mean oscillation of
`u` there by a multiple of `r ^ (1 - n / p)`. For `p = ∞` the exponent is `1`, and
`TauCeti.W1p.lipschitzOnWith_preciseRepresentative_of_convex` gives the sharp constant. -/
theorem W1p.holderOnWith_preciseRepresentative_of_convex
    (hp : (Module.finrank ℝ E : ℝ≥0∞) < p) (hconv : Convex ℝ (Ω : Set E))
    (hb : Bornology.IsBounded (Ω : Set E)) {z : E} {ρ : ℝ} (hρ : 0 < ρ)
    (hball : ball z ρ ⊆ Ω) (u : W1p μ Ω p) :
    HolderOnWith (W1p.convexMorreyConst μ p (diam (Ω : Set E) / ρ) * ‖W1p.gradient u‖).toNNReal
      ((1 : ℝ≥0∞) - Module.finrank ℝ E / p).toNNReal
      (preciseRepresentative μ (W1p.value u)) Ω := by
  set n := Module.finrank ℝ E
  set α : ℝ≥0 := ((1 : ℝ≥0∞) - n / p).toNNReal
  have hα : 0 < α := ENNReal.toNNReal_one_sub_div_pos hp
  have hαp : (α : ℝ) = 1 - n / p.toReal := by
    rw [ENNReal.coe_toNNReal_eq_toReal, ENNReal.toReal_one_sub_div hp.le, ENNReal.toReal_natCast]
  have hz : z ∈ (Ω : Set E) := hball (mem_ball_self hρ)
  set d := diam (Ω : Set E)
  set q := 1 / p.toReal
  set ω := μ.real (ball (0 : E) 1)
  set t := 2 * (d / ρ) + 1
  set c : ℝ := (t ^ n)⁻¹
  have hd : 0 ≤ d := diam_nonneg
  have hω : 0 < ω := Metric.measureReal_ball_pos μ 0 one_pos
  have hc : 0 < c := by positivity
  -- Convexity gives the measure density property, at every radius up to `2 diam Ω`.
  have hdens : ∀ x ∈ (Ω : Set E), ∀ r : ℝ, 0 < r → ENNReal.ofReal r ≤ 2 * ediam (Ω : Set E) →
      ENNReal.ofReal c * μ (closedBall x r) ≤ μ (closedBall x r ∩ Ω) := by
    intro x hx r hr hrd
    have hrd' : r ≤ 2 * d := by
      have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hb.ediam_ne_top) hrd
      rwa [ENNReal.toReal_ofReal hr.le, ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h
    have hcR : c = (ρ / (2 * d + ρ)) ^ n := by
      rw [show ρ / (2 * d + ρ) = t⁻¹ by simp only [t]; field_simp, inv_pow]
    rw [hcR]
    exact hconv.ofReal_div_pow_mul_addHaar_closedBall_le_addHaar_closedBall_inter hρ hball
      (subset_closure hx) hr (by linarith) (by linarith [dist_le_diam_of_mem hb hx hz])
  -- The mean oscillation is at most `K ‖∇u‖ r^α`.
  set K := 2 ^ (n + 1) * ω * (c * ω) ^ (-(1 + q))
  set K₀ : ℝ := 2 * 2 ^ (α : ℝ) * (2 ^ n / (c.toNNReal * (1 - 2 ^ (-(α : ℝ)))))
  -- The two constants multiply to the stated one.
  have hKK : K₀ * K = W1p.convexMorreyConst μ p (d / ρ) := by
    simp only [K₀, K, Real.coe_toNNReal _ hc.le, hαp, c, t]
    exact W1p.mul_eq_convexMorreyConst hp (by positivity)
  have hK₀ : 0 ≤ K₀ :=
    mul_nonneg (by positivity) (two_pow_div_mul_one_sub_two_rpow_neg_nonneg (NNReal.coe_pos.2 hα))
  have hholder := holderOnWith_preciseRepresentative_restrict_of_setAverage_norm_sub_le
    (M := (K * ‖W1p.gradient u‖).toNNReal) hα (Real.toNNReal_pos.2 hc)
    ((Lp.memLp (W1p.value u)).locallyIntegrable Fact.out)
    (fun x hx r hr hrd ↦ by rw [ENNReal.ofNNReal_toNNReal]; exact hdens x hx r hr hrd)
    fun x hx r hr hrd ↦ by
      rw [Real.coe_toNNReal _ (by positivity), hαp]
      exact W1p.setAverage_closedBall_norm_sub_le_of_convex hconv u hr hc
        (hdens x hx r hr hrd)
  have hC : (W1p.convexMorreyConst μ p (d / ρ) * ‖W1p.gradient u‖).toNNReal =
      K₀.toNNReal * (K * ‖W1p.gradient u‖).toNNReal := by
    rw [← hKK, mul_assoc, Real.toNNReal_mul hK₀]
  intro x hx y hy
  rw [hC, ← preciseRepresentative_restrict_of_mem_nhds (Ω.isOpen.mem_nhds hx),
    ← preciseRepresentative_restrict_of_mem_nhds (Ω.isOpen.mem_nhds hy)]
  exact hholder x hx y hy

/-- **Morrey's embedding on a bounded convex domain, up to the boundary.** Let `Ω` be a bounded
convex open subset of a finite-dimensional real inner product space of dimension `n`, containing
the ball of radius `ρ > 0` about `z`, and let `n < p ≤ ∞`. Every `u ∈ W^{1,p}(Ω)` agrees almost
everywhere on `Ω` with a function which is Hölder continuous on `closure Ω` with exponent
`1 - n / p` and constant `C ‖∇u‖_{Lᵖ(Ω)}`, where
`C = TauCeti.W1p.convexMorreyConst μ p (diam Ω / ρ)`. -/
theorem W1p.exists_holderOnWith_closure_ae_eq_of_convex
    (hp : (Module.finrank ℝ E : ℝ≥0∞) < p) (hconv : Convex ℝ (Ω : Set E))
    (hb : Bornology.IsBounded (Ω : Set E)) {z : E} {ρ : ℝ} (hρ : 0 < ρ)
    (hball : ball z ρ ⊆ Ω) (u : W1p μ Ω p) :
    ∃ g : E → ℝ,
      HolderOnWith (W1p.convexMorreyConst μ p (diam (Ω : Set E) / ρ) * ‖W1p.gradient u‖).toNNReal
        ((1 : ℝ≥0∞) - Module.finrank ℝ E / p).toNNReal g (closure Ω) ∧
      W1p.value u =ᵐ[μ.restrict Ω] g := by
  obtain ⟨g, hfg, hg⟩ := (W1p.holderOnWith_preciseRepresentative_of_convex hp hconv hb hρ hball
    u).exists_eqOn_holderOnWith_closure (ENNReal.toNNReal_one_sub_div_pos hp)
  exact ⟨g, hg, (W1p.ae_eq_preciseRepresentative u).trans
    (ae_restrict_of_forall_mem Ω.isOpen.measurableSet fun x hx ↦ (hfg hx).symm)⟩

/-- **The supremum bound of Morrey's inequality on a bounded convex domain.** Let `Ω` be a bounded
convex open subset of a finite-dimensional real inner product space of dimension `n`, containing
the ball of radius `ρ > 0` about `z`, and let `n < p ≤ ∞`. At every point `x ∈ Ω` the precise
representative `ū` of `u ∈ W^{1,p}(Ω)` satisfies
`|ū(x)| ≤ |Ω| ^ (-1 / p) ‖u‖_{Lᵖ(Ω)} + C (diam Ω) ^ (1 - n / p) ‖∇u‖_{Lᵖ(Ω)}`,
where `C = TauCeti.W1p.convexMorreyConst μ p (diam Ω / ρ)` and `1 / ∞ = 0`: the value at `x`
differs from the values at the other points of `Ω` by at most the second term, and their average
is at most the first. -/
theorem W1p.abs_preciseRepresentative_le_of_convex
    (hp : (Module.finrank ℝ E : ℝ≥0∞) < p) (hconv : Convex ℝ (Ω : Set E))
    (hb : Bornology.IsBounded (Ω : Set E)) {z : E} {ρ : ℝ} (hρ : 0 < ρ)
    (hball : ball z ρ ⊆ Ω) (u : W1p μ Ω p) {x : E} (hx : x ∈ Ω) :
    |preciseRepresentative μ (W1p.value u) x| ≤
      μ.real Ω ^ (-(1 / p.toReal)) * ‖W1p.value u‖ +
        W1p.convexMorreyConst μ p (diam (Ω : Set E) / ρ) *
          diam (Ω : Set E) ^ (1 - Module.finrank ℝ E / p.toReal) * ‖W1p.gradient u‖ := by
  set n := Module.finrank ℝ E
  set f := preciseRepresentative μ (W1p.value u)
  set C := W1p.convexMorreyConst μ p (diam (Ω : Set E) / ρ)
  set β : ℝ := 1 - n / p.toReal
  set A := C * diam (Ω : Set E) ^ β * ‖W1p.gradient u‖
  set m := μ.real Ω
  have hαp : (((1 : ℝ≥0∞) - n / p).toNNReal : ℝ) = β := by
    rw [ENNReal.coe_toNNReal_eq_toReal, ENNReal.toReal_one_sub_div hp.le, ENNReal.toReal_natCast]
  have hβ : 0 ≤ β := hαp ▸ NNReal.coe_nonneg _
  have hC : 0 ≤ C := (W1p.convexMorreyConst_pos hp (div_nonneg diam_nonneg hρ.le)).le
  -- The value at `x` exceeds the value at any other point of `Ω` by at most `A`.
  have hpt : ∀ y ∈ (Ω : Set E), |f x| ≤ |f y| + A := by
    intro y hy
    have h := (W1p.holderOnWith_preciseRepresentative_of_convex hp hconv hb hρ hball u).dist_le
      hx hy
    rw [Real.coe_toNNReal _ (by positivity), hαp] at h
    have hd : dist x y ^ β ≤ diam (Ω : Set E) ^ β :=
      Real.rpow_le_rpow dist_nonneg (dist_le_diam_of_mem hb hx hy) hβ
    have hA : C * ‖W1p.gradient u‖ * dist x y ^ β ≤ A := by
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hC) (norm_nonneg _)
    have habs := abs_sub_abs_le_abs_sub (f x) (f y)
    rw [← Real.dist_eq] at habs
    linarith
  -- Averaging over `Ω`: the average of `|u|` is at most `|Ω| ^ (-1 / p) ‖u‖_{Lᵖ(Ω)}`.
  have : IsFiniteMeasure (μ.restrict Ω) := isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  have hm : 0 < m := ENNReal.toReal_pos
    (Ω.isOpen.measure_ne_zero μ ⟨z, hball (mem_ball_self hρ)⟩) hb.measure_lt_top.ne
  have hint : Integrable (fun y ↦ ‖W1p.value u y‖) (μ.restrict Ω) :=
    ((Lp.memLp (W1p.value u)).integrable Fact.out).norm
  have hint' : Integrable (fun y ↦ ‖W1p.value u y‖ + A) (μ.restrict Ω) :=
    hint.add (integrable_const A)
  have h1 : m * |f x| ≤ ∫ y in Ω, ‖W1p.value u y‖ ∂μ + m * A := by
    have h := integral_mono_ae (integrable_const |f x|) hint' (by
      filter_upwards [W1p.ae_eq_preciseRepresentative u,
        self_mem_ae_restrict Ω.isOpen.measurableSet] with y hy hyΩ
      simpa only [Real.norm_eq_abs, hy] using hpt y hyΩ)
    rwa [integral_add hint (integrable_const A), setIntegral_const, setIntegral_const,
      smul_eq_mul, smul_eq_mul] at h
  have h2 : ∫ y in Ω, ‖W1p.value u y‖ ∂μ ≤ m ^ (1 - 1 / p.toReal) * ‖W1p.value u‖ := by
    have h := Lp.integral_norm_le_mul_norm (W1p.value u)
    rwa [Measure.restrict_apply_univ, ← ENNReal.toReal_rpow] at h
  have hmq : m * m ^ (-(1 / p.toReal)) = m ^ (1 - 1 / p.toReal) := by
    rw [Real.rpow_sub hm, Real.rpow_one, Real.rpow_neg hm.le]
    ring
  refine le_of_mul_le_mul_left ?_ hm
  rw [mul_add, ← mul_assoc, hmq]
  linarith

/-- On a bounded convex open set, a Sobolev function with exponent above the dimension has
an essentially bounded value. This follows from the supremum bound of Morrey's inequality,
`TauCeti.W1p.abs_preciseRepresentative_le_of_convex`. -/
theorem W1p.memLp_value_top_of_convex {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (w : W1p μ Ω q) (hc : Convex ℝ (Ω : Set E))
    (hb : Bornology.IsBounded (Ω : Set E))
    (hq : (Module.finrank ℝ E : ℝ≥0∞) < q) :
    MemLp (W1p.value w) ⊤ (μ.restrict (Ω : Set E)) := by
  rcases (Ω : Set E).eq_empty_or_nonempty with hΩ | ⟨z, hz⟩
  · refine memLp_top_of_bound (Lp.aestronglyMeasurable _) 0
      (ae_restrict_of_forall_mem Ω.isOpen.measurableSet fun x hx ↦ ?_)
    rw [hΩ] at hx
    exact hx.elim
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 Ω.isOpen z hz
  refine memLp_top_of_bound (Lp.aestronglyMeasurable _)
    (μ.real Ω ^ (-(1 / q.toReal)) * ‖W1p.value w‖ +
      W1p.convexMorreyConst μ q (diam (Ω : Set E) / ρ) *
        diam (Ω : Set E) ^ (1 - Module.finrank ℝ E / q.toReal) * ‖W1p.gradient w‖) ?_
  filter_upwards [W1p.ae_eq_preciseRepresentative w,
    self_mem_ae_restrict Ω.isOpen.measurableSet] with x hx hxΩ
  rw [hx, Real.norm_eq_abs]
  exact W1p.abs_preciseRepresentative_le_of_convex hq hc hb hρ hball w hxΩ

/-- The precise representative of `u ∈ W^{1,p}(Ω)` on a bounded convex domain `Ω` extends to an
element of the Hölder space of `closure Ω`, with the norm bound of
`TauCeti.W1p.exists_morreyEmbeddingL_of_convex`. -/
private theorem W1p.exists_holderSpace_ae_eq_and_norm_le_of_convex
    (hp : (Module.finrank ℝ E : ℝ≥0∞) < p) (hconv : Convex ℝ (Ω : Set E))
    (hb : Bornology.IsBounded (Ω : Set E)) {z : E} {ρ : ℝ} (hρ : 0 < ρ)
    (hball : ball z ρ ⊆ Ω) (u : W1p μ Ω p) :
    ∃ g : HolderSpace ((1 : ℝ≥0∞) - Module.finrank ℝ E / p).toNNReal (closure (Ω : Set E)) ℝ,
      (∀ᵐ x ∂μ, ∀ hx : x ∈ Ω, g ⟨x, subset_closure hx⟩ = W1p.value u x) ∧
      ‖g‖ ≤ μ.real Ω ^ (-(1 / p.toReal)) * ‖W1p.value u‖ +
        W1p.convexMorreyConst μ p (diam (Ω : Set E) / ρ) *
          (diam (Ω : Set E) ^ (1 - Module.finrank ℝ E / p.toReal) + 1) * ‖W1p.gradient u‖ := by
  have hC : 0 ≤ W1p.convexMorreyConst μ p (diam (Ω : Set E) / ρ) :=
    (W1p.convexMorreyConst_pos hp (div_nonneg diam_nonneg hρ.le)).le
  obtain ⟨g, hg, hgn⟩ := HolderSpace.exists_apply_eq_and_norm_le_of_holderOnWith
    (M := μ.real Ω ^ (-(1 / p.toReal)) * ‖W1p.value u‖ +
      W1p.convexMorreyConst μ p (diam (Ω : Set E) / ρ) *
        diam (Ω : Set E) ^ (1 - Module.finrank ℝ E / p.toReal) * ‖W1p.gradient u‖)
    (ENNReal.toNNReal_one_sub_div_pos hp) (by positivity) (fun x hx ↦ by
      rw [Real.norm_eq_abs]
      exact W1p.abs_preciseRepresentative_le_of_convex hp hconv hb hρ hball u hx)
    (W1p.holderOnWith_preciseRepresentative_of_convex hp hconv hb hρ hball u)
  refine ⟨g, ?_, hgn.trans_eq ?_⟩
  · filter_upwards [ae_imp_of_ae_restrict (W1p.ae_eq_preciseRepresentative u)] with x hx hxΩ
    rw [hg x hxΩ, hx hxΩ]
  · rw [Real.coe_toNNReal _ (by positivity)]
    ring

/-- **Morrey's embedding of `W^{1,p}(Ω)` into `C^{0,1-n/p}(closure Ω)` on a bounded convex
domain.** Let `Ω` be a bounded convex open subset of a finite-dimensional real inner product space
of dimension `n`, containing the ball of radius `ρ > 0` about `z`, and let `n < p ≤ ∞`. There is
a bounded linear map `T` from `W^{1,p}(Ω)` to the Hölder space of exponent `1 - n / p` on
`closure Ω` such that `T u` agrees with `u` almost everywhere on `Ω` and
`‖T u‖ ≤ |Ω| ^ (-1 / p) ‖u‖_{Lᵖ(Ω)} + C ((diam Ω) ^ (1 - n / p) + 1) ‖∇u‖_{Lᵖ(Ω)}`,
where `C = TauCeti.W1p.convexMorreyConst μ p (diam Ω / ρ)`, `1 / ∞ = 0`, and the norm on the
Hölder space is the sum of the supremum norm and the Hölder seminorm. The map is unique: a
continuous function on `closure Ω` is determined by its values at almost every point of `Ω`
(`IsOpen.ext_closure_of_ae_eq`). -/
theorem W1p.exists_morreyEmbeddingL_of_convex
    (hp : (Module.finrank ℝ E : ℝ≥0∞) < p) (hconv : Convex ℝ (Ω : Set E))
    (hb : Bornology.IsBounded (Ω : Set E)) {z : E} {ρ : ℝ} (hρ : 0 < ρ)
    (hball : ball z ρ ⊆ Ω) :
    ∃ T : W1p μ Ω p →L[ℝ] HolderSpace ((1 : ℝ≥0∞) - Module.finrank ℝ E / p).toNNReal
        (closure (Ω : Set E)) ℝ,
      (∀ u, ∀ᵐ x ∂μ, ∀ hx : x ∈ Ω, T u ⟨x, subset_closure hx⟩ = W1p.value u x) ∧
      ∀ u, ‖T u‖ ≤ μ.real Ω ^ (-(1 / p.toReal)) * ‖W1p.value u‖ +
        W1p.convexMorreyConst μ p (diam (Ω : Set E) / ρ) *
          (diam (Ω : Set E) ^ (1 - Module.finrank ℝ E / p.toReal) + 1) * ‖W1p.gradient u‖ := by
  set α := ((1 : ℝ≥0∞) - Module.finrank ℝ E / p).toNNReal
  set C := W1p.convexMorreyConst μ p (diam (Ω : Set E) / ρ)
  set β : ℝ := 1 - Module.finrank ℝ E / p.toReal
  set m := μ.real Ω
  have hC : 0 ≤ C := (W1p.convexMorreyConst_pos hp (div_nonneg diam_nonneg hρ.le)).le
  choose G hGae hGnorm using
    W1p.exists_holderSpace_ae_eq_and_norm_le_of_convex hp hconv hb hρ hball (μ := μ)
  -- Elements of the Hölder space of `closure Ω` agreeing almost everywhere on `Ω` are equal.
  have huniq : ∀ g g' : HolderSpace α (closure (Ω : Set E)) ℝ,
      (∀ᵐ x ∂μ, ∀ hx : x ∈ (Ω : Set E), g ⟨x, subset_closure hx⟩ = g' ⟨x, subset_closure hx⟩) →
        g = g' := fun g g' h ↦
    HolderSpace.ext (congrFun (Ω.isOpen.ext_closure_of_ae_eq g.continuous g'.continuous h))
  let L : W1p μ Ω p →ₗ[ℝ] HolderSpace α (closure (Ω : Set E)) ℝ :=
    { toFun := G
      map_add' := fun u v ↦ huniq _ _ (by
        filter_upwards [hGae (u + v), hGae u, hGae v,
          ae_imp_of_ae_restrict (W1p.value_add_ae u v)] with x huv hu hv hval hxΩ
        rw [huv hxΩ, HolderSpace.add_apply, hu hxΩ, hv hxΩ, hval hxΩ, Pi.add_apply])
      map_smul' := fun c u ↦ huniq _ _ (by
        filter_upwards [hGae (c • u), hGae u,
          ae_imp_of_ae_restrict (W1p.value_smul_ae c u)] with x hcu hu hval hxΩ
        rw [hcu hxΩ, RingHom.id_apply, HolderSpace.smul_apply, hu hxΩ, hval hxΩ,
          Pi.smul_apply]) }
  refine ⟨L.mkContinuous (m ^ (-(1 / p.toReal)) + C * (diam (Ω : Set E) ^ β + 1))
    fun u ↦ (hGnorm u).trans ?_, fun u ↦ hGae u, fun u ↦ hGnorm u⟩
  have : 0 ≤ diam (Ω : Set E) ^ β := Real.rpow_nonneg diam_nonneg β
  calc m ^ (-(1 / p.toReal)) * ‖W1p.value u‖ + C * (diam (Ω : Set E) ^ β + 1) *
        ‖W1p.gradient u‖
      ≤ m ^ (-(1 / p.toReal)) * ‖u‖ + C * (diam (Ω : Set E) ^ β + 1) * ‖u‖ := by
        gcongr
        · exact W1p.norm_value_le u
        · exact W1p.norm_gradient_le u
    _ = _ := by ring

end Morrey

end TauCeti
