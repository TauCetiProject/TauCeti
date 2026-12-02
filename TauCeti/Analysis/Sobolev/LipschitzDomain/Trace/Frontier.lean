/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.SurfaceMeasure
import TauCeti.Analysis.Sobolev.LipschitzDomain.GlobalExtension
import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Kernel
import TauCeti.MeasureTheory.Function.Lp.ExtendByZero
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The boundary trace of a bounded Lipschitz domain

Let `Ω ⊆ ℝ × E` be a bounded Lipschitz domain and let `σ` be normalized `dim E`-dimensional
Euclidean Hausdorff measure restricted to `frontier Ω`. For `1 ≤ p < ∞`, this file constructs
the trace operator

`TauCeti.W1p.frontierTrace : W^{1,p}(Ω) →L[ℝ] Lᵖ(frontier Ω, σ)`,

the unique bounded linear operator that sends every `u ∈ W^{1,p}(Ω)` represented by a function `f`
continuous on `closure Ω` to the restriction of `f` to the frontier.

The construction glues the local chart traces. In one Lipschitz boundary chart, the local trace
is an `Lᵖ` function of the tangential parameter. Reading it at the tangential coordinate of each
boundary point transports it to `Lᵖ` of surface measure on the frontier patch; this is bounded
because surface measure pushes forward to at most `(L + 1) ^ dim E` times tangential Lebesgue
measure (`Set.IsLipschitzChartWith.map_snd_euclideanHausdorffMeasure_frontier_inter_le`).
Extension by zero gives `TauCeti.W1p.lipschitzChartFrontierTrace`. Summing over the charts of a
partition of unity, whose interior cutoff vanishes on the frontier, produces an operator with the
required boundary values. Uniqueness, and hence independence of all choices, follows because
restrictions of test functions are dense in `W^{1,p}(Ω)`
(`TauCeti.W1p.denseRange_restrictL_ofTestFunctionₗ_top`).

Uniqueness also shows that the trace is this sum for every finite family of Lipschitz boundary
charts whose cutoffs sum to one on the frontier, not only for the one used in the construction.
Each summand is bounded by the local trace estimate, so the norm of the trace is bounded in terms
of the chart data and `p`: for charts with Lipschitz constants `Lᵢ` and cutoffs bounded together
with their gradients by `Mᵢ`,

`‖Tu‖_{Lᵖ(∂Ω)} ≤ (∑ᵢ 2 Mᵢ p ^ (1 / p) (1 + Lᵢ) ^ (1 + dim E / p)) ‖u‖_{W^{1,p}(Ω)}`,

where the factor `(1 + Lᵢ) ^ (dim E / p)` comes from comparing surface measure with tangential
Lebesgue measure.

The same density argument shows that the trace commutes with multiplication by smooth bounded
functions, and that the frontier version of each local chart trace is the trace of the cutoff
product. Hence a function whose trace vanishes on a set `Γ` has local chart traces vanishing over
the tangential parameters of `Γ`; in particular a function of zero trace has zero local trace in
every chart, and the chart
characterization of `W^{1,p}_0(Ω)`
(`TauCeti.W1p.mem_w1p0Submodule_iff_forall_lipschitzChartTrace_eq_zero`) identifies the kernel
of the trace with `W^{1,p}_0(Ω)`.

For functions continuous up to the boundary the trace condition is the classical one. Surface
measure charges every relatively open piece of the frontier
(`Set.IsLipschitzDomainAtWith.euclideanHausdorffMeasure_frontier_inter_ne_zero`), so two
continuous functions with the same trace agree at every frontier point. Hence `u - v ∈ W^{1,p}_0(Ω)`
says exactly that the continuous representatives of `u` and `v` coincide on the frontier. This
identifies the boundary values of a weak solution of the Dirichlet problem, once it is known to
be continuous up to the boundary, with its boundary datum.

## Main declarations

* `TauCeti.W1p.lipschitzChartFrontierTrace`: a local chart trace as an `Lᵖ` function on the
  frontier for surface measure.
* `TauCeti.W1p.frontierTrace`: the trace operator of a bounded Lipschitz domain.
* `TauCeti.W1p.frontierTrace_ae_eq_of_continuousOn`: the trace of a function continuous up to
  the boundary is its restriction to the frontier.
* `TauCeti.W1p.eq_frontierTrace`: any bounded operator with these boundary values is the trace.
* `TauCeti.W1p.frontierTrace_eq_of_isLipschitzDomainWith`: the trace does not depend on the
  Lipschitz constant used to construct it.
* `TauCeti.W1p.frontierTrace_eq_sum_lipschitzChartFrontierTrace`: the trace is the sum of the
  local chart traces of any chart cover with cutoffs summing to one on the frontier.
* `TauCeti.W1p.norm_frontierTrace_le_of_norm_lipschitzChartTrace_le`: the trace estimate from
  local chart estimates.
* `TauCeti.W1p.norm_frontierTrace_le` and `TauCeti.W1p.opNorm_frontierTrace_le`: the trace
  estimate with explicit constants in the chart data and `p`, and its `H¹` form
  `TauCeti.W1p.norm_frontierTrace_two_le`, `TauCeti.W1p.opNorm_frontierTrace_two_le`.
* `TauCeti.W1p.w1p0Submodule_le_ker_frontierTrace`: functions in `W^{1,p}_0(Ω)` have zero trace.
* `TauCeti.W1p.frontierTrace_contDiffSMul_ae`: the trace of `ψ u` is `ψ` times the trace of `u`.
* `TauCeti.W1p.lipschitzChartTrace_ae_eq_zero_of_frontierTrace_ae_eq_zero`: if the trace vanishes
  on a set `Γ`, every local chart trace vanishes over the tangential parameters of `Γ`.
* `TauCeti.W1p.mem_w1p0Submodule_iff_frontierTrace_eq_zero` and `TauCeti.W1p.ker_frontierTrace`:
  the kernel of the trace is `W^{1,p}_0(Ω)`.
* `TauCeti.W1p.mem_w1p0Submodule_iff_frontierTrace_compAffineIsometryEquivL_eq_zero` and
  `TauCeti.W1p.sub_mem_w1p0Submodule_iff_frontierTrace_compAffineIsometryEquivL_eq`: the same for
  an open set of another inner product space that a rigid motion carries onto `Ω`.
* `TauCeti.W1p.sub_mem_w1p0Submodule_iff_eqOn_frontier` and
  `TauCeti.W1p.mem_w1p0Submodule_iff_eqOn_frontier`: for functions continuous up to the boundary,
  `u - v ∈ W^{1,p}_0(Ω)` exactly when their continuous representatives agree at every frontier
  point, and `u ∈ W^{1,p}_0(Ω)` exactly when its continuous representative vanishes there;
  `TauCeti.W1p.sub_mem_w1p0Submodule_iff_eqOn_frontier_of_affineIsometryEquiv` is the first in
  rigid coordinates.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §5.5, Theorems 1 and 2.
* J. Nečas, *Direct Methods in the Theory of Elliptic Equations*, Chapter 2, §4
  (traces on Lipschitz domains by local flattening).
-/

public section

noncomputable section

open MeasureTheory Module Set TopologicalSpace
open scoped ENNReal NNReal ContDiff Gradient Distributions

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
  {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
  {ψ : WithLp 2 (ℝ × E) → ℝ} {M : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-! ### Local chart traces on the frontier -/

/-- **A local chart trace on the frontier.** The localized `W^{1,p}` trace through a Lipschitz
boundary chart, read at the tangential coordinate `(e x).snd` of each point `x` of the frontier
patch inside the chart cylinder, and extended by zero to the rest of the frontier. The result is
in `Lᵖ` for normalized Euclidean Hausdorff measure on `frontier Ω`. -/
def W1p.lipschitzChartFrontierTrace (hp : p ≠ (∞ : ℝ≥0∞))
    (h : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b)
    (ψ : WithLp 2 (ℝ × E) → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hM : 0 ≤ M)
    (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M)
    (hs : tsupport ψ ⊆ e ⁻¹' normalCylinder a b) :
    W1p volume Ω p →L[ℝ] Lp ℝ p ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω : Set (WithLp 2 (ℝ × E))))) :=
  (extendByZeroLpₗᵢ ℝ (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E)))
      (measurableSet_frontier_inter_preimage_normalCylinder _ e a b).nullMeasurableSet
      inter_subset_left).toContinuousLinearMap.comp <|
    ((Lp.compMeasurePreservingₗᵢ ℝ (fun x => (e x).snd)
        (e.measurable_snd_apply.measurePreserving _)).toContinuousLinearMap.comp
      (Lp.LpToLpOfMeasureLeSMul (by simp)
        h.map_snd_euclideanHausdorffMeasure_frontier_inter_le)).comp
    (W1p.lipschitzChartTrace hp h ψ hψ hM hψM hgM hs)

/-- The frontier version of a local chart trace is the local trace evaluated at the tangential
coordinate on the frontier patch of the chart, and zero elsewhere on the frontier. -/
theorem W1p.lipschitzChartFrontierTrace_ae_eq (hp : p ≠ (∞ : ℝ≥0∞))
    (h : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b)
    (hψ : ContDiff ℝ ∞ ψ) (hM : 0 ≤ M)
    (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M)
    (hs : tsupport ψ ⊆ e ⁻¹' normalCylinder a b) (u : W1p volume Ω p) :
    W1p.lipschitzChartFrontierTrace hp h ψ hψ hM hψM hgM hs u =ᵐ[
      (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω : Set (WithLp 2 (ℝ × E))))]
      (frontier (Ω : Set (WithLp 2 (ℝ × E))) ∩ e ⁻¹' normalCylinder a b).indicator
        fun x =>
          W1p.lipschitzChartTrace hp h ψ hψ hM hψM hgM hs u (e x).snd := by
  have hpatch := measurableSet_frontier_inter_preimage_normalCylinder (Ω : Set _) e a b
  have hm := e.measurable_snd_apply
  set g := W1p.lipschitzChartTrace hp h ψ hψ hM hψM hgM hs u
  set g' := Lp.LpToLpOfMeasureLeSMul (by simp)
    h.map_snd_euclideanHausdorffMeasure_frontier_inter_le g
  -- On the patch, the transported class is represented by `g ∘ (snd ∘ e)`.
  have hcomp : (Lp.compMeasurePreservingₗᵢ ℝ (fun x => (e x).snd) (hm.measurePreserving _) g' :
        WithLp 2 (ℝ × E) → ℝ) =ᵐ[(μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
          (frontier (Ω : Set (WithLp 2 (ℝ × E))) ∩ e ⁻¹' normalCylinder a b)]
        fun x => g (e x).snd := by
    filter_upwards [Lp.coeFn_compMeasurePreserving g' (hm.measurePreserving _),
      ae_of_ae_map hm.aemeasurable (Lp.coeFn_LpToLpOfMeasureLeSMul (by simp)
        h.map_snd_euclideanHausdorffMeasure_frontier_inter_le g)] with x hx hx'
    rw [Lp.compMeasurePreservingₗᵢ_apply]
    exact hx.trans hx'
  refine (coeFn_extendByZeroLpₗᵢ ℝ hpatch.nullMeasurableSet inter_subset_left _).trans ?_
  exact ae_restrict_of_ae ((ae_eq_restrict_iff_indicator_ae_eq hpatch).1 hcomp)

/-- Moving a local chart trace to the frontier costs at most the factor `(1 + L) ^ (dim E / p)`:
surface measure on the frontier patch pushes forward to at most `(1 + L) ^ dim E` times tangential
Lebesgue measure. -/
theorem W1p.norm_lipschitzChartFrontierTrace_le (hp : p ≠ (∞ : ℝ≥0∞))
    (h : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b)
    (hψ : ContDiff ℝ ∞ ψ) (hM : 0 ≤ M)
    (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M)
    (hs : tsupport ψ ⊆ e ⁻¹' normalCylinder a b) (u : W1p volume Ω p) :
    ‖W1p.lipschitzChartFrontierTrace hp h ψ hψ hM hψM hgM hs u‖ ≤
      (1 + (L : ℝ)) ^ ((finrank ℝ E : ℝ) / p.toReal) *
        ‖W1p.lipschitzChartTrace hp h ψ hψ hM hψM hgM hs u‖ := by
  have hc : ((((L + 1 : ℝ≥0) : ℝ≥0∞) ^ finrank ℝ E).toReal) ^ (1 / p).toReal =
      (1 + (L : ℝ)) ^ ((finrank ℝ E : ℝ) / p.toReal) := by
    simp only [ENNReal.toReal_pow, ENNReal.coe_toReal, one_div, ENNReal.toReal_inv]
    push_cast
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    ring_nf
  -- Extension by zero and the transport along the tangential coordinate are isometries.
  simp only [W1p.lipschitzChartFrontierTrace, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.norm_map]
  rw [← hc]
  exact ContinuousLinearMap.le_of_opNorm_le _ (Lp.norm_LpToLpOfMeasureLeSMul_le _ _) _

/-- **A local chart trace on the frontier of a function continuous up to the boundary.** If
`u ∈ W^{1,p}(Ω)` agrees almost everywhere with a function `f` continuous on `closure Ω`, then the
frontier version of its local chart trace is `ψ f` almost everywhere on the frontier. -/
theorem W1p.lipschitzChartFrontierTrace_ae_eq_of_continuousOn (hp : p ≠ (∞ : ℝ≥0∞))
    (h : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b)
    (hψ : ContDiff ℝ ∞ ψ) (hM : 0 ≤ M)
    (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M)
    (hs : tsupport ψ ⊆ e ⁻¹' normalCylinder a b) {u : W1p volume Ω p}
    {f : WithLp 2 (ℝ × E) → ℝ} (hf : ContinuousOn f (closure (Ω : Set (WithLp 2 (ℝ × E)))))
    (hu : W1p.value u =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))] f) :
    W1p.lipschitzChartFrontierTrace hp h ψ hψ hM hψM hgM hs u =ᵐ[
      (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω : Set (WithLp 2 (ℝ × E))))] fun x => ψ x * f x := by
  have hpatch := measurableSet_frontier_inter_preimage_normalCylinder (Ω : Set _) e a b
  filter_upwards [W1p.lipschitzChartFrontierTrace_ae_eq hp h hψ hM hψM hgM hs u,
    ae_restrict_of_ae ((ae_restrict_iff' hpatch).1
      (W1p.lipschitzChartTrace_comp_snd_ae_of_continuousOn hp h hψ hM hψM hgM
        hs hf hu)),
    ae_restrict_mem isClosed_frontier.measurableSet] with x hx hpx hxF
  rw [hx]
  by_cases hxp : x ∈ frontier (Ω : Set (WithLp 2 (ℝ × E))) ∩ e ⁻¹' normalCylinder a b
  · rw [indicator_of_mem hxp, hpx hxp]
  · -- Off the chart cylinder, the cutoff vanishes.
    have hxs : x ∉ tsupport ψ := fun hxs => hxp ⟨hxF, hs hxs⟩
    rw [indicator_of_notMem hxp, image_eq_zero_of_notMem_tsupport hxs, zero_mul]

/-- **Gluing local chart traces.** If the cutoffs `ψ i` of finitely many Lipschitz boundary
charts sum to one on the frontier, then the sum of the frontier versions of the local traces
of a function continuous up to the boundary is its restriction to the frontier. -/
theorem W1p.sum_lipschitzChartFrontierTrace_ae_eq_of_continuousOn {ι : Type*} [Fintype ι]
    {L : ι → ℝ≥0} {e : ι → WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : ι → E → ℝ}
    {a b : ι → ℝ} {ψ : ι → WithLp 2 (ℝ × E) → ℝ} {M : ι → ℝ} (hp : p ≠ (∞ : ℝ≥0∞))
    (h : ∀ i, (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith (L i) (e i) (φ i) (a i) (b i))
    (hψ : ∀ i, ContDiff ℝ ∞ (ψ i)) (hM : ∀ i, 0 ≤ M i)
    (hψM : ∀ i, ∀ x ∈ Ω, |ψ i x| ≤ M i) (hgM : ∀ i, ∀ x ∈ Ω, ‖∇ (ψ i) x‖ ≤ M i)
    (hs : ∀ i, tsupport (ψ i) ⊆ e i ⁻¹' normalCylinder (a i) (b i))
    (hsum : ∀ x ∈ frontier (Ω : Set (WithLp 2 (ℝ × E))), ∑ i, ψ i x = 1)
    {u : W1p volume Ω p} {f : WithLp 2 (ℝ × E) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (WithLp 2 (ℝ × E)))))
    (hu : W1p.value u =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))] f) :
    (∑ i, W1p.lipschitzChartFrontierTrace hp (h i) (ψ i) (hψ i) (hM i) (hψM i) (hgM i) (hs i)) u
      =ᵐ[(μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω : Set (WithLp 2 (ℝ × E))))] f := by
  rw [sum_apply]
  filter_upwards [Lp.coeFn_finsetSum (μ := (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω : Set (WithLp 2 (ℝ × E))))) Finset.univ fun i =>
      W1p.lipschitzChartFrontierTrace hp (h i) (ψ i) (hψ i) (hM i) (hψM i) (hgM i) (hs i) u,
    ae_all_iff.2 fun i => W1p.lipschitzChartFrontierTrace_ae_eq_of_continuousOn hp (h i) (hψ i)
      (hM i) (hψM i) (hgM i) (hs i) hf hu,
    ae_restrict_mem isClosed_frontier.measurableSet] with x hx hi hxF
  rw [hx, Finset.sum_apply]
  simp only [hi, ← Finset.sum_mul, hsum x hxF, one_mul]

/-! ### The trace operator -/

/-- **Existence of the trace on a bounded Lipschitz domain.** There is a bounded linear operator
`W^{1,p}(Ω) → Lᵖ(frontier Ω)`, for `p < ∞` and normalized Euclidean Hausdorff measure on the
frontier, sending every function continuous up to the boundary to its restriction to the
frontier. -/
theorem W1p.exists_frontierTrace (hp : p ≠ (∞ : ℝ≥0∞))
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) :
    ∃ T : W1p volume Ω p →L[ℝ] Lp ℝ p ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω : Set (WithLp 2 (ℝ × E))))),
      ∀ (u : W1p volume Ω p) (f : WithLp 2 (ℝ × E) → ℝ),
        ContinuousOn f (closure (Ω : Set (WithLp 2 (ℝ × E)))) →
        W1p.value u =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))] f →
        T u =ᵐ[(μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
          (frontier (Ω : Set (WithLp 2 (ℝ × E))))] f := by
  obtain ⟨t, e, φ, a, b, ψ₀, ψ, M, hchart, ⟨-, -, hψ₀Ω⟩, hψ, hsum⟩ :=
    hΩ.exists_lipschitzChart_cutoffs hb
  choose hψ hM hψM hgM hs using hψ
  -- The interior cutoff `ψ₀` vanishes on the frontier, so the boundary cutoffs sum to one there.
  have hsumF : ∀ x ∈ frontier (Ω : Set (WithLp 2 (ℝ × E))), ∑ i, ψ i x = 1 := by
    intro x hx
    have hx₀ : ψ₀ x = 0 := image_eq_zero_of_notMem_tsupport fun hxs =>
      (Ω.isOpen.frontier_eq ▸ hx).2 (hψ₀Ω hxs)
    rw [← hsum x (frontier_subset_closure hx), hx₀, zero_add]
  exact ⟨∑ i, W1p.lipschitzChartFrontierTrace hp (hchart i) (ψ i) (hψ i) (hM i)
      (fun x _ => hψM i x) (fun x _ => hgM i x) (hs i),
    fun u f hf hu => W1p.sum_lipschitzChartFrontierTrace_ae_eq_of_continuousOn hp _ _ _ _ _ _
      hsumF hf hu⟩

/-- **The trace operator of a bounded Lipschitz domain**, `W^{1,p}(Ω) → Lᵖ(frontier Ω)` for
`p < ∞` and normalized `dim E`-dimensional Euclidean Hausdorff measure on the frontier. It is
characterized by `TauCeti.W1p.frontierTrace_ae_eq_of_continuousOn` and
`TauCeti.W1p.eq_frontierTrace`: it is the unique bounded linear operator sending every function
continuous up to the boundary to its restriction to the frontier. -/
def W1p.frontierTrace (hp : p ≠ (∞ : ℝ≥0∞))
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) :
    W1p volume Ω p →L[ℝ] Lp ℝ p ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω : Set (WithLp 2 (ℝ × E))))) :=
  (W1p.exists_frontierTrace hp hΩ hb).choose

/-- **The trace of a function continuous up to the boundary is its boundary restriction.** If
`u ∈ W^{1,p}(Ω)` agrees almost everywhere on `Ω` with a function `f` continuous on `closure Ω`, then
the trace of `u` is `f` almost everywhere on the frontier for surface measure. -/
theorem W1p.frontierTrace_ae_eq_of_continuousOn (hp : p ≠ (∞ : ℝ≥0∞))
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) {u : W1p volume Ω p}
    {f : WithLp 2 (ℝ × E) → ℝ} (hf : ContinuousOn f (closure (Ω : Set (WithLp 2 (ℝ × E)))))
    (hu : W1p.value u =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))] f) :
    W1p.frontierTrace hp hΩ hb u =ᵐ[(μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω : Set (WithLp 2 (ℝ × E))))] f :=
  (W1p.exists_frontierTrace hp hΩ hb).choose_spec u f hf hu

/-- **Uniqueness of the trace.** A bounded linear operator `W^{1,p}(Ω) → Lᵖ(frontier Ω)` that sends
the restriction to `Ω` of every test function on the whole space to its restriction to the
frontier is the trace operator. -/
theorem W1p.eq_frontierTrace (hp : p ≠ (∞ : ℝ≥0∞))
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (T : W1p volume Ω p →L[ℝ] Lp ℝ p ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω : Set (WithLp 2 (ℝ × E))))))
    (hT : ∀ φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ),
      T (W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ p φ)) =ᵐ[
        (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
          (frontier (Ω : Set (WithLp 2 (ℝ × E))))] φ) :
    T = W1p.frontierTrace hp hΩ hb := by
  refine DFunLike.coe_injective <|
    (W1p.denseRange_restrictL_ofTestFunctionₗ_top hp hΩ hb).equalizer
      T.continuous (W1p.frontierTrace hp hΩ hb).continuous (funext fun φ => ?_)
  exact Lp.ext ((hT φ).trans (W1p.frontierTrace_ae_eq_of_continuousOn hp hΩ hb
    φ.continuous.continuousOn (W1p.value_restrictL_ofTestFunctionₗ_ae le_top φ)).symm)

/-- **The trace does not depend on the Lipschitz constant** used to construct it: the trace
operators built from two Lipschitz bounds of the same bounded domain agree. -/
theorem W1p.frontierTrace_eq_of_isLipschitzDomainWith (hp : p ≠ (∞ : ℝ≥0∞)) {L' : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hΩ' : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L')
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) :
    W1p.frontierTrace hp hΩ hb = W1p.frontierTrace hp hΩ' hb :=
  W1p.eq_frontierTrace hp hΩ' hb _ fun φ =>
    W1p.frontierTrace_ae_eq_of_continuousOn hp hΩ hb φ.continuous.continuousOn
      (W1p.value_restrictL_ofTestFunctionₗ_ae le_top φ)

/-! ### The trace estimate with explicit chart constants -/

section ChartCover

variable {ι : Type*} [Fintype ι] {L' : ι → ℝ≥0}
  {e' : ι → WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ' : ι → E → ℝ} {a' b' : ι → ℝ}
  {ψ' : ι → WithLp 2 (ℝ × E) → ℝ} {M' : ι → ℝ}

/-- **The trace through any chart cover.** For finitely many Lipschitz boundary charts whose
cutoffs `ψ' i` sum to one on the frontier, the trace is the sum of the frontier versions of the
local chart traces. The charts need not be those used to construct the trace, and each may have
its own Lipschitz constant. -/
theorem W1p.frontierTrace_eq_sum_lipschitzChartFrontierTrace (hp : p ≠ (∞ : ℝ≥0∞))
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (h : ∀ i, (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith (L' i) (e' i) (φ' i) (a' i)
      (b' i))
    (hψ : ∀ i, ContDiff ℝ ∞ (ψ' i)) (hM : ∀ i, 0 ≤ M' i)
    (hψM : ∀ i, ∀ x ∈ Ω, |ψ' i x| ≤ M' i) (hgM : ∀ i, ∀ x ∈ Ω, ‖∇ (ψ' i) x‖ ≤ M' i)
    (hs : ∀ i, tsupport (ψ' i) ⊆ e' i ⁻¹' normalCylinder (a' i) (b' i))
    (hsum : ∀ x ∈ frontier (Ω : Set (WithLp 2 (ℝ × E))), ∑ i, ψ' i x = 1) :
    W1p.frontierTrace hp hΩ hb =
      ∑ i, W1p.lipschitzChartFrontierTrace hp (h i) (ψ' i) (hψ i) (hM i) (hψM i) (hgM i) (hs i) :=
  (W1p.eq_frontierTrace hp hΩ hb _ fun φ =>
    W1p.sum_lipschitzChartFrontierTrace_ae_eq_of_continuousOn hp h hψ hM hψM hgM hs hsum
      φ.continuous.continuousOn (W1p.value_restrictL_ofTestFunctionₗ_ae le_top φ)).symm

/-- **The trace estimate from local chart estimates.** For a chart cover as in
`TauCeti.W1p.frontierTrace_eq_sum_lipschitzChartFrontierTrace`, if each local chart trace of
`u` is bounded by `Cᵢ ‖u‖`, then `‖Tu‖_{Lᵖ(∂Ω)} ≤ (∑ᵢ (1 + Lᵢ) ^ (dim E / p) Cᵢ) ‖u‖`. -/
theorem W1p.norm_frontierTrace_le_of_norm_lipschitzChartTrace_le (hp : p ≠ (∞ : ℝ≥0∞))
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (h : ∀ i, (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith (L' i) (e' i) (φ' i) (a' i)
      (b' i))
    (hψ : ∀ i, ContDiff ℝ ∞ (ψ' i)) (hM : ∀ i, 0 ≤ M' i)
    (hψM : ∀ i, ∀ x ∈ Ω, |ψ' i x| ≤ M' i) (hgM : ∀ i, ∀ x ∈ Ω, ‖∇ (ψ' i) x‖ ≤ M' i)
    (hs : ∀ i, tsupport (ψ' i) ⊆ e' i ⁻¹' normalCylinder (a' i) (b' i))
    (hsum : ∀ x ∈ frontier (Ω : Set (WithLp 2 (ℝ × E))), ∑ i, ψ' i x = 1)
    (u : W1p volume Ω p) {C : ι → ℝ}
    (hC : ∀ i, ‖W1p.lipschitzChartTrace hp (h i) (ψ' i) (hψ i) (hM i) (hψM i) (hgM i) (hs i) u‖ ≤
      C i * ‖u‖) :
    ‖W1p.frontierTrace hp hΩ hb u‖ ≤
      (∑ i, (1 + (L' i : ℝ)) ^ ((finrank ℝ E : ℝ) / p.toReal) * C i) * ‖u‖ := by
  rw [W1p.frontierTrace_eq_sum_lipschitzChartFrontierTrace hp hΩ hb h hψ hM hψM hgM hs hsum,
    sum_apply, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (W1p.norm_lipschitzChartFrontierTrace_le hp (h i) (hψ i) (hM i) (hψM i) (hgM i) (hs i)
    u).trans ?_
  rw [mul_assoc]
  gcongr
  exact hC i

/-- **The trace estimate with explicit chart constants.** For `1 ≤ p < ∞`, let finitely many
Lipschitz boundary charts, with Lipschitz constants `Lᵢ`, carry smooth cutoffs `ψᵢ` supported in
their cylinders, bounded together with their gradients by `Mᵢ` on `Ω`, and summing to one on the
frontier. Then for every `u ∈ W^{1,p}(Ω)`

`‖Tu‖_{Lᵖ(∂Ω)} ≤ (∑ᵢ 2 Mᵢ p ^ (1 / p) (1 + Lᵢ) ^ (1 + dim E / p)) ‖u‖_{W^{1,p}(Ω)}`. -/
theorem W1p.norm_frontierTrace_le (hp : p ≠ (∞ : ℝ≥0∞))
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (h : ∀ i, (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith (L' i) (e' i) (φ' i) (a' i)
      (b' i))
    (hψ : ∀ i, ContDiff ℝ ∞ (ψ' i)) (hM : ∀ i, 0 ≤ M' i)
    (hψM : ∀ i, ∀ x ∈ Ω, |ψ' i x| ≤ M' i) (hgM : ∀ i, ∀ x ∈ Ω, ‖∇ (ψ' i) x‖ ≤ M' i)
    (hs : ∀ i, tsupport (ψ' i) ⊆ e' i ⁻¹' normalCylinder (a' i) (b' i))
    (hsum : ∀ x ∈ frontier (Ω : Set (WithLp 2 (ℝ × E))), ∑ i, ψ' i x = 1)
    (u : W1p volume Ω p) :
    ‖W1p.frontierTrace hp hΩ hb u‖ ≤
      (∑ i, 2 * M' i * p.toReal ^ p.toReal⁻¹ *
        (1 + (L' i : ℝ)) ^ (1 + (finrank ℝ E : ℝ) / p.toReal)) * ‖u‖ := by
  refine (W1p.norm_frontierTrace_le_of_norm_lipschitzChartTrace_le hp hΩ hb h hψ hM hψM hgM hs
    hsum u fun i => W1p.norm_lipschitzChartTrace_le hp (h i) (hψ i) (hM i) (hψM i) (hgM i) (hs i)
      u).trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.rpow_add (by positivity), Real.rpow_one]
  ring

/-- For `1 ≤ p < ∞`, the trace has operator norm at most
`∑ᵢ 2 Mᵢ p ^ (1 / p) (1 + Lᵢ) ^ (1 + dim E / p)` for every chart cover as in
`TauCeti.W1p.norm_frontierTrace_le`. -/
theorem W1p.opNorm_frontierTrace_le (hp : p ≠ (∞ : ℝ≥0∞))
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (h : ∀ i, (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith (L' i) (e' i) (φ' i) (a' i)
      (b' i))
    (hψ : ∀ i, ContDiff ℝ ∞ (ψ' i)) (hM : ∀ i, 0 ≤ M' i)
    (hψM : ∀ i, ∀ x ∈ Ω, |ψ' i x| ≤ M' i) (hgM : ∀ i, ∀ x ∈ Ω, ‖∇ (ψ' i) x‖ ≤ M' i)
    (hs : ∀ i, tsupport (ψ' i) ⊆ e' i ⁻¹' normalCylinder (a' i) (b' i))
    (hsum : ∀ x ∈ frontier (Ω : Set (WithLp 2 (ℝ × E))), ∑ i, ψ' i x = 1) :
    ‖W1p.frontierTrace hp hΩ hb‖ ≤
      ∑ i, 2 * M' i * p.toReal ^ p.toReal⁻¹ *
        (1 + (L' i : ℝ)) ^ (1 + (finrank ℝ E : ℝ) / p.toReal) :=
  ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun i _ => by have := hM i; positivity)
    (W1p.norm_frontierTrace_le hp hΩ hb h hψ hM hψM hgM hs hsum)

/-- **The `H¹` trace estimate with explicit chart constants.** For a chart cover as in
`TauCeti.W1p.norm_frontierTrace_le`,
`‖Tu‖_{L²(∂Ω)} ≤ (∑ᵢ 2 Mᵢ (1 + Lᵢ) ^ (1 + dim E / 2)) ‖u‖_{H¹(Ω)}`. -/
theorem W1p.norm_frontierTrace_two_le
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (h : ∀ i, (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith (L' i) (e' i) (φ' i) (a' i)
      (b' i))
    (hψ : ∀ i, ContDiff ℝ ∞ (ψ' i)) (hM : ∀ i, 0 ≤ M' i)
    (hψM : ∀ i, ∀ x ∈ Ω, |ψ' i x| ≤ M' i) (hgM : ∀ i, ∀ x ∈ Ω, ‖∇ (ψ' i) x‖ ≤ M' i)
    (hs : ∀ i, tsupport (ψ' i) ⊆ e' i ⁻¹' normalCylinder (a' i) (b' i))
    (hsum : ∀ x ∈ frontier (Ω : Set (WithLp 2 (ℝ × E))), ∑ i, ψ' i x = 1)
    (u : W1p volume Ω 2) :
    ‖W1p.frontierTrace ENNReal.ofNat_ne_top hΩ hb u‖ ≤
      (∑ i, 2 * M' i * (1 + (L' i : ℝ)) ^ (1 + (finrank ℝ E : ℝ) / 2)) * ‖u‖ := by
  refine (W1p.norm_frontierTrace_le_of_norm_lipschitzChartTrace_le ENNReal.ofNat_ne_top hΩ hb h
    hψ hM hψM hgM hs hsum u fun i => W1p.norm_lipschitzChartTrace_two_le (h i) (hψ i) (hM i)
      (hψM i) (hgM i) (hs i) u).trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.toReal_ofNat, Real.rpow_add (by positivity), Real.rpow_one]
  ring

/-- The `H¹` trace has operator norm at most `∑ᵢ 2 Mᵢ (1 + Lᵢ) ^ (1 + dim E / 2)` for every chart
cover as in `TauCeti.W1p.norm_frontierTrace_le`. -/
theorem W1p.opNorm_frontierTrace_two_le
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (h : ∀ i, (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith (L' i) (e' i) (φ' i) (a' i)
      (b' i))
    (hψ : ∀ i, ContDiff ℝ ∞ (ψ' i)) (hM : ∀ i, 0 ≤ M' i)
    (hψM : ∀ i, ∀ x ∈ Ω, |ψ' i x| ≤ M' i) (hgM : ∀ i, ∀ x ∈ Ω, ‖∇ (ψ' i) x‖ ≤ M' i)
    (hs : ∀ i, tsupport (ψ' i) ⊆ e' i ⁻¹' normalCylinder (a' i) (b' i))
    (hsum : ∀ x ∈ frontier (Ω : Set (WithLp 2 (ℝ × E))), ∑ i, ψ' i x = 1) :
    ‖(W1p.frontierTrace ENNReal.ofNat_ne_top hΩ hb : W1p volume Ω 2 →L[ℝ] _)‖ ≤
      ∑ i, 2 * M' i * (1 + (L' i : ℝ)) ^ (1 + (finrank ℝ E : ℝ) / 2) :=
  ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun i _ => by have := hM i; positivity)
    (W1p.norm_frontierTrace_two_le hΩ hb h hψ hM hψM hgM hs hsum)

end ChartCover

/-- **Functions in `W^{1,p}_0(Ω)` have zero trace.** -/
theorem W1p.w1p0Submodule_le_ker_frontierTrace (hp : p ≠ (∞ : ℝ≥0∞))
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) :
    (w1p0Submodule volume Ω p : Submodule ℝ (W1p volume Ω p)) ≤
      LinearMap.ker (W1p.frontierTrace hp hΩ hb).toLinearMap := by
  -- The kernel is closed, so it suffices to treat test functions supported in `Ω`.
  intro u hu
  have hu' : u ∈ closure (range (W1p.ofTestFunctionₗ volume Ω p)) := by
    rw [← coe_w1p0Submodule]
    exact hu
  refine closure_minimal ?_ (W1p.frontierTrace hp hΩ hb).isClosed_ker hu'
  rintro _ ⟨φ, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  refine Lp.ext ((W1p.frontierTrace_ae_eq_of_continuousOn hp hΩ hb φ.continuous.continuousOn
    (W1p.value_ofTestFunctionₗ_ae φ)).trans ?_)
  -- A test function supported in the open set `Ω` vanishes on its frontier.
  filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet,
    (Lp.coeFn_zero ℝ p _).symm] with x hxF hx0
  rw [← hx0]
  exact image_eq_zero_of_notMem_tsupport fun hxs =>
    (Ω.isOpen.frontier_eq ▸ hxF).2 (φ.tsupport_subset hxs)

/-! ### Localization and the kernel of the trace -/

/-- The trace of `ψ` times the restriction of a whole-space test function `φ` is `ψ φ` on the
frontier. This is the test-function case of `TauCeti.W1p.frontierTrace_contDiffSMul_ae`. -/
private theorem W1p.frontierTrace_contDiffSMul_restrictL_ofTestFunctionₗ_ae
    (hp : p ≠ (∞ : ℝ≥0∞)) (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) (hψ : ContDiff ℝ ∞ ψ) (hM : 0 ≤ M)
    (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M)
    (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) :
    W1p.frontierTrace hp hΩ hb (W1p.contDiffSMul ψ hψ hM hψM hgM
        (W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ p φ))) =ᵐ[
      (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω : Set (WithLp 2 (ℝ × E))))] fun x => ψ x * φ x :=
  W1p.frontierTrace_ae_eq_of_continuousOn hp hΩ hb (hψ.continuous.mul φ.continuous).continuousOn
    (Filter.EventuallyEq.trans (W1p.value_contDiffSMul_ae hψ hM hψM hgM _)
      (Filter.EventuallyEq.rfl.smul (W1p.value_restrictL_ofTestFunctionₗ_ae le_top φ)))

/-- **The trace commutes with smooth bounded multiplication.** On a bounded Lipschitz domain, for
`1 ≤ p < ∞`, the trace of `ψ u` is `ψ` times the trace of `u`, for every smooth `ψ` bounded
together with its gradient on `Ω`. The density argument is adapted from the flat version
`TauCeti.W1p.hyperplaneTrace_contDiffSMul_ae` in `TauCeti.Analysis.Sobolev.Trace.Multiplication`. -/
theorem W1p.frontierTrace_contDiffSMul_ae (hp : p ≠ (∞ : ℝ≥0∞))
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) (hψ : ContDiff ℝ ∞ ψ) (hM : 0 ≤ M)
    (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M) (u : W1p volume Ω p) :
    W1p.frontierTrace hp hΩ hb (W1p.contDiffSMul ψ hψ hM hψM hgM u) =ᵐ[
      (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω : Set (WithLp 2 (ℝ × E))))]
      fun x => ψ x * W1p.frontierTrace hp hΩ hb u x := by
  let σ := (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
    (frontier (Ω : Set (WithLp 2 (ℝ × E))))
  -- The frontier lies in the closure of `Ω`, where `ψ` is still bounded by `M`.
  have hB : MemLp ψ ∞ σ := memLp_top_of_bound hψ.continuous.aestronglyMeasurable M <|
    (ae_restrict_mem isClosed_frontier.measurableSet).mono fun x hx =>
      closure_minimal (fun y hy => (Real.norm_eq_abs _).trans_le (hψM y hy))
        (isClosed_le hψ.continuous.norm continuous_const) (frontier_subset_closure hx)
  let T : Lp ℝ p σ →L[ℝ] Lp ℝ p σ :=
    (ContinuousLinearMap.lsmul ℝ ℝ).holderL σ ∞ p p (hB.toLp ψ)
  have hT (f : Lp ℝ p σ) : T f =ᵐ[σ] fun x => ψ x * f x := by
    filter_upwards [(ContinuousLinearMap.lsmul ℝ ℝ).coeFn_holder (r := p) (hB.toLp ψ) f,
      hB.coeFn_toLp] with x hx hψx
    simpa only [T, ContinuousLinearMap.holderL_apply_apply, hψx,
      ContinuousLinearMap.lsmul_apply, smul_eq_mul] using hx
  -- Both sides are continuous in `u`, so it suffices to check restrictions of test functions.
  have heq : W1p.frontierTrace hp hΩ hb (W1p.contDiffSMul ψ hψ hM hψM hgM u) =
      T (W1p.frontierTrace hp hΩ hb u) := by
    refine (W1p.denseRange_restrictL_ofTestFunctionₗ_top hp hΩ hb).induction_on u
      (isClosed_eq ?_ ?_) fun φ => ?_
    · exact ((W1p.frontierTrace hp hΩ hb).continuous.comp
        (W1p.contDiffSMulL ψ hψ hM hψM hgM).continuous).congr fun v =>
          congrArg _ (W1p.contDiffSMulL_apply hψ hM hψM hgM v)
    · exact T.continuous.comp (W1p.frontierTrace hp hΩ hb).continuous
    have hφ := W1p.frontierTrace_ae_eq_of_continuousOn hp hΩ hb φ.continuous.continuousOn
      (W1p.value_restrictL_ofTestFunctionₗ_ae le_top φ)
    exact Lp.ext <| (W1p.frontierTrace_contDiffSMul_restrictL_ofTestFunctionₗ_ae hp hΩ hb hψ hM hψM
      hgM φ).trans ((hT _).trans (Filter.EventuallyEq.rfl.mul hφ)).symm
  exact (Filter.EventuallyEq.of_eq (congrArg (fun f : Lp ℝ p σ => (f : WithLp 2 (ℝ × E) → ℝ))
    heq)).trans (hT _)

/-- **A local chart trace on the frontier is the trace of the cutoff product.** On a bounded
Lipschitz domain, for `1 ≤ p < ∞`, the frontier version of the local trace through a Lipschitz
boundary chart with cutoff `ψ` is the trace of `ψ u`. -/
theorem W1p.lipschitzChartFrontierTrace_eq_frontierTrace_comp (hp : p ≠ (∞ : ℝ≥0∞))
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) {L' : ℝ≥0}
    (h : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L' e φ a b)
    (hψ : ContDiff ℝ ∞ ψ) (hM : 0 ≤ M)
    (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M)
    (hs : tsupport ψ ⊆ e ⁻¹' normalCylinder a b) :
    W1p.lipschitzChartFrontierTrace hp h ψ hψ hM hψM hgM hs =
      (W1p.frontierTrace hp hΩ hb).comp (W1p.contDiffSMulL ψ hψ hM hψM hgM) := by
  refine DFunLike.coe_injective <|
    (W1p.denseRange_restrictL_ofTestFunctionₗ_top hp hΩ hb).equalizer
      (W1p.lipschitzChartFrontierTrace hp h ψ hψ hM hψM hgM hs).continuous
      ((W1p.frontierTrace hp hΩ hb).comp (W1p.contDiffSMulL ψ hψ hM hψM hgM)).continuous
      (funext fun χ => ?_)
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, W1p.contDiffSMulL_apply]
  exact Lp.ext <| (W1p.lipschitzChartFrontierTrace_ae_eq_of_continuousOn hp h hψ hM hψM hgM hs
    χ.continuous.continuousOn (W1p.value_restrictL_ofTestFunctionₗ_ae le_top χ)).trans
      (W1p.frontierTrace_contDiffSMul_restrictL_ofTestFunctionₗ_ae hp hΩ hb hψ hM hψM hgM χ).symm

/-- **A local chart trace vanishes off the chart.** On a bounded Lipschitz domain, for
`1 ≤ p < ∞`, the local trace through a Lipschitz boundary chart vanishes almost everywhere at
the tangential parameters whose graph point lies outside the chart cylinder. -/
theorem W1p.lipschitzChartTrace_ae_eq_zero_of_notMem (hp : p ≠ (∞ : ℝ≥0∞))
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) {L' : ℝ≥0}
    (h : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L' e φ a b)
    (hψ : ContDiff ℝ ∞ ψ) (hM : 0 ≤ M)
    (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M)
    (hs : tsupport ψ ⊆ e ⁻¹' normalCylinder a b) (u : W1p volume Ω p) :
    ∀ᵐ y ∂(volume : Measure E), normalGraphEmbedding φ y ∉ normalCylinder a b →
      W1p.lipschitzChartTrace hp h ψ hψ hM hψM hgM hs u y = 0 := by
  let S : Set E := (normalGraphEmbedding φ ⁻¹' normalCylinder a b)ᶜ
  let R := (LpToLpRestrictCLM E ℝ ℝ (volume : Measure E) p S).comp
    (W1p.lipschitzChartTrace hp h ψ hψ hM hψM hgM hs)
  -- `R v` is zero exactly when the local trace of `v` vanishes almost everywhere on `S`.
  have hR (v : W1p volume Ω p) :
      R v = 0 ↔ W1p.lipschitzChartTrace hp h ψ hψ hM hψM hgM hs v =ᵐ[volume.restrict S] 0 :=
    LpToLpRestrictCLM_eq_zero_iff (𝕜 := ℝ) S _
  -- On restrictions of test functions, the local trace is the cutoff product at the graph point,
  -- which vanishes on `S`; the general case follows by density.
  have hu : R u = 0 := (W1p.denseRange_restrictL_ofTestFunctionₗ_top hp hΩ hb).induction_on u
    (isClosed_eq R.continuous continuous_const) fun χ => (hR _).2 <| by
      filter_upwards [ae_restrict_of_ae (W1p.lipschitzChartTrace_apply_ae_of_continuousOn hp h hψ
          hM hψM hgM hs χ.continuous.continuousOn
            (W1p.value_restrictL_ofTestFunctionₗ_ae le_top χ)),
        ae_restrict_mem h.measurableSet_normalGraphEmbedding_preimage_normalCylinder.compl]
        with y hy hyS
      exact hy.trans (mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport fun hys =>
        hyS (by simpa using hs hys)) _)
  exact (ae_restrict_iff' h.measurableSet_normalGraphEmbedding_preimage_normalCylinder.compl).1
    ((hR u).1 hu)

/-- **Zero trace on a set gives zero local chart trace over it.** On a bounded Lipschitz domain, for
`1 ≤ p < ∞`, if the trace of `u ∈ W^{1,p}(Ω)` vanishes almost everywhere on a set `Γ` for surface
measure, then the local trace of `u` through every Lipschitz boundary chart vanishes at almost
every tangential parameter whose graph point corresponds to a point of `Γ`. No regularity or
measurability of `Γ` is assumed. -/
theorem W1p.lipschitzChartTrace_ae_eq_zero_of_frontierTrace_ae_eq_zero (hp : p ≠ (∞ : ℝ≥0∞))
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) {L' : ℝ≥0}
    (h : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L' e φ a b)
    (hψ : ContDiff ℝ ∞ ψ) (hM : 0 ≤ M)
    (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M)
    (hs : tsupport ψ ⊆ e ⁻¹' normalCylinder a b) {Γ : Set (WithLp 2 (ℝ × E))}
    {u : W1p volume Ω p}
    (hu : W1p.frontierTrace hp hΩ hb u =ᵐ[((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω : Set (WithLp 2 (ℝ × E))))).restrict Γ] 0) :
    ∀ᵐ y ∂(volume : Measure E), e.symm (normalGraphEmbedding φ y) ∈ Γ →
      W1p.lipschitzChartTrace hp h ψ hψ hM hψM hgM hs u y = 0 := by
  -- The frontier version of the local trace is the trace of `ψ u`, which is `ψ` times the trace of
  -- `u`, hence zero on `Γ`.
  have hF : ∀ᵐ x ∂(μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω : Set (WithLp 2 (ℝ × E)))),
      x ∈ Γ → W1p.lipschitzChartFrontierTrace hp h ψ hψ hM hψM hgM hs u x = 0 := by
    rw [W1p.lipschitzChartFrontierTrace_eq_frontierTrace_comp hp hΩ hb,
      ContinuousLinearMap.comp_apply, W1p.contDiffSMulL_apply]
    filter_upwards [W1p.frontierTrace_contDiffSMul_ae hp hΩ hb hψ hM hψM hgM u,
      ae_imp_of_ae_restrict hu] with x hx h0 hxΓ
    rw [hx, h0 hxΓ, Pi.zero_apply, mul_zero]
  -- Hence the local trace vanishes at almost every tangential parameter in the chart cylinder whose
  -- graph point corresponds to a point of `Γ`.
  have hP : ∀ᵐ y ∂(volume : Measure E).restrict (normalGraphEmbedding φ ⁻¹' normalCylinder a b),
      e.symm (normalGraphEmbedding φ y) ∈ Γ →
        W1p.lipschitzChartTrace hp h ψ hψ hM hψM hgM hs u y = 0 := by
    refine h.ae_restrict_frontier_inter_iff.1 ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left
        ((W1p.lipschitzChartFrontierTrace_ae_eq hp h hψ hM hψM hgM hs u).symm),
      ae_restrict_of_ae_restrict_of_subset inter_subset_left hF,
      ae_restrict_mem (measurableSet_frontier_inter_preimage_normalCylinder _ e a b)]
      with x hx hFx hxP hxΓ
    -- The frontier point `x` is the graph point of its tangential coordinate.
    have hxg : e.symm (normalGraphEmbedding φ (e x).snd) = x := by
      rw [AffineIsometryEquiv.symm_apply_eq]
      simp [WithLp.ext_iff, Prod.ext_iff, normalGraphEmbedding_apply,
        h.toIsLipschitzChart.fst_apply_eq_of_mem_frontier hxP.1 hxP.2]
    rw [hxg] at hxΓ
    simpa [← hx, indicator_of_mem hxP] using hFx hxΓ
  filter_upwards [W1p.lipschitzChartTrace_ae_eq_zero_of_notMem hp hΩ hb h hψ hM hψM hgM hs u,
    (ae_restrict_iff' h.measurableSet_normalGraphEmbedding_preimage_normalCylinder).1 hP]
    with y hy hy' hyΓ
  exact (em _).elim (fun hyC => hy' hyC hyΓ) hy

/-- **Zero trace gives zero local chart traces.** On a bounded Lipschitz domain, for
`1 ≤ p < ∞`, if the trace of `u ∈ W^{1,p}(Ω)` vanishes, then so does its local trace through
every Lipschitz boundary chart. -/
theorem W1p.lipschitzChartTrace_eq_zero_of_frontierTrace_eq_zero (hp : p ≠ (∞ : ℝ≥0∞))
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) {L' : ℝ≥0}
    (h : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L' e φ a b)
    (hψ : ContDiff ℝ ∞ ψ) (hM : 0 ≤ M)
    (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M)
    (hs : tsupport ψ ⊆ e ⁻¹' normalCylinder a b) {u : W1p volume Ω p}
    (hu : W1p.frontierTrace hp hΩ hb u = 0) :
    W1p.lipschitzChartTrace hp h ψ hψ hM hψM hgM hs u = 0 := by
  refine Lp.eq_zero_iff_ae_eq_zero.2 ?_
  filter_upwards [W1p.lipschitzChartTrace_ae_eq_zero_of_frontierTrace_ae_eq_zero hp hΩ hb h hψ hM
    hψM hgM hs (Γ := univ) (ae_restrict_of_ae (Lp.eq_zero_iff_ae_eq_zero.1 hu))] with y hy
  exact hy (mem_univ _)

/-- **The functions of zero trace on a bounded Lipschitz domain are those of `W^{1,p}_0`.** For
`1 ≤ p < ∞`, `u ∈ W^{1,p}(Ω)` lies in `W^{1,p}_0(Ω)` exactly when its trace on the frontier
vanishes. -/
theorem W1p.mem_w1p0Submodule_iff_frontierTrace_eq_zero (hp : p ≠ (∞ : ℝ≥0∞))
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) (u : W1p volume Ω p) :
    u ∈ w1p0Submodule volume Ω p ↔ W1p.frontierTrace hp hΩ hb u = 0 := by
  refine ⟨fun hu => W1p.w1p0Submodule_le_ker_frontierTrace hp hΩ hb hu, fun hu => ?_⟩
  obtain ⟨t, e, φ, a, b, ψ₀, ψ, M, hchart, ⟨hψ₀, hψ₀c, hψ₀Ω⟩, hψ, hsum⟩ :=
    hΩ.exists_lipschitzChart_cutoffs hb
  choose hψ hM hψM hgM hs using hψ
  exact (W1p.mem_w1p0Submodule_iff_forall_lipschitzChartTrace_eq_zero hp hchart hψ₀ hψ₀c hψ₀Ω hψ hM
    (fun i x _ => hψM i x) (fun i x _ => hgM i x) hs (fun x hx => hsum x (subset_closure hx))
      u).2 fun i => W1p.lipschitzChartTrace_eq_zero_of_frontierTrace_eq_zero hp hΩ hb (hchart i)
        (hψ i) (hM i) _ _ (hs i) hu

/-- **The kernel of the trace on a bounded Lipschitz domain is `W^{1,p}_0`.** For `1 ≤ p < ∞`,
the trace `W^{1,p}(Ω) → Lᵖ(frontier Ω)` vanishes exactly on the closure of the test functions
supported in `Ω`. -/
theorem W1p.ker_frontierTrace (hp : p ≠ (∞ : ℝ≥0∞))
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) :
    LinearMap.ker (W1p.frontierTrace hp hΩ hb).toLinearMap =
      (w1p0Submodule volume Ω p).toSubmodule := by
  ext u
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ClosedSubmodule.mem_toSubmodule_iff,
    W1p.mem_w1p0Submodule_iff_frontierTrace_eq_zero hp hΩ hb]

/-! ### Boundary values of functions continuous up to the boundary -/

/-- **Equal boundary values, pointwise.** Let `Ω` be a bounded Lipschitz domain and `1 ≤ p < ∞`.
If `u, v ∈ W^{1,p}(Ω)` agree almost everywhere on `Ω` with functions `f` and `g` continuous on
`closure Ω`, then `u - v` lies in `W^{1,p}_0(Ω)` exactly when `f = g` at every point of the
frontier. So for functions continuous up to the boundary the Sobolev boundary condition is the
classical one. -/
theorem W1p.sub_mem_w1p0Submodule_iff_eqOn_frontier (hp : p ≠ (∞ : ℝ≥0∞))
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) {u v : W1p volume Ω p}
    {f g : WithLp 2 (ℝ × E) → ℝ} (hf : ContinuousOn f (closure (Ω : Set (WithLp 2 (ℝ × E)))))
    (hg : ContinuousOn g (closure (Ω : Set (WithLp 2 (ℝ × E)))))
    (hu : W1p.value u =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))] f)
    (hv : W1p.value v =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))] g) :
    u - v ∈ w1p0Submodule volume Ω p ↔ EqOn f g (frontier (Ω : Set (WithLp 2 (ℝ × E)))) := by
  have htu := W1p.frontierTrace_ae_eq_of_continuousOn hp hΩ hb hf hu
  have htv := W1p.frontierTrace_ae_eq_of_continuousOn hp hΩ hb hg hv
  rw [W1p.mem_w1p0Submodule_iff_frontierTrace_eq_zero hp hΩ hb, map_sub, sub_eq_zero]
  refine ⟨fun h => hΩ.eqOn_frontier_of_ae_eq (hf.mono frontier_subset_closure)
      (hg.mono frontier_subset_closure) (htu.symm.trans (h ▸ htv)), fun h => Lp.ext ?_⟩
  have hfg : f =ᵐ[(μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω : Set (WithLp 2 (ℝ × E))))] g :=
    ae_restrict_of_forall_mem isClosed_frontier.measurableSet h
  exact htu.trans (hfg.trans htv.symm)

/-- **Zero boundary values, pointwise.** Let `Ω` be a bounded Lipschitz domain and `1 ≤ p < ∞`.
If `u ∈ W^{1,p}(Ω)` agrees almost everywhere on `Ω` with a function `f` continuous on
`closure Ω`, then `u` lies in `W^{1,p}_0(Ω)` exactly when `f` vanishes at every point of the
frontier. -/
theorem W1p.mem_w1p0Submodule_iff_eqOn_frontier (hp : p ≠ (∞ : ℝ≥0∞))
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) {u : W1p volume Ω p}
    {f : WithLp 2 (ℝ × E) → ℝ} (hf : ContinuousOn f (closure (Ω : Set (WithLp 2 (ℝ × E)))))
    (hu : W1p.value u =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))] f) :
    u ∈ w1p0Submodule volume Ω p ↔ EqOn f 0 (frontier (Ω : Set (WithLp 2 (ℝ × E)))) := by
  simpa using W1p.sub_mem_w1p0Submodule_iff_eqOn_frontier hp hΩ hb (v := 0) (g := 0) hf
    continuous_zero.continuousOn hu (by rw [W1p.value_zero]; exact Lp.coeFn_zero _ _ _)

/-! ### Domains carried onto a Lipschitz domain by a rigid motion -/

section AffineIsometry

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {U : Opens F}

/-- **Zero trace in rigid coordinates.** Let an affine isometry `g` carry the open set `U ⊆ F`
onto a bounded Lipschitz domain `Ω`, so that `Ω = g.symm⁻¹(U)`. For `1 ≤ p < ∞`, a function
`u ∈ W^{1,p}(U)` lies in `W^{1,p}_0(U)` exactly when the trace of `u ∘ g⁻¹` on `frontier Ω`
vanishes. -/
theorem W1p.mem_w1p0Submodule_iff_frontierTrace_compAffineIsometryEquivL_eq_zero
    (hp : p ≠ (∞ : ℝ≥0∞)) (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (g : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (hΩU : (Ω : Set (WithLp 2 (ℝ × E))) = g.symm ⁻¹' U)
    (u : W1p volume U p) :
    u ∈ w1p0Submodule volume U p ↔
      W1p.frontierTrace hp hΩ hb (W1p.compAffineIsometryEquivL g.symm hΩU u) = 0 := by
  rw [← W1p.mem_w1p0Submodule_iff_frontierTrace_eq_zero,
    W1p.compAffineIsometryEquivL_mem_w1p0Submodule_iff]

/-- **Equal boundary values in rigid coordinates.** Let an affine isometry `g` carry the open set
`U ⊆ F` onto a bounded Lipschitz domain `Ω`. For `1 ≤ p < ∞` and `u, v ∈ W^{1,p}(U)`, the
difference `u - v` lies in `W^{1,p}_0(U)` exactly when `u ∘ g⁻¹` and `v ∘ g⁻¹` have the same
trace on `frontier Ω`. -/
theorem W1p.sub_mem_w1p0Submodule_iff_frontierTrace_compAffineIsometryEquivL_eq
    (hp : p ≠ (∞ : ℝ≥0∞)) (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (g : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (hΩU : (Ω : Set (WithLp 2 (ℝ × E))) = g.symm ⁻¹' U)
    (u v : W1p volume U p) :
    u - v ∈ w1p0Submodule volume U p ↔
      W1p.frontierTrace hp hΩ hb (W1p.compAffineIsometryEquivL g.symm hΩU u) =
        W1p.frontierTrace hp hΩ hb (W1p.compAffineIsometryEquivL g.symm hΩU v) := by
  rw [W1p.mem_w1p0Submodule_iff_frontierTrace_compAffineIsometryEquivL_eq_zero hp hΩ hb g hΩU,
    map_sub, map_sub, sub_eq_zero]

/-- **Equal boundary values in rigid coordinates, pointwise.** Let an affine isometry `g` carry the
open set `U ⊆ F` onto a bounded Lipschitz domain `Ω`, and let `1 ≤ p < ∞`. If `u, v ∈ W^{1,p}(U)`
agree almost everywhere on `U` with functions `f₁` and `f₂` continuous on `closure U`, then
`u - v` lies in `W^{1,p}_0(U)` exactly when `f₁ = f₂` at every point of `frontier U`. -/
theorem W1p.sub_mem_w1p0Submodule_iff_eqOn_frontier_of_affineIsometryEquiv
    (hp : p ≠ (∞ : ℝ≥0∞)) (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (g : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (hΩU : (Ω : Set (WithLp 2 (ℝ × E))) = g.symm ⁻¹' U)
    {u v : W1p volume U p} {f₁ f₂ : F → ℝ} (hf₁ : ContinuousOn f₁ (closure (U : Set F)))
    (hf₂ : ContinuousOn f₂ (closure (U : Set F)))
    (hu : W1p.value u =ᵐ[volume.restrict (U : Set F)] f₁)
    (hv : W1p.value v =ᵐ[volume.restrict (U : Set F)] f₂) :
    u - v ∈ w1p0Submodule volume U p ↔ EqOn f₁ f₂ (frontier (U : Set F)) := by
  -- Transport the representatives, their continuity and the frontier to `Ω` through `g.symm`.
  have hmp : MeasurePreserving g.symm (volume.restrict (Ω : Set (WithLp 2 (ℝ × E))))
      (volume.restrict (U : Set F)) := by
    rw [hΩU]
    exact g.symm.measurePreserving.restrict_preimage U.isOpen.measurableSet
  have hae (w : W1p volume U p) (f : F → ℝ) (hw : W1p.value w =ᵐ[volume.restrict (U : Set F)] f) :
      W1p.value (W1p.compAffineIsometryEquivL g.symm hΩU w) =ᵐ[volume.restrict
        (Ω : Set (WithLp 2 (ℝ × E)))] f ∘ g.symm :=
    (W1p.value_compAffineIsometryEquivL_ae g.symm hΩU w).trans
      (hmp.quasiMeasurePreserving.ae_eq_comp hw)
  have hcont (f : F → ℝ) (hf : ContinuousOn f (closure (U : Set F))) :
      ContinuousOn (f ∘ g.symm) (closure (Ω : Set (WithLp 2 (ℝ × E)))) := by
    rw [hΩU, ← g.symm.coe_toHomeomorph, ← Homeomorph.preimage_closure]
    exact hf.comp g.symm.continuous.continuousOn (mapsTo_preimage _ _)
  rw [← W1p.compAffineIsometryEquivL_mem_w1p0Submodule_iff g.symm hΩU, map_sub,
    W1p.sub_mem_w1p0Submodule_iff_eqOn_frontier hp hΩ hb (hcont f₁ hf₁) (hcont f₂ hf₂)
      (hae u f₁ hu) (hae v f₂ hv), hΩU, ← g.symm.coe_toHomeomorph,
    ← Homeomorph.preimage_frontier, eqOn_comp_right_iff,
    image_preimage_eq _ g.symm.toHomeomorph.surjective]

end AffineIsometry

end TauCeti
