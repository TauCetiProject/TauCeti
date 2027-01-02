/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti
-/
module

public import TauCeti.Analysis.Pseudodifferential.Kernel
public import TauCeti.Analysis.Pseudodifferential.Manifold.SmoothKernel
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Pseudodifferential.Manifold.DimensionZero
import TauCeti.Geometry.Manifold.ContMDiff.Chart.Cutoff
import TauCeti.Geometry.Manifold.DifferentialOperator.ChartCompression.Splitting
import TauCeti.Geometry.Manifold.Measure.Chart.Basic

/-!
# Operators of order `-∞` have smooth kernels

Let `M` be a manifold modelled on `ℝⁿ` and `μ` a measure on `M` with a smooth nonvanishing
density in every chart `e` of the maximal atlas: there is a function `ρ`, smooth and nonzero on
the chart target, with `∫ f dμ = ∫_{e.target} ρ(y) f(e⁻¹ y) dy` for continuous compactly supported
functions `f` supported in the chart source; the Riemannian volume of a smooth metric is an
example.

This file shows that an operator `P` of order `-∞` on the complex-valued smooth functions on `M`
(`TauCeti.smoothingPseudodifferentialOperators`) is an integral operator with a smooth kernel, on
any manifold once it is localized by compactly supported cutoffs:

* **In a chart** (`TauCeti.exists_contMDiff_forall_mul_apply_mul_eq_integral`): for cutoffs `φ` and
  `ψ` in the target of a chart `e`, read on `M` through the chart, there is a smooth compactly
  supported function `K` on `M × M` with `φ(x) P (ψ u) (x) = ∫ K(x, y) u(y) dμ(y)` for every
  smooth `u`. The chart compression of `P` by `φ` and `ψ` is the quantization `Op(r)` of a
  smoothing symbol `r`, which is the integral operator with the smooth kernel
  `TauCeti.quantizationKernel r.coefficient`
  (`TauCeti.Symbol.IsSmoothing.contDiff_quantizationKernel`,
  `TauCeti.quantizeSchwartzValue_eq_integral_quantizationKernel`). Read on `M`, and divided by the
  density of `μ` in the chart, this kernel is `K`.
* **Between compactly supported cutoffs**, on a manifold that need not be compact
  (`TauCeti.exists_contMDiff_forall_mul_apply_mul_eq_integral_of_hasCompactSupport`): for
  compactly supported smooth functions `f` and `g` there is a smooth compactly supported function
  `K` on `M × M` with `f(x) P (g u) (x) = ∫ K(x, y) u(y) dμ(y)` for every smooth `u`. Finitely many
  cutoffs `ρₖ` in charts add up to `1` on the support of `f`, and `τₗ` on that of `g`
  (`IsCompact.exists_sum_cutoffPullback_eq_one`), so `f P g = ∑ₖ ∑ₗ f ρₖ P τₗ g`. Each `ρₖ P τₗ`
  is a finite sum `∑ᵢ φᵢ P ψᵢ` with `φᵢ` and `ψᵢ` cutoffs in one chart `eᵢ` of the maximal atlas
  (`TauCeti.exists_forall_mulLeft_comp_comp_mulLeft_eq_sum_mulLeft_comp_comp_mulLeft`). When `ψᵢ`
  is supported far from `φᵢ`, the chart `eᵢ` has two components with disjoint images in `ℝⁿ`: the
  class of operators of order `-∞` is defined by chart compressions in every chart of the maximal
  atlas, and these are the charts that see how `P` connects two distant points. Each piece
  `φᵢ P ψᵢ` has a smooth kernel `kᵢ` by the chart statement, and `K(x, y) = f(x) g(y) ∑ᵢ kᵢ(x, y)`.
  This uses charts containing two distant points, so it needs `n ≠ 0`. In dimension `0` the manifold
  is discrete, `P` is a matrix `(a(x, y))` with finite rows
  (`TauCeti.IsProperlySupported.exists_forall_apply_eq_sum_of_discreteTopology`), and
  `K(x, y) = f(x) a(x, y) g(y) / μ{y}`.
* **On a compact manifold**
  (`TauCeti.exists_contMDiff_forall_apply_eq_integral_of_mem_smoothingPseudodifferentialOperators`),
  the cutoffs can be `1`: there is a smooth function `K` on `M × M` with
  `P u (x) = ∫ K(x, y) u(y) dμ(y)` for every smooth `u`.

Conversely, integral operators with smooth compactly supported kernels have order `-∞`
(`TauCeti.mem_smoothingPseudodifferentialOperators_of_forall_apply_eq_integral`), and order `-∞`
is a local property of properly supported operators: it holds as soon as `f P g` has order `-∞` for
all compactly supported smooth `f` and `g`
(`TauCeti.mem_smoothingPseudodifferentialOperators_of_forall_hasCompactSupport`). So, for a measure
that is also finite on compact sets, the operators of order `-∞` are exactly the properly supported
operators `P` such that every `f P g` is an integral operator with a smooth compactly supported
kernel (`TauCeti.mem_smoothingPseudodifferentialOperators_iff_forall_exists_apply_eq_integral`), as
in Hörmander (III, §18.1). Operators of order `-∞` are the remainders of the pseudodifferential
calculus, for instance of the elliptic parametrices.

## Main results

* `TauCeti.exists_contMDiff_forall_mul_apply_mul_eq_integral`: an operator of order `-∞`,
  localized by two cutoffs in one chart, is an integral operator with a smooth compactly supported
  kernel.
* `TauCeti.exists_contMDiff_forall_mul_apply_mul_eq_integral_of_hasCompactSupport`: an operator
  of order `-∞`, localized by two compactly supported smooth functions, is an integral operator
  with a smooth compactly supported kernel.
* `TauCeti.exists_contMDiff_forall_apply_eq_integral_of_mem_smoothingPseudodifferentialOperators`:
  on a compact manifold, an operator of order `-∞` is an integral operator with a smooth kernel.
* `TauCeti.mem_smoothingPseudodifferentialOperators_iff_forall_exists_apply_eq_integral`: the
  operators of order `-∞` are the properly supported operators whose localizations have smooth
  compactly supported kernels.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1, Definition
  18.1.20 and the remark following it (operators of order `-∞` are those with smooth kernels).
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, §8.
-/

public section

open MeasureTheory Set Filter
open scoped ContDiff Manifold Distributions SchwartzMap Topology

namespace TauCeti

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [MeasurableSpace M] {μ : Measure M}
  {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}

/-! ### In a chart -/

section Chart

variable {e : OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [MeasurableSpace M] in
/-- **The chart compression as an integral.** Let `Op(r)`, for a smoothing symbol `r`, be the
compression of `P` by cutoffs `φ` and `ψ` in the chart `e`, and let `φ₁ = 1` on the support of `φ`
and `ψ₁ = 1` on the support of `ψ`. At a point `x` of the chart source,
`φ(x) P (ψ u) (x) = ∫ φ₁(e x) ψ₁(w) k(e x, w) u(e⁻¹ w) dw` for the kernel `k` of `r`. -/
private theorem mul_apply_mul_eq_integral_quantizationKernel {φ ψ φ₁ ψ₁ :
    𝓓(⟨e.target, e.open_target⟩, ℝ)} {r : Symbol n ℂ ℂ 0} (hr : r.IsSmoothing)
    (hop : ∀ (u : 𝓢(CoordinateSpace n, ℂ)) (z : CoordinateSpace n),
      quantizeSchwartzValue r.coefficient u z =
        e.complexChartCompression he φ ψ P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) z)
    (hφ₁ : EqOn φ₁ 1 (tsupport φ)) (hψ₁ : EqOn ψ₁ 1 (tsupport ψ))
    (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) {x : M} (hx : x ∈ e.source) :
    e.complexCutoffPullback he φ 1 x * P (e.complexCutoffPullback he ψ 1 * u) x =
      ∫ w, ((φ₁ (e x) * ψ₁ w : ℝ) : ℂ) * quantizationKernel r.coefficient (e x) w 1 *
        u (e.symm w) := by
  -- The Schwartz function `U = ψ₁ · (u ∘ e⁻¹)` satisfies `(ψ U) ∘ e = (ψ ∘ e) · u`.
  set U := e.cutoffPushforwardSchwartz he ψ₁ u
  have hU (w : CoordinateSpace n) : U w = ψ₁ w • u (e.symm w) :=
    e.cutoffPushforwardSchwartz_apply he ψ₁ u w
  -- So `φ(x) P (ψ u) (x) = Op(r) U (e x)`, which is `φ(e x)` times a number, and `φ₁ = 1` where
  -- `φ ≠ 0`. The kernel representation of `Op(r) U` gives the integral.
  have h := hop U (e x)
  rw [e.complexChartCompression_apply he,
    e.complexCutoffPullback_cutoffPushforwardSchwartz he hψ₁ u, e.left_inv hx,
    quantizeSchwartzValue_eq_integral_quantizationKernel (hr.integrable_coefficient (e x))] at h
  have hφx : e.complexCutoffPullback he φ 1 x * P (e.complexCutoffPullback he ψ 1 * u) x =
      (φ₁ (e x) : ℂ) * (φ (e x) • P (e.complexCutoffPullback he ψ 1 * u) x) := by
    rw [e.complexCutoffPullback_apply_of_mem he _ _ hx, ContMDiffMap.coe_one, Pi.one_apply]
    by_cases hφx : φ (e x) = 0
    · simp [hφx]
    · simp [hφ₁ (subset_tsupport _ hφx), Complex.real_smul]
  rw [hφx, ← h, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun w ↦ ?_)
  dsimp only
  rw [show quantizationKernel r.coefficient (e x) w (U w) =
      U w * quantizationKernel r.coefficient (e x) w 1 by
    simpa using (quantizationKernel r.coefficient (e x) w).map_smul (U w) 1, hU, Complex.real_smul]
  push_cast
  ring

/-- **An operator of order `-∞` has a smooth kernel in a chart.** Let `μ` have a density `ρ` in a
chart `e` of the maximal atlas, smooth and nonzero on the chart target:
`∫ f dμ = ∫_{e.target} ρ(y) f(e⁻¹ y) dy` for continuous compactly supported functions `f`
supported in the chart source. If `P` has order `-∞` and `φ`, `ψ` are cutoffs in the chart
target, read on `M` through the chart, there is a smooth compactly supported function `K` on
`M × M` with `φ(x) P (ψ u) (x) = ∫ K(x, y) u(y) dμ(y)` for every smooth `u`. -/
theorem exists_contMDiff_forall_mul_apply_mul_eq_integral
    (hP : P ∈ smoothingPseudodifferentialOperators) {ρ : CoordinateSpace n → ℝ}
    (hρ : ContDiffOn ℝ ∞ ρ e.target) (hρ0 : ∀ y ∈ e.target, ρ y ≠ 0)
    (hint : ∀ f : M → ℂ, Continuous f → HasCompactSupport f → tsupport f ⊆ e.source →
      ∫ x, f x ∂μ = ∫ y in e.target, (ρ y : ℂ) * f (e.symm y))
    (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) :
    ∃ K : M × M → ℂ,
      ContMDiff (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, ℂ) ∞ K ∧
        HasCompactSupport K ∧ ∀ (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (x : M),
          e.complexCutoffPullback he φ 1 x * P (e.complexCutoffPullback he ψ 1 * u) x =
            ∫ y, K (x, y) * u y ∂μ := by
  -- The compression of `P` by `φ` and `ψ` is `Op(r)` for a smoothing symbol `r`, with smooth
  -- kernel `k`. Take cutoffs `φ₁ = 1` near the support of `φ` and `ψ₁ = 1` near that of `ψ`.
  obtain ⟨r, hr, hop⟩ := ((mem_smoothingPseudodifferentialOperators_iff_isSmoothing 0).1 hP).2
    e he φ ψ
  set k := quantizationKernel r.coefficient
  obtain ⟨φ₁, hφ₁, -⟩ := TestFunction.exists_eventually_eq_one (n := ⊤)
    φ.hasCompactSupport.isCompact φ.tsupport_subset
  obtain ⟨ψ₁, hψ₁, -⟩ := TestFunction.exists_eventually_eq_one (n := ⊤)
    ψ.hasCompactSupport.isCompact ψ.tsupport_subset
  -- The kernel in the chart is `F(z, w) = φ₁(z) θ(w) k(z, w)`, with `θ = ψ₁ / ρ`. It vanishes
  -- off the compact set `supp φ₁ × supp θ` inside the product of the chart targets.
  set θ : CoordinateSpace n → ℝ := fun w ↦ ψ₁ w • (ρ w)⁻¹
  have hθt : tsupport θ ⊆ e.target :=
    (tsupport_smul_subset_left (f := ⇑ψ₁) _).trans ψ₁.tsupport_subset
  have hθc : HasCompactSupport θ := ψ₁.hasCompactSupport.smul_right
  set F : CoordinateSpace n × CoordinateSpace n → ℂ := fun p ↦
    ((φ₁ p.1 * θ p.2 : ℝ) : ℂ) * k p.1 p.2 1
  have hF : ContDiff ℝ ∞ F := (Complex.ofRealCLM.contDiff.comp ((φ₁.contDiff.comp contDiff_fst).mul
    ((ContDiffOn.contDiff_smul_of_tsupport_subset (hρ.inv hρ0) e.open_target
      ψ₁.contDiff.contDiffOn ψ₁.tsupport_subset).comp contDiff_snd))).mul
    (((ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).restrictScalars ℝ).contDiff.comp
      hr.contDiff_quantizationKernel)
  have hFt : tsupport F ⊆ tsupport φ₁ ×ˢ tsupport θ :=
    closure_minimal (fun p hp ↦ ⟨subset_tsupport _ fun h ↦ hp (by simp [F, h]),
      subset_tsupport _ fun h ↦ hp (by simp [F, h])⟩)
      ((isClosed_tsupport _).prod (isClosed_tsupport _))
  have hFc : HasCompactSupport F :=
    (φ₁.hasCompactSupport.isCompact.prod hθc.isCompact).of_isClosed_subset (isClosed_tsupport _) hFt
  -- Read on `M × M` through the chart in both variables, `F` is the kernel `K`.
  obtain ⟨K, hKs, hKc, hKF, hK0⟩ := e.exists_contMDiff_eq_comp_prodMap he he hF hFc
    (by simpa using hFt.trans (prod_mono φ₁.tsupport_subset hθt))
  refine ⟨K, hKs, hKc, fun u x ↦ ?_⟩
  by_cases hx : x ∉ e.source
  · -- Off the chart source both sides vanish.
    simp [e.complexCutoffPullback_apply_of_notMem he _ _ hx, fun y ↦ hK0 (x, y) fun h ↦ hx h.1]
  -- On it, both sides are integrals over the chart target, and `θ ρ = ψ₁` there.
  push Not at hx
  rw [mul_apply_mul_eq_integral_quantizationKernel he hr hop
      (fun y hy ↦ hφ₁.self_of_nhdsSet y hy) (fun y hy ↦ hψ₁.self_of_nhdsSet y hy) u hx,
    integral_mul_eq_setIntegral_target hint hKs.continuous (by simpa using hKF) hK0 hθc.isCompact
      hθt (fun z w hw ↦ by simp [F, image_eq_zero_of_notMem_tsupport hw]) u.contMDiff.continuous hx,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := e.target) fun w hw ↦ by
      simp [image_eq_zero_of_notMem_tsupport fun h ↦ hw (ψ₁.tsupport_subset h)]]
  refine setIntegral_congr_fun e.open_target.measurableSet fun w hw ↦ ?_
  have hρw : (ρ w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hρ0 w hw)
  simp only [F, θ, k, smul_eq_mul]
  push_cast
  field_simp

end Chart

/-! ### Smooth kernels between compactly supported cutoffs -/

section CompactSupport

variable [OpensMeasurableSpace M] [IsFiniteMeasureOnCompacts μ]
  (hμ : ∀ e : OpenPartialHomeomorph M (CoordinateSpace n),
    e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M →
      ∃ ρ : CoordinateSpace n → ℝ, ContDiffOn ℝ ∞ ρ e.target ∧ (∀ y ∈ e.target, ρ y ≠ 0) ∧
        ∀ f : M → ℂ, Continuous f → HasCompactSupport f → tsupport f ⊆ e.source →
          ∫ x, f x ∂μ = ∫ y in e.target, (ρ y : ℂ) * f (e.symm y))
include hμ

/-- An operator of order `-∞` localized by cutoffs `ρ` and `τ` in two charts `e` and `e'`, read on
`M`, has a smooth kernel: `ρ P τ` is a finite sum `∑ᵢ φᵢ P ψᵢ` with `φᵢ` and `ψᵢ` cutoffs in one
chart `eᵢ` of the maximal atlas, and each piece has a smooth compactly supported kernel `kᵢ` by
`TauCeti.exists_contMDiff_forall_mul_apply_mul_eq_integral`; the kernel of `ρ P τ` is `∑ᵢ kᵢ`. -/
private theorem exists_contMDiff_forall_cutoffPullback_mul_apply_mul_eq_integral [NeZero n]
    (hP : P ∈ smoothingPseudodifferentialOperators)
    {e e' : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (ρ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (τ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)) :
    ∃ K : M × M → ℂ,
      ContMDiff (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, ℂ) ∞ K ∧
        ∀ (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (x : M),
          e.complexCutoffPullback he ρ 1 x * P (e'.complexCutoffPullback he' τ 1 * u) x =
            ∫ y, K (x, y) * u y ∂μ := by
  obtain ⟨ι, _, e'', he'', φ, ψ, hsplit⟩ :=
    exists_forall_mulLeft_comp_comp_mulLeft_eq_sum_mulLeft_comp_comp_mulLeft he ρ he' τ
  choose ϱ hϱ hϱ0 hint using fun i ↦ hμ (e'' i) (he'' i)
  choose k hk hkc hku using fun i ↦ exists_contMDiff_forall_mul_apply_mul_eq_integral (he'' i) hP
    (hϱ i) (hϱ0 i) (hint i) (φ i) (ψ i)
  refine ⟨fun p ↦ ∑ i, k i p, contMDiff_finsetSum fun i _ ↦ hk i, fun u x ↦ ?_⟩
  have hk1 (i : ι) : Integrable (fun y ↦ k i (x, y) * u y) μ :=
    (((hk i).continuous.comp (continuous_const.prodMk continuous_id)).mul
      u.contMDiff.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.intro ((hkc i).isCompact.image continuous_snd) fun y hy ↦
          image_eq_zero_of_notMem_tsupport fun h ↦ hy ⟨_, h, rfl⟩).mul_right
  have h := congrArg (fun T ↦ T u x) (hsplit P)
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.sum_apply,
    ContMDiffMap.coe_sum, Finset.sum_apply, ContMDiffMap.coe_mul, Pi.mul_apply, hku] at h
  rw [h, ← integral_finsetSum _ fun i _ ↦ hk1 i]
  simp [Finset.sum_mul]

omit [T2Space M] [OpensMeasurableSpace M] [IsFiniteMeasureOnCompacts μ] in
/-- On a manifold modelled on `ℝ⁰`, a measure with nonvanishing chart densities charges every point:
the mass of `w` is the density at the only point of a chart at `w`. -/
private theorem measureReal_singleton_ne_zero_of_dim_eq_zero [MeasurableSingletonClass M]
    (hn : n = 0) (w : M) : μ.real {w} ≠ 0 := by
  subst hn
  have : DiscreteTopology M := ChartedSpace.discreteTopology (CoordinateSpace 0) M
  let e := chartAt (CoordinateSpace 0) w
  obtain ⟨ρ, -, hρ0, hρ⟩ := hμ e (IsManifold.chart_mem_maximalAtlas w)
  -- The chart maps `w` to the only point `0` of `ℝ⁰`, so its target is everything.
  have hew : e w = 0 := Subsingleton.elim _ _
  have h0 : 0 ∈ e.target := by
    rw [← hew]
    exact mem_chart_target _ w
  have htarget : e.target = univ := Subsingleton.eq_univ_of_nonempty ⟨0, h0⟩
  have hw : e.symm 0 = w := by
    rw [← hew]
    exact e.left_inv (mem_chart_source _ w)
  have h := hρ (({w} : Set M).indicator fun _ ↦ 1) continuous_of_discreteTopology
    (.intro isCompact_singleton fun z hz ↦ indicator_of_notMem hz _) (by
      rw [tsupport, closure_discrete]
      exact support_indicator_subset.trans (singleton_subset_iff.2 (mem_chart_source _ w)))
  -- The left side of `h` is the mass of `w`, and the right side is the density at `0`.
  have hleft : ∫ z, ({w} : Set M).indicator (fun _ ↦ (1 : ℂ)) z ∂μ = μ.real {w} := by
    rw [integral_indicator_const _ (measurableSet_singleton w), Complex.real_smul, mul_one]
  have hright : ∫ y in e.target, (ρ y : ℂ) * ({w} : Set M).indicator (fun _ ↦ 1) (e.symm y) =
      ρ 0 := by
    rw [htarget, Measure.restrict_univ, volume_euclideanSpace_eq_dirac, integral_dirac, hw,
      indicator_of_mem (mem_singleton w), mul_one]
  have hμw : μ.real {w} = ρ 0 := Complex.ofReal_inj.1 (hleft.symm.trans (h.trans hright))
  rw [hμw]
  exact hρ0 0 h0

/-- **Smooth kernels in dimension `0`.** On a manifold modelled on `ℝ⁰`, a properly supported
operator `P` is a matrix `(a x y)` with finite rows, and `f P g` is the integral operator with
kernel `f(x) a(x, y) g(y) / μ{y}`. Every function on the discrete space `M × M` is smooth. -/
private theorem exists_contMDiff_forall_mul_apply_mul_eq_integral_of_dim_eq_zero (hn : n = 0)
    (hP : IsProperlySupported P) {f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hf : HasCompactSupport f) (hg : HasCompactSupport g) :
    ∃ K : M × M → ℂ,
      ContMDiff (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, ℂ) ∞ K ∧
        HasCompactSupport K ∧ ∀ (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (x : M),
          f x * P (g * u) x = ∫ y, K (x, y) * u y ∂μ := by
  classical
  have : DiscreteTopology M := by
    subst hn
    exact ChartedSpace.discreteTopology (CoordinateSpace 0) M
  choose s a ha using hP.exists_forall_apply_eq_sum_of_discreteTopology
  refine ⟨fun p ↦ f p.1 * (if p.2 ∈ s p.1 then a p.1 p.2 else 0) * g p.2 / μ.real {p.2},
    contMDiff_of_discreteTopology, .intro (hf.isCompact.prod hg.isCompact) fun p hp ↦ ?_,
    fun u x ↦ ?_⟩
  · rw [mem_prod, not_and_or] at hp
    rcases hp with hp | hp <;> simp [image_eq_zero_of_notMem_tsupport hp]
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := s x) fun y hy ↦ by
      simp [Finset.mem_coe.not.1 hy], setIntegral_finset _
        (continuous_of_discreteTopology.continuousOn.integrableOn_compact
          (s x).finite_toSet.isCompact), ha, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have h0 := Complex.ofReal_ne_zero.2 (measureReal_singleton_ne_zero_of_dim_eq_zero hμ hn y)
    simp only [ContMDiffMap.coe_mul, Pi.mul_apply, ite_eq_left hy, Complex.real_smul]
    field_simp

/-- **An operator of order `-∞` between compactly supported cutoffs has a smooth kernel.** Let `M`
be a manifold modelled on `ℝⁿ`, not necessarily compact, and `μ` a measure on `M`, finite
on compact sets, with a smooth nonvanishing density in every chart `e` of the maximal atlas: there
is `ρ`, smooth and nonzero on the chart target, with `∫ f dμ = ∫_{e.target} ρ(y) f(e⁻¹ y) dy` for
continuous compactly supported functions `f` supported in the chart source. If `P` has order `-∞`
and `f`, `g` are compactly supported smooth functions, there is a smooth compactly supported
function `K` on `M × M` with `f(x) P (g u) (x) = ∫ K(x, y) u(y) dμ(y)` for every smooth `u` and
every `x`. -/
theorem exists_contMDiff_forall_mul_apply_mul_eq_integral_of_hasCompactSupport
    (hP : P ∈ smoothingPseudodifferentialOperators)
    {f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} (hf : HasCompactSupport f)
    (hg : HasCompactSupport g) :
    ∃ K : M × M → ℂ,
      ContMDiff (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, ℂ) ∞ K ∧
        HasCompactSupport K ∧ ∀ (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (x : M),
          f x * P (g * u) x = ∫ y, K (x, y) * u y ∂μ := by
  rcases eq_or_ne n 0 with hn | hn
  · exact exists_contMDiff_forall_mul_apply_mul_eq_integral_of_dim_eq_zero hμ hn
      ((mem_smoothingPseudodifferentialOperators_iff_isSmoothing 0).1 hP).1 hf hg
  have : NeZero n := ⟨hn⟩
  -- Cutoffs `ρₖ` in charts adding up to `1` on the support of `f`, and `τₗ` on that of `g`; each
  -- `ρₖ P τₗ` has a smooth kernel `kₖₗ`.
  obtain ⟨N, c, ρ, hρ⟩ := hf.isCompact.exists_sum_cutoffPullback_eq_one (E := CoordinateSpace n)
  obtain ⟨N', c', τ, hτ⟩ := hg.isCompact.exists_sum_cutoffPullback_eq_one (E := CoordinateSpace n)
  choose k hk hku using fun (i : Fin N) (j : Fin N') ↦
    exists_contMDiff_forall_cutoffPullback_mul_apply_mul_eq_integral hμ hP
      (IsManifold.chart_mem_maximalAtlas (c i)) (IsManifold.chart_mem_maximalAtlas (c' j))
      (ρ i) (τ j)
  -- The kernel is `K(x, y) = f(x) g(y) ∑ₖₗ kₖₗ(x, y)`, supported in `supp f × supp g`.
  refine ⟨fun p ↦ f p.1 * g p.2 * ∑ i, ∑ j, k i j p,
    ((f.contMDiff.comp contMDiff_fst).mul (g.contMDiff.comp contMDiff_snd)).mul
      (contMDiff_finsetSum fun i _ ↦ contMDiff_finsetSum fun j _ ↦ hk i j),
    (hf.isCompact.prod hg.isCompact).of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal (fun p hp ↦ ⟨subset_tsupport _ fun h ↦ hp (by simp [h]),
        subset_tsupport _ fun h ↦ hp (by simp [h])⟩)
        ((isClosed_tsupport _).prod (isClosed_tsupport _))), fun u x ↦ ?_⟩
  by_cases hx : x ∉ tsupport f
  · simp [image_eq_zero_of_notMem_tsupport hx]
  push Not at hx
  -- `g u = ∑ₗ τₗ g u`, and `∑ₖ ρₖ = 1` at `x`, so `P (g u) (x) = ∑ₖ ∑ₗ ρₖ(x) P (τₗ g u) (x)`.
  have hgu : ∑ l, (chartAt (CoordinateSpace n) (c' l)).complexCutoffPullback
      (IsManifold.chart_mem_maximalAtlas (c' l)) (τ l) 1 * (g * u) = g * u := by
    rw [← Finset.sum_mul]
    ext y
    by_cases hy : y ∈ tsupport g
    · simp [OpenPartialHomeomorph.complexCutoffPullback_one_apply, ← Complex.ofReal_sum, hτ y hy]
    · simp [image_eq_zero_of_notMem_tsupport hy]
  have hρx : ∑ k, (chartAt (CoordinateSpace n) (c k)).complexCutoffPullback
      (IsManifold.chart_mem_maximalAtlas (c k)) (ρ k) 1 x = 1 := by
    simp [OpenPartialHomeomorph.complexCutoffPullback_one_apply, ← Complex.ofReal_sum, hρ x hx]
  have hPx : P (g * u) x = ∑ i, ∑ j, ∫ y, k i j (x, y) * (g * u) y ∂μ := by
    conv_lhs => rw [← one_mul (P (g * u) x), ← hρx, ← hgu]
    simp only [Finset.sum_mul, map_sum, ContMDiffMap.coe_sum, Finset.sum_apply, Finset.mul_sum,
      hku]
    exact Finset.sum_comm
  have hint (i : Fin N) (j : Fin N') : Integrable (fun y ↦ k i j (x, y) * (g * u) y) μ :=
    (((hk i j).continuous.comp (continuous_const.prodMk continuous_id)).mul
      (g * u).contMDiff.continuous).integrable_of_hasCompactSupport
        (by rw [ContMDiffMap.coe_mul]; exact hg.mul_right.mul_left)
  simp only [hPx, ← integral_finsetSum _ fun j _ ↦ hint _ j]
  rw [← integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j,
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp only [ContMDiffMap.coe_mul, Pi.mul_apply, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

end CompactSupport

/-! ### On a compact manifold -/

/-- **On a compact manifold, an operator of order `-∞` is an integral operator with a smooth
kernel.** Let `M` be a compact manifold modelled on `ℝⁿ`, and `μ` a measure on `M`, finite
on compact sets, with a smooth nonvanishing density in every chart `e` of the maximal atlas: there
is `ρ`, smooth and nonzero on the chart target, with `∫ f dμ = ∫_{e.target} ρ(y) f(e⁻¹ y) dy` for
continuous compactly supported functions `f` supported in the chart source. Then for every operator
`P` of order `-∞` there is a smooth function `K` on `M × M` with
`P u (x) = ∫ K(x, y) u(y) dμ(y)` for every smooth `u` and every `x`. -/
theorem exists_contMDiff_forall_apply_eq_integral_of_mem_smoothingPseudodifferentialOperators
    [CompactSpace M] [OpensMeasurableSpace M] [IsFiniteMeasureOnCompacts μ]
    (hμ : ∀ e : OpenPartialHomeomorph M (CoordinateSpace n),
      e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M →
        ∃ ρ : CoordinateSpace n → ℝ, ContDiffOn ℝ ∞ ρ e.target ∧ (∀ y ∈ e.target, ρ y ≠ 0) ∧
          ∀ f : M → ℂ, Continuous f → HasCompactSupport f → tsupport f ⊆ e.source →
            ∫ x, f x ∂μ = ∫ y in e.target, (ρ y : ℂ) * f (e.symm y))
    (hP : P ∈ smoothingPseudodifferentialOperators) :
    ∃ K : M × M → ℂ,
      ContMDiff (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, ℂ) ∞ K ∧
        ∀ (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (x : M),
          P u x = ∫ y, K (x, y) * u y ∂μ := by
  -- On a compact manifold the cutoffs can be `1`.
  obtain ⟨K, hK, -, hKu⟩ := exists_contMDiff_forall_mul_apply_mul_eq_integral_of_hasCompactSupport
    hμ hP (f := 1) (g := 1) (.of_compactSpace _) (.of_compactSpace _)
  exact ⟨K, hK, fun u x ↦ by simpa using hKu u x⟩

/-! ### Operators of order `-∞` are the operators with smooth kernels -/

/-- **The operators of order `-∞` are the properly supported operators with smooth kernels.** Let
`M` be a manifold modelled on `ℝⁿ`, not necessarily compact, and `μ` a measure on `M`,
finite on compact sets, with a smooth nonvanishing density in every chart of the maximal atlas. An
operator `P` has order `-∞` exactly when it is properly supported and, for all compactly supported
smooth functions `f` and `g`, the operator `u ↦ f · P (g u)` is the integral operator
`u ↦ ∫ K(·, y) u(y) dμ(y)` of a smooth compactly supported kernel `K` on `M × M`. -/
theorem mem_smoothingPseudodifferentialOperators_iff_forall_exists_apply_eq_integral
    [OpensMeasurableSpace M] [IsFiniteMeasureOnCompacts μ]
    (hμ : ∀ e : OpenPartialHomeomorph M (CoordinateSpace n),
      e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M →
        ∃ ρ : CoordinateSpace n → ℝ, ContDiffOn ℝ ∞ ρ e.target ∧ (∀ y ∈ e.target, ρ y ≠ 0) ∧
          ∀ f : M → ℂ, Continuous f → HasCompactSupport f → tsupport f ⊆ e.source →
            ∫ x, f x ∂μ = ∫ y in e.target, (ρ y : ℂ) * f (e.symm y)) :
    P ∈ smoothingPseudodifferentialOperators ↔ IsProperlySupported P ∧
      ∀ f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯, HasCompactSupport f →
        HasCompactSupport g → ∃ K : M × M → ℂ,
          ContMDiff (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, ℂ) ∞ K ∧
            HasCompactSupport K ∧ ∀ u x, f x * P (g * u) x = ∫ y, K (x, y) * u y ∂μ := by
  refine ⟨fun hP ↦ ⟨((mem_smoothingPseudodifferentialOperators_iff_isSmoothing 0).1 hP).1,
      fun f g hf hg ↦
        exists_contMDiff_forall_mul_apply_mul_eq_integral_of_hasCompactSupport hμ hP hf hg⟩,
    fun ⟨hP, h⟩ ↦ mem_smoothingPseudodifferentialOperators_of_forall_hasCompactSupport hP
      fun f g hf hg ↦ ?_⟩
  -- Each `f P g` is an integral operator with a smooth compactly supported kernel.
  obtain ⟨K, hK, hKc, hKu⟩ := h f g hf hg
  exact mem_smoothingPseudodifferentialOperators_of_forall_apply_eq_integral
    (fun e he ↦ (hμ e he).imp fun _ h ↦ ⟨h.1, h.2.2⟩) hK hKc fun u x ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
        LinearMap.mulLeft_apply, ContMDiffMap.coe_mul, Pi.mul_apply, hKu]

end TauCeti
