/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Lp.CalderonZygmund
public import TauCeti.Analysis.Pseudodifferential.Manifold.ChartQuantization
public import TauCeti.Geometry.Manifold.Measure.SmoothDensity
import TauCeti.Geometry.Manifold.IsManifold.MaximalAtlas
import TauCeti.Geometry.Manifold.PartitionOfUnity.Basic
import TauCeti.Geometry.Manifold.Sobolev.L2
import TauCeti.MeasureTheory.Function.LpSeminorm.Const

/-!
# `Lᵖ` boundedness of pseudodifferential operators of order at most `0` on a manifold

Let `M` be a manifold modelled on `ℝⁿ` and `μ` a measure on `M` that is finite on compact sets
and has a smooth positive density (`TauCeti.HasSmoothPositiveDensity`): the measures for which
formal adjoints and the `L²` realizations of pseudodifferential operators on `M` are taken. This
file shows that on a compact manifold every classical pseudodifferential operator `P` of order
`m ≤ 0` (`TauCeti.classicalPseudodifferentialOperators`) is bounded for the `Lᵖ(μ)` norm, for
every `1 < p < ∞`: there is a constant `C` with

`‖P u‖_{Lᵖ(μ)} ≤ C ‖u‖_{Lᵖ(μ)}`

for every smooth function `u`
(`TauCeti.exists_eLpNorm_le_of_mem_classicalPseudodifferentialOperators`). This is the a priori
estimate on smooth functions; it gives a bounded extension of `P` to `Lᵖ(M, μ)` once smooth
functions are known to be dense there, which is not done here.

The local statement is that a chart quantization `u ↦ (φ · Op(a) (ψ · (u ∘ e⁻¹))) ∘ e`
(`OpenPartialHomeomorph.chartQuantization`) of a classical symbol `a` of order `m ≤ 0` is bounded on
`Lᵖ(μ)` (`OpenPartialHomeomorph.exists_eLpNorm_chartQuantization_le`). The symbol `φ(x) a(x, ξ)`
has compact spatial support, so its estimates are uniform in `x` and `Op(φ a)` is bounded on
`Lᵖ(ℝⁿ)` (`TauCeti.Symbol.IsUniform.exists_eLpNorm_quantizeSchwartzValue_le_of_one_lt`). Reading
functions in the chart is bounded on `Lᵖ` in both directions
(`TauCeti.exists_eLpNorm_cutoffPushforwardSchwartz_le`,
`TauCeti.exists_eLpNorm_mulLeft_ofReal_cutoffPullback_le`), because over a compact subset of the
chart target the measure `μ`, read in the chart `e`, is comparable to Lebesgue measure.

For the global statement, a partition of unity `ρ_x` subordinate to preferred charts splits `P` as
`∑ₓ ρ_x P`. Each `ρ_x P` is split further by a partition of unity `σ_{x,i}` of `M` whose pieces lie
in the sources of charts `E_{x,i}` of the maximal atlas that also contain the support of `ρ_x`
(`IsCompact.exists_smoothPartition_mem_maximalAtlas_eqOn_symm`); such charts join two distant
regions of `M` when needed. In the chart `E_{x,i}` the operator `ρ_x P σ_{x,i}` is the chart
quantization of a chart symbol of `P`
(`OpenPartialHomeomorph.chartQuantization_eq_mulLeft_comp_comp_mulLeft`), so `P` is a finite sum of
operators bounded on `Lᵖ(μ)`. No separate estimate of the smoothing part of `P` between distant
points is needed: it is part of the chart symbols in the charts `E_{x,i}`. In dimension `0` the
charts cannot join distant points, but then `M` is a finite discrete space whose points have
positive measure, and every linear operator is bounded.

## Main results

* `OpenPartialHomeomorph.exists_eLpNorm_chartQuantization_le`: a chart quantization of a classical
  symbol of order at most `0` is bounded on `Lᵖ(μ)`, `1 < p < ∞`.
* `TauCeti.exists_eLpNorm_le_of_mem_classicalPseudodifferentialOperators`: on a compact manifold, a
  classical pseudodifferential operator of order at most `0` is bounded on `Lᵖ(μ)`, `1 < p < ∞`.

## References

* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, §3 and §8.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1.
-/

public section

noncomputable section

open MeasureTheory Set Filter TauCeti
open scoped ENNReal NNReal ContDiff Manifold Distributions SchwartzMap Topology

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {μ : Measure M} {m : ℝ} {p : ℝ≥0∞}

namespace OpenPartialHomeomorph

variable {e : OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)

/-- **Chart quantizations of order at most `0` are bounded on `Lᵖ`.** Let `μ` be a measure on
`M`, finite on compact sets, with a smooth positive density, `e` a chart of the maximal atlas, `φ`
and `ψ` cutoffs with compact supports in the chart target and `a` a classical symbol of order
`m ≤ 0`. For every
`1 < p < ∞` there is a constant `C` with `‖Op_e(a) u‖_{Lᵖ(μ)} ≤ C ‖u‖_{Lᵖ(μ)}` for every smooth
function `u` on `M`, where `Op_e(a) u = (φ · Op(a) (ψ · (u ∘ e⁻¹))) ∘ e` is the chart
quantization. -/
theorem exists_eLpNorm_chartQuantization_le [IsFiniteMeasureOnCompacts μ]
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (a : ClassicalSymbol n ℂ ℂ m) (hm : m ≤ 0)
    (hp : 1 < p) (hp_top : p ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      eLpNorm (e.chartQuantization he φ ψ a u) p μ ≤ C * eLpNorm u p μ := by
  -- The symbol `φ(x) a(x, ξ)` of order `0` has compact spatial support, so `Op(φ a)` is bounded
  -- on `Lᵖ(ℝⁿ)`.
  have hφc : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ ⇑φ) := Complex.ofRealCLM.contDiff.comp φ.contDiff
  set b : Symbol n ℂ ℂ 0 := Symbol.inclusion hm (Symbol.smulLeft hφc a.toSymbol)
  have hb : b.IsUniform := ((Symbol.hasCompactSpatialSupport_smulLeft hφc
    (φ.hasCompactSupport.comp_left (map_zero Complex.ofRealCLM)) a.toSymbol).inclusion hm).isUniform
  have hbq (v : 𝓢(CoordinateSpace n, ℂ)) (y : CoordinateSpace n) :
      quantizeSchwartzValue b.coefficient v y =
        φ y • quantizeSchwartzValue a.toSymbol.coefficient v y := by
    rw [Symbol.coefficient_inclusion, Symbol.quantizeSchwartzValue_smulLeft, Function.comp_apply,
      Complex.ofRealCLM_apply, Complex.coe_smul]
  obtain ⟨C₀, hC₀⟩ := hb.exists_eLpNorm_quantizeSchwartzValue_le_of_one_lt hp hp_top
  -- Reading in the chart is bounded on `Lᵖ` in both directions.
  obtain ⟨C₁, hC₁⟩ := exists_eLpNorm_mulLeft_ofReal_cutoffPullback_le hμ he φ p
  obtain ⟨C₂, hC₂⟩ := exists_eLpNorm_cutoffPushforwardSchwartz_le hμ he ψ p
  -- A cutoff `φ₁` equal to `1` on the support of `φ`.
  obtain ⟨φ₁, hφ₁, -⟩ := TestFunction.exists_eventually_eq_one (n := ⊤)
    φ.hasCompactSupport.isCompact φ.tsupport_subset
  have hφ₁' : ∀ y ∈ tsupport φ, φ₁ y = 1 := fun y hy ↦ hφ₁.self_of_nhdsSet y hy
  refine ⟨C₁ * C₀ * C₂, fun u ↦ ?_⟩
  -- With `v = ψ · (u ∘ e⁻¹)` and `F = Op(a) v`, the chart quantization is `(φ F) ∘ e`, which is
  -- `(φ ∘ e) · H` for `H = (φ₁ F) ∘ e`; and `H` reads through `φ` as `φ F = Op(φ a) v`.
  set v := e.cutoffPushforwardSchwartz he ψ u
  set F : C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; 𝓘(ℝ, ℂ), ℂ⟯ :=
    ContMDiffMap.ofContDiff (quantizeSchwartzValue a.toSymbol.coefficient v)
      (a.toSymbol.contDiff_quantizeSchwartzValue v)
  have hQ : e.chartQuantization he φ ψ a u = LinearMap.mulLeft ℂ
      (ContMDiffMap.ofReal (e.cutoffPullback he φ 1)) (e.complexCutoffPullback he φ₁ F) := by
    rw [mulLeft_ofReal_cutoffPullback_one_complexCutoffPullback_eq_complexCutoffPullback he hφ₁']
    ext x
    by_cases hx : x ∈ e.source
    · rw [e.chartQuantization_apply_of_mem he φ ψ a u (cutoffPushforwardSchwartz_apply he ψ u) hx,
        e.complexCutoffPullback_apply_of_mem he φ _ hx, ContMDiffMap.coe_ofContDiff]
    · rw [e.chartQuantization_apply_of_notMem he φ ψ a u hx,
        e.complexCutoffPullback_apply_of_notMem he φ _ hx]
  have hH : ⇑(e.cutoffPushforwardSchwartz he φ (e.complexCutoffPullback he φ₁ F)) =
      quantizeSchwartzValue b.coefficient v := funext fun y ↦ by
    rw [cutoffPushforwardSchwartz_complexCutoffPullback_apply_of_eq_one he hφ₁',
      ContMDiffMap.coe_ofContDiff, hbq]
  calc eLpNorm (e.chartQuantization he φ ψ a u) p μ
      ≤ C₁ * eLpNorm (quantizeSchwartzValue b.coefficient v) p volume := by
        rw [hQ, ← hH]
        exact hC₁ _
    _ ≤ C₁ * (C₀ * (C₂ * eLpNorm u p μ)) := by
        gcongr
        exact (hC₀ v).trans (by gcongr; exact hC₂ u)
    _ = _ := by push_cast; ring

end OpenPartialHomeomorph

namespace TauCeti

variable {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
  C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}

/-- If `ρ` and `σ` have compact supports in the source of one chart of the maximal atlas, then
`ρ P σ` is the chart quantization of a chart symbol of `P`, hence bounded on `Lᵖ(μ)`. -/
private theorem exists_eLpNorm_mulLeft_comp_comp_mulLeft_le
    [IsFiniteMeasureOnCompacts μ] (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hP : P ∈ classicalPseudodifferentialOperators m) (hm : m ≤ 0) (hp : 1 < p) (hp_top : p ≠ ⊤)
    {E : OpenPartialHomeomorph M (CoordinateSpace n)}
    (hE : E ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {ρ σ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hρc : HasCompactSupport ρ)
    (hρ : tsupport ρ ⊆ E.source) (hσc : HasCompactSupport σ) (hσ : tsupport σ ⊆ E.source) :
    ∃ C : ℝ≥0, ∀ u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      eLpNorm ((LinearMap.mulLeft ℂ (ContMDiffMap.ofReal ρ) ∘ₗ P ∘ₗ
        LinearMap.mulLeft ℂ (ContMDiffMap.ofReal σ)) u) p μ ≤ C * eLpNorm u p μ := by
  obtain ⟨φ, hφ⟩ := E.exists_cutoffPullback_one_eq hE hρc hρ
  obtain ⟨ψ, hψ⟩ := E.exists_cutoffPullback_one_eq hE hσc hσ
  obtain ⟨a, ha⟩ := (mem_classicalPseudodifferentialOperators_iff.1 hP).2 E hE φ ψ
  obtain ⟨φ₁, hφ₁, -⟩ := TestFunction.exists_eventually_eq_one (n := ⊤)
    φ.hasCompactSupport.isCompact φ.tsupport_subset
  obtain ⟨ψ₁, hψ₁, -⟩ := TestFunction.exists_eventually_eq_one (n := ⊤)
    ψ.hasCompactSupport.isCompact ψ.tsupport_subset
  obtain ⟨C, hC⟩ := E.exists_eLpNorm_chartQuantization_le hE hμ φ₁ ψ₁ a hm hp hp_top
  refine ⟨C, fun u ↦ ?_⟩
  rw [← hφ, ← hψ, ← E.complexCutoffPullback_one hE φ, ← E.complexCutoffPullback_one hE ψ,
    ← E.chartQuantization_eq_mulLeft_comp_comp_mulLeft hE ha
    (fun y hy ↦ hφ₁.self_of_nhdsSet y hy) (fun y hy ↦ hψ₁.self_of_nhdsSet y hy)]
  exact hC u

omit [T2Space M] in
/-- **Dimension zero.** A compact manifold modelled on `ℝ⁰` is a finite discrete space, each point
of which has positive measure, and every linear operator on its smooth functions is bounded on
`Lᵖ(μ)`. -/
private theorem exists_eLpNorm_le_of_dim_eq_zero [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
    [CompactSpace M] [IsFiniteMeasureOnCompacts μ] (hn : n = 0)
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ) (hp : 1 ≤ p) (hp_top : p ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      eLpNorm (P u) p μ ≤ C * eLpNorm u p μ := by
  classical
  subst hn
  have : DiscreteTopology M := ChartedSpace.discreteTopology (CoordinateSpace 0) M
  have : Finite M := finite_of_compact_of_discrete
  have : Fintype M := Fintype.ofFinite M
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  set r := 1 / p.toReal
  -- The indicator functions of points, and the expansion of `u` in them.
  let δ (y : M) : C^∞⟮𝓘(ℝ, CoordinateSpace 0), M; 𝓘(ℝ, ℂ), ℂ⟯ :=
    ⟨fun z ↦ if z = y then 1 else 0, contMDiff_of_discreteTopology⟩
  have hδ (y z : M) : δ y z = if z = y then 1 else 0 :=
    congrFun (ContMDiffMap.coeFn_mk _ contMDiff_of_discreteTopology) z
  have hu (u : C^∞⟮𝓘(ℝ, CoordinateSpace 0), M; 𝓘(ℝ, ℂ), ℂ⟯) : u = ∑ y, u y • δ y := by
    ext z
    simp [hδ, ContMDiffMap.complex_smul_apply]
  -- The value at a point is controlled by the `Lᵖ` norm: `‖u y‖ μ{y}^(1/p) ≤ ‖u‖_p`.
  have hμy (y : M) : μ {y} ^ r ≠ 0 :=
    (ENNReal.rpow_pos ((isOpen_discrete {y}).measure_pos μ (singleton_nonempty y))
      (isCompact_singleton.measure_lt_top.ne)).ne'
  have hpt (u : C^∞⟮𝓘(ℝ, CoordinateSpace 0), M; 𝓘(ℝ, ℂ), ℂ⟯) (y : M) :
      ‖u y‖ₑ ≤ (μ {y} ^ r)⁻¹ * eLpNorm u p μ := by
    rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (Or.inl (hμy y))
      (Or.inl (ENNReal.rpow_ne_top_of_nonneg (by positivity)
        isCompact_singleton.measure_lt_top.ne))]
    exact enorm_mul_measure_singleton_rpow_le_eLpNorm hp0 hp_top u y
  have hfin (y : M) : eLpNorm (P (δ y)) p μ ≠ ⊤ := by
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
      (P (δ y)).contMDiff.continuous.continuousOn
    exact (MemLp.of_bound (P (δ y)).contMDiff.continuous.aestronglyMeasurable B
      (Eventually.of_forall fun z ↦ hB z (mem_univ z))).eLpNorm_ne_top
  refine ⟨∑ y, ((μ {y} ^ r)⁻¹ * eLpNorm (P (δ y)) p μ).toNNReal, fun u ↦ ?_⟩
  have hcoe (c : ℂ) (g : C^∞⟮𝓘(ℝ, CoordinateSpace 0), M; 𝓘(ℝ, ℂ), ℂ⟯) : ⇑(c • g) = c • ⇑g :=
    funext fun z ↦ ContMDiffMap.complex_smul_apply c g z
  calc eLpNorm (P u) p μ = eLpNorm (∑ y, u y • ⇑(P (δ y))) p μ := by
        conv_lhs => rw [hu u]
        simp [hcoe]
    _ ≤ ∑ y, ‖u y‖ₑ * eLpNorm (P (δ y)) p μ :=
        (eLpNorm_sum_le hp).trans (Finset.sum_le_sum fun y _ ↦ (eLpNorm_const_smul _ _ _ _).le)
    _ ≤ ∑ y, (μ {y} ^ r)⁻¹ * eLpNorm u p μ * eLpNorm (P (δ y)) p μ :=
        Finset.sum_le_sum fun y _ ↦ by gcongr; exact hpt u y
    _ = _ := by
        push_cast
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [ENNReal.coe_toNNReal (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (hμy y)) (hfin y))]
        ring

/-- **Pseudodifferential operators of order at most `0` are bounded on `Lᵖ`.** Let `M` be a
compact manifold modelled on `ℝⁿ` and `μ` a measure on `M`, finite on compact sets, with a smooth
positive density.
For every classical pseudodifferential operator `P` of order `m ≤ 0` and every `1 < p < ∞` there is
a constant `C` with `‖P u‖_{Lᵖ(μ)} ≤ C ‖u‖_{Lᵖ(μ)}` for every smooth function `u` on `M`. -/
theorem exists_eLpNorm_le_of_mem_classicalPseudodifferentialOperators
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M] [IsFiniteMeasureOnCompacts μ]
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hP : P ∈ classicalPseudodifferentialOperators m) (hm : m ≤ 0) (hp : 1 < p) (hp_top : p ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      eLpNorm (P u) p μ ≤ C * eLpNorm u p μ := by
  classical
  rcases eq_or_ne n 0 with hn | hn
  · exact exists_eLpNorm_le_of_dim_eq_zero hn hμ hp.le hp_top
  have : NeZero n := ⟨hn⟩
  -- A partition of unity `f` subordinate to the preferred charts, with finitely many nonzero
  -- functions `f x`, `x ∈ s`.
  obtain ⟨f, hf⟩ :=
    SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source 𝓘(ℝ, CoordinateSpace n) M
  have hs := f.locallyFinite.finite_nonempty_of_compact
  have hfc (x : M) : IsCompact (tsupport (f x)) :=
    isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _)
  -- For each `x`, a partition of unity `σ x i` of `M` whose pieces lie in charts `E x i` that
  -- also contain the support of `f x`.
  choose ι hι σ E hσ1 hE using fun x : M ↦
    isCompact_univ.exists_smoothPartition_mem_maximalAtlas_eqOn_symm
      (IsManifold.chart_mem_maximalAtlas x)
      ((hfc x).image_of_continuousOn ((chartAt (CoordinateSpace n) x).continuousOn.mono (hf x)))
      (image_subset_iff.2 fun y hy ↦ (chartAt (CoordinateSpace n) x).map_source (hf x hy))
  choose hEm hσc hσE hCt hEq using hE
  have hfE (x : M) (i : ι x) : tsupport (f x) ⊆ (E x i).source := fun z hz ↦ by
    have hz' := hf x hz
    rw [← (chartAt (CoordinateSpace n) x).left_inv hz', ← hEq x i (mem_image_of_mem _ hz)]
    exact (E x i).map_target (hCt x i (mem_image_of_mem _ hz))
  choose C hC using fun x i ↦ exists_eLpNorm_mulLeft_comp_comp_mulLeft_le hμ hP hm hp hp_top
    (hEm x i) (hfc x) (hfE x i) (hσc x i) (hσE x i)
  refine ⟨∑ x ∈ hs.toFinset, ∑ i, C x i, fun u ↦ ?_⟩
  -- `P = ∑ₓ ∑ᵢ (f x) P (σ x i)`.
  have hfs : ∑ x ∈ hs.toFinset, ContMDiffMap.ofReal (f x) = 1 := by
    rw [← map_sum, f.sum_eq_one_of_forall_finsupport_subset fun z x hx ↦
      hs.mem_toFinset.2 ⟨z, (f.mem_finsupport z).1 hx⟩, map_one]
  have hσs (x : M) : ∑ i, ContMDiffMap.ofReal (σ x i) = 1 := by
    ext z
    simp [← Complex.ofReal_sum, hσ1 x z (mem_univ z)]
  have hdec : P u = ∑ x ∈ hs.toFinset, ∑ i, (LinearMap.mulLeft ℂ (ContMDiffMap.ofReal (f x)) ∘ₗ
      P ∘ₗ LinearMap.mulLeft ℂ (ContMDiffMap.ofReal (σ x i))) u := by
    conv_lhs => rw [← one_mul (P u), ← hfs, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, ← Finset.mul_sum, ← map_sum,
      ← Finset.sum_mul, hσs, one_mul]
  rw [hdec, ContMDiffMap.coe_sum]
  refine (eLpNorm_sum_le hp.le).trans ?_
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [ContMDiffMap.coe_sum, Finset.sum_mul]
  exact (eLpNorm_sum_le hp.le).trans (Finset.sum_le_sum fun i _ ↦ hC x i u)

end TauCeti
