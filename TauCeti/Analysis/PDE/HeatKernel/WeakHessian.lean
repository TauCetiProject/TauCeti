/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Complexification
public import TauCeti.Analysis.InnerProductSpace.Laplacian.WeakLaplacianLp
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import TauCeti.MeasureTheory.Function.Lp.LinearIsometry
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.LocallyConvex.WeakSpace.Norm
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.PDE.HeatKernel.Generator
import TauCeti.Analysis.PDE.HeatKernel.SobolevDomain
import TauCeti.Analysis.Semigroups.Generator.Closed
import TauCeti.Analysis.Sobolev.WeakDeriv.TemperedDistribution
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.OperatorField.Comp
import TauCeti.MeasureTheory.Measure.Restrict
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic

/-!
# The weak Hessian of a field whose Laplacian lies in `L²`

Let `E` and `F` be finite-dimensional real inner product spaces, with Lebesgue measure on `E`. A
field `u` of `H¹(E; F)` whose Laplacian in the sense of distributions lies in `L²` lies in `H²`:
its weak derivative `U` has a weak derivative `V ∈ L²`, and `Δu = ∑ᵢ V (bᵢ) (bᵢ)` in every
orthonormal basis `(bᵢ)` of `E`
(`TauCeti.HasWeakFDerivOn.exists_hasWeakFDerivOn_of_mem_graph_weakLaplacianLp`). Componentwise
this is the identification of the domain of the heat generator with `W^{2,2}(E)`
(`TauCeti.mem_domain_heatSemigroup_iff_exists_wkp`), which rests on the Calderón–Zygmund estimates.
With `TauCeti.HasWeakFDerivOn.eLpNorm_le_eLpNorm_sum_apply_apply` the whole Hessian is then
controlled in `L²` by the Laplacian. On the Fourier side, the tempered Laplacian of the
complexification of such a field is the complexification of its `L²` Laplacian
(`TauCeti.HasWeakFDerivOn.laplacian_compLpₗᵢ_complexificationOfRealₗᵢ_eq`).

For a function of time with values in `Lᵖ`, `1 ≤ p < ∞`, the Laplacian at each time is the limit
of the difference quotients `n (e^{Δ/n} u - u)` of the heat semigroup
(`TauCeti.generator_heatSemigroup_eq_weakLaplacianLp`). So a time-dependent Laplacian of a
measurable path is measurable
(`TauCeti.aestronglyMeasurable_of_ae_mem_graph_weakLaplacianLp`), which is what puts the
Laplacian of a strong solution of an evolution equation in a Bochner space.

The graph of the Laplacian on `L²` is closed and convex, hence weakly closed. So if `wₙ → W` in
`L²` and the Laplacians `Δwₙ` stay bounded along a subsequence, then `W` has a Laplacian in `L²`,
with `‖ΔW‖₂² ≤ liminf ‖Δwₙ‖₂²`
(`TauCeti.exists_mem_graph_weakLaplacianLp_ofReal_norm_sq_le_liminf`). This is how `H²` bounds
pass to strong limits in compactness arguments.

## Main statements

* `TauCeti.HasWeakFDerivOn.exists_hasWeakFDerivOn_of_mem_graph_weakLaplacianLp`: a field of `H¹`
  whose Laplacian lies in `L²` has a weak Hessian in `L²` whose trace is the Laplacian.
* `TauCeti.HasWeakFDerivOn.laplacian_compLpₗᵢ_complexificationOfRealₗᵢ_eq`: for such a field the
  Laplacian of the complexification, as a tempered distribution, is the complexification of the
  `L²` Laplacian.
* `TauCeti.aestronglyMeasurable_of_ae_mem_graph_weakLaplacianLp`: the Laplacian of a measurable
  path in `Lᵖ` is measurable.
* `TauCeti.exists_mem_graph_weakLaplacianLp_norm_le_of_tendsto`,
  `TauCeti.exists_mem_graph_weakLaplacianLp_ofReal_norm_sq_le_liminf`: bounds on the Laplacian
  pass to strong limits in `L²`.

## References

* L. C. Evans, *Partial Differential Equations*, §6.3.1.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Module TopologicalSpace Filter Topology
open scoped ENNReal InnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **A real function whose Laplacian lies in `L²` is in `H²`.** If `f ∈ L²(E)` has the Laplacian
`g ∈ L²(E)` in the sense of distributions, then `f` has a weak gradient `G` with a weak derivative
`H ∈ L²` whose trace is `g` almost everywhere. -/
private theorem exists_hasWeakFDerivOn_gradient_of_mem_graph {f g : Lp ℝ 2 (volume : Measure E)}
    (hfg : (f, g) ∈ (weakLaplacianLp E ℝ 2).graph) :
    ∃ (G : E → E) (H : E → E →L[ℝ] E),
      HasWeakFDerivOn volume ⊤ (f : E → ℝ) (fun x ↦ innerSL ℝ (G x)) ∧
      HasWeakFDerivOn volume ⊤ G H ∧ MemLp H 2 volume ∧
      ∀ᵐ x ∂volume, LinearMap.trace ℝ E (H x) = g x := by
  have hp : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
  set S := heatSemigroup (E := E) (F := ℝ) hp
  have hgen : (f, g) ∈ S.generator.graph := by
    rwa [generator_heatSemigroup_eq_weakLaplacianLp hp]
  have hdom : f ∈ S.domain := by
    rw [← S.generator_domain]
    exact LinearPMap.mem_domain_of_mem_graph hgen
  obtain ⟨w, hw⟩ := (mem_domain_heatSemigroup_iff_exists_wkp (by norm_num) hp).1 hdom
  have hw' : (Wkp.value 1 (Wkp.lowerOrder 1 w) : E → ℝ) =ᵐ[volume.restrict (⊤ : Opens E)] f := by
    rw [← Wkp.value_succ]
    exact hw.filter_mono (Measure.ae_restrict_coe_opens_top volume).le
  refine ⟨Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 w), Wkp.iteratedGradient 1 w,
    (Wkp.hasWeakFDerivOn_value (Wkp.lowerOrder 1 w)).congr_ae hw',
    Wkp.hasWeakFDerivOn_iteratedGradient 0 w, ?_, ?_⟩
  · exact Lp.memLp_of_restrict_coe_opens_top (Wkp.iteratedGradient 1 w)
  -- The generator applied to `f` is `g`, and it is the trace of the weak Hessian.
  have htr := generator_heatSemigroup_ae_eq_trace hp ⟨f, by rw [S.generator_domain]; exact hdom⟩
    (w := w) hw
  have hg : S.generator ⟨f, by rw [S.generator_domain]; exact hdom⟩ = g :=
    S.generator.mem_graph_snd_inj (LinearPMap.mem_graph _ _) hgen rfl
  rw [hg] at htr
  filter_upwards [htr] with x hx
  exact hx.symm

variable [FiniteDimensional ℝ F]

/-- **A field of `H¹` whose Laplacian lies in `L²` is in `H²`.** Let `u : E → F` have a weak
derivative `U` on the whole space, and let its class `f ∈ L²(E; F)` have the Laplacian `g ∈ L²`
in the sense of distributions. Then `U` has a weak derivative `V ∈ L²`, and
`∑ᵢ V (bᵢ) (bᵢ) = g` almost everywhere for every orthonormal basis `(bᵢ)` of `E`. -/
theorem HasWeakFDerivOn.exists_hasWeakFDerivOn_of_mem_graph_weakLaplacianLp {u : E → F}
    {U : E → E →L[ℝ] F} (hu : HasWeakFDerivOn volume ⊤ u U) {f g : Lp F 2 (volume : Measure E)}
    (hf : ⇑f =ᵐ[volume] u) (hfg : (f, g) ∈ (weakLaplacianLp E F 2).graph) :
    ∃ V : E → E →L[ℝ] E →L[ℝ] F, HasWeakFDerivOn volume ⊤ U V ∧ MemLp V 2 volume ∧
      ∀ {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E),
        ∀ᵐ x ∂volume, ∑ i, V x (b i) (b i) = g x := by
  set c := stdOrthonormalBasis ℝ F
  -- The components `⟪c j, u⟫` have Laplacians `⟪c j, g⟫` in `L²`, hence weak Hessians `H j`.
  choose G H hG hH hHm htr using fun j ↦ exists_hasWeakFDerivOn_gradient_of_mem_graph
    ((innerSL ℝ (c j)).compLpL_mem_graph_weakLaplacianLp hfg)
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : _ → E →L[ℝ] E →L[ℝ] F, ∀ j y k, Ψ j y k = ⟪y, k⟫_ℝ • c j :=
    ⟨fun j ↦ ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ E F).flip (c j)).comp (innerSL ℝ),
      fun j y k ↦ by simp⟩
  -- The gradient of `⟪c j, u⟫` is `⟪c j, U ·⟫`, so `U` is assembled from the gradients `G j`.
  have hcomp (j) : (fun x ↦ (innerSL ℝ (c j)).comp (U x)) =ᵐ[volume] fun x ↦ innerSL ℝ (G j x) := by
    have h₁ := hu.clm_comp (innerSL ℝ (c j))
    have h₂ := (hG j).congr_ae (u := ((innerSL ℝ (c j)).compLpL 2 volume f : E → ℝ))
      (w := fun x ↦ innerSL ℝ (c j) (u x)) ?_
    · simpa only [Measure.restrict_coe_opens_top] using h₁.ae_eq h₂
    rw [Measure.restrict_coe_opens_top]
    filter_upwards [(innerSL ℝ (c j)).coeFn_compLpL f, hf] with x h₁ h₂
    rw [h₁, h₂]
  have hU : U =ᵐ[volume.restrict (⊤ : Opens E)] fun x ↦ ∑ j, Ψ j (G j x) := by
    rw [Measure.restrict_coe_opens_top]
    filter_upwards [ae_all_iff.2 hcomp] with x hx
    ext k
    conv_lhs => rw [← c.sum_repr' (U x k)]
    simp only [sum_apply, hΨ]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h := congrArg (· k) (hx j)
    simp only [ContinuousLinearMap.comp_apply] at h
    simp only [innerSL_apply_apply] at h
    rw [h]
  refine ⟨fun x ↦ ∑ j, (Ψ j).comp (H j x), ?_, ?_, ?_⟩
  · refine (HasWeakFDerivOn.sum Finset.univ fun j _ ↦ (hH j).clm_comp (Ψ j)).congr_ae ?_
    exact hU.symm
  · exact memLp_sum_clm_comp hHm
  · intro ι _ b
    filter_upwards [ae_all_iff.2 htr, ae_all_iff.2 fun j ↦ (innerSL ℝ (c j)).coeFn_compLpL g]
      with x hx hg
    -- `∑ᵢ ⟪H j bᵢ, bᵢ⟫` is the trace of `H j`, the Laplacian of `⟪c j, u⟫`.
    have htrace (j) : ∑ i, ⟪H j x (b i), b i⟫_ℝ = ⟪c j, g x⟫_ℝ := by
      have h := hx j
      rw [hg j, LinearMap.trace_eq_sum_inner _ b] at h
      simp only [ContinuousLinearMap.coe_coe, innerSL_apply_apply] at h
      rw [← h]
      exact Finset.sum_congr rfl fun i _ ↦ real_inner_comm _ _
    simp only [sum_apply, ContinuousLinearMap.comp_apply, hΨ]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, htrace]
    exact c.sum_repr' (g x)

/-- **The Laplacian of a measurable path is measurable.** Let `1 ≤ p < ∞`, and let `f` and `g`
be functions on a measure space `α` with values in `Lᵖ(E; F)`, with `f` almost everywhere strongly
measurable and `g s` the Laplacian of `f s` for almost every `s`. Then `g` is almost everywhere
strongly measurable: it is the almost-everywhere limit of the difference quotients
`n (e^{Δ/n} f - f)` of the heat semigroup. -/
theorem aestronglyMeasurable_of_ae_mem_graph_weakLaplacianLp {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {α : Type*}
    [MeasurableSpace α] {ν : Measure α} {f g : α → Lp F p (volume : Measure E)}
    (hf : AEStronglyMeasurable f ν)
    (hfg : ∀ᵐ s ∂ν, (f s, g s) ∈ (weakLaplacianLp E F p).graph) :
    AEStronglyMeasurable g ν := by
  set S := heatSemigroup (E := E) (F := F) hp
  have hseq : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      .of_forall fun n ↦ Set.mem_Ioi.2 (by positivity)⟩
  refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun (n : ℕ) s ↦
      (1 / (1 / ((n : ℝ) + 1))) • (S.realOperator (1 / ((n : ℝ) + 1)) (f s) - f s))
    (fun n ↦ ?_) ?_
  · exact (((S.realOperator _).continuous.comp_aestronglyMeasurable hf).sub hf).const_smul
      (1 / (1 / ((n : ℝ) + 1)))
  filter_upwards [hfg] with s hs
  rw [← generator_heatSemigroup_eq_weakLaplacianLp hp, S.mem_graph_generator_iff_tendsto] at hs
  exact hs.comp hseq

section Limit

omit [FiniteDimensional ℝ F]
variable [CompleteSpace F]

/-- **Bounds on the Laplacian pass to limits.** Let `wₙ → W` in `L²(E; F)`, and let `Lₙ` be the
Laplacian of `wₙ`. If `‖Lₙ‖₂ ≤ C` for infinitely many `n`, then `W` has a Laplacian `ℓ ∈ L²` with
`‖ℓ‖₂ ≤ C`: a weak limit point of these `Lₙ`, since the graph of the Laplacian is weakly closed. -/
theorem exists_mem_graph_weakLaplacianLp_norm_le_of_tendsto {W : Lp F 2 (volume : Measure E)}
    {w L : ℕ → Lp F 2 (volume : Measure E)} (hw : Tendsto w atTop (𝓝 W))
    (hg : ∀ n, (w n, L n) ∈ (weakLaplacianLp E F 2).graph) {C : ℝ}
    (hC : ∃ᶠ n in atTop, ‖L n‖ ≤ C) :
    ∃ ℓ, (W, ℓ) ∈ (weakLaplacianLp E F 2).graph ∧ ‖ℓ‖ ≤ C := by
  obtain ⟨ψ, hψ, hψC⟩ := extraction_of_frequently_atTop hC
  have hbdd : Bornology.IsBounded (Set.range fun n ↦ L (ψ n)) :=
    isBounded_iff_forall_norm_le.2 ⟨C, by rintro _ ⟨n, rfl⟩; exact hψC n⟩
  obtain ⟨ℓ, χ, hχ, hlim⟩ := tendsto_subseq_toWeakSpace_of_isBounded
    (surjective_inclusionInDoubleDual_of_innerProductSpace (𝕜 := ℝ)) hbdd
  have hp : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
  have hG : IsClosed ((weakLaplacianLp E F 2).graph : Set (Lp F 2 (volume : Measure E) ×
      Lp F 2 (volume : Measure E))) := by
    have h := (heatSemigroup (E := E) (F := F) hp).isClosed_generator
    rwa [generator_heatSemigroup_eq_weakLaplacianLp hp] at h
  -- Along the subsequence the pairs `(wₙ, Lₙ)` converge weakly to `(W, ℓ)`.
  have hpair : Tendsto (fun n ↦ toWeakSpace ℝ _ (w (ψ (χ n)), L (ψ (χ n)))) atTop
      (𝓝 (toWeakSpace ℝ _ (W, ℓ))) := by
    refine tendsto_toWeakSpace_iff_forall_eval_tendsto.2 fun f ↦ ?_
    have hsplit (x y : Lp F 2 (volume : Measure E)) :
        f (x, y) = f.comp (.inl ℝ _ _) x + f.comp (.inr ℝ _ _) y := by
      simp [← map_add]
    simp only [hsplit]
    exact (((f.comp (.inl ℝ _ _)).continuous.tendsto W).comp
      (hw.comp (hψ.comp hχ).tendsto_atTop)).add
      (tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hlim _)
  obtain ⟨z, hz, hzW⟩ := (Convex.isClosed_toWeakSpace_image ℝ
    (weakLaplacianLp E F 2).graph.convex hG).mem_of_tendsto hpair
    (.of_forall fun n ↦ ⟨_, hg _, rfl⟩)
  refine ⟨ℓ, (toWeakSpace ℝ _).injective hzW ▸ hz, ?_⟩
  have hball := (lowerSemicontinuous_norm_comp_toWeakSpace_symm (𝕜 := ℝ)
    (E := Lp F 2 (volume : Measure E))).isClosed_preimage C
  simpa using hball.mem_of_tendsto hlim (.of_forall fun n ↦ by simpa using hψC (χ n))

/-- **The Laplacian of a limit is bounded by the lower limit.** Let `wₙ → W` in `L²(E; F)`, and
let `Lₙ` be the Laplacian of `wₙ`, with `liminf ‖Lₙ‖₂² < ∞`. Then `W` has a Laplacian `ℓ ∈ L²`,
and `‖ℓ‖₂² ≤ liminf ‖Lₙ‖₂²`. -/
theorem exists_mem_graph_weakLaplacianLp_ofReal_norm_sq_le_liminf
    {W : Lp F 2 (volume : Measure E)} {w L : ℕ → Lp F 2 (volume : Measure E)}
    (hw : Tendsto w atTop (𝓝 W)) (hg : ∀ n, (w n, L n) ∈ (weakLaplacianLp E F 2).graph)
    (hL : liminf (fun n ↦ ENNReal.ofReal (‖L n‖ ^ 2)) atTop ≠ ∞) :
    ∃ ℓ, (W, ℓ) ∈ (weakLaplacianLp E F 2).graph ∧
      ENNReal.ofReal (‖ℓ‖ ^ 2) ≤ liminf (fun n ↦ ENNReal.ofReal (‖L n‖ ^ 2)) atTop := by
  set m := liminf (fun n ↦ ENNReal.ofReal (‖L n‖ ^ 2)) atTop
  -- Every level `r` above the lower limit gives a Laplacian of `W` with `‖ℓ‖₂² ≤ r`.
  have hlevel (r : ℝ) (hr : m < ENNReal.ofReal r) :
      ∃ ℓ, (W, ℓ) ∈ (weakLaplacianLp E F 2).graph ∧ ‖ℓ‖ ^ 2 ≤ r := by
    obtain ⟨ℓ, hℓ, hℓr⟩ := exists_mem_graph_weakLaplacianLp_norm_le_of_tendsto hw hg (C := √r)
      ((frequently_lt_of_liminf_lt (by isBoundedDefault) hr).mono fun n hn ↦
        Real.le_sqrt_of_sq_le (ENNReal.ofReal_lt_ofReal_iff'.1 hn).1.le)
    have hr₀ : 0 < r := ENNReal.ofReal_pos.1 ((zero_le (a := m)).trans_lt hr)
    exact ⟨ℓ, hℓ, (Real.sq_le hr₀.le).2
      ⟨(neg_nonpos.2 (Real.sqrt_nonneg r)).trans (norm_nonneg ℓ), hℓr⟩⟩
  obtain ⟨r₀, -, hr₀, -⟩ := ENNReal.lt_iff_exists_real_btwn.1 (lt_top_iff_ne_top.2 hL)
  obtain ⟨ℓ, hℓ, -⟩ := hlevel r₀ hr₀
  refine ⟨ℓ, hℓ, not_lt.1 fun h ↦ ?_⟩
  obtain ⟨r, -, hmr, hr⟩ := ENNReal.lt_iff_exists_real_btwn.1 h
  obtain ⟨ℓ', hℓ', hℓ'r⟩ := hlevel r hmr
  rw [(weakLaplacianLp E F 2).mem_graph_snd_inj hℓ hℓ' rfl] at hr
  exact (ENNReal.ofReal_le_ofReal hℓ'r).not_gt hr

end Limit

section Complexification

open TemperedDistribution
open scoped Laplacian

/-- **The tempered Laplacian of a complexified field.** If a real field `f ∈ L²(E; F)` has an `L²`
gradient and its distributional Laplacian `g` lies in `L²`, then the Laplacian of the tempered
distribution `f + 0 i` is `g + 0 i`. -/
theorem HasWeakFDerivOn.laplacian_compLpₗᵢ_complexificationOfRealₗᵢ_eq
    {f g : Lp F 2 (volume : Measure E)} {D : Lp (E →L[ℝ] F) 2 (volume : Measure E)}
    (hD : HasWeakFDerivOn volume ⊤ f D) (hfg : (f, g) ∈ (weakLaplacianLp E F 2).graph) :
    Δ (Lp.toTemperedDistribution ((WithLp.complexificationOfRealₗᵢ F).compLpₗᵢ 2 volume f)) =
      Lp.toTemperedDistribution ((WithLp.complexificationOfRealₗᵢ F).compLpₗᵢ 2 volume g) := by
  obtain ⟨V, hV, hVm, htr⟩ := hD.exists_hasWeakFDerivOn_of_mem_graph_weakLaplacianLp .rfl hfg
  set b := stdOrthonormalBasis ℝ E
  rw [TemperedDistribution.laplacian_eq_sum b, ← LinearIsometry.toContinuousLinearMap_compLp]
  simp only [hD.lineDerivOp_toTemperedDistribution_compLp_eq (Lp.memLp D) _, Lp.toLp_coeFn,
    hV.lineDerivOp_toTemperedDistribution_compLp_eq hVm]
  simp only [← Lp.toTemperedDistributionCLM_apply]
  rw [← map_sum]
  congr 1
  refine Lp.ext ((coeFn_sum_compLp _ _).trans ?_)
  filter_upwards [MemLp.coeFn_toLp (E := E →L[ℝ] E →L[ℝ] F) hVm, htr b,
    (WithLp.complexificationOfRealₗᵢ F).coeFn_compLpₗᵢ g] with x h₄ h₅ h₆
  rw [h₆, ← h₅, h₄, map_sum]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    LinearIsometry.coe_toContinuousLinearMap]

end Complexification

end TauCeti
