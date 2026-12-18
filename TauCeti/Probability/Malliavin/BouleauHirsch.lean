/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Malliavin.Derivative
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Analysis.Calculus.IntervalIntegral.ParametricPrimitive
import TauCeti.MeasureTheory.Function.ContinuousApproximation
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.Probability.Malliavin.ChainRule

/-!
# The Bouleau–Hirsch criterion

For an isonormal process `W` on a complete real inner product space `H` and `F ∈ 𝔻^{1,2}`, the law
of `F` restricted to the event `{DF ≠ 0}` is absolutely continuous with respect to Lebesgue measure:
`P(F ∈ B, DF ≠ 0) = 0` for every Lebesgue-null set `B`. In particular, if `DF ≠ 0` almost surely
then the law of `F` has a density.

The proof is the closed-graph argument of Bouleau and Hirsch. Approximate the indicator `1_B` by
continuous functions `gₙ` with `|gₙ| ≤ 1`, almost everywhere both for the law of `F` and for
Lebesgue measure, and let `ψₙ(t) = ∫₀ᵗ gₙ`. By the chain rule `(ψₙ(F), gₙ(F) DF)` lies in the
graph of the Malliavin derivative. Since `gₙ → 1_B = 0` Lebesgue-almost everywhere, `ψₙ → 0`
pointwise with `|ψₙ(t)| ≤ |t|`, so `ψₙ(F) → 0` in `L²`, while `gₙ(F) DF → 1_B(F) DF` in `L²` by
dominated convergence. The graph is closed, so `(0, 1_B(F) DF)` lies in it, and closability of
the Malliavin derivative gives `1_B(F) DF = 0` almost surely.

## Main results

* `TauCeti.IsIsonormal.ae_snd_eq_zero_of_mem_malliavinGraph`: for `(F, G)` in the graph of the
  Malliavin derivative and a Lebesgue-null `B`, `G = 0` almost surely on `{F ∈ B}`.
* `TauCeti.IsIsonormal.ae_malliavinDeriv_eq_zero_of_volume_eq_zero`: `P(F ∈ B, DF ≠ 0) = 0` for
  `F ∈ 𝔻^{1,2}` and a Lebesgue-null `B` (and trivially for `F ∉ 𝔻^{1,2}`, where `DF = 0`).
* `TauCeti.IsIsonormal.absolutelyContinuous_map_restrict`: the law of `F` restricted to `{DF ≠ 0}`
  is absolutely continuous with respect to Lebesgue measure.
* `TauCeti.IsIsonormal.absolutelyContinuous_map`: if `DF ≠ 0` almost surely, the law of `F` is
  absolutely continuous with respect to Lebesgue measure.

## References

* N. Bouleau, F. Hirsch, *Dirichlet Forms and Analysis on Wiener Space*, de Gruyter (1991),
  Chapter I, Theorem 7.1.1 (the energy image density property).
* D. Nualart, *The Malliavin Calculus and Related Topics*, 2nd ed., Springer (2006),
  Theorem 2.1.3.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace TauCeti

/-- Continuous functions bounded by `1` that converge to the indicator of a Lebesgue-null Borel set
`B` almost everywhere for a given finite measure `μ` and to `0` Lebesgue-almost everywhere:
approximate `1_B` in `L¹` of `μ` plus the standard Gaussian, which dominates Lebesgue measure. -/
private theorem exists_seq_continuous_tendsto_indicator (μ : Measure ℝ) [IsFiniteMeasure μ]
    {B : Set ℝ} (hB : MeasurableSet B) (hB0 : volume B = 0) :
    ∃ g : ℕ → C(ℝ, ℝ), (∀ n x, ‖g n x‖ ≤ 1) ∧
      (∀ᵐ x ∂μ, Tendsto (fun n ↦ g n x) atTop (𝓝 (B.indicator 1 x))) ∧
      ∀ᵐ x ∂volume, Tendsto (fun n ↦ g n x) atTop (𝓝 0) := by
  set ν : Measure ℝ := μ + gaussianReal 0 1
  have hf : Integrable (B.indicator (1 : ℝ → ℝ)) ν := (integrable_const (1 : ℝ)).indicator hB
  obtain ⟨g, hg1, hgi, hlim⟩ := exists_seq_continuous_norm_le_tendsto_integral_norm_sub
    (μ := fun _ : Unit ↦ ν) (fun _ ↦ hf) (M := 1) fun x ↦ by by_cases hx : x ∈ B <;> simp [hx]
  have hL : Tendsto (fun n ↦ eLpNorm (⇑(g n) - B.indicator 1) 1 ν) atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal (hlim ())
    rw [ENNReal.ofReal_zero] at h
    refine h.congr fun n ↦ ?_
    rw [eLpNorm_one_eq_lintegral_eNorm ((g n).continuous.aestronglyMeasurable.sub hf.1),
      ← ofReal_integral_norm_eq_lintegral_eNorm ((hgi n ()).sub hf)]
    simp only [Pi.sub_apply, norm_sub_rev]
  obtain ⟨ns, -, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hL).exists_seq_tendsto_ae
  refine ⟨fun n ↦ g (ns n), fun n ↦ hg1 _, ae_mono (Measure.le_add_right le_rfl) hae, ?_⟩
  have hvol : ∀ᵐ x ∂volume, Tendsto (fun n ↦ g (ns n) x) atTop (𝓝 (B.indicator 1 x)) :=
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero).ae_le
      (ae_mono (Measure.le_add_left le_rfl) hae)
  filter_upwards [hvol, measure_eq_zero_iff_ae_notMem.1 hB0] with x hx hxB
  simpa [hxB] using hx

/-- The primitives `t ↦ ∫₀ᵗ gₙ` of functions bounded by `1` that tend to `0` Lebesgue-almost
everywhere tend to `0` pointwise. -/
private theorem tendsto_primitive_zero {g : ℕ → C(ℝ, ℝ)} (hg1 : ∀ n x, ‖g n x‖ ≤ 1)
    (hlim : ∀ᵐ x ∂volume, Tendsto (fun n ↦ g n x) atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun n ↦ ∫ s in 0..t, g n s) atTop (𝓝 0) := by
  simpa using intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
    (a := 0) (b := t) (f := fun _ ↦ (0 : ℝ)) (fun _ ↦ 1)
    (.of_forall fun n ↦ (g n).continuous.aestronglyMeasurable)
    (.of_forall fun n ↦ .of_forall fun x _ ↦ hg1 n x) intervalIntegrable_const
    (hlim.mono fun _ hx _ ↦ hx)

variable {Ω H : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {W : H → Ω → ℝ}

/-- The compositions `ψₙ(F)` of `F ∈ L²` with the primitives `ψₙ(t) = ∫₀ᵗ gₙ` of functions bounded
by `1` that tend to `0` Lebesgue-almost everywhere tend to `0` in `L²`, dominated by `|F|`. -/
private theorem tendsto_toLp_primitive_comp {F : Lp ℝ 2 P} {g : ℕ → C(ℝ, ℝ)}
    (hg1 : ∀ n x, ‖g n x‖ ≤ 1) (hvol : ∀ᵐ t ∂volume, Tendsto (fun n ↦ g n t) atTop (𝓝 0))
    (hG : ∀ n, MemLp (fun ω ↦ ∫ s in 0..F ω, g n s) 2 P) :
    Tendsto (fun n ↦ (hG n).toLp) atTop (𝓝 0) := by
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  refine (tendsto_eLpNorm_sub_of_ae_tendsto (q := 2) (by simp)
    (f := fun n ω ↦ ∫ s in 0..F ω, g n s) (g := 0) (.of_forall fun n ↦ (hG n).aestronglyMeasurable)
    (Lp.memLp F) (C := 1) (.of_forall fun n ↦ .of_forall fun ω ↦ ?_)
    (.of_forall fun ω ↦ tendsto_primitive_zero hg1 hvol (F ω))).congr' ?_
  · simpa using eNorm_le_iff_norm_le.2 (by
      simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := F ω)
        fun s _ ↦ hg1 n s)
  · exact .of_forall fun n ↦ eLpNorm_congr_ae ((hG n).coeFn_toLp.sub (Lp.coeFn_zero ℝ 2 P)).symm

/-- The closed-graph step: if `(F, G)` lies in the graph and `gₙ` are continuous, bounded by `1`,
tend to `1_B` almost everywhere for the law of `F` and to `0` Lebesgue-almost everywhere, then
`(0, 1_B(F) G)` lies in the graph, as the limit of the pairs `(ψₙ(F), gₙ(F) G)` with
`ψₙ(t) = ∫₀ᵗ gₙ`. -/
private theorem zero_mk_mem_malliavinGraph_of_tendsto [IsFiniteMeasure P]
    {x : Lp ℝ 2 P × Lp H 2 P} (hx : x ∈ malliavinGraph W P) {B : Set ℝ} {g : ℕ → C(ℝ, ℝ)}
    (hg1 : ∀ n x, ‖g n x‖ ≤ 1)
    (hμ : ∀ᵐ ω ∂P, Tendsto (fun n ↦ g n (x.1 ω)) atTop (𝓝 (B.indicator 1 (x.1 ω))))
    (hvol : ∀ᵐ t ∂volume, Tendsto (fun n ↦ g n t) atTop (𝓝 0)) {D₀ : Lp H 2 P}
    (hD₀ : D₀ =ᵐ[P] fun ω ↦ B.indicator (1 : ℝ → ℝ) (x.1 ω) • x.2 ω) :
    ((0 : Lp ℝ 2 P), D₀) ∈ malliavinGraph W P := by
  have hF := Lp.aestronglyMeasurable x.1
  have hψ (n : ℕ) := (g n).continuous.contDiff_primitive 0
  have hψ' (n : ℕ) (t : ℝ) : deriv (fun t ↦ ∫ s in 0..t, g n s) t = g n t :=
    (g n).continuous.deriv_integral _ 0 t
  have hG (n : ℕ) : MemLp (fun ω ↦ ∫ s in 0..x.1 ω, g n s) 2 P :=
    (Lp.memLp x.1).of_le ((hψ n).continuous.comp_aestronglyMeasurable hF) (.of_forall fun ω ↦ by
      simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := x.1 ω)
        fun s _ ↦ hg1 n s)
  have hD (n : ℕ) : MemLp (fun ω ↦ g n (x.1 ω) • x.2 ω) 2 P :=
    (Lp.memLp x.2).of_le (((g n).continuous.comp_aestronglyMeasurable hF).smul
      (Lp.aestronglyMeasurable _)) (.of_forall fun ω ↦ by
        rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) (hg1 _ _))
  refine isClosed_malliavinGraph.mem_of_tendsto (b := atTop)
    (Tendsto.prodMk_nhds (tendsto_toLp_primitive_comp hg1 hvol hG) ?_)
    (.of_forall fun n ↦ mk_mem_malliavinGraph_comp_real hx (hψ n) (C := 1)
      (fun t ↦ by simpa [hψ'] using hg1 n t) (hG n).coeFn_toLp
      ((hD n).coeFn_toLp.trans (.of_forall fun ω ↦ by simp only [hψ'])))
  -- `gₙ(F) G → 1_B(F) G` in `L²`, dominated by `2 ‖G‖`
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  refine (tendsto_eLpNorm_sub_of_ae_tendsto (q := 2) (by simp)
    (f := fun n ω ↦ g n (x.1 ω) • x.2 ω) (g := fun ω ↦ B.indicator (1 : ℝ → ℝ) (x.1 ω) • x.2 ω)
    (.of_forall fun n ↦ (hD n).aestronglyMeasurable) ((Lp.memLp x.2).norm.const_mul 2) (C := 1)
    (.of_forall fun n ↦ .of_forall fun ω ↦ ?_) (hμ.mono fun ω hω ↦ hω.smul_const _)).congr' ?_
  · have h : ‖g n (x.1 ω) • x.2 ω - B.indicator (1 : ℝ → ℝ) (x.1 ω) • x.2 ω‖ ≤
        ‖2 * ‖x.2 ω‖‖ := by
      rw [← sub_smul, norm_smul, Real.norm_of_nonneg (r := 2 * ‖x.2 ω‖) (by positivity)]
      refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
      have hg := hg1 n (x.1 ω)
      rw [Real.norm_eq_abs] at hg
      by_cases h : x.1 ω ∈ B <;> simp [h] <;> linarith
    simpa using eNorm_le_iff_norm_le.2 h
  · exact .of_forall fun n ↦ eLpNorm_congr_ae ((hD n).coeFn_toLp.sub hD₀).symm

variable [CompleteSpace H]

/-- The closed-graph step for a measurable set: under the hypotheses of
`zero_mk_mem_malliavinGraph_of_tendsto`, closability gives `G = 0` almost surely on `{F ∈ B}`. -/
private theorem IsIsonormal.ae_snd_eq_zero_of_tendsto (hW : IsIsonormal W P)
    {x : Lp ℝ 2 P × Lp H 2 P} (hx : x ∈ malliavinGraph W P) {B : Set ℝ} (hB : MeasurableSet B)
    {g : ℕ → C(ℝ, ℝ)} (hg1 : ∀ n x, ‖g n x‖ ≤ 1)
    (hμ : ∀ᵐ ω ∂P, Tendsto (fun n ↦ g n (x.1 ω)) atTop (𝓝 (B.indicator 1 (x.1 ω))))
    (hvol : ∀ᵐ t ∂volume, Tendsto (fun n ↦ g n t) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, x.1 ω ∈ B → x.2 ω = 0 := by
  have := hW.isProbabilityMeasure
  have hI : AEStronglyMeasurable (fun ω ↦ B.indicator (1 : ℝ → ℝ) (x.1 ω)) P :=
    ((measurable_one.indicator hB).comp_aemeasurable
      (Lp.aestronglyMeasurable x.1).aemeasurable).aestronglyMeasurable
  have hD0 : MemLp (fun ω ↦ B.indicator (1 : ℝ → ℝ) (x.1 ω) • x.2 ω) 2 P :=
    (Lp.memLp x.2).of_le (hI.smul (Lp.aestronglyMeasurable _))
      (.of_forall fun ω ↦ by by_cases h : x.1 ω ∈ B <;> simp [h])
  have h0 := hW.malliavinGraph_closable
    (zero_mk_mem_malliavinGraph_of_tendsto hx hg1 hμ hvol hD0.coeFn_toLp)
  filter_upwards [hD0.coeFn_toLp, Lp.coeFn_zero H 2 P] with ω h1 h2 hω
  rw [h0, h2] at h1
  simpa [hω] using h1.symm

/-- **The Bouleau–Hirsch argument on the graph.** For an isonormal process on a complete `H`, if
`(F, G)` lies in the graph of the Malliavin derivative and `B ⊆ ℝ` is Lebesgue-null, then `G = 0`
almost surely on the event `{F ∈ B}`. -/
theorem IsIsonormal.ae_snd_eq_zero_of_mem_malliavinGraph (hW : IsIsonormal W P)
    {x : Lp ℝ 2 P × Lp H 2 P} (hx : x ∈ malliavinGraph W P) {B : Set ℝ} (hB : volume B = 0) :
    ∀ᵐ ω ∂P, x.1 ω ∈ B → x.2 ω = 0 := by
  have := hW.isProbabilityMeasure
  -- Replace `B` by a measurable null superset.
  have hB' : volume (toMeasurable volume B) = 0 := by rwa [measure_toMeasurable]
  have hF : AEMeasurable x.1 P := (Lp.aestronglyMeasurable x.1).aemeasurable
  obtain ⟨g, hg1, hμ, hvol⟩ :=
    exists_seq_continuous_tendsto_indicator (P.map x.1) (measurableSet_toMeasurable _ _) hB'
  filter_upwards [hW.ae_snd_eq_zero_of_tendsto hx (measurableSet_toMeasurable _ _) hg1
    (ae_of_ae_map hF hμ) hvol] with ω hω hB
  exact hω (subset_toMeasurable _ _ hB)

/-- **Bouleau–Hirsch.** For an isonormal process on a complete `H`, `F ∈ L²` and a Lebesgue-null
set `B ⊆ ℝ`, almost surely `DF = 0` on the event `{F ∈ B}`, that is, `P(F ∈ B, DF ≠ 0) = 0`. For
`F ∉ 𝔻^{1,2}` this holds because `DF = 0` by convention. -/
theorem IsIsonormal.ae_malliavinDeriv_eq_zero_of_volume_eq_zero (hW : IsIsonormal W P)
    (F : Lp ℝ 2 P) {B : Set ℝ} (hB : volume B = 0) :
    ∀ᵐ ω ∂P, F ω ∈ B → malliavinDeriv W P F ω = 0 := by
  by_cases hF : F ∈ sobolev12 W P
  · exact hW.ae_snd_eq_zero_of_mem_malliavinGraph (mk_malliavinDeriv_mem_malliavinGraph hF) hB
  · filter_upwards [Lp.coeFn_zero H 2 P] with ω hω _
    rw [malliavinDeriv_of_notMem hF, hω, Pi.zero_apply]

/-- **Bouleau–Hirsch criterion.** For an isonormal process on a complete `H` and `F ∈ L²`, the law
of `F` restricted to the event `{DF ≠ 0}` is absolutely continuous with respect to Lebesgue
measure. This is the content for `F ∈ 𝔻^{1,2}`; otherwise `DF = 0` and the restricted law is
`0`. -/
theorem IsIsonormal.absolutelyContinuous_map_restrict (hW : IsIsonormal W P) (F : Lp ℝ 2 P) :
    (P.restrict {ω | malliavinDeriv W P F ω ≠ 0}).map F ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_
  have hFm : Measurable F := (Lp.stronglyMeasurable F).measurable
  rw [Measure.map_apply hFm hs, Measure.restrict_apply (hFm hs)]
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [hW.ae_malliavinDeriv_eq_zero_of_volume_eq_zero F h0] with ω hω h
  exact h.2 (hω h.1)

/-- **Bouleau–Hirsch criterion, density form.** For an isonormal process on a complete `H`, if
`F ∈ L²` has `DF ≠ 0` almost surely (which forces `F ∈ 𝔻^{1,2}`), then the law of `F` is
absolutely continuous with respect to Lebesgue measure. -/
theorem IsIsonormal.absolutelyContinuous_map (hW : IsIsonormal W P) {F : Lp ℝ 2 P}
    (hD : ∀ᵐ ω ∂P, malliavinDeriv W P F ω ≠ 0) : P.map F ≪ volume := by
  have h := hW.absolutelyContinuous_map_restrict F
  rwa [Measure.restrict_eq_self_of_ae_mem hD] at h

end TauCeti
