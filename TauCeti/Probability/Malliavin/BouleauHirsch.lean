/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Malliavin.Derivative
import TauCeti.MeasureTheory.Function.ContinuousApproximation
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence.Smul
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive
import TauCeti.MeasureTheory.Integral.IntervalIntegral.PrimitiveConvergence
import TauCeti.Probability.Malliavin.ChainRule

/-!
# The Bouleau–Hirsch criterion

For an isonormal process `W` on a complete real inner product space `H` and `F ∈ 𝔻^{1,2}`, the law
of `F` restricted to the event `{DF ≠ 0}` is absolutely continuous with respect to Lebesgue measure:
`P(F ∈ B, DF ≠ 0) = 0` for every Lebesgue-null set `B`. In particular, if `DF ≠ 0` almost surely
then the law of `F` has a density.

The proof is the closed-graph argument of Bouleau and Hirsch. First enlarge `B` to a Borel
Lebesgue-null superset, so that `B` may be assumed Borel. Approximate the indicator `1_B` by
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

variable {Ω H : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {W : H → Ω → ℝ}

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
  have hψ (n : ℕ) := (g n).continuous.contDiff_one_primitive 0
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
  refine isClosed_malliavinGraph.mem_of_tendsto (b := atTop) (Tendsto.prodMk_nhds ?_ ?_)
    (.of_forall fun n ↦ mk_mem_malliavinGraph_comp_real hx (hψ n) (C := 1)
      (fun t ↦ by simpa [hψ'] using hg1 n t) (hG n).coeFn_toLp
      ((hD n).coeFn_toLp.trans (.of_forall fun ω ↦ by simp only [hψ'])))
  · -- `ψₙ(F) → 0` in `L²`, dominated by `|F|`
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine (TauCeti.intervalIntegral.tendsto_eLpNorm_primitive_comp (by simp) (Lp.memLp x.1)
      hg1 hvol).congr' (.of_forall fun n ↦ eLpNorm_congr_ae ?_)
    filter_upwards [(hG n).coeFn_toLp, Lp.coeFn_zero ℝ 2 P] with ω h1 h2
    rw [Pi.sub_apply, h1, h2, Pi.zero_apply, sub_zero]
  -- `gₙ(F) G → 1_B(F) G` in `L²`: bounded multipliers of a constant sequence
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  refine (tendsto_eLpNorm_smul_sub_smul_of_ae_tendsto (q := 2) one_le_two (by simp)
    (c := fun n ω ↦ g n (x.1 ω)) (c₀ := fun ω ↦ B.indicator 1 (x.1 ω))
    (fun n ↦ (g n).continuous.comp_aestronglyMeasurable hF) (C := 1)
    (fun n ↦ .of_forall fun ω ↦ hg1 n _) hμ (f := fun _ ↦ x.2)
    (fun _ ↦ Lp.aestronglyMeasurable _) (Lp.memLp x.2) (by simp)).congr'
    (.of_forall fun n ↦ eLpNorm_congr_ae ((hD n).coeFn_toLp.sub hD₀).symm)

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
  -- Replace `B` by a measurable null superset `B'`.
  obtain ⟨B', hBB', hB'm, hB'⟩ : ∃ B', B ⊆ B' ∧ MeasurableSet B' ∧ volume B' = 0 :=
    ⟨toMeasurable volume B, subset_toMeasurable _ _, measurableSet_toMeasurable _ _,
      by rwa [measure_toMeasurable]⟩
  have hF : AEMeasurable x.1 P := (Lp.aestronglyMeasurable x.1).aemeasurable
  -- Approximate `1_{B'}` almost everywhere for the law of `F` plus the standard Gaussian; the
  -- latter dominates Lebesgue measure, for which `1_{B'} = 0` almost everywhere.
  obtain ⟨g, hg1, hlim⟩ := exists_seq_continuous_norm_le_ae_tendsto
    (μ := fun _ : Unit ↦ P.map x.1 + gaussianReal 0 1)
    (fun _ ↦ (integrable_const (1 : ℝ)).indicator hB'm) (M := 1)
    fun t ↦ by by_cases ht : t ∈ B' <;> simp [ht]
  have hvol : ∀ᵐ t ∂volume, Tendsto (fun n ↦ g n t) atTop (𝓝 0) := by
    filter_upwards [(gaussianReal_absolutelyContinuous' 0 one_ne_zero).ae_le
      (ae_mono (Measure.le_add_left le_rfl) (hlim ())), measure_eq_zero_iff_ae_notMem.1 hB']
      with t ht htB
    simpa [htB] using ht
  filter_upwards [hW.ae_snd_eq_zero_of_tendsto hx hB'm hg1
    (ae_of_ae_map hF (ae_mono (Measure.le_add_right le_rfl) (hlim ()))) hvol] with ω hω hB
  exact hω (hBB' hB)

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
