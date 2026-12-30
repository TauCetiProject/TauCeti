/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.FirstChaos.Truncation
public import TauCeti.Probability.RandomSums.Coordinates
import TauCeti.Analysis.Normed.Module.WeaklyUnconditionallyCauchy
import TauCeti.Analysis.Normed.Operator.Dense.Basic
import TauCeti.MeasureTheory.Function.Lp.DenseSpan
import TauCeti.MeasureTheory.Function.Lp.Integral.Basic
import TauCeti.Probability.RandomSums.LpC0
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

/-!
# Strong convergence of first chaos projections

For a biorthogonal system, uniform boundedness of the finite truncations on the whole
Bochner space `Lᵖ(μ; E)`, with `1 ≤ p < ∞`, gives a bounded projection onto the closed
span of the coefficient sums. The truncations converge strongly over all finite subsets,
even for uncountable index sets. For independent centered coordinates the norm of the
projection is exactly the supremum of the finite operator norms.

The convergence argument uses the Bessaga–Pełczyński theorem
(`TauCeti.summable_of_forall_not_antilipschitzWith`) in scalar `Lᵖ`. On an elementary
tensor all the truncations have the same vector factor, so boundedness gives unconditional
convergence there. Density then gives convergence for arbitrary inputs, without any
restriction on copies of `c₀` in the Banach space `E`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.4, item 7.4.13, p. 116.
-/

public section

open MeasureTheory ProbabilityTheory ContinuousLinearMap Filter
open scoped ENNReal ComplexConjugate Topology

namespace TauCeti.BiorthogonalAt

variable {Ω ι 𝕜 E : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] [CompleteSpace E]
  {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b : ι → Ω → 𝕜}
  (h : BiorthogonalAt a b p μ)

/-- A finite truncation acts on the scalar factor of an elementary tensor. -/
theorem coe_truncation_toSpanSingleton_compLp (t : Finset ι) (φ : Lp 𝕜 p μ) (x : E) :
    (h.truncation E t ((toSpanSingleton 𝕜 x).compLp φ) : Lp E p μ) =
      (toSpanSingleton 𝕜 x).compLpL p μ
        (∑ i ∈ t, (∫ ω, φ ω * conj (b i ω) ∂μ) • h.coord i) := by
  rw [h.truncation_apply, Submodule.coe_sum, map_sum]
  simp only [coe_chaosTerm, Lp.integral_smul_toSpanSingleton_compLp, map_smul,
    SetLike.val_smul, compLpL_apply]

private theorem exists_tendsto_truncation_tensor (hp : p ≠ ∞) {C : ℝ}
    (hC : ∀ t, ‖h.truncation E t‖ ≤ C) (φ : Lp 𝕜 p μ) (x : E) :
    ∃ y, Tendsto (fun t ↦ h.truncation E t ((toSpanSingleton 𝕜 x).compLp φ)) atTop (𝓝 y) := by
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  let u (i : ι) := (∫ ω, φ ω * conj (b i ω) ∂μ) • h.coord i
  have hsum : Summable u := by
    refine summable_of_forall_not_antilipschitzWith (𝕜 := 𝕜)
      (Probability.forall_not_antilipschitzWith_Lp_of_forall_not_antilipschitzWith hp ?_)
      ⟨C * ‖φ‖, fun t ↦ ?_⟩
    · intro T K hT
      have := Module.Finite.of_injective T.toLinearMap hT.injective
      exact Infinite.not_finite (ZeroAtInftyContinuousMap.linearIndependent_single_one
        (I := ℕ) (R := 𝕜)).finite
    · apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hx)
      have ht := (h.truncation E t).le_of_opNorm_le (hC t) ((toSpanSingleton 𝕜 x).compLp φ)
      rw [← Submodule.norm_coe, h.coe_truncation_toSpanSingleton_compLp] at ht
      simpa only [compLpL_apply, Lp.norm_toSpanSingleton_compLp, ← mul_assoc] using ht
  have hlim : Tendsto (fun t ↦ (h.truncation E t ((toSpanSingleton 𝕜 x).compLp φ) :
      Lp E p μ)) atTop (𝓝 ((toSpanSingleton 𝕜 x).compLpL p μ (∑' i, u i))) := by
    simp_rw [h.coe_truncation_toSpanSingleton_compLp]
    exact ((toSpanSingleton 𝕜 x).compLpL p μ).continuous.tendsto _ |>.comp hsum.hasSum
  exact ⟨⟨_, (isClosed_firstChaos h.coord).mem_of_tendsto hlim
    (.of_forall fun t ↦ (h.truncation E t _).property)⟩, tendsto_subtype_rng.mpr hlim⟩

/-- Uniformly bounded finite truncations converge strongly to a retraction onto the
closed coefficient span with the same bound. The coordinates and tests need only be
biorthogonal. -/
theorem exists_tendsto_truncation (hp : p ≠ ∞) {C : ℝ} (hC : ∀ t, ‖h.truncation E t‖ ≤ C) :
    ∃ P : Lp E p μ →L[𝕜] firstChaos h.coord E, ‖P‖ ≤ C ∧
      (∀ F, Tendsto (fun t ↦ h.truncation E t F) atTop (𝓝 (P F))) ∧
      ∀ G : firstChaos h.coord E, P G = G := by
  have hd := Submodule.dense_iff_topologicalClosure_eq_top.mpr
    (Lp.topologicalClosure_span_compLp_toSpanSingleton_eq_top (𝕜 := 𝕜) (E := E) (μ := μ) hp)
  obtain ⟨P, hP⟩ := exists_tendsto_apply_of_dense_span hd (f := h.truncation E)
    (l := atTop) (.of_forall hC) (by
      rintro _ ⟨φ, x, rfl⟩
      exact h.exists_tendsto_truncation_tensor hp hC φ x)
  have hbound : ‖P‖ ≤ C := by
    refine opNorm_le_bound P ((norm_nonneg (h.truncation E ∅)).trans (hC ∅)) fun F ↦ ?_
    exact le_of_tendsto (hP F).norm (.of_forall fun t ↦
      (h.truncation E t).le_of_opNorm_le (hC t) F)
  refine ⟨P, hbound, hP, fun G ↦ tendsto_nhds_unique (hP G) (Metric.tendsto_nhds.mpr ?_)⟩
  intro ε hε
  filter_upwards [h.eventually_dist_truncation_lt G C hε] with t ht
  exact ht fun g ↦ (h.truncation E t).le_of_opNorm_le (hC t) g

/-- For independent centered coordinates, uniformly bounded finite biorthogonal projections
converge strongly to a projection onto the first chaos. Its operator norm is the supremum of
the finite norms, and each projected function has the indicated unconditional expansion.
For independent signs or phases one can take the coordinates themselves as the tests. -/
theorem exists_projection_of_iSup_eNorm_truncation_lt_top
    (hp : p ≠ ∞) (hi : iIndepFun a μ) (hmean : ∀ i, ∫ ω, a i ω ∂μ = 0)
    (hb : (⨆ t, ‖h.truncation E t‖ₑ) < ∞) :
    ∃ P : Lp E p μ →L[𝕜] Lp E p μ, IsIdempotentElem P ∧ P.range = firstChaos h.coord E ∧
      ‖P‖ₑ = ⨆ t, ‖h.truncation E t‖ₑ ∧
      ∀ F, HasSum (fun i ↦ (toSpanSingleton 𝕜 (∫ ω, conj (b i ω) • F ω ∂μ)).compLp
        (h.coord i)) (P F) := by
  let K := ⨆ t, ‖h.truncation E t‖ₑ
  have hK (t) : ‖h.truncation E t‖ₑ ≤ K := le_iSup (fun s ↦ ‖h.truncation E s‖ₑ) t
  obtain ⟨Q, hbound, hQ, hfix⟩ := h.exists_tendsto_truncation hp (E := E) (C := K.toReal)
    fun t ↦ by simpa only [toReal_eNorm] using ENNReal.toReal_mono hb.ne (hK t)
  let P := (firstChaos h.coord E).subtypeL.comp Q
  have hsum (F : Lp E p μ) : HasSum (fun i ↦
      (toSpanSingleton 𝕜 (∫ ω, conj (b i ω) • F ω ∂μ)).compLp (h.coord i)) (P F) := by
    apply (firstChaos.hasSum_coe_iff h.coord _ (Q F)).mpr
    have ht := hQ F
    simp_rw [h.truncation_apply] at ht
    exact ht
  refine ⟨P, ?_, ?_, le_antisymm ?_ ?_, hsum⟩
  · ext1 F
    simp only [P, mul_apply_eq_comp, comp_apply, Submodule.subtypeL_apply, hfix]
  · apply le_antisymm
    · rintro _ ⟨F, rfl⟩
      exact (Q F).property
    · intro F hF
      exact ⟨F, congrArg Subtype.val (hfix ⟨F, hF⟩)⟩
  · rw [← ofReal_norm, ENNReal.ofReal_le_iff_le_toReal hb.ne]
    exact (firstChaos h.coord E).subtypeₗᵢ.norm_toContinuousLinearMap_comp.trans_le hbound
  · have hi' : iIndepFun (fun i ↦ ⇑(h.coord i)) μ := hi.congr fun i ↦ (h.coeFn_coord i).symm
    refine iSup_le fun t ↦ opENorm_le_bound _ fun F ↦ le_trans ?_ (P.le_opENorm F)
    rw [eNorm_le_iff_norm_le, ← Submodule.norm_coe, h.truncation_apply, Submodule.coe_sum]
    simp only [coe_chaosTerm]
    exact hi'.norm_sum_compLp_toSpanSingleton_le_of_hasSum (hsum F) t fun j _ ↦
      (integral_congr_ae (h.coeFn_coord j)).trans (hmean j)

end TauCeti.BiorthogonalAt
