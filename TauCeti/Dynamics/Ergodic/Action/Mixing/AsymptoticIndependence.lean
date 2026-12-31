/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.HasLaw
public import TauCeti.Dynamics.Ergodic.Action.Mixing
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Mixing gives asymptotic independence of every event

Let the action of `M` on `(X, μ)` be mixing along a filter `l` on `M`. Then the correlations of
an integrable function and a measurable set converge:
`∫_{m • x ∈ B} f dμ → (∫ f dμ) μ(B)` along `l`, for all `f ∈ L¹(μ)` and all measurable `B`
(`TauCeti.MixingAlong.tendsto_setIntegral_preimage`).

If `μ` is finite, it follows that a random point `Z` with law `μ`, moved by the action, is
asymptotically independent of every event `F` of the probability space on which it is defined,
whether or not `F` is determined by `Z`: `P(F ∩ {m • Z ∈ B}) → P(F) μ(B)`
(`TauCeti.MixingAlong.tendsto_measureReal_inter`). This is mixing in the sense of Rényi.

Neither theorem assumes that the action preserves `μ` or that `x ↦ m • x` is measurable: if `μ` is
finite, mixing makes the preimages of a measurable set asymptotically measurable. Both theorems have
additive versions.

## References

* A. Rényi, *On mixing sequences of sets*, Acta Math. Acad. Sci. Hungar. 9 (1958), 215-228.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology

namespace TauCeti

variable {M X : Type*} [MeasurableSpace X] {μ : Measure X} {l : Filter M} [SMul M X]

/-- If an action is mixing along `l`, then for every integrable `f` and every measurable `B` the
integrals of `f` over `(m • ·)⁻¹' B` tend to `(∫ f dμ) μ(B)` along `l`. -/
@[to_additive /-- If an additive action is mixing along `l`, then for every integrable `f` and every
measurable `B` the integrals of `f` over `(m +ᵥ ·)⁻¹' B` tend to `(∫ f dμ) μ(B)` along `l`. -/]
theorem MixingAlong.tendsto_setIntegral_preimage (h : MixingAlong M X μ l) {f : X → ℝ}
    (hf : Integrable f μ) {B : Set X} (hB : MeasurableSet B) :
    Tendsto (fun m : M ↦ ∫ x in (m • ·) ⁻¹' B, f x ∂μ) l (𝓝 ((∫ x, f x ∂μ) * μ.real B)) := by
  refine Integrable.induction (fun f ↦ Tendsto (fun m : M ↦ ∫ x in (m • ·) ⁻¹' B, f x ∂μ) l
    (𝓝 ((∫ x, f x ∂μ) * μ.real B))) ?_ ?_ ?_ ?_ hf
  · intro c s hs _
    simp only [setIntegral_indicator hs, integral_indicator_const _ hs, setIntegral_const,
      smul_eq_mul]
    convert (h.tendsto hs hB).mul_const c using 2
    · rw [inter_comm]
    · ring
  · intro f g _ hf hg ihf ihg
    simp only [Pi.add_apply, integral_add hf hg, integral_add hf.integrableOn hg.integrableOn,
      add_mul]
    exact ihf.add ihg
  · have hlip (m : M) : LipschitzWith 1 fun f : X →₁[μ] ℝ ↦ ∫ x in (m • ·) ⁻¹' B, f x ∂μ := by
      refine .of_dist_le_mul fun f g ↦ ?_
      have hfi := L1.integrable_coeFn f
      have hgi := L1.integrable_coeFn g
      rw [NNReal.coe_one, one_mul, L1.dist_eq_integral_dist, dist_eq_norm,
        ← integral_sub hfi.integrableOn hgi.integrableOn]
      refine (norm_integral_le_integral_norm _).trans ?_
      simp only [← dist_eq_norm]
      exact setIntegral_le_integral (hfi.sub hgi).norm (.of_forall fun _ ↦ dist_nonneg)
    exact ((LipschitzWith.uniformEquicontinuous _ _ hlip).equicontinuous).isClosed_setOfPred_tendsto
      (continuous_integral.mul continuous_const)
  · intro f g hfg _ ih
    rw [← integral_congr_ae hfg]
    exact ih.congr fun m ↦ integral_congr_ae (ae_restrict_of_ae hfg)

/-- If an action is mixing along `l` for a measure `μ`, then the preimages of a measurable set
under it are asymptotically measurable: the measurable hulls of `(m • ·)⁻¹' B` and of its complement
have an intersection whose measure tends to `0`. -/
@[to_additive]
private theorem MixingAlong.tendsto_measureReal_toMeasurable_inter_toMeasurable_compl
    (h : MixingAlong M X μ l) {B : Set X} (hB : MeasurableSet B) :
    Tendsto (fun m : M ↦ μ.real (toMeasurable μ ((m • ·) ⁻¹' B) ∩
      toMeasurable μ ((m • ·) ⁻¹' B)ᶜ)) l (𝓝 0) := by
  obtain rfl | hl := l.eq_or_neBot
  · exact tendsto_bot
  by_cases hμ : IsFiniteMeasure μ
  swap
  · -- Mixing for an infinite measure forces every measurable set to have measure `0` or `∞`.
    have h₀ {S : Set X} (hS : MeasurableSet S) : μ.real S = 0 := by
      have h₁ := h.tendsto hS .univ
      simp only [preimage_univ, inter_univ] at h₁
      have h₂ : μ.real univ = 0 := by
        rw [measureReal_def, not_isFiniteMeasure_iff.1 hμ, ENNReal.toReal_top]
      rw [tendsto_nhds_unique tendsto_const_nhds h₁, h₂, mul_zero]
    simp only [h₀ ((measurableSet_toMeasurable μ _).inter (measurableSet_toMeasurable μ _)),
      tendsto_const_nhds]
  have h₁ := h.tendsto .univ hB
  have h₂ := h.tendsto .univ hB.compl
  have h₃ := h.tendsto .univ .univ
  simp only [univ_inter, preimage_univ] at h₁ h₂ h₃
  have h₄ := tendsto_nhds_unique tendsto_const_nhds h₃
  have h₅ : μ.real univ * μ.real B + μ.real univ * μ.real Bᶜ - μ.real univ = 0 := by
    rw [← mul_add, measureReal_add_measureReal_compl hB, ← h₄, sub_self]
  rw [← h₅]
  refine ((h₁.add h₂).sub_const (μ.real univ)).congr fun m ↦ ?_
  have hU : toMeasurable μ ((m • ·) ⁻¹' B) ∪ toMeasurable μ ((m • ·) ⁻¹' B)ᶜ = univ :=
    univ_subset_iff.1 <| (union_compl_self _).ge.trans
      (union_subset_union (subset_toMeasurable _ _) (subset_toMeasurable _ _))
  have h₆ := measureReal_union_add_inter (μ := μ) (s := toMeasurable μ ((m • ·) ⁻¹' B))
    (measurableSet_toMeasurable μ ((m • ·) ⁻¹' B)ᶜ)
  rw [hU, measureReal_def (s := toMeasurable _ _), measureReal_def (s := toMeasurable _ _),
    measure_toMeasurable, measure_toMeasurable, ← measureReal_def, ← measureReal_def] at h₆
  rw [preimage_compl]
  linarith

/-- **Mixing gives asymptotic independence of every event.** Let the action be mixing along `l`
and let `Z : Ω → X` have the finite law `μ` under `P`. For every `F ⊆ Ω`, which need
not be determined by `Z` nor measurable, and every measurable `B`, the probabilities
`P(F ∩ {m • Z ∈ B})` tend to `P(F) μ(B)` along `l`. The maps `x ↦ m • x` need not be measurable. -/
@[to_additive /-- **Mixing gives asymptotic independence of every event.** Let the additive action
be mixing along `l` and let `Z : Ω → X` have the finite law `μ` under `P`. For every `F ⊆ Ω`,
which need not be determined by `Z` nor measurable, and every measurable `B`, the probabilities
`P(F ∩ {m +ᵥ Z ∈ B})` tend to `P(F) μ(B)` along `l`. The maps `x ↦ m +ᵥ x` need not be
measurable. -/]
theorem MixingAlong.tendsto_measureReal_inter [IsFiniteMeasure μ]
    (h : MixingAlong M X μ l) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → X}
    (hZ : HasLaw Z μ P) (F : Set Ω) {B : Set X} (hB : MeasurableSet B) :
    Tendsto (fun m : M ↦ P.real (F ∩ {ω | m • Z ω ∈ B})) l (𝓝 (P.real F * μ.real B)) := by
  have : IsFiniteMeasure (P.map Z) := hZ.map_eq ▸ inferInstance
  have : IsFiniteMeasure P := Measure.isFiniteMeasure_of_map hZ.aemeasurable
  -- The part of the law of `Z` on `F` has a density `f` with respect to `μ`.
  have hZF : AEMeasurable Z (P.restrict F) := hZ.aemeasurable.restrict
  have hρ : (P.restrict F).map Z ≤ μ :=
    hZ.map_eq ▸ Measure.map_mono_of_aemeasurable Measure.restrict_le_self hZ.aemeasurable
  have := isFiniteMeasure_of_le μ hρ
  let f x := (((P.restrict F).map Z).rnDeriv μ x).toReal
  have hreal {S : Set X} (hS : MeasurableSet S) : ∫ x in S, f x ∂μ = P.real (F ∩ Z ⁻¹' S) := by
    rw [Measure.setIntegral_toReal_rnDeriv hρ.absolutelyContinuous,
      map_measureReal_apply_of_aemeasurable hZF hS, measureReal_def, measureReal_def,
      Measure.restrict_apply₀ (hZF.nullMeasurable hS), inter_comm]
  have hF : ∫ x, f x ∂μ = P.real F := by simpa using hreal .univ
  -- The claim holds with the measurable hull of the preimage of `B`.
  have key : Tendsto (fun m : M ↦ P.real (F ∩ Z ⁻¹' toMeasurable μ ((m • ·) ⁻¹' B))) l
      (𝓝 (P.real F * μ.real B)) := by
    rw [← hF]
    refine (h.tendsto_setIntegral_preimage (f := f) Measure.integrable_toReal_rnDeriv hB).congr
      fun m ↦ ?_
    rw [← hreal (measurableSet_toMeasurable _ _),
      Measure.restrict_toMeasurable (measure_ne_top _ _)]
  -- The hull exceeds the preimage by a subset of a set of small measure.
  have hgap := h.tendsto_measureReal_toMeasurable_inter_toMeasurable_compl hB
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using key.sub hgap) key (fun m ↦ ?_)
    fun m ↦ measureReal_mono (inter_subset_inter_right F fun ω hω ↦ subset_toMeasurable μ _ hω)
  have hS := (measurableSet_toMeasurable μ ((m • ·) ⁻¹' B)).inter
    (measurableSet_toMeasurable μ ((m • ·) ⁻¹' B)ᶜ)
  rw [sub_le_iff_le_add, ← hZ.map_eq,
    map_measureReal_apply_of_aemeasurable hZ.aemeasurable (hZ.map_eq ▸ hS), hZ.map_eq]
  refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_union_le _ _)
  by_cases hωB : m • Z ω ∈ B
  · exact .inl ⟨hω.1, hωB⟩
  · exact .inr ⟨hω.2, subset_toMeasurable μ _ hωB⟩

end TauCeti
