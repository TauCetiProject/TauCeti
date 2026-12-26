/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.StochasticInterval
public import TauCeti.Probability.StochasticIntegral.Isometric.Basic
import TauCeti.Probability.Process.SimpleProcess.Map
import TauCeti.Probability.Process.StoppingApproximation

/-!
# Stopping the isometric stochastic integral

Let `N = ∫ B(V, dM)` be the isometric stochastic integral of `V ∈ L²(ν)` against a square-integrable
martingale `M`, and let `τ` be a stopping time. This file proves that stopping `N` at `τ` amounts to
stopping the integrand, or the integrator:
`N^τ = ∫ B(1_{⟦⊥, τ⟧} V, dM) = ∫ B(V, dM^τ)`.

The equalities hold up to indistinguishability. In particular `N^τ` is again a square-integrable
martingale, up to indistinguishability, and its distance to `N` in `ℳ²(G)` is at most
`‖B‖ ‖1_{⟧τ, ∞⟦} V‖_{L²(ν)}`.

The stopping time may take the value `⊤`, and the filtration is not assumed to be right-continuous.
The first equality is an explicit computation for a simple process `V` and a bounded stopping time
with finitely many values. It passes to the limit simultaneously in `V` and in `τ`, since the paths
of a convergent sequence of `ℳ²(G)` converge uniformly along a subsequence and are
right-continuous, and since the approximating times decrease to `τ`.

## Main statements

* `TauCeti.stoppedProcess_stochasticIntegralL2_eq_indicatorCLM`: stopping the integral is
  multiplying the integrand by the indicator of `⟦⊥, τ⟧`.
* `TauCeti.stochasticIntegralL2_stoppedProcess`, `TauCeti.stoppedProcess_stochasticIntegralL2`:
  stopping the integral is stopping the integrator.
* `TauCeti.norm_stochasticIntegralL2_sub_stoppedProcess_le`: the distance in `ℳ²(G)` between the
  integral and the stopped integral.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §§20–22.

## Provenance

The main statements follow brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/SquareIntegrable/IntegralStopping.lean` by Rémy Degenne. There `ν` is the Doléans
measure of the predictable quadratic variation of `M`. No code was copied; the proofs were written
for this file from the mathematics.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal TauCeti.SimpleProcess

namespace TauCeti

variable {ι Ω E F G : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} {𝓕 : Filtration ι mΩ} {τ : Ω → WithTop ι}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ### Simple processes and bounded stopping times with finite range -/

/-- For a stopping time `ρ ≤ u` with finite range, the indicator of `⟦⊥, ρ⟧` is a simple process,
and its elementary integral against `X` is `X^ρ - X ⊥`. -/
private theorem exists_simpleProcess_indicator_le [NormedAddCommGroup G] [NormedSpace ℝ G]
    {ρ : Ω → WithTop ι} (hρ : IsStoppingTime 𝓕 ρ) (hfin : (range ρ).Finite) {u : ι}
    (hu : ∀ ω, ρ ω ≤ u) :
    ∃ K : SimpleProcess ℝ 𝓕, (∀ t ω, K t ω = if (t : WithTop ι) ≤ ρ ω then 1 else 0) ∧
      ∀ (X : ι → Ω → G) t ω, (K ●[ContinuousLinearMap.lsmul ℝ ℝ] X) t ω =
        stoppedProcess X ρ t ω - X ⊥ ω := by
  classical
  let S : Finset ι := (hfin.preimage WithTop.coe_injective.injOn).toFinset
  have hS (ω : Ω) (r : ι) (h : ρ ω = r) : r ∈ S := by simpa [S] using ⟨ω, h⟩
  have hSu (s : ι) (hs : s ∈ S) : s ≤ u := by
    obtain ⟨ω, hω⟩ : ∃ ω, ρ ω = s := by simpa [S] using hs
    exact WithTop.coe_le_coe.1 (hω ▸ hu ω)
  -- `1_{⟦⊥, ρ⟧} = 1_{⟦⊥, u⟧} - ∑ s, 1_{(s, u] × {ρ = s}}`
  let J : SimpleProcess ℝ 𝓕 := .ofFamily S id (fun _ ↦ u) (fun s ↦ {ω | ρ ω = s}.indicator 1) hSu
    (fun s _ ↦ stronglyMeasurable_one.indicator
      (hρ.measurableSet_eq_of_countable_range hfin.countable s))
    ⟨1, fun s _ ω ↦ (norm_indicator_le_norm_self _ _).trans (by simp)⟩
  refine ⟨(ElementaryPredictableSet.singletonBotProd .univ).indicator 1 +
    (ElementaryPredictableSet.IocProd ⊥ u .univ).indicator 1 - J, fun t ω ↦ ?_, fun X t ω ↦ ?_⟩
  all_goals obtain ⟨r, hr⟩ :=
    WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top (hu ω))
  all_goals have hru : r ≤ u := WithTop.coe_le_coe.1 (hr ▸ hu ω)
  · rw [SimpleProcess.coe_sub, SimpleProcess.coe_add]
    simp only [J, Pi.sub_apply, Pi.add_apply, SimpleProcess.ofFamily_apply]
    rw [Finset.sum_eq_single_of_mem r (hS ω r hr.symm) fun s _ hs ↦ by simp [← hr, hs.symm]]
    rcases eq_or_ne t ⊥ with rfl | ht
    · simp
    · by_cases htr : t ≤ r
      · simp [ElementaryPredictableSet.indicator_apply, ← hr, ht, htr, htr.trans hru,
          bot_lt_iff_ne_bot]
      · by_cases htu : t ≤ u <;>
          simp [ElementaryPredictableSet.indicator_apply, ← hr, ht, htr, htu, not_le.1 htr,
            bot_lt_iff_ne_bot]
  · simp only [SimpleProcess.integral_sub_left, SimpleProcess.integral_add_left, Pi.sub_apply,
      Pi.add_apply, J, SimpleProcess.integral_ofFamily_apply,
      ElementaryPredictableSet.integral_indicator_apply]
    rw [Finset.sum_eq_single_of_mem r (hS ω r hr.symm) fun s _ hs ↦ by simp [← hr, hs.symm]]
    have hX : stoppedProcess X ρ t ω = X (min r t) ω := by
      rw [stoppedProcess, ← hr, ← WithTop.coe_min, WithTop.untopA, WithTop.untopD_coe, min_comm]
    simp [ElementaryPredictableSet.I_IocProd, ElementaryPredictableSet.set_IocProd, hX, ← hr]

/-- For a simple process `V` and a stopping time `ρ ≤ u` with finite range, the process
`1_{⟦⊥, ρ⟧} V` is simple, and its elementary integral is the stopped elementary integral of `V`. -/
private theorem exists_simpleProcess_stop [NormedAddCommGroup G] [NormedSpace ℝ G]
    {ρ : Ω → WithTop ι} (hρ : IsStoppingTime 𝓕 ρ) (hfin : (range ρ).Finite) {u : ι}
    (hu : ∀ ω, ρ ω ≤ u) (B : E →L[ℝ] F →L[ℝ] G) (X : ι → Ω → F) (V : SimpleProcess E 𝓕) :
    ∃ W : SimpleProcess E 𝓕,
      uncurry ⇑W = {p : ι × Ω | (p.1 : WithTop ι) ≤ ρ p.2}.indicator (uncurry ⇑V) ∧
        (W ●[B] X) = stoppedProcess (V ●[B] X) ρ := by
  classical
  obtain ⟨K, hK, hK_int⟩ := exists_simpleProcess_indicator_le (G := G) hρ hfin hu
  refine ⟨.map₂ (ContinuousLinearMap.lsmul ℝ ℝ) K V, ?_, ?_⟩
  · ext ⟨t, ω⟩
    simp [SimpleProcess.coe_map₂, hK, indicator_apply, uncurry]
  · rw [← SimpleProcess.integral_assoc (B₁ := ContinuousLinearMap.lsmul ℝ ℝ) (B₂ := B)
      (fun x y z ↦ by simp)]
    ext t ω
    rw [hK_int, SimpleProcess.integral_bot, Pi.zero_apply, sub_zero]

/-! ### Approximation of a stopping time -/

variable [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]

/-- A stopping time `τ` is approximated by stopping times `ρ n` with finite range, each bounded by a
time, such that `t ∧ ρ n` tends to `t ∧ τ` from above for every time `t`. -/
private theorem exists_seq_bounded_finite_range (hτ : IsStoppingTime 𝓕 τ) :
    ∃ ρ : ℕ → Ω → WithTop ι, (∀ n, IsStoppingTime 𝓕 (ρ n)) ∧ (∀ n, (range (ρ n)).Finite) ∧
      (∀ n, ∃ u : ι, ∀ ω, ρ n ω ≤ u) ∧
      ∀ (t : ι) ω, Tendsto (fun n ↦ min (t : WithTop ι) (ρ n ω)) atTop
        (𝓝[≥] min (t : WithTop ι) (τ ω)) := by
  obtain ⟨σ, hσ, hfin, -, hle, hlim⟩ := hτ.exists_seq_antitone_finite_range_tendsto
  obtain ⟨u, -, hu⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
  have h_eq (t : ι) (ω : Ω) :
      ∀ᶠ n in atTop, min (t : WithTop ι) (min (σ n ω) (u n)) = min (t : WithTop ι) (σ n ω) := by
    filter_upwards [hu.eventually_ge_atTop t] with n hn
    rw [min_comm (σ n ω), ← min_assoc, min_eq_left (WithTop.coe_le_coe.2 hn)]
  refine ⟨fun n ω ↦ min (σ n ω) (u n), fun n ↦ (hσ n).min_const (u n), fun n ↦ ?_,
    fun n ↦ ⟨u n, fun ω ↦ min_le_right _ _⟩, fun t ω ↦ tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩⟩
  · rw [range_comp' (min · (u n : WithTop ι)) (σ n)]
    exact (hfin n).image _
  · exact (tendsto_const_nhds.min (hlim ω)).congr' ((h_eq t ω).mono fun n hn ↦ hn.symm)
  · filter_upwards [h_eq t ω] with n hn
    exact hn ▸ min_le_min_left _ (hle n ω)

omit [OrderBot ι] [SecondCountableTopology ι] in
/-- If the times `t ∧ ρ n` converge to `t ∧ τ` from above, then a point `(t, ω)` is in `⟦⊥, ρ n⟧`
for large `n` if and only if it is in `⟦⊥, τ⟧`. -/
private theorem eventually_le_iff_le {α : Type*} {l : Filter α} {t : ι} {a : WithTop ι}
    {b : α → WithTop ι}
    (h_lim : Tendsto (fun n ↦ min (t : WithTop ι) (b n)) l (𝓝[≥] min (t : WithTop ι) a)) :
    ∀ᶠ n in l, (t : WithTop ι) ≤ b n ↔ (t : WithTop ι) ≤ a := by
  obtain ⟨hlim, hle⟩ := tendsto_nhdsWithin_iff.1 h_lim
  rcases le_or_gt (t : WithTop ι) a with h | h
  · filter_upwards [hle] with n hn
    exact iff_of_true ((min_eq_left h ▸ hn).trans (min_le_right _ _)) h
  · filter_upwards [hlim.eventually_lt_const (min_lt_iff.2 (.inr h))] with n hn
    exact iff_of_false (not_le.2 ((min_lt_iff.1 hn).resolve_left (lt_irrefl _))) (not_le.2 h)

section Limit

variable [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [IsFiniteMeasure P]

/-- The relation `X = Y^τ` passes to the limit in `ℳ²(G)`, jointly in `X`, in `Y` and in the random
time, if the times converge from above. -/
private theorem indist_stoppedProcess_of_tendsto {X Y : ℕ → SquareIntegrable G P 𝓕}
    {X' Y' : SquareIntegrable G P 𝓕} (hX : Tendsto X atTop (𝓝 X')) (hY : Tendsto Y atTop (𝓝 Y'))
    {ρ : ℕ → Ω → WithTop ι}
    (hρ : ∀ (t : ι) ω, Tendsto (fun n ↦ min (t : WithTop ι) (ρ n ω)) atTop
      (𝓝[≥] min (t : WithTop ι) (τ ω)))
    (h : ∀ n, X n ≡ᵐ[P] stoppedProcess (Y n) (ρ n)) : X' ≡ᵐ[P] stoppedProcess Y' τ := by
  obtain ⟨φ, hφ, hφX⟩ := hX.exists_subseq_ae_tendstoUniformly
  obtain ⟨ψ, hψ, hψY⟩ := (hY.comp hφ.tendsto_atTop).exists_subseq_ae_tendstoUniformly
  have hφψ : Tendsto (φ ∘ ψ) atTop atTop := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  filter_upwards [hφX, hψY, ae_all_iff.2 h] with ω hωX hωY hω t
  refine tendsto_nhds_unique ((hωX.tendsto_at t).comp hψ.tendsto_atTop) ?_
  obtain ⟨hlim, hle⟩ := tendsto_nhdsWithin_iff.1 (hρ t ω)
  -- the paths of `Y'` are right-continuous, and those of `Y` converge uniformly
  have h₁ : Tendsto (fun n ↦ stoppedProcess Y' (ρ (φ (ψ n))) t ω) atTop
      (𝓝 (stoppedProcess Y' τ t ω)) :=
    tendsto_stoppedValue_of_tendsto_of_le Y' (σ := fun n ω ↦ min (t : WithTop ι) (ρ (φ (ψ n)) ω))
      (τ := fun ω ↦ min (t : WithTop ι) (τ ω))
      (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)) (hlim.comp hφψ)
      (hφψ.eventually hle)
      (continuousWithinAt_Ioi_iff_Ici.1 ((Y'.isSquareIntegrable.isCadlag ω).isRightContinuous _))
  refine (tendsto_of_tendsto_of_dist h₁ ?_).congr fun n ↦ (hω (φ (ψ n)) t).symm
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (Metric.tendstoUniformly_iff.1 hωY ε hε)
  exact ⟨n₀, fun n hn ↦ by simpa [stoppedProcess] using hn₀ n hn _⟩

end Limit

/-! ### Stopping the integral -/

variable [MeasurableSpace ι] [OpensMeasurableSpace ι] {ν : Measure (ι × Ω)} [IsFiniteMeasure ν]
  [CompleteSpace F] [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  [IsFiniteMeasure P] [𝓕.IsComplete P] {M : ι → Ω → F} {B : E →L[ℝ] F →L[ℝ] G}
  (hM : IsSquareIntegrable M 𝓕 P)
  (hν : ∀ u v, u ≤ v → ∀ A, MeasurableSet[𝓕 u] A →
    ∫⁻ ω in A, ‖M v ω - M u ω‖ₑ ^ 2 ∂P ≤ ν (Ioc u v ×ˢ A))

include hν

/-- **Stopping the integral is stopping the integrand**: `(∫ B(V, dM))^τ` is indistinguishable from
`∫ B(1_{⟦⊥, τ⟧} V, dM)`. -/
theorem stoppedProcess_stochasticIntegralL2_eq_indicatorCLM (hτ : IsStoppingTime 𝓕 τ)
    (V : L2Predictable E 𝓕 ν) :
    stoppedProcess (stochasticIntegralL2 B hM ν V) τ ≡ᵐ[P]
      stochasticIntegralL2 B hM ν
        (L2Predictable.indicatorCLM hτ.measurableSet_predictable_ge V) := by
  obtain ⟨ρ, hρ, hfin, hbdd, hρτ⟩ := exists_seq_bounded_finite_range hτ
  choose u hu using hbdd
  obtain ⟨x, hx, hxV⟩ := mem_closure_iff_seq_limit.1
    (SimpleProcess.denseRange_toL2Predictable (E := E) (𝓕 := 𝓕) (ν := ν) V)
  choose U hU using hx
  obtain rfl : (fun n ↦ SimpleProcess.toL2Predictable E 𝓕 ν (U n)) = x := funext hU
  choose W hW hW_int using fun n ↦ exists_simpleProcess_stop (hρ n) (hfin n) (hu n) B M (U n)
  have h_lim : Tendsto (fun n ↦ L2Predictable.indicatorCLM (hρ n).measurableSet_predictable_ge
      (SimpleProcess.toL2Predictable E 𝓕 ν (U n))) atTop
      (𝓝 (L2Predictable.indicatorCLM hτ.measurableSet_predictable_ge V)) := by
    refine (L2Predictable.tendsto_indicatorCLM (fun n ↦ (hρ n).measurableSet_predictable_ge)
      hτ.measurableSet_predictable_ge
      (.of_forall fun q ↦ eventually_le_iff_le (hρτ q.1 q.2)) V).congr_dist ?_
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
      (tendsto_iff_dist_tendsto_zero.1 hxV)
    rw [dist_comm, dist_eq_norm, ← map_sub, dist_eq_norm]
    exact L2Predictable.norm_indicatorCLM_apply_le _ _
  have hI := (stochasticIntegralL2 (E := E) B hM ν).continuous
  refine (indist_stoppedProcess_of_tendsto ((hI.tendsto _).comp h_lim) ((hI.tendsto _).comp hxV)
    hρτ fun n ↦ ?_).symm
  have h_class : L2Predictable.indicatorCLM (hρ n).measurableSet_predictable_ge
      (SimpleProcess.toL2Predictable E 𝓕 ν (U n)) = SimpleProcess.toL2Predictable E 𝓕 ν (W n) := by
    rw [SimpleProcess.toL2Predictable_apply, SimpleProcess.toL2Predictable_apply]
    exact L2Predictable.indicatorCLM_toL2Predictable _ _ _ _ _ (hW n)
  simp only [comp_apply, h_class, stochasticIntegralL2_toL2Predictable hM hν]
  filter_upwards [SimpleProcess.coeFn_integralL2ₗ (B := B) hM (W n),
    SimpleProcess.coeFn_integralL2ₗ (B := B) hM (U n)] with ω h₁ h₂ t
  rw [h₁ t, hW_int n]
  exact (h₂ _).symm

/-- The stopped isometric stochastic integral is, up to indistinguishability, a square-integrable
martingale. -/
theorem isAESquareIntegrable_stoppedProcess_stochasticIntegralL2 (hτ : IsStoppingTime 𝓕 τ)
    (V : L2Predictable E 𝓕 ν) :
    IsAESquareIntegrable (stoppedProcess (stochasticIntegralL2 B hM ν V) τ) 𝓕 P :=
  (SquareIntegrable.isSquareIntegrable _).isAESquareIntegrable.congr
    (stoppedProcess_stochasticIntegralL2_eq_indicatorCLM hM hν hτ V).symm

/-- **The distance between the integral and the stopped integral**: in `ℳ²(G)`, it is at most
`‖B‖ ‖1_{⟧τ, ∞⟦} V‖`, where the norm of the integrand is that of `L²(ν)`. -/
theorem norm_stochasticIntegralL2_sub_stoppedProcess_le (hτ : IsStoppingTime 𝓕 τ)
    (V : L2Predictable E 𝓕 ν)
    (h : IsAESquareIntegrable (stoppedProcess (stochasticIntegralL2 B hM ν V) τ) 𝓕 P) :
    ‖stochasticIntegralL2 B hM ν V - .mk (stoppedProcess (stochasticIntegralL2 B hM ν V) τ) h‖ ≤
      ‖B‖ * ‖L2Predictable.indicatorCLM hτ.measurableSet_predictable_lt V‖ := by
  have h_mk : SquareIntegrable.mk (stoppedProcess (stochasticIntegralL2 B hM ν V) τ) h =
      stochasticIntegralL2 B hM ν
        (L2Predictable.indicatorCLM hτ.measurableSet_predictable_lt.compl V) := by
    refine SquareIntegrable.ext ((SquareIntegrable.coeFn_mk _ h).trans ?_)
    convert stoppedProcess_stochasticIntegralL2_eq_indicatorCLM hM hν hτ V using 5
    simp [compl_ofPred]
  rw [h_mk, ← map_sub, sub_eq_of_eq_add (L2Predictable.indicatorCLM_add_compl _ V).symm]
  exact (stochasticIntegralL2 B hM ν).le_of_opNorm_le (norm_stochasticIntegralL2_le hM hν) _

/-- **Stopping the integrator is stopping the integrand**: if the stopped martingale `M^τ` is square
integrable, then the integral `V ↦ ∫ B(V, dM^τ)` is `V ↦ ∫ B(1_{⟦⊥, τ⟧} V, dM)`. -/
theorem stochasticIntegralL2_stoppedProcess (hτ : IsStoppingTime 𝓕 τ)
    (hMτ : IsSquareIntegrable (stoppedProcess M τ) 𝓕 P) :
    stochasticIntegralL2 (E := E) B hMτ ν =
      stochasticIntegralL2 B hM ν ∘L
        L2Predictable.indicatorCLM hτ.measurableSet_predictable_ge := by
  refine stochasticIntegralL2_unique hMτ _ fun V ↦ SquareIntegrable.ext ?_
  refine (stoppedProcess_stochasticIntegralL2_eq_indicatorCLM hM hν hτ _).symm.trans ?_
  rw [stochasticIntegralL2_toL2Predictable hM hν]
  filter_upwards [SimpleProcess.coeFn_integralL2ₗ (B := B) hM V,
    SimpleProcess.coeFn_integralL2ₗ (B := B) hMτ V] with ω h₁ h₂ t
  rw [h₂ t, ← SimpleProcess.stoppedProcess_integral]
  exact h₁ _

/-- **Stopping the integral is stopping the integrator**: if the stopped martingale `M^τ` is square
integrable, `(∫ B(V, dM))^τ` is indistinguishable from `∫ B(V, dM^τ)`. -/
theorem stoppedProcess_stochasticIntegralL2 (hτ : IsStoppingTime 𝓕 τ)
    (hMτ : IsSquareIntegrable (stoppedProcess M τ) 𝓕 P) (V : L2Predictable E 𝓕 ν) :
    stoppedProcess (stochasticIntegralL2 B hM ν V) τ ≡ᵐ[P] stochasticIntegralL2 B hMτ ν V := by
  rw [stochasticIntegralL2_stoppedProcess hM hν hτ hMτ]
  exact stoppedProcess_stochasticIntegralL2_eq_indicatorCLM hM hν hτ V

end TauCeti
