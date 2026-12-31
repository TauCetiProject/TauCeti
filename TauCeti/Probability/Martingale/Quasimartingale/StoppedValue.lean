/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.Stopping
public import TauCeti.Probability.Process.SimpleProcess.Basic
import TauCeti.MeasureTheory.Function.StronglyMeasurable.OperatorField
import TauCeti.MeasureTheory.Integral.Bochner.Fatou
import TauCeti.MeasureTheory.Measure.Continuity
import TauCeti.Probability.Process.HittingTime.Sampled
import TauCeti.Probability.Process.StoppedValue.Basic
import TauCeti.Probability.Process.StoppingApproximation
import TauCeti.Topology.Order.LeftRight

/-!
# Quasimartingales at stopping times

Let `X` be an adapted process with values in a real normed space `F`, integrable at the times
`t ≤ T`, and suppose that the elementary integrals at time `T` of the simple processes with values
in the unit ball of the dual of `F` have expectations at most `C`. This is the condition at `T` in
the definition of a quasimartingale; martingales with values in a Banach space satisfy it with
`C = 0`, since their elementary integrals have expectation zero. This file shows that the values of
`X` at stopping times `ρ ≤ T` are then integrable, with one bound for all of them:
`E‖X_ρ‖ ≤ E‖X_T‖ + C`. This holds without any regularity of the paths if `ρ` has countable range.
For a general `ρ` it holds if the order topology of the times is second countable and the paths are
almost surely right-continuous at the time `ρ`.

The estimate is first proved for finitely many times `d ≤ T` and pairwise disjoint events `A d`,
each known at time `d`: `∑ d, E[‖X_d‖; A d] ≤ E[‖X_T‖; ⋃ d, A d] + C`. Hold on `A d`, over the
interval `(d, T]`, the opposite of a functional `u_d` of norm at most `1`, known at time `d`, which
almost norms `X_d`. As the events are disjoint the heights do not add up, so this simple process
has values in the unit ball, and its elementary integral at `T` is `u_d X_d - u_d X_T` on `A d`. In
a Hilbert space one may take for `u_d` the direction of `X_d`; in a normed space a measurable
choice of almost norming functionals does the same work.

With `A d = {ρ = d}` this is the bound for the stopping times with countable range, on any linear
order with a least element. If the order topology is second countable, a general `ρ ≤ T` is a limit
from above of stopping times with finite range. If moreover the paths are almost surely
right-continuous at `ρ`, the values of `X` converge along these times, and Fatou's lemma concludes.

Applied to the first time of a finite set at which `‖X‖` exceeds `ε`, the bound gives a maximal
inequality along countable sets `S` of times `s ≤ T`: `ε P(∃ s ∈ S, ε < ‖X_s‖) ≤ E‖X_T‖ + C`. If
the order topology is second countable, almost every right-continuous path is thus bounded on
`(-∞, T]`.

The bound controls the running supremum of `X` up to a stopping time before which `X` is bounded:
if `‖X_s‖ ≤ a` for `s < ρ`, the supremum of `‖X‖` over the times `s ≤ T` with `s ≤ ρ` is at most
`a + ‖X_{ρ ∧ T}‖`, the size of a jump at `ρ` being the only thing which is not controlled by `a`.
The supremum need not be measurable, and it is this measurable majorant whose integral is bounded.

## Main statements

* `MeasureTheory.StronglyAdapted.sum_setIntegral_norm_le`: the estimate for disjoint events.
* `MeasureTheory.StronglyAdapted.integrable_and_integral_norm_stoppedValue_le_of_countable_range`:
  the bound at the stopping times with countable range, on any linear order with a least element.
* `MeasureTheory.StronglyAdapted.mul_measure_exists_lt_norm_le`: the maximal inequality along a
  countable set of times.
* `MeasureTheory.StronglyAdapted.ae_bddAbove_norm_image_Iic`: almost sure boundedness on `(-∞, T]`
  of right-continuous paths, for a second countable order topology on the times.
* `MeasureTheory.StronglyAdapted.integrable_and_integral_norm_le_of_tendsto_stoppedValue`: the
  bound for the almost sure limits of values at such stopping times.
* `MeasureTheory.StronglyAdapted.integrable_and_integral_norm_stoppedValue_le`: the bound at all
  stopping times `ρ ≤ T`, for a second countable order topology on the times and paths almost surely
  right-continuous at `ρ`.
* `MeasureTheory.StronglyAdapted.ae_iSup_eNorm_stoppedProcess_le_and_lintegral_le`: under the same
  assumptions at `ρ ∧ T`, if `‖X_s‖ ≤ a` for `s < ρ`, the supremum over `[⊥, T]` of the norm of the
  process stopped at `ρ` is almost surely at most `a + ‖X_{ρ ∧ T}‖`, and the integral of this
  majorant is at most `a P(Ω) + E‖X_T‖ + C`.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §10.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/HilbertSemimartingale/StoppedValue.lean` by Rémy Degenne, declarations
`IsQuasimartingale.integrable_and_integral_norm_le_of_finite` and
`IsQuasimartingale.integrable_and_integral_norm_stoppedValue_le`. There the process has values in a
Hilbert space and the first statement is for stopping times with finite range. The estimate for
disjoint events, the almost norming functionals, the maximal inequality and the bound for the
supremum are not in that file.
-/

public section

open MeasureTheory Filter Set TauCeti
open scoped ENNReal NNReal Topology TauCeti.SimpleProcess

namespace MeasureTheory.StronglyAdapted

variable {ι Ω F : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {𝓕 : Filtration ι mΩ} {P : Measure Ω} {X : ι → Ω → F} {T : ι} {C : ℝ}

/-- **The quasimartingale estimate on disjoint events.** Let `X` be an adapted process, integrable
at the times `t ≤ T`, such that the elementary integrals at `T` of the simple processes with values
in the unit ball of the dual have expectations at most `C`. For finitely many times `d ≤ T` and
pairwise disjoint events `A d`, each known at time `d`, the sum of the integrals of `‖X d‖` over
`A d` is at most the integral of `‖X T‖` over the union of the events, plus `C`. -/
theorem sum_setIntegral_norm_le (hX : StronglyAdapted 𝓕 X) (hint : ∀ t ≤ T, Integrable (X t) P)
    (hC : ∀ V : SimpleProcess (F →L[ℝ] ℝ) 𝓕, (∀ s ω, ‖V s ω‖ ≤ 1) → ∫ ω, (V ●L X) T ω ∂P ≤ C)
    {D : Finset ι} (hDT : ∀ d ∈ D, d ≤ T) {A : ι → Set Ω}
    (hA : ∀ d ∈ D, MeasurableSet[𝓕 d] (A d)) (hdisj : (D : Set ι).PairwiseDisjoint A) :
    ∑ d ∈ D, ∫ ω in A d, ‖X d ω‖ ∂P ≤ ∫ ω in ⋃ d ∈ D, A d, ‖X T ω‖ ∂P + C := by
  have hA' (d : ι) (hd : d ∈ D) : MeasurableSet (A d) := 𝓕.le d _ (hA d hd)
  have hlim : Tendsto (fun c : ℝ ↦ c * ∑ d ∈ D, ∫ ω in A d, ‖X d ω‖ ∂P) (𝓝[<] 1)
      (𝓝 (∑ d ∈ D, ∫ ω in A d, ‖X d ω‖ ∂P)) := by
    simpa using ((continuous_mul_const _).tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun c (hc : c < 1) ↦ ?_)
  choose u hu hu1 using fun d ↦
    (hX d).exists_stronglyMeasurable_strongDual_almost_norming hc
  obtain ⟨V, -, hV1, hV⟩ := SimpleProcess.exists_eq_sum_indicator_and_norm_le_of_disjoint
    (𝓕 := 𝓕) (F := F) (G := ℝ) hDT (v := fun d ↦ (A d).indicator (-u d))
    (fun d hd ↦ (hu d).neg.indicator (hA d hd)) zero_le_one
    (fun d _ ω ↦ (norm_indicator_le_norm_self _ _).trans (by simpa using (hu1 d ω).1))
    (hdisj.mono fun _ ↦ support_indicator_subset)
  have hint' (d : ι) (hd : d ∈ D) : Integrable (fun ω ↦ c * ‖X d ω‖ - ‖X T ω‖) P :=
    ((hint d (hDT d hd)).norm.const_mul c).sub (hint T le_rfl).norm
  have hle : ∑ d ∈ D, ∫ ω in A d, (c * ‖X d ω‖ - ‖X T ω‖) ∂P ≤ C := by
    calc ∑ d ∈ D, ∫ ω in A d, (c * ‖X d ω‖ - ‖X T ω‖) ∂P
        = ∫ ω, ∑ d ∈ D, (A d).indicator (fun ω ↦ c * ‖X d ω‖ - ‖X T ω‖) ω ∂P := by
          rw [integral_finsetSum _ fun d hd ↦ (hint' d hd).indicator (hA' d hd)]
          exact Finset.sum_congr rfl fun d hd ↦ (integral_indicator (hA' d hd)).symm
      _ ≤ ∫ ω, (V ●L X) T ω ∂P := by
          refine integral_mono (integrable_finsetSum _ fun d hd ↦
            (hint' d hd).indicator (hA' d hd)) (memLp_one_iff_integrable.1
              (V.memLp_integral_apply fun s hs ↦ memLp_one_iff_integrable.2 (hint s hs)))
            fun ω ↦ ?_
          rw [SimpleProcess.integralEval, hV]
          refine Finset.sum_le_sum fun d hd ↦ ?_
          rw [min_self, min_eq_left (hDT d hd), ContinuousLinearMap.id_apply]
          by_cases hω : ω ∈ A d
          · have h1 := (hu1 d ω).2
            have h2 := (Real.le_norm_self _).trans ((u d ω).le_of_opNorm_le (hu1 d ω).1 (X T ω))
            simp only [indicator_of_mem hω, Pi.neg_apply, neg_apply, map_sub]
            linarith
          · simp [hω]
      _ ≤ C := hC V hV1
  have hUnion : ∫ ω in ⋃ d ∈ D, A d, ‖X T ω‖ ∂P = ∑ d ∈ D, ∫ ω in A d, ‖X T ω‖ ∂P :=
    integral_biUnion_finset D hA' hdisj fun d _ ↦ (hint T le_rfl).norm.integrableOn
  rw [hUnion, Finset.mul_sum, ← sub_le_iff_le_add', ← Finset.sum_sub_distrib]
  refine le_of_eq_of_le (Finset.sum_congr rfl fun d hd ↦ ?_) hle
  rw [integral_sub ((hint d (hDT d hd)).norm.const_mul c).integrableOn
    (hint T le_rfl).norm.integrableOn, integral_const_mul]

/-- **A quasimartingale at a stopping time with countable range.** Let `X` be an adapted process,
integrable at the times `t ≤ T`, such that the elementary integrals at `T` of the simple processes
with values in the unit ball of the dual have expectations at most `C`. At a stopping time `ρ` with
countable range and almost surely at most `T`, the value `X_ρ` is integrable and
`E‖X_ρ‖ ≤ E‖X_T‖ + C`. No topology on the times is needed. -/
theorem integrable_and_integral_norm_stoppedValue_le_of_countable_range
    (hX : StronglyAdapted 𝓕 X) (hint : ∀ t ≤ T, Integrable (X t) P)
    (hC : ∀ V : SimpleProcess (F →L[ℝ] ℝ) 𝓕, (∀ s ω, ‖V s ω‖ ≤ 1) → ∫ ω, (V ●L X) T ω ∂P ≤ C)
    {ρ : Ω → WithTop ι} (hρ : IsStoppingTime 𝓕 ρ) (hc : (range ρ).Countable)
    (hρT : ∀ᵐ ω ∂P, ρ ω ≤ T) :
    Integrable (stoppedValue X ρ) P ∧
      ∫ ω, ‖stoppedValue X ρ ω‖ ∂P ≤ ∫ ω, ‖X T ω‖ ∂P + C := by
  let R : Set ι := {i | i ≤ T ∧ (i : WithTop ι) ∈ range ρ}
  have hR : R.Countable := (hc.preimage WithTop.coe_injective).mono fun i hi ↦ hi.2
  have hmeas (i : ι) : MeasurableSet[𝓕 i] {ω | ρ ω = i} :=
    hρ.measurableSet_eq_of_countable_range hc i
  have hdisj (s : Set ι) : s.PairwiseDisjoint fun i ↦ {ω | ρ ω = i} := fun i _ j _ hij ↦
    disjoint_left.2 fun ω hi hj ↦ hij (WithTop.coe_injective (hi.symm.trans hj))
  have hC0 : 0 ≤ C := by simpa using hC 0 (by simp)
  have hsm : AEStronglyMeasurable (stoppedValue X ρ) P :=
    ((hX.stronglyMeasurable_stoppedValue_of_countable_range hρ hc).mono
      hρ.measurableSpace_le).aestronglyMeasurable
  have hcover : ∀ᵐ ω ∂P, ω ∈ ⋃ i ∈ R, {ω | ρ ω = i} := by
    filter_upwards [hρT] with ω hω
    obtain ⟨i, hi⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top hω)
    exact mem_biUnion (x := i) ⟨WithTop.coe_le_coe.1 (hi.trans_le hω), ω, hi.symm⟩ hi.symm
  have hle : ∫⁻ ω, ‖stoppedValue X ρ ω‖ₑ ∂P ≤ ENNReal.ofReal (∫ ω, ‖X T ω‖ ∂P + C) := by
    rw [← Measure.restrict_eq_self_of_ae_mem hcover, lintegral_biUnion hR
      (fun i _ ↦ 𝓕.le i _ (hmeas i)) (hdisj R), Measure.restrict_eq_self_of_ae_mem hcover]
    refine CompleteLattice.summable.tsum_le_of_sum_le fun s ↦ ?_
    have hsT : ∀ d ∈ s.map (Function.Embedding.subtype _), d ≤ T := by
      simp only [Finset.mem_map]
      rintro _ ⟨i, -, rfl⟩
      exact i.property.1
    calc ∑ i ∈ s, ∫⁻ ω in {ω | ρ ω = (i : ι)}, ‖stoppedValue X ρ ω‖ₑ ∂P
        = ∑ d ∈ s.map (Function.Embedding.subtype _),
            ENNReal.ofReal (∫ ω in {ω | ρ ω = d}, ‖X d ω‖ ∂P) := by
          rw [Finset.sum_map]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Function.Embedding.subtype_apply,
            ofReal_integral_norm_eq_lintegral_eNorm (hint i i.property.1).integrableOn]
          exact setLIntegral_congr_fun (𝓕.le _ _ (hmeas i)) fun ω hω ↦ by
            rw [stoppedValue_of_eq hω]
      _ ≤ ENNReal.ofReal (∫ ω, ‖X T ω‖ ∂P + C) := by
          rw [← ENNReal.ofReal_sum_of_nonneg fun d _ ↦ integral_nonneg fun _ ↦ norm_nonneg _]
          refine ENNReal.ofReal_le_ofReal ((hX.sum_setIntegral_norm_le hint hC hsT
            (fun d _ ↦ hmeas d) (hdisj _)).trans (add_le_add_left ?_ C))
          exact setIntegral_le_integral (hint T le_rfl).norm (ae_of_all _ fun _ ↦ norm_nonneg _)
  refine ⟨⟨hsm, hle.trans_lt ENNReal.ofReal_lt_top⟩, ?_⟩
  rw [integral_norm_eq_lintegral_eNorm hsm]
  exact ENNReal.toReal_le_of_le_ofReal
    (add_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) hC0) hle

/-- **Maximal inequality for quasimartingales.** Let `X` be an adapted process, integrable at the
times `t ≤ T`, such that the elementary integrals at `T` of the simple processes with values in the
unit ball of the dual have expectations at most `C`. Then, for every countable set `S` of times
`s ≤ T`, `ε P(∃ s ∈ S, ε < ‖X_s‖) ≤ E‖X_T‖ + C`. No topology on the times is needed. -/
theorem mul_measure_exists_lt_norm_le
    (hX : StronglyAdapted 𝓕 X) (hint : ∀ t ≤ T, Integrable (X t) P)
    (hC : ∀ V : SimpleProcess (F →L[ℝ] ℝ) 𝓕, (∀ s ω, ‖V s ω‖ ≤ 1) → ∫ ω, (V ●L X) T ω ∂P ≤ C)
    (ε : ℝ≥0) {S : Set ι} (hS : S.Countable) (hST : S ⊆ Iic T) :
    ε * P {ω | ∃ s ∈ S, ε < ‖X s ω‖} ≤ ENNReal.ofReal (∫ ω, ‖X T ω‖ ∂P + C) := by
  refine mul_measure_exists_mem_le_of_forall_finset hS fun D hD ↦ ?_
  -- stop at the first time of `D` at which the norm exceeds `ε`, and at `T` if there is none
  set σ := sampledHit (fun s ω ↦ ‖X s ω‖) (Ioi (ε : ℝ)) D with hσ
  have hσs : IsStoppingTime 𝓕 σ :=
    Adapted.isStoppingTime_sampledHit (fun s ↦ (hX s).norm.measurable) measurableSet_Ioi D
  obtain ⟨hρ, hle⟩ := hX.integrable_and_integral_norm_stoppedValue_le_of_countable_range hint hC
    (hσs.min_const T) (((finite_range_sampledHit _ _ D).image (min · (T : WithTop ι))).subset
      (by rintro _ ⟨ω, rfl⟩; exact ⟨_, ⟨ω, rfl⟩, rfl⟩)).countable
    (ae_of_all _ fun ω ↦ min_le_right _ _)
  calc ε * P {ω | ∃ s ∈ D, ε < ‖X s ω‖}
      ≤ ε * P {ω | ε ≤ ‖stoppedValue X (fun ω ↦ min (σ ω) T) ω‖ₑ} := by
        gcongr with ω
        rintro ⟨s, hs, hsω⟩
        obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1
          (mt sampledHit_eq_top_iff.1 fun h ↦ h s hs hsω : σ ω ≠ ⊤)
        obtain ⟨htD, htε, -⟩ := sampledHit_eq_coe_iff.1 (hσ ▸ ht.symm)
        rw [stoppedValue_of_eq (i := t)
          (by rw [← ht, min_eq_left (WithTop.coe_le_coe.2 (hST (hD htD)))])]
        exact ENNReal.coe_le_coe.2 (le_of_lt htε)
    _ ≤ ∫⁻ ω, ‖stoppedValue X (fun ω ↦ min (σ ω) T) ω‖ₑ ∂P :=
        mul_meas_ge_le_lintegral₀ hρ.aestronglyMeasurable.eNorm _
    _ ≤ ENNReal.ofReal (∫ ω, ‖X T ω‖ ∂P + C) := by
        rw [← ofReal_integral_norm_eq_lintegral_eNorm hρ]
        gcongr

/-- **Limits of values of a quasimartingale at stopping times.** Let `X` be an adapted process,
integrable at the times `t ≤ T`, such that the elementary integrals at `T` of the simple processes
with values in the unit ball of the dual have expectations at most `C`. If `Y` is the almost sure
limit, along a countably generated filter, of the values of `X` at stopping times with countable
range and almost surely at most `T`, then `Y` is integrable and `E‖Y‖ ≤ E‖X_T‖ + C`. -/
theorem integrable_and_integral_norm_le_of_tendsto_stoppedValue
    (hX : StronglyAdapted 𝓕 X) (hint : ∀ t ≤ T, Integrable (X t) P)
    (hC : ∀ V : SimpleProcess (F →L[ℝ] ℝ) 𝓕, (∀ s ω, ‖V s ω‖ ≤ 1) → ∫ ω, (V ●L X) T ω ∂P ≤ C)
    {κ : Type*} {l : Filter κ} [l.NeBot] [l.IsCountablyGenerated] {σ : κ → Ω → WithTop ι}
    (hσ : ∀ n, IsStoppingTime 𝓕 (σ n)) (hc : ∀ n, (range (σ n)).Countable)
    (hσT : ∀ n, ∀ᵐ ω ∂P, σ n ω ≤ T) {Y : Ω → F}
    (hY : ∀ᵐ ω ∂P, Tendsto (fun n ↦ stoppedValue X (σ n) ω) l (𝓝 (Y ω))) :
    Integrable Y P ∧ ∫ ω, ‖Y ω‖ ∂P ≤ ∫ ω, ‖X T ω‖ ∂P + C := by
  have h (n : κ) := hX.integrable_and_integral_norm_stoppedValue_le_of_countable_range hint hC
    (hσ n) (hc n) (hσT n)
  have hmeas : AEStronglyMeasurable Y P :=
    aestronglyMeasurable_of_tendsto_ae l (fun n ↦ (h n).1.aestronglyMeasurable) hY
  have hF : ∀ᶠ n in l, Integrable (fun ω ↦ ‖stoppedValue X (σ n) ω‖) P :=
    .of_forall fun n ↦ (h n).1.norm
  have hF0 : ∀ᶠ n in l, 0 ≤ᵐ[P] fun ω ↦ ‖stoppedValue X (σ n) ω‖ :=
    .of_forall fun n ↦ ae_of_all _ fun ω ↦ norm_nonneg _
  have hlim := hY.mono fun ω hω ↦ hω.norm
  have hD := Frequently.of_forall (f := l) fun n ↦ (h n).2
  exact ⟨(integrable_norm_iff hmeas).1 (integrable_of_tendsto_of_integral_le hF hF0 hlim hD),
    integral_le_of_tendsto_of_integral_le hF hF0 hlim hD⟩

variable [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]

/-- **Right-continuous quasimartingales have locally bounded paths.** Let `X` be an adapted process,
integrable at the times `t ≤ T`, such that the elementary integrals at `T` of the simple processes
with values in the unit ball of the dual have expectations at most `C`. If almost every path of `X`
is right-continuous at the times `t < T`, then almost every path is bounded on `(-∞, T]`. -/
theorem ae_bddAbove_norm_image_Iic
    (hX : StronglyAdapted 𝓕 X) (hint : ∀ t ≤ T, Integrable (X t) P)
    (hC : ∀ V : SimpleProcess (F →L[ℝ] ℝ) 𝓕, (∀ s ω, ‖V s ω‖ ≤ 1) → ∫ ω, (V ●L X) T ω ∂P ≤ C)
    (hrc : ∀ᵐ ω ∂P, ∀ t < T, ContinuousWithinAt (X · ω) (Ioi t) t) :
    ∀ᵐ ω ∂P, BddAbove ((fun t ↦ ‖X t ω‖) '' Iic T) := by
  obtain ⟨S, hSc, hST, hS⟩ :=
    TopologicalSpace.exists_countable_subset_Iic_exists_mem_lt (α := ℝ) T
  -- almost every path is bounded along the countable set `S`
  have hb : ∀ᵐ ω ∂P, ∃ n : ℕ, ∀ s ∈ S, ‖X s ω‖ ≤ n := by
    rw [ae_iff]
    by_contra h0
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt h0
      (ENNReal.ofReal_ne_top (r := ∫ ω, ‖X T ω‖ ∂P + C))
    refine (hn.trans_le (le_trans ?_ (hX.mul_measure_exists_lt_norm_le hint hC n hSc hST))).false
    rw [ENNReal.coe_natCast]
    gcongr
    exact fun hω ↦ by push Not at hω; exact hω n
  filter_upwards [hb, hrc] with ω ⟨n, hn⟩ hω
  refine ⟨n, forall_mem_image.2 fun t ht ↦ not_lt.1 fun hlt ↦ ?_⟩
  obtain ⟨s, hs, hns⟩ := hS (fun t ht ↦ (hω t ht).norm) ht hlt
  exact (hn s hs).not_gt hns

/-- **A quasimartingale at a bounded stopping time.** Let `X` be an adapted process,
integrable at the times `t ≤ T`, such that the elementary integrals at `T` of the simple processes
with values in the unit ball of the dual have expectations at most `C`. Let `ρ` be a stopping time
almost surely at most `T`, such that almost every path of `X` is right-continuous at the time `ρ`.
Then the value `X_ρ` is integrable and `E‖X_ρ‖ ≤ E‖X_T‖ + C`. -/
theorem integrable_and_integral_norm_stoppedValue_le
    (hX : StronglyAdapted 𝓕 X) (hint : ∀ t ≤ T, Integrable (X t) P)
    (hC : ∀ V : SimpleProcess (F →L[ℝ] ℝ) 𝓕, (∀ s ω, ‖V s ω‖ ≤ 1) → ∫ ω, (V ●L X) T ω ∂P ≤ C)
    {ρ : Ω → WithTop ι} (hρ : IsStoppingTime 𝓕 ρ) (hρT : ∀ᵐ ω ∂P, ρ ω ≤ T)
    (hrc : ∀ᵐ ω ∂P, ContinuousWithinAt (X · ω) (Ici (ρ ω).untopA) (ρ ω).untopA) :
    Integrable (stoppedValue X ρ) P ∧
      ∫ ω, ‖stoppedValue X ρ ω‖ ∂P ≤ ∫ ω, ‖X T ω‖ ∂P + C := by
  -- `ρ` is almost surely the limit from above of finite-range stopping times bounded by `T`
  obtain ⟨σ, hσ, hc, -, hρσ, hσT, hlim⟩ :=
    (hρ.min_const T).exists_seq_antitone_finite_range_tendsto_of_le_const fun ω ↦ min_le_right _ _
  refine hX.integrable_and_integral_norm_le_of_tendsto_stoppedValue hint hC hσ
    (fun n ↦ (hc n).countable) (fun n ↦ ae_of_all _ (hσT n)) (l := atTop) ?_
  filter_upwards [hρT, hrc] with ω hω hωrc
  exact tendsto_stoppedValue_of_tendsto_of_le X (ne_top_of_le_ne_top WithTop.coe_ne_top hω)
    (by simpa only [min_eq_left hω] using hlim ω)
    (.of_forall fun n ↦ (min_eq_left hω).ge.trans (hρσ n ω)) hωrc

/-- **The supremum of a quasimartingale up to a stopping time.** Let `X` be an adapted process,
integrable at the times `t ≤ T`, such that the elementary integrals at `T` of the simple processes
with values in the unit ball of the dual have expectations at most `C`. Let `ρ` be a stopping time
before which `X` is almost surely bounded by `a`, such that almost every path of `X` is
right-continuous at the time `ρ ∧ T`. The supremum over the times `s ≤ T` of the norm of `X` stopped
at `ρ` is almost surely at most `a + ‖X_{ρ ∧ T}‖`, where `X_{ρ ∧ T}` is integrable, and the integral
of this majorant is at most `a P(Ω) + E‖X_T‖ + C`. The supremum itself need not be measurable. -/
theorem ae_iSup_eNorm_stoppedProcess_le_and_lintegral_le
    (hX : StronglyAdapted 𝓕 X) (hint : ∀ t ≤ T, Integrable (X t) P)
    (hC : ∀ V : SimpleProcess (F →L[ℝ] ℝ) 𝓕, (∀ s ω, ‖V s ω‖ ≤ 1) → ∫ ω, (V ●L X) T ω ∂P ≤ C)
    {ρ : Ω → WithTop ι} (hρ : IsStoppingTime 𝓕 ρ)
    (hrc : ∀ᵐ ω ∂P, ContinuousWithinAt (X · ω) (Ici (min (ρ ω) T).untopA) (min (ρ ω) T).untopA)
    {a : ℝ≥0∞} (ha : ∀ᵐ ω ∂P, ∀ s : ι, s < ρ ω → ‖X s ω‖ₑ ≤ a) :
    (∀ᵐ ω ∂P, ⨆ s ≤ T, ‖MeasureTheory.stoppedProcess X ρ s ω‖ₑ ≤
        a + ‖stoppedValue X (fun ω ↦ min (ρ ω) T) ω‖ₑ) ∧
      Integrable (stoppedValue X fun ω ↦ min (ρ ω) T) P ∧
      ∫⁻ ω, a + ‖stoppedValue X (fun ω ↦ min (ρ ω) T) ω‖ₑ ∂P ≤
        a * P univ + ENNReal.ofReal (∫ ω, ‖X T ω‖ ∂P + C) := by
  obtain ⟨hint', hle⟩ := hX.integrable_and_integral_norm_stoppedValue_le hint hC
    (hρ.min_const T) (ae_of_all _ fun ω ↦ min_le_right _ _) hrc
  refine ⟨ha.mono fun ω hω ↦ iSup_eNorm_stoppedProcess_le_add hω, hint', ?_⟩
  rw [lintegral_add_left measurable_const, lintegral_const,
    ← ofReal_integral_norm_eq_lintegral_eNorm hint']
  gcongr

end MeasureTheory.StronglyAdapted
