/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.Stopping
public import Mathlib.Topology.Order.Cadlag
public import TauCeti.Probability.Process.SimpleProcess.Basic
import TauCeti.MeasureTheory.Function.StronglyMeasurable.OperatorField
import TauCeti.Probability.Process.StoppedValue
import TauCeti.Probability.Process.StoppingApproximation

/-!
# Quasimartingales at stopping times

Let `X` be an adapted process with values in a real normed space `F`, integrable at the times
`t ≤ T`, and suppose that the elementary integrals at time `T` of the simple processes with values
in the unit ball of the dual of `F` have expectations at most `C`. This is the condition at `T` in
the definition of a quasimartingale; martingales with values in a Banach space satisfy it with
`C = 0`, since their elementary integrals have expectation zero. This file shows that the values of
`X` at the stopping times `ρ ≤ T` are then integrable, with one bound for all of them:
`E‖X_ρ‖ ≤ E‖X_T‖ + C`.

The estimate is first proved for finitely many times `d ≤ T` and pairwise disjoint events `A d`,
each known at time `d`: `∑ d, E[‖X_d‖; A d] ≤ E[‖X_T‖; ⋃ d, A d] + C`. Hold on `A d`, over the
interval `(d, T]`, the opposite of a functional `u_d` of norm at most `1`, known at time `d`, which
almost norms `X_d`. As the events are disjoint the heights do not add up, so this simple process
has values in the unit ball, and its elementary integral at `T` is `u_d X_d - u_d X_T` on `A d`. In
a Hilbert space one may take for `u_d` the direction of `X_d`; in a normed space a measurable
choice of almost norming functionals does the same work.

With `A d = {ρ = d}` this is the bound for the stopping times with countable range, on any linear
order. If the paths are right-continuous, a general `ρ ≤ T` is a limit from above of stopping times
with finite range, and Fatou's lemma concludes.

The bound controls the running supremum of `X` up to a stopping time before which `X` is bounded:
if `‖X_s‖ ≤ a` for `s < ρ`, the supremum of `‖X‖` over the times `s ≤ T` with `s ≤ ρ` is at most
`a + ‖X_{ρ ∧ T}‖`, the size of a jump at `ρ` being the only thing which is not controlled by `a`.

## Main statements

* `MeasureTheory.StronglyAdapted.sum_setIntegral_norm_le`: the estimate for disjoint events.
* `MeasureTheory.StronglyAdapted.integrable_and_integral_norm_stoppedValue_le_of_countable_range`:
  the bound at the stopping times with countable range, on any linear order.
* `MeasureTheory.StronglyAdapted.integrable_and_integral_norm_le_of_tendsto_stoppedValue`: the
  bound for the almost sure limits of values at such stopping times.
* `MeasureTheory.StronglyAdapted.integrable_and_integral_norm_stoppedValue_le`: the bound at all
  stopping times `ρ ≤ T`, for right-continuous paths.
* `MeasureTheory.StronglyAdapted.lintegral_iSup_enorm_stoppedProcess_le`: the bound for the
  supremum over `[⊥, T]` of the norm of the process stopped at `ρ`.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §10.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/HilbertSemimartingale/StoppedValue.lean` by Rémy Degenne, declarations
`IsQuasimartingale.integrable_and_integral_norm_le_of_finite` and
`IsQuasimartingale.integrable_and_integral_norm_stoppedValue_le`. There the process has values in a
Hilbert space and the first statement is for stopping times with finite range. The estimate for
disjoint events, the almost norming functionals and the bound for the supremum are not in that file.
-/

public section

open MeasureTheory Filter Set TauCeti
open scoped ENNReal Topology TauCeti.SimpleProcess

namespace MeasureTheory.StronglyAdapted

variable {ι Ω F : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {𝓕 : Filtration ι mΩ} {P : Measure Ω} {X : ι → Ω → F} {T : ι} {C : ℝ}

/-- The sum of a finitely supported function on pairs which is supported on the pairs `(d, T)`,
`d ∈ D`, as a sum over `D`. -/
private theorem sum_onFinset_image_prodMk {ι α M : Type*} [DecidableEq ι] [Zero α]
    [AddCommMonoid M] {D : Finset ι} {T : ι} {f : ι × ι → α} {v : ι → α}
    (hmem : ∀ p, f p ≠ 0 → p ∈ D.image fun d ↦ (d, T)) (hf : ∀ d ∈ D, f (d, T) = v d)
    (g : ι × ι → α → M) (hg : ∀ p, g p 0 = 0) :
    (Finsupp.onFinset _ f hmem).sum g = ∑ d ∈ D, g (d, T) (v d) := by
  rw [Finsupp.onFinset_sum hmem hg, Finset.sum_image fun _ _ _ _ h ↦ congrArg Prod.fst h]
  exact Finset.sum_congr rfl fun d hd ↦ by rw [hf d hd]

/-- Heights `v d` held on the intervals `(d, T]`, at most one of which is nonzero at each `ω`, form
a simple process with values in the unit ball if each of them has values in the unit ball. -/
private theorem exists_simpleProcess_of_disjoint {D : Finset ι} (hDT : ∀ d ∈ D, d ≤ T)
    {v : ι → Ω → F →L[ℝ] ℝ} (hv : ∀ d ∈ D, StronglyMeasurable[𝓕 d] (v d))
    (hv1 : ∀ d ∈ D, ∀ ω, ‖v d ω‖ ≤ 1)
    (hdisj : ∀ ω, ∀ d ∈ D, ∀ d' ∈ D, d' ≠ d → v d ω ≠ 0 → v d' ω = 0) :
    ∃ V : SimpleProcess (F →L[ℝ] ℝ) 𝓕, (∀ s ω, ‖V s ω‖ ≤ 1) ∧
      ∀ (X : ι → Ω → F) ω, (V ●L X) T ω = ∑ d ∈ D, v d ω (X T ω - X d ω) := by
  classical
  let f : ι × ι → Ω → F →L[ℝ] ℝ := fun p ↦ if p.1 ∈ D ∧ p.2 = T then v p.1 else 0
  have hf (p : ι × ι) (hp : f p ≠ 0) : p.1 ∈ D ∧ p.2 = T := by
    by_contra h
    exact hp (ite_eq_right h)
  have hfD (d : ι) (hd : d ∈ D) : f (d, T) = v d := ite_eq_left ⟨hd, rfl⟩
  have hmem (p : ι × ι) (hp : f p ≠ 0) : p ∈ D.image fun d ↦ (d, T) :=
    Finset.mem_image.2 ⟨p.1, (hf p hp).1, Prod.ext rfl (hf p hp).2.symm⟩
  let V : SimpleProcess (F →L[ℝ] ℝ) 𝓕 :=
    { valueBot := 0
      value := Finsupp.onFinset _ f hmem
      le_of_mem_support_value p hp := by
        obtain ⟨h1, h2⟩ := hf p (by simpa using hp)
        exact h2 ▸ hDT _ h1
      stronglyMeasurable_valueBot := stronglyMeasurable_const
      stronglyMeasurable_value' p hp := by
        have h := hf p (by simpa using hp)
        simpa [f, h] using hv _ h.1
      bounded_valueBot := ⟨0, by simp⟩
      bounded_value := ⟨1, fun p hp ω ↦ by
        have h := hf p (by simpa using hp)
        simpa [f, h] using hv1 _ h.1 ω⟩ }
  refine ⟨V, fun s ω ↦ ?_, fun X ω ↦ ?_⟩
  · rcases eq_or_ne s ⊥ with rfl | hs
    · simp [V]
    have hV : V s ω = ∑ d ∈ D, (Ioc d T).indicator (fun _ ↦ v d ω) s :=
      (V.apply_of_ne_bot hs ω).trans
        (sum_onFinset_image_prodMk hmem hfD (fun p v ↦ (Ioc p.1 p.2).indicator (fun _ ↦ v ω) s)
          (by simp))
    rw [hV]
    by_cases h : ∃ d ∈ D, v d ω ≠ 0
    · obtain ⟨d, hd, hd0⟩ := h
      rw [Finset.sum_eq_single_of_mem d hd fun d' hd' hne ↦ by
        simp [hdisj ω d hd d' hd' hne hd0]]
      exact (norm_indicator_le_norm_self _ _).trans (hv1 d hd ω)
    · push Not at h
      rw [Finset.sum_eq_zero fun d hd ↦ by simp [h d hd]]
      simp
  · rw [SimpleProcess.integralEval_apply]
    refine (sum_onFinset_image_prodMk hmem hfD
      (fun p v ↦ v ω (X (min p.2 T) ω - X (min p.1 T) ω)) (by simp)).trans ?_
    exact Finset.sum_congr rfl fun d hd ↦ by rw [min_self, min_eq_left (hDT d hd)]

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
  obtain ⟨V, hV1, hV⟩ := exists_simpleProcess_of_disjoint (𝓕 := 𝓕) hDT
    (v := fun d ↦ (A d).indicator (-u d))
    (fun d hd ↦ (hu d).neg.indicator (hA d hd))
    (fun d _ ω ↦ (norm_indicator_le_norm_self _ _).trans (by simpa using (hu1 d ω).1))
    (fun ω d hd d' hd' hne h ↦ indicator_of_notMem
      (fun h' ↦ (hdisj hd' hd hne).le_bot ⟨h', mem_of_indicator_ne_zero h⟩) _)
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
          rw [hV]
          refine Finset.sum_le_sum fun d _ ↦ ?_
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
            (fun d _ ↦ hmeas d) (hdisj _)).trans ?_)
          gcongr
          · exact ae_of_all _ fun _ ↦ norm_nonneg _
          · exact (hint T le_rfl).norm
          · exact Measure.restrict_le_self
  refine ⟨⟨hsm, hle.trans_lt ENNReal.ofReal_lt_top⟩, ?_⟩
  rw [integral_norm_eq_lintegral_eNorm hsm]
  exact ENNReal.toReal_le_of_le_ofReal
    (add_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) hC0) hle

/-- **Limits of values of a quasimartingale at stopping times.** Let `X` be an adapted process,
integrable at the times `t ≤ T`, such that the elementary integrals at `T` of the simple processes
with values in the unit ball of the dual have expectations at most `C`. If `Y` is the almost sure
limit of the values of `X` at stopping times with countable range and almost surely at most `T`,
then `Y` is integrable and `E‖Y‖ ≤ E‖X_T‖ + C`. -/
theorem integrable_and_integral_norm_le_of_tendsto_stoppedValue
    (hX : StronglyAdapted 𝓕 X) (hint : ∀ t ≤ T, Integrable (X t) P)
    (hC : ∀ V : SimpleProcess (F →L[ℝ] ℝ) 𝓕, (∀ s ω, ‖V s ω‖ ≤ 1) → ∫ ω, (V ●L X) T ω ∂P ≤ C)
    {σ : ℕ → Ω → WithTop ι} (hσ : ∀ n, IsStoppingTime 𝓕 (σ n)) (hc : ∀ n, (range (σ n)).Countable)
    (hσT : ∀ n, ∀ᵐ ω ∂P, σ n ω ≤ T) {Y : Ω → F}
    (hY : ∀ᵐ ω ∂P, Tendsto (fun n ↦ stoppedValue X (σ n) ω) atTop (𝓝 (Y ω))) :
    Integrable Y P ∧ ∫ ω, ‖Y ω‖ ∂P ≤ ∫ ω, ‖X T ω‖ ∂P + C := by
  have h (n : ℕ) := hX.integrable_and_integral_norm_stoppedValue_le_of_countable_range hint hC
    (hσ n) (hc n) (hσT n)
  have hmeas : AEStronglyMeasurable Y P :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (h n).1.aestronglyMeasurable) hY
  have hle : ∫⁻ ω, ‖Y ω‖ₑ ∂P ≤ ENNReal.ofReal (∫ ω, ‖X T ω‖ ∂P + C) := by
    calc ∫⁻ ω, ‖Y ω‖ₑ ∂P
        = ∫⁻ ω, liminf (fun n ↦ ‖stoppedValue X (σ n) ω‖ₑ) atTop ∂P :=
          lintegral_congr_ae (hY.mono fun ω hω ↦ hω.eNorm.liminf_eq.symm)
      _ ≤ liminf (fun n ↦ ∫⁻ ω, ‖stoppedValue X (σ n) ω‖ₑ ∂P) atTop :=
          lintegral_liminf_le' fun n ↦ (h n).1.aestronglyMeasurable.eNorm
      _ ≤ ENNReal.ofReal (∫ ω, ‖X T ω‖ ∂P + C) := by
          refine liminf_le_of_frequently_le' (Frequently.of_forall fun n ↦ ?_)
          rw [← ofReal_integral_norm_eq_lintegral_eNorm (h n).1]
          exact ENNReal.ofReal_le_ofReal (h n).2
  refine ⟨⟨hmeas, hle.trans_lt ENNReal.ofReal_lt_top⟩, ?_⟩
  rw [integral_norm_eq_lintegral_eNorm hmeas]
  exact ENNReal.toReal_le_of_le_ofReal
    ((integral_nonneg fun _ ↦ norm_nonneg _).trans (h 0).2) hle

variable [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]

/-- **A quasimartingale at a bounded stopping time.** Let `X` be an adapted process with almost
surely right-continuous paths, integrable at the times `t ≤ T`, such that the elementary integrals
at `T` of the simple processes with values in the unit ball of the dual have expectations at most
`C`. At a stopping time `ρ` almost surely at most `T`, the value `X_ρ` is integrable and
`E‖X_ρ‖ ≤ E‖X_T‖ + C`. -/
theorem integrable_and_integral_norm_stoppedValue_le
    (hX : StronglyAdapted 𝓕 X) (hint : ∀ t ≤ T, Integrable (X t) P)
    (hC : ∀ V : SimpleProcess (F →L[ℝ] ℝ) 𝓕, (∀ s ω, ‖V s ω‖ ≤ 1) → ∫ ω, (V ●L X) T ω ∂P ≤ C)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) {ρ : Ω → WithTop ι} (hρ : IsStoppingTime 𝓕 ρ)
    (hρT : ∀ᵐ ω ∂P, ρ ω ≤ T) :
    Integrable (stoppedValue X ρ) P ∧
      ∫ ω, ‖stoppedValue X ρ ω‖ ∂P ≤ ∫ ω, ‖X T ω‖ ∂P + C := by
  classical
  obtain ⟨S, hST, hSc, hS⟩ := exists_countable_subset_mem_closure_inter_Ici (Iic T)
  obtain ⟨e, rfl⟩ := hSc.exists_eq_range
    ((closure_nonempty_iff.1 ⟨T, hS T self_mem_Iic⟩).mono inter_subset_left)
  -- `σ n` is the least time in the finite set `D n` which is at least `ρ`
  let D (n : ℕ) : Finset ι := insert T ((Finset.range n).image e)
  let σ (n : ℕ) (ω : Ω) : WithTop ι := {d ∈ D n | ρ ω ≤ (d : ι)}.inf (↑)
  have hσle {n : ℕ} {ω : Ω} {d : ι} (hd : d ∈ D n) (h : ρ ω ≤ d) : σ n ω ≤ d :=
    Finset.inf_le (Finset.mem_filter.2 ⟨hd, h⟩)
  have hρσ (n : ℕ) (ω : Ω) : ρ ω ≤ σ n ω := Finset.le_inf fun d hd ↦ (Finset.mem_filter.1 hd).2
  have hσ (n : ℕ) : IsStoppingTime 𝓕 (σ n) := by
    intro i
    have h_eq : {ω | σ n ω ≤ i} = ⋃ d ∈ {d ∈ D n | d ≤ i}, {ω | ρ ω ≤ d} := by
      ext ω
      simp only [σ, mem_ofPred_eq, Finset.inf_le_iff (WithTop.coe_lt_top i), Finset.mem_filter,
        WithTop.coe_le_coe, mem_iUnion, exists_prop]
      grind
    rw [h_eq]
    exact Finset.measurableSet_biUnion _ fun d hd ↦ 𝓕.mono (Finset.mem_filter.1 hd).2 _ (hρ d)
  have hc (n : ℕ) : (range (σ n)).Countable := by
    refine (((D n).powerset.finite_toSet.image fun s ↦ s.inf (↑)).subset ?_).countable
    rintro _ ⟨ω, rfl⟩
    exact ⟨_, Finset.mem_coe.2 (Finset.mem_powerset.2 (Finset.filter_subset _ _)), rfl⟩
  have hlim (ω : Ω) (hω : ρ ω ≤ T) : Tendsto (σ · ω) atTop (𝓝 (ρ ω)) := by
    refine tendsto_order.2 ⟨fun b hb ↦ .of_forall fun n ↦ hb.trans_le (hρσ n ω), fun b hb ↦ ?_⟩
    obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hb)
    rw [← hx] at hb hω
    cases b with
    | top =>
      exact .of_forall fun n ↦ (hσle (d := T) (Finset.mem_insert_self _ _) (hx ▸ hω)).trans_lt
        (WithTop.coe_lt_top T)
    | coe b =>
      obtain ⟨_, hyb, ⟨k, rfl⟩, hxk⟩ := mem_closure_iff.1 (hS x (WithTop.coe_le_coe.1 hω))
        (Iio b) isOpen_Iio (WithTop.coe_lt_coe.1 hb)
      filter_upwards [eventually_gt_atTop k] with n hn
      exact (hσle (Finset.mem_insert_of_mem (Finset.mem_image_of_mem e (Finset.mem_range.2 hn)))
        (hx ▸ WithTop.coe_le_coe.2 hxk)).trans_lt (WithTop.coe_lt_coe.2 hyb)
  refine hX.integrable_and_integral_norm_le_of_tendsto_stoppedValue hint hC hσ hc
    (fun n ↦ hρT.mono fun ω hω ↦ hσle (Finset.mem_insert_self _ _) hω) ?_
  filter_upwards [hρT, hrc] with ω hω hωrc
  exact tendsto_stoppedValue_of_tendsto_of_le X (ne_top_of_le_ne_top WithTop.coe_ne_top hω)
    (hlim ω hω) (.of_forall fun n ↦ hρσ n ω) (continuousWithinAt_Ioi_iff_Ici.1 (hωrc _))

/-- **The supremum of a quasimartingale up to a stopping time.** Let `X` be as in
`integrable_and_integral_norm_stoppedValue_le` and let `ρ` be a stopping time before which `X` is
bounded by `a`. The supremum over the times `s ≤ T` of the norm of `X` stopped at `ρ` has
expectation at most `a P(Ω) + E‖X_T‖ + C`. The supremum need not be measurable: the bound is for its
upper integral. -/
theorem lintegral_iSup_enorm_stoppedProcess_le
    (hX : StronglyAdapted 𝓕 X) (hint : ∀ t ≤ T, Integrable (X t) P)
    (hC : ∀ V : SimpleProcess (F →L[ℝ] ℝ) 𝓕, (∀ s ω, ‖V s ω‖ ≤ 1) → ∫ ω, (V ●L X) T ω ∂P ≤ C)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) {ρ : Ω → WithTop ι} (hρ : IsStoppingTime 𝓕 ρ)
    {a : ℝ≥0∞} (ha : ∀ᵐ ω ∂P, ∀ s : ι, s < ρ ω → ‖X s ω‖ₑ ≤ a) :
    ∫⁻ ω, ⨆ s ≤ T, ‖MeasureTheory.stoppedProcess X ρ s ω‖ₑ ∂P ≤
      a * P univ + ENNReal.ofReal (∫ ω, ‖X T ω‖ ∂P + C) := by
  obtain ⟨hint', hle⟩ := hX.integrable_and_integral_norm_stoppedValue_le hint hC hrc
    (hρ.min_const T) (ae_of_all _ fun ω ↦ min_le_right _ _)
  calc ∫⁻ ω, ⨆ s ≤ T, ‖MeasureTheory.stoppedProcess X ρ s ω‖ₑ ∂P
      ≤ ∫⁻ ω, a + ‖stoppedValue X (fun ω ↦ min (ρ ω) T) ω‖ₑ ∂P := by
        refine lintegral_mono_ae (ha.mono fun ω hω ↦ iSup₂_le fun s hs ↦ ?_)
        rcases lt_or_ge (s : WithTop ι) (ρ ω) with h | h
        · rw [stoppedProcess_eq_of_le h.le]
          exact (hω s h).trans le_self_add
        · rw [stoppedProcess_eq_of_ge h, stoppedValue,
            min_eq_left (h.trans (WithTop.coe_le_coe.2 hs))]
          exact le_add_self
    _ = a * P univ + ENNReal.ofReal (∫ ω, ‖stoppedValue X (fun ω ↦ min (ρ ω) T) ω‖ ∂P) := by
        rw [lintegral_add_left measurable_const, lintegral_const,
          ofReal_integral_norm_eq_lintegral_eNorm hint']
    _ ≤ a * P univ + ENNReal.ofReal (∫ ω, ‖X T ω‖ ∂P + C) := by gcongr

end MeasureTheory.StronglyAdapted
