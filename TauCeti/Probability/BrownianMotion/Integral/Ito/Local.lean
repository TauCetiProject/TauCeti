/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.LocalProperty
public import Mathlib.Probability.StrongLaw
public import TauCeti.Probability.BrownianMotion.Integral.Energy.Localization
public import TauCeti.Probability.BrownianMotion.Integral.Ito.L2
public import TauCeti.Probability.BrownianMotion.Integral.Ito.Stopping
import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.Probability.BrownianMotion.Integral.Continuous
import TauCeti.Probability.BrownianMotion.Integral.Ito.Energy
import TauCeti.Probability.BrownianMotion.Integral.Progressive
import TauCeti.Probability.BrownianMotion.Predictable
import TauCeti.Probability.Martingale.Local.Congruence
import TauCeti.Probability.Martingale.Local.Plateau
import TauCeti.Probability.Process.Indistinguishable
import TauCeti.Probability.Process.Patching
import TauCeti.Probability.Process.StopIndicator
import TauCeti.Probability.Process.Stopping
import TauCeti.Probability.StrongLaw

/-!
# Local-martingale property and localized existence

`TauCeti.LocallyBrownianIntegrable ℱ P H` relaxes `TauCeti.BrownianIntegrable ℱ P H` to predictable
integrands with a.s. finite pathwise square energy on every finite horizon. Building on optional
stopping and localization stability (`TauCeti.Probability.IsItoIntegral.stoppedProcess`,
`stoppedProcess_indist`, `ite_Ioc`, `of_stoppedProcess`) and the `L²` theory
(`TauCeti.Probability.BrownianMotion.Integral.Ito.Isometry`,
`TauCeti.Probability.BrownianMotion.Integral.Ito.L2`), this module establishes:

* `TauCeti.Probability.IsItoIntegral.locally_martingale` and
  `TauCeti.Probability.IsItoIntegral.locally_martingale_sq_sub`: strongly progressive continuous Itô
  integrals `I` and their square-compensated brackets `I t ^ 2 - ∫ s, H s ^ 2 ∂timeMeasure t` are
  native local martingales on the raw filtration (whose real-valued compensator path continuity and
  monotonicity are in `TauCeti.LocallyBrownianIntegrable.ae_continuous_integral_sq_timeMeasure` and
  `TauCeti.LocallyBrownianIntegrable.ae_monotone_integral_sq_timeMeasure`);
* `TauCeti.Probability.IsItoIntegral.ae_forall_apply_eq_of_ae_eq_zero`: almost surely, an Itô
  integral is constant on every time interval on which its integrand vanishes almost everywhere;
* `TauCeti.Probability.IsItoIntegral.ae_forall_nonneg_of_eq_zero_of_neg`: a process
  `x + δ t + ∫₀ᵗ H dW` with `δ, x ≥ 0`, whose integrand vanishes where the process is negative, is
  nonnegative;
* `TauCeti.LocallyBrownianIntegrable.exists_isItoIntegral` and
  `TauCeti.Probability.IsFilteredPreBrownianReal.exists_isItoIntegral_of_isStronglyProgressive`:
  existence of a strongly progressive continuous local-martingale Itô integral for
  `LocallyBrownianIntegrable` integrands (and predictable representative for strongly progressive
  inputs), without path continuity of `W`;
* `TauCeti.Probability.IsItoIntegral.exists_isItoIntegral_truncation`: the Itô integrals of the
  truncated integrands converge in probability to the Itô integral;
* `TauCeti.Probability.IsFilteredPreBrownianReal.exists_isItoIntegral_comp`: existence of the Itô
  integral of `g (B)` for a locally bounded Borel function `g`, up to a predictable representative.

No completeness or right continuity of the filtration is assumed anywhere; transport of
`IsItoIntegral` to the completion and usual augmentation is in
`TauCeti.Probability.BrownianMotion.Integral.Ito.Filtration`.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §3.2.D.
* D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, third edition,
  Springer, 1999, Chapter IV, §2.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open Finset hiding Iic mem_Iic
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} {W H I J : ℝ≥0 → Ω → ℝ}

namespace Probability

/-! ### Local-martingale property and square compensation -/

namespace IsItoIntegral

private def energyStage (H : ℝ≥0 → Ω → ℝ) (k : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if (t : WithTop ℝ≥0) ≤ nnvolume.energyLocalizer H ((k : ℝ≥0) + 1) ω then
    nnvolume.finiteEnergyCutoff H t ω else 0

private theorem stoppedProcess_energyStage
    (hW : IsFilteredPreBrownianReal ℱ W P) (hI : IsItoIntegral ℱ P W H I) {k : ℕ}
    (hτ : IsStoppingTime ℱ (nnvolume.energyLocalizer H ((k : ℝ≥0) + 1)))
    (hHs : BrownianIntegrable ℱ P (energyStage H k)) :
    IsItoIntegral ℱ P W (energyStage H k)
      (MeasureTheory.stoppedProcess I (nnvolume.energyLocalizer H ((k : ℝ≥0) + 1))) := by
  let := (hW.hasLaw_eval 0).isProbabilityMeasure
  refine (hI.stoppedProcess hW hτ).congr_integrand hHs.isStronglyPredictable fun T ↦ ?_
  filter_upwards [ae_mem_Ioc_timeMeasure_prod P T,
    (Measure.quasiMeasurePreserving_snd (μ := timeMeasure T)
      (ν := P)).ae hI.locallyBrownianIntegrable.ae_accumulatedEnergy_lt_top] with p hpT hfin
  dsimp only [Function.uncurry, energyStage]
  have hcut : nnvolume.finiteEnergyCutoff H p.1 p.2 = H p.1 p.2 :=
    nnvolume.finiteEnergyCutoff_eqOn (hfin T) hpT.2
  rw [hcut]

/-- Every strongly progressive continuous Itô integral against a filtered pre-Brownian motion `W`
is a native local martingale on the raw filtration, without path continuity of `W` or moment
bounds. -/
theorem locally_martingale
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hI : IsItoIntegral ℱ P W H I) (hprog : IsStronglyProgressive ℱ I) :
    Locally (fun X ↦ Martingale X ℱ P) ℱ I P := by
  let := (hW.hasLaw_eval 0).isProbabilityMeasure
  let τ (k : ℕ) := nnvolume.energyLocalizer H ((k : ℝ≥0) + 1)
  have hτ_loc : IsLocalizingSequence ℱ τ P :=
    hI.locallyBrownianIntegrable.isLocalizingSequence_energyLocalizer
  have hHs (k : ℕ) : BrownianIntegrable ℱ P (energyStage H k) :=
    hI.isStronglyPredictable.brownianIntegrable_ite_le_energyLocalizer ((k : ℝ≥0) + 1)
  have hmart (k : ℕ) : Martingale (MeasureTheory.stoppedProcess I (τ k)) ℱ P :=
    (hI.stoppedProcess_energyStage hW (hτ_loc.isStoppingTime k) (hHs k)).martingale hW (hHs k)
      (hprog.stoppedProcess (hτ_loc.isStoppingTime k)).stronglyAdapted
  refine hprog.locally_martingale_of_ae_stopped_eq hτ_loc hmart fun k _ ↦ ?_
  rw [MeasureTheory.stopIndicator_eq_stoppedProcess fun ω ↦
    bot_le.trans_lt (nnvolume.energyLocalizer_pos H (by positivity) ω)]

/-- **Local-martingale Itô square compensation (quadratic variation bracket).** For any strongly
progressive Itô integral `I` of `H` against a filtered pre-Brownian motion `W`, the process
`I t ^ 2 - ∫ s, H s ^ 2 ∂timeMeasure t` is a native local martingale on the raw filtration,
without path continuity of `W`. -/
theorem locally_martingale_sq_sub
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hI : IsItoIntegral ℱ P W H I) (hprog : IsStronglyProgressive ℱ I) :
    Locally (fun X ↦ Martingale X ℱ P) ℱ
      (fun t ω ↦ I t ω ^ 2 - ∫ s, H s ω ^ 2 ∂timeMeasure t) P := by
  let := (hW.hasLaw_eval 0).isProbabilityMeasure
  let τ (k : ℕ) := nnvolume.energyLocalizer H ((k : ℝ≥0) + 1)
  have hτ_loc : IsLocalizingSequence ℱ τ P :=
    hI.locallyBrownianIntegrable.isLocalizingSequence_energyLocalizer
  have hHs (k : ℕ) : BrownianIntegrable ℱ P (energyStage H k) :=
    hI.isStronglyPredictable.brownianIntegrable_ite_le_energyLocalizer ((k : ℝ≥0) + 1)
  have hmart (k : ℕ) : Martingale
      (fun t ω ↦ MeasureTheory.stoppedProcess I (τ k) t ω ^ 2 -
        ∫ s, energyStage H k s ω ^ 2 ∂timeMeasure t) ℱ P :=
    (hI.stoppedProcess_energyStage hW (hτ_loc.isStoppingTime k)
      (hHs k)).martingale_sq_sub hW (hHs k)
      (hprog.stoppedProcess (hτ_loc.isStoppingTime k)).stronglyAdapted
  have hX_prog : IsStronglyProgressive ℱ (fun t ω ↦ I t ω ^ 2 - ∫ s, H s ω ^ 2 ∂timeMeasure t) :=
    fun t ↦ ((hprog t).pow 2).sub
      (hI.isStronglyPredictable.isStronglyPredictable_integral_sq_timeMeasure
        |>.isStronglyProgressive t)
  refine hX_prog.locally_martingale_of_ae_stopped_eq hτ_loc hmart fun k t ↦ ?_
  rw [MeasureTheory.stopIndicator_eq_stoppedProcess fun ω ↦
    bot_le.trans_lt (nnvolume.energyLocalizer_pos H (by positivity) ω)]
  filter_upwards [hI.locallyBrownianIntegrable.ae_accumulatedEnergy_lt_top] with ω hfin
  have hE_eq := hI.isStronglyPredictable.stoppedProcess_integral_sq_timeMeasure_eq (τ k) t hfin
  have hstop_sub :
      MeasureTheory.stoppedProcess (fun t ω ↦ I t ω ^ 2 - ∫ s, H s ω ^ 2 ∂timeMeasure t)
          (τ k) t ω =
        MeasureTheory.stoppedProcess I (τ k) t ω ^ 2 -
          MeasureTheory.stoppedProcess (fun u ω' ↦ ∫ s, H s ω' ^ 2 ∂timeMeasure u)
            (τ k) t ω := by
    simp only [MeasureTheory.stoppedProcess_apply]
  rw [hstop_sub, ← hE_eq]
  simp only [energyStage, τ]

/-- An Itô integral is almost surely constant on every time interval on which its integrand
vanishes almost everywhere. -/
theorem ae_forall_apply_eq_of_ae_eq_zero (hW : IsFilteredPreBrownianReal ℱ W P)
    (hI : IsItoIntegral ℱ P W H I) :
    ∀ᵐ ω ∂P, ∀ s t, s ≤ t → (∀ᵐ u ∂timeMeasure t, s < u → H u ω = 0) → I t ω = I s ω := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨V, hVp, hV, hVI⟩ := hI.exists_isStronglyPredictable_indist hW.adapted
  have hloc := hI.locallyBrownianIntegrable
  filter_upwards [(hV.locally_martingale hW hVp.isStronglyProgressive
      ).ae_forall_apply_eq_iff_forall_mem_Icc hV.ae_continuous
      (A := fun t ω ↦ ∫ u, H u ω ^ 2 ∂timeMeasure t)
      (by simpa only [Real.norm_eq_abs, sq_abs] using
        hV.locally_martingale_sq_sub hW hVp.isStronglyProgressive)
      (hloc.ae_monotone_integral_sq_timeMeasure.and hloc.ae_continuous_integral_sq_timeMeasure),
    hVI] with ω hω hVω s t hst h0
  rw [← hVω, ← hVω]
  refine (hω s t hst).1 ?_ t ⟨hst, le_rfl⟩
  rw [← min_eq_left hst, ← timeMeasure_restrict_Iic]
  exact setIntegral_eq_integral_of_ae_compl_eq_zero <| h0.mono fun u hu hus ↦ by
    simp [hu (not_le.1 hus)]

/-- **Nonnegativity of solutions.** Let `Z_t = x + δ t + I_t` for all `t` almost surely, where
`δ, x ≥ 0` and `I` is an Itô integral of an integrand `H` which vanishes almost everywhere where
`Z < 0`. Then almost every path of `Z` is nonnegative. In particular this holds for `H = 2 √Z`,
because `√z = 0` for `z ≤ 0`. -/
theorem ae_forall_nonneg_of_eq_zero_of_neg {Z : ℝ≥0 → Ω → ℝ} {δ x : ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hI : IsItoIntegral ℱ P W H I) (hδ : 0 ≤ δ) (hx : 0 ≤ x)
    (hH : ∀ T, ∀ᵐ p ∂(timeMeasure T).prod P, Z p.1 p.2 < 0 → H p.1 p.2 = 0)
    (hZ : ∀ᵐ ω ∂P, ∀ t, Z t ω = x + δ * t + I t ω) : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Z t ω := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hH' : ∀ᵐ ω ∂P, ∀ n : ℕ, ∀ᵐ u ∂timeMeasure n, Z u ω < 0 → H u ω = 0 :=
    ae_all_iff.2 fun n ↦ Measure.ae_ae_snd_of_ae_prod _ _ (hH n)
  filter_upwards [hI.ae_forall_apply_eq_of_ae_eq_zero hW, hH', hZ, hI.ae_continuous,
    hI.eval_zero_ae_eq_zero] with ω hconst hHω hZω hc h0 t
  have hcZ : Continuous (Z · ω) := by
    simp only [hZω]
    fun_prop
  have hZ0 : 0 ≤ Z 0 ω := by simpa [hZω 0, h0] using hx
  by_contra! hneg
  -- the last time `s` before `t` at which the path is nonnegative
  let S := Set.Icc 0 t ∩ (Z · ω) ⁻¹' Set.Ici 0
  have hS : IsCompact S := isCompact_Icc.inter_right (isClosed_Ici.preimage hcZ)
  obtain ⟨s, hsS, hs⟩ := hS.exists_isGreatest ⟨0, ⟨le_rfl, zero_le⟩, hZ0⟩
  have hst : s ≤ t := hsS.1.2
  obtain ⟨n, hn⟩ := exists_nat_ge t
  have hI' := hconst s t hst <| by
    filter_upwards [ae_mono (timeMeasure_mono hn) (hHω n), ae_mem_Ioc_timeMeasure t]
      with u hu hut hsu
    exact hu (not_le.1 fun h ↦ (hs ⟨⟨zero_le, hut.2⟩, h⟩).not_gt hsu)
  have h1 : 0 ≤ Z s ω := hsS.2
  have h2 : δ * s ≤ δ * t := mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 hst) hδ
  rw [hZω] at h1 hneg
  linarith

end IsItoIntegral

end Probability

/-! ### Localized existence -/

/-- **Existence of the localized continuous Brownian Itô integral**: every
`LocallyBrownianIntegrable` integrand against a filtered pre-Brownian motion `W` admits a strongly
progressive continuous local-martingale Itô integral on the raw filtration. The paths of `W` need
not be continuous. -/
theorem LocallyBrownianIntegrable.exists_isItoIntegral
    (hW : Probability.IsFilteredPreBrownianReal ℱ W P)
    (hH : LocallyBrownianIntegrable ℱ P H) :
    ∃ I : ℝ≥0 → Ω → ℝ, Probability.IsItoIntegral ℱ P W H I ∧ IsStronglyProgressive ℱ I ∧
      Locally (fun X ↦ Martingale X ℱ P) ℱ I P := by
  let := (hW.hasLaw_eval 0).isProbabilityMeasure
  let τ (k : ℕ) := nnvolume.energyLocalizer H ((k : ℝ≥0) + 1)
  have hτ_loc : IsLocalizingSequence ℱ τ P := hH.isLocalizingSequence_energyLocalizer
  have hHs (k : ℕ) : BrownianIntegrable ℱ P (Probability.IsItoIntegral.energyStage H k) :=
    hH.isStronglyPredictable.brownianIntegrable_ite_le_energyLocalizer ((k : ℝ≥0) + 1)
  choose U hU_ito hU_pred _ using fun k ↦ (hHs k).exists_isItoIntegral hW
  have hcompat (k m : ℕ) (hkm : k ≤ m) : MeasureTheory.stoppedProcess (U m) (τ k) ≡ᵐ[P] U k := by
    have hcut : (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ τ k ω then
        Probability.IsItoIntegral.energyStage H m t ω else 0) =
        Probability.IsItoIntegral.energyStage H k := by
      ext t ω; dsimp only [Probability.IsItoIntegral.energyStage, τ]
      have hmono := nnvolume.monotone_energyLocalizer H ω
        (add_le_add (Nat.cast_le.mpr hkm) (le_rfl : (1 : ℝ≥0) ≤ 1))
      split_ifs with h1 h2
      · rfl
      · exact (h2 (h1.trans hmono)).elim
      · rfl
    exact (hU_ito m).stoppedProcess_indist hW (hτ_loc.isStoppingTime k) (hcut ▸ hU_ito k)
  obtain ⟨I, hI_prog, hI_cont, hI_stop⟩ := exists_isStronglyProgressive_patch_stoppedProcess
    hτ_loc.tendsto_top (fun k ↦ (hU_pred k).isStronglyProgressive)
    (fun k ↦ (hU_ito k).ae_continuous) hcompat
  have hI_ito := Probability.IsItoIntegral.of_stoppedProcess hH.isStronglyPredictable hI_cont
    (fun k ↦ (hτ_loc.isStoppingTime k).measurable') hτ_loc.tendsto_top hU_ito
    (fun k t ↦ (hI_stop k).ae_eq_eval t) fun T ↦
      hH.ae_eventually_ite_le_energyLocalizer_eqOn.mono fun ω hω ↦
        (hω T).mono fun k hk ↦ (Probability.ae_mem_Ioc_timeMeasure T).mono fun s hs ↦ hk hs.2
  exact ⟨I, hI_ito, hI_prog, hI_ito.locally_martingale hW hI_prog⟩

/-- **Approximation by Itô integrals of bounded integrands.** Let `I` be an Itô integral of `H`.
Then there are Itô integrals `J A` of the truncations of `H`, whose values outside `(-A, A]` are
replaced by `0`, and they converge in probability to `I` at every time as `A → ∞`. -/
theorem Probability.IsItoIntegral.exists_isItoIntegral_truncation {I : ℝ≥0 → Ω → ℝ}
    (hI : Probability.IsItoIntegral ℱ P W H I) (hW : Probability.IsFilteredPreBrownianReal ℱ W P) :
    ∃ J : ℝ → ℝ≥0 → Ω → ℝ,
      (∀ A, Probability.IsItoIntegral ℱ P W (fun t ω ↦ truncation (H · ω) A t) (J A)) ∧
      ∀ T, TendstoInMeasure P (J · T) atTop (I T) := by
  have hloc (A : ℝ) : LocallyBrownianIntegrable ℱ P fun t ω ↦ truncation (H · ω) A t := by
    have e (t : ℝ≥0) (ω : Ω) : truncation (H · ω) A t =
        (Function.uncurry H ⁻¹' Set.Ioc (-A) A).indicator (Function.uncurry H) (t, ω) := by
      simp only [truncation, Function.comp_apply]
      exact (Set.indicator_comp_right (g := id) (Function.uncurry H) (x := (t, ω))).symm
    simpa only [e] using hI.locallyBrownianIntegrable.indicator
      (hI.isStronglyPredictable.measurable measurableSet_Ioc)
  choose J hJ _ using fun A ↦ (hloc A).exists_isItoIntegral hW
  refine ⟨J, hJ, fun T ↦ hW.tendstoInMeasure_isItoIntegral_of_dominated (.of_forall hJ) hI
    (G := fun s ω ↦ ‖H s ω‖)
    (hI.locallyBrownianIntegrable.ae_memLp_timeMeasure.mono fun ω h ↦ (h T).norm)
    (.of_forall fun ω ↦ .of_forall fun A ↦ .of_forall fun s ↦ abs_truncation_le_abs_self _ _ s)
    (.of_forall fun ω ↦ .of_forall fun s ↦ tendsto_truncation (H · ω) s)⟩

/-- **Existence of the Itô integral for strongly progressive integrands.** Against a
filtered pre-Brownian motion, every strongly progressive integrand with almost surely finite
pathwise square energy on every finite horizon admits a predictable representative `G`
agreeing with `H` almost everywhere with respect to `(timeMeasure T).prod P` on every finite
horizon `T`, together with a strongly progressive, almost surely continuous Itô integral `I` of `G`
that is a native local martingale on the raw filtration. By
`TauCeti.Probability.IsItoIntegral.indist_of_ae_eq`, any two such predictable representatives yield
indistinguishable Itô integrals. -/
theorem Probability.IsFilteredPreBrownianReal.exists_isItoIntegral_of_isStronglyProgressive
    (hW : Probability.IsFilteredPreBrownianReal ℱ W P)
    (hH : IsStronglyProgressive ℱ H)
    (hHmem : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, MemLp (fun t ↦ H t ω) 2 (Probability.timeMeasure T)) :
    ∃ G I : ℝ≥0 → Ω → ℝ,
      IsStronglyPredictable ℱ G ∧
      (∀ T : ℝ≥0, Function.uncurry G =ᵐ[(Probability.timeMeasure T).prod P] Function.uncurry H) ∧
      Probability.IsItoIntegral ℱ P W G I ∧ IsStronglyProgressive ℱ I ∧
        Locally (fun Y ↦ Martingale Y ℱ P) ℱ I P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have henergy (n : ℕ) : ∀ᵐ ω ∂P,
      (∫⁻ t, ‖H t ω‖ₑ ^ 2 ∂Probability.timeMeasure n) < ∞ := by
    filter_upwards [hHmem] with ω hω
    exact (hω n).aestronglyMeasurable.memLp_two_iff_lintegral_enorm_sq_lt_top.mp (hω n)
  obtain ⟨G, hG_loc, hGH⟩ := hH.exists_locallyBrownianIntegrable_ae_prod henergy
  obtain ⟨I, hI, hIprog, hIloc⟩ := hG_loc.exists_isItoIntegral hW
  exact ⟨G, I, hG_loc.isStronglyPredictable, hGH, hI, hIprog, hIloc⟩

/-- **Itô integrals of locally bounded Borel functions of a Brownian motion.** Let `B` be a
pre-Brownian motion relative to the filtration, with almost surely continuous paths, and let `g` be
a Borel function that is bounded on bounded sets. The integrand `g (B)` need only be predictable up
to a null set, so the integral is taken of a predictable process `H` that agrees with `g (B)` almost
everywhere on every finite horizon. -/
theorem Probability.IsFilteredPreBrownianReal.exists_isItoIntegral_comp {B : ℝ≥0 → Ω → ℝ}
    (hB : Probability.IsFilteredPreBrownianReal ℱ B P) (hc : ∀ᵐ ω ∂P, Continuous (B · ω))
    {g : ℝ → ℝ} (hg : Measurable g) (hgb : ∀ R : ℝ, ∃ C : ℝ, ∀ x, |x| ≤ R → |g x| ≤ C) :
    ∃ H I, Probability.IsItoIntegral ℱ P B H I ∧
      ∀ T, Function.uncurry H =ᵐ[(Probability.timeMeasure T).prod P]
        Function.uncurry fun s ω ↦ g (B s ω) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨W, hp, hWB, hW, hWeq⟩ := hB.exists_isStronglyPredictable_isBrownianReal_indist hc
  have hb : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, ∃ R : ℝ, ∀ t ≤ T, ‖W t ω‖ ≤ R := by
    filter_upwards [hWB.cont] with ω hω T
    obtain ⟨R, hR⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
      hω.continuousOn
    exact ⟨R, fun t ht ↦ hR t ⟨bot_le, ht⟩⟩
  obtain ⟨I, hI, -⟩ := (hp.locallyBrownianIntegrable_comp hb hg hgb).exists_isItoIntegral hW
  exact ⟨_, I, hI.congr_integrator hWeq.ae_eq_eval, fun T ↦
    (ProbabilityTheory.Indistinguishable.uncurry_ae_eq_prod hWeq
      (Probability.timeMeasure T)).fun_comp g⟩

end TauCeti
