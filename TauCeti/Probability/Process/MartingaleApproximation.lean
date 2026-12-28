/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
public import TauCeti.MeasureTheory.Measure.NNReal
import Mathlib.Data.NNRat.Encodable
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Data.ENNReal.Inv
import TauCeti.MeasureTheory.Integral.Bochner.SymmDiff
import TauCeti.MeasureTheory.Integral.IntervalIntegral.NNReal
import TauCeti.MeasureTheory.Measure.Typeclasses.Finite
import TauCeti.Probability.Martingale.CountableStopping
import TauCeti.Probability.Process.Filtration.Progressive
import TauCeti.Probability.Process.Filtration.RightCont
import TauCeti.Probability.Process.StoppingApproximation
import TauCeti.Probability.Process.TimeIntegral
import TauCeti.Topology.Instances.NNRat

/-!
# Processes approximated by martingales with an absolutely continuous drift

A real process `Y` has *martingale drift* `Z` if `Y t - ∫_0^t Z s ds` is a martingale
(`TauCeti.HasMartingaleDrift`). A family of real processes `g i`, on probability spaces which may
depend on `i`, is *martingale approximable* along a filter `l` on the index set
(`TauCeti.IsMartingaleApproximable`) if on every interval `[0, T]` it can be approximated, uniformly
over rational times and in mean, by processes `Y i` with martingale drifts `Z i` such that the means
of the `L^p` norms of the `Z i` on `[0, T]` are bounded, for some `p > 1`. The approximation and the
bound are uniform over eventually every `i`; nothing is said about the paths of the `Y i` between
rational times. This is the hypothesis of a tightness theorem of Ethier and Kurtz. Along `⊤` it is
the form with suprema over the whole family, and along `atTop`, for a sequence, the form with upper
limits (`TauCeti.isMartingaleApproximable_iff_limsup`).

The main result, `TauCeti.IsMartingaleApproximable.exists_eventually_measure_le_dist_le`, is that if
the measures are finite, the `g i` are uniformly bounded, adapted and right-continuous, and both
`g i` and `(g i) ^ 2` are martingale approximable along `l`, then the increments of `g i` over
`[τ, τ + u]` are small in probability, uniformly over eventually every `i`, over the stopping times
`τ ≤ N`, and over `u ≤ δ`, as `δ → 0`. This is the condition of Aldous's criterion for tightness.
The hypothesis on the squares controls the martingale part and cannot be dropped: every martingale
is martingale approximable (`TauCeti.IsMartingaleApproximable.of_martingale`), and the constant
family of a bounded right-continuous martingale which jumps at a fixed time violates the conclusion
along every nontrivial filter.

Under probability measures, uniform limits of martingale approximable families are martingale
approximable (`TauCeti.IsMartingaleApproximable.of_forall_exists_dist_le`). So, for given
processes `X i`, the bounded continuous functions `f` for which the family `f (X i)` is martingale
approximable form a closed set for uniform convergence
(`TauCeti.IsMartingaleApproximable.isClosed_setOf_comp`).

Assume that the measure is σ-finite on every σ-algebra of the filtration (`SigmaFiniteFiltration`).
Then an adapted process with integrable values has the strongly progressive process `Z`, integrable
on `Ω × [0, t]` for every `t`, as martingale drift if its mean increments over events known in the
past are the integrals in time of the means of `Z`
(`MeasureTheory.StronglyAdapted.hasMartingaleDrift_of_setIntegral_sub_eq`). Under the same
assumption, this applies to strongly progressive processes whose conditional expectations relax
exponentially towards a constant, such as the functions of a two-state Markov chain
(`MeasureTheory.IsStronglyProgressive.hasMartingaleDrift_of_condExp_ae_eq`).

## Proof of the main result

At a stopping time `σ` with finitely many rational values,

`E[(g (σ + u) - g σ) ^ 2] = E[g (σ + u) ^ 2 - g σ ^ 2] - 2 E[g σ * (g (σ + u) - g σ)]`.

Replace `g` and `g ^ 2` by their approximations. The martingale parts contribute zero, by optional
sampling, and the drifts at most a constant times `u ^ (1 - 1 / p)`, by Hölder's inequality. General
stopping times are limits from above of such `σ`, and one concludes by right-continuity, Fatou's
lemma and Markov's inequality. Ethier and Kurtz use the same expansion with conditional expectations
at deterministic times.

## References

* S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley, 1986,
  Chapter 3, Theorem 9.4 and Remark 9.5(b).
-/

public section

open Filter MeasureTheory Set Function
open scoped BoundedContinuousFunction ENNReal NNReal symmDiff Topology

namespace TauCeti

section Drift

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- The process `Y` has martingale drift `Z` for the filtration `F` and the measure `μ` if `Z` is
jointly measurable and `Y t - ∫_0^t Z s ds` is an `F`-martingale. Neither `Y` nor `Z` is required to
be adapted; adaptedness of `Y t - ∫_0^t Z s ds` is part of the martingale property. No integrability
of `Z` in time is required either: for an outcome at which `Z` is not integrable on `[0, t]`, the
integral is `0` by convention. -/
structure HasMartingaleDrift (F : Filtration ℝ≥0 m) (μ : Measure Ω) (Y Z : ℝ≥0 → Ω → ℝ) :
    Prop where
  /-- The drift is jointly measurable in the time and the outcome. -/
  measurable_uncurry : Measurable (uncurry Z)
  /-- The process minus the integral of its drift is a martingale. -/
  martingale : Martingale (fun t ω ↦ Y t ω - ∫ s in Iic t, Z s ω ∂nnvolume) F μ

variable {F : Filtration ℝ≥0 m} {μ : Measure Ω} {Y Z g h : ℝ≥0 → Ω → ℝ}

/-- A martingale has martingale drift zero. -/
theorem _root_.MeasureTheory.Martingale.hasMartingaleDrift_zero (hY : Martingale Y F μ) :
    HasMartingaleDrift F μ Y 0 where
  measurable_uncurry := measurable_const
  martingale := by simpa using hY

/-- If `Y t = Y₀ + ∫_0^t Z s ds` with `Y₀` integrable and known at time `0`, then `Y` has martingale
drift `Z`. -/
theorem HasMartingaleDrift.of_eq_add_setIntegral [SigmaFiniteFiltration μ F] {Y₀ : Ω → ℝ}
    (hY : ∀ t ω, Y t ω = Y₀ ω + ∫ s in Iic t, Z s ω ∂nnvolume) (hY₀ : StronglyMeasurable[F 0] Y₀)
    (hi : Integrable Y₀ μ) (hZ : Measurable (uncurry Z)) : HasMartingaleDrift F μ Y Z where
  measurable_uncurry := hZ
  martingale := by
    simpa only [hY, add_sub_cancel_right] using martingale_const_fun F μ (by rwa [bot_eq_zero]) hi

/-- Let `μ` be σ-finite on every σ-algebra of the filtration `F` (`SigmaFiniteFiltration μ F`).
Let `Y` be an adapted process with integrable values, and let `Z` be a strongly progressive process
which is integrable on `Ω × [0, t]` for every `t`. If the mean increment of `Y` between any
times `s ≤ t`, over any event known at time `s`, is the integral over `(s, t]` of the means of `Z`
over this event, then `Y` has martingale drift `Z`. -/
theorem _root_.MeasureTheory.StronglyAdapted.hasMartingaleDrift_of_setIntegral_sub_eq
    [SigmaFiniteFiltration μ F] (hY : StronglyAdapted F Y) (hi : ∀ t, Integrable (Y t) μ)
    (hZ : IsStronglyProgressive F Z)
    (hZi : ∀ t, Integrable (uncurry fun ω s ↦ Z s ω) (μ.prod (nnvolume.restrict (Iic t))))
    (h : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → ∀ A, MeasurableSet[F s] A →
      ∫ ω in A, Y t ω ∂μ - ∫ ω in A, Y s ω ∂μ =
        ∫ u in Ioc s t, ∫ ω in A, Z u ω ∂μ ∂nnvolume) :
    HasMartingaleDrift F μ Y Z := by
  have : SigmaFinite μ := .of_trim (F.le 0)
  refine ⟨hZ.stronglyMeasurable_uncurry.measurable, ?_⟩
  have hprod (t : ℝ≥0) (A : Set Ω) : Integrable (uncurry fun ω s ↦ Z s ω)
      ((μ.restrict A).prod (nnvolume.restrict (Iic t))) :=
    (hZi t).mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  have hint (t : ℝ≥0) : Integrable (fun ω ↦ ∫ s in Iic t, Z s ω ∂nnvolume) μ :=
    (hZi t).integral_prod_left
  have hadapted : StronglyAdapted F fun t ω ↦ Y t ω - ∫ s in Iic t, Z s ω ∂nnvolume :=
    fun t ↦ (hY t).sub ((hZ.integral_Iic nnvolume).stronglyAdapted t)
  refine (hadapted.martingale_iff_setIntegral_eq fun t ↦ (hi t).sub (hint t)).2
    fun s t hst A hA ↦ ?_
  -- By Fubini's theorem, the mean of the integrated drift is the integral of the means.
  have hfub : ∫ ω in A, ∫ u in Iic t, Z u ω ∂nnvolume ∂μ =
      ∫ ω in A, ∫ u in Iic s, Z u ω ∂nnvolume ∂μ +
        ∫ u in Ioc s t, ∫ ω in A, Z u ω ∂μ ∂nnvolume := by
    rw [integral_integral_swap (hprod t A), integral_integral_swap (hprod s A),
      ← Iic_union_Ioc_eq_Iic hst]
    have hI := (hprod t A).integral_prod_right
    exact setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      (IntegrableOn.mono_set hI (Iic_subset_Iic.2 hst))
      (IntegrableOn.mono_set hI Ioc_subset_Iic_self)
  rw [integral_sub (hi s).integrableOn (hint s).integrableOn,
    integral_sub (hi t).integrableOn (hint t).integrableOn, hfub, ← h hst A hA]
  ring

/-- Let `μ` be σ-finite on every σ-algebra of the filtration `F` (`SigmaFiniteFiltration μ F`).
Let `Y` be a strongly progressive process whose conditional expectations relax exponentially at
rate `a` towards `b`: for `s ≤ t`, almost surely,
`E[Y t | F s] = exp (-a (t - s)) Y s + (1 - exp (-a (t - s))) b`. Then `Y` has martingale drift
`a (b - Y)`. This applies to functions of a two-state Markov chain. The sign of `a` is arbitrary.
The hypothesis for `s = t` says that the values of `Y` are integrable, since the conditional
expectation of a function which is not integrable is `0` by convention. -/
theorem _root_.MeasureTheory.IsStronglyProgressive.hasMartingaleDrift_of_condExp_ae_eq
    [SigmaFiniteFiltration μ F] (hY : IsStronglyProgressive F Y) (a b : ℝ)
    (h : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → μ[Y t | F s] =ᵐ[μ] fun ω ↦
      Real.exp (-(a * (t - s))) * Y s ω + (1 - Real.exp (-(a * (t - s)))) * b) :
    HasMartingaleDrift F μ Y fun t ω ↦ a * (b - Y t ω) := by
  have : SigmaFinite μ := .of_trim (F.le 0)
  have hi (t : ℝ≥0) : Integrable (Y t) μ := by
    simpa using integrable_condExp.congr (h (le_refl t))
  -- If `a ≠ 0`, the hypothesis between the times `0` and `1` shows that `b` is integrable.
  have hc : Integrable (fun _ : Ω ↦ a * b) μ := by
    obtain rfl | ha := eq_or_ne a 0
    · simp
    have he : 1 - Real.exp (-a) ≠ 0 := by
      simpa [sub_eq_zero, eq_comm (a := (1 : ℝ))] using ha
    have hb := ((integrable_condExp.congr (h (zero_le (a := 1)))).sub
      ((hi 0).const_mul (Real.exp (-a)))).const_mul (a / (1 - Real.exp (-a)))
    refine hb.congr (ae_of_all _ fun ω ↦ ?_)
    simp only [Pi.sub_apply, NNReal.coe_one, NNReal.coe_zero, sub_zero, mul_one]
    field_simp
    ring
  have hZi (t : ℝ≥0) : Integrable (fun ω ↦ a * (b - Y t ω)) μ := by
    simpa only [mul_sub, Pi.sub_def] using hc.sub ((hi t).const_mul a)
  have hcond ⦃s t : ℝ≥0⦄ (hst : s ≤ t) : μ[fun ω ↦ a * (b - Y t ω) | F s] =ᵐ[μ] fun ω ↦
      Real.exp (-(a * (t - s))) * (a * (b - Y s ω)) := by
    have hsub := condExp_sub hc ((hi t).smul a) (F s)
    rw [condExp_of_stronglyMeasurable (F.le s) stronglyMeasurable_const hc] at hsub
    have hW : (fun ω ↦ a * (b - Y t ω)) = (fun _ ↦ a * b) - a • Y t :=
      funext fun ω ↦ by simp [mul_sub]
    rw [hW]
    filter_upwards [hsub, condExp_smul (μ := μ) a (Y t) (F s), h hst] with ω h1 h2 h3
    rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, smul_eq_mul]
    ring
  have hZ : IsStronglyProgressive F fun t ω ↦ a * (b - Y t ω) := fun t ↦
    (stronglyMeasurable_const.sub (hY t)).const_mul a
  have hZm : StronglyMeasurable (uncurry fun ω t ↦ a * (b - Y t ω)) :=
    hZ.stronglyMeasurable_uncurry.comp_measurable measurable_swap
  refine hY.stronglyAdapted.hasMartingaleDrift_of_setIntegral_sub_eq hi hZ
    (fun t ↦ hZm.aestronglyMeasurable.integrable_uncurry_of_condExp_ae_eq a fun _ ↦ @hcond _ t)
    fun s t hst A hA ↦ ?_
  have hmean (u : ℝ≥0) (hu : s ≤ u) : ∫ ω in A, a * (b - Y u ω) ∂μ =
      -a • Real.exp (-a * (u - s)) • ∫ ω in A, Y s ω - b ∂μ := by
    rw [← setIntegral_condExp (F.le s) (hZi u) hA,
      setIntegral_congr_ae (F.le s A hA) ((hcond hu).mono fun _ h _ ↦ h), smul_smul, smul_eq_mul,
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    ring_nf
  rw [setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ hmean u hu.1.le,
    setIntegral_Ioc_nnvolume_comp_coe (fun u : ℝ ↦
      -a • Real.exp (-a * (u - s)) • ∫ ω in A, Y s ω - b ∂μ) hst,
    integral_smul_exp_mul_smul, smul_eq_mul, ← integral_const_mul,
    ← setIntegral_condExp (F.le s) (hi t) hA, ← integral_sub integrable_condExp.integrableOn
      (hi s).integrableOn]
  refine setIntegral_congr_ae (F.le s A hA) ((h hst).mono fun ω h _ ↦ ?_)
  rw [h]
  ring_nf

/-- Every value of a process with a martingale drift is almost everywhere strongly measurable. -/
theorem HasMartingaleDrift.aestronglyMeasurable (hY : HasMartingaleDrift F μ Y Z) (t : ℝ≥0) :
    AEStronglyMeasurable (Y t) μ := by
  have hI : StronglyMeasurable fun ω ↦ ∫ s in Iic t, Z s ω ∂nnvolume :=
    hY.measurable_uncurry.stronglyMeasurable.integral_prod_left'
  simpa only [Pi.add_def, sub_add_cancel] using
    (hY.martingale.integrable t).aestronglyMeasurable.add hI.aestronglyMeasurable

/-- A process with measurable values, evaluated at a shift of a stopping time with finitely many
rational values, is measurable. -/
private theorem measurable_apply_add (hg : ∀ t, Measurable (g t)) {σ : Ω → ℚ≥0}
    (hσ : IsStoppingTime F fun ω ↦ ((σ ω : ℝ≥0) : WithTop ℝ≥0)) (hfin : (range σ).Finite)
    (u : ℝ≥0) : Measurable fun ω ↦ g (σ ω + u) ω := by
  simpa only [← WithTop.coe_add, stoppedValue_coe] using
    (hσ.add_const_of_nonneg (zero_le (a := u))).measurable_stoppedValue_of_countable_range
      (range_comp' (fun q : ℚ≥0 ↦ ((q : ℝ≥0) : WithTop ℝ≥0) + u) σ ▸ hfin.image _).countable hg

/-- At a stopping time with finitely many values, a bounded adapted factor times the increment of a
martingale over the next `u` units of time is integrable and has mean zero. -/
private theorem integral_mul_martingale_sub [IsFiniteMeasure μ] {N : ℝ≥0 → Ω → ℝ}
    (hN : Martingale N F μ) {σ : Ω → ℝ≥0} (hσ : IsStoppingTime F fun ω ↦ (σ ω : WithTop ℝ≥0))
    (hfin : (range σ).Finite) (hh : StronglyAdapted F h) {B : ℝ} (hB : ∀ t ω, ‖h t ω‖ ≤ B)
    (u : ℝ≥0) :
    Integrable (fun ω ↦ h (σ ω) ω * (N (σ ω + u) ω - N (σ ω) ω)) μ ∧
      ∫ ω, h (σ ω) ω * (N (σ ω + u) ω - N (σ ω) ω) ∂μ = 0 := by
  have hc := (range_comp' (fun s : ℝ≥0 ↦ (s : WithTop ℝ≥0) + u) σ ▸ hfin.image _).countable
  have hc₀ := (range_comp' (fun s : ℝ≥0 ↦ (s : WithTop ℝ≥0)) σ ▸ hfin.image _).countable
  have hσu := hσ.add_const_of_nonneg (zero_le (a := u))
  obtain ⟨T, hT⟩ := hfin.bddAbove
  have hTσ (ω : Ω) : σ ω ≤ T := hT (mem_range_self ω)
  have hb (ω : Ω) : (σ ω : WithTop ℝ≥0) + u ≤ ((T + u : ℝ≥0) : WithTop ℝ≥0) := by
    exact_mod_cast add_le_add_left (hTσ ω) u
  have hhσ := hh.stronglyMeasurable_stoppedValue_of_countable_range hσ hc₀
  have hzero := hN.integral_smul_stoppedValue_sub_stoppedValue_eq_zero_of_countable_range hσu hσ
    (fun _ ↦ le_self_add) hc hc₀ hb hhσ.aestronglyMeasurable
  have hint := ((hN.integrable_stoppedValue_of_countable_range hσu hc hb).sub
    (hN.integrable_stoppedValue_of_countable_range hσ hc₀ fun ω ↦
      WithTop.coe_le_coe.2 (hTσ ω))).bdd_mul
    (hhσ.mono hσ.measurableSpace_le).aestronglyMeasurable (ae_of_all _ fun ω ↦ hB (σ ω) ω)
  simp only [← WithTop.coe_add, stoppedValue_coe, smul_eq_mul] at hzero hint
  exact ⟨hint, hzero⟩

/-- **The key estimate.** Let `Y` have martingale drift `Z`, let `h` be adapted and bounded by `B`,
and let `σ` be a stopping time with finitely many rational values such that `σ + u ≤ T`. Then
`E[h σ * (g (σ + u) - g σ)]` is at most `B` times the sum of twice the mean distance of `Y` and `g`
at rational times of `[0, T]` and of the mean `L^p` norm of `Z` on `[0, T]` times
`u ^ (1 - 1 / p)`. -/
private theorem HasMartingaleDrift.eNorm_integral_mul_sub_le [IsFiniteMeasure μ]
    (hY : HasMartingaleDrift F μ Y Z) (hg : ∀ t, AEStronglyMeasurable (g t) μ)
    (hh : StronglyAdapted F h) {B : ℝ≥0} (hB : ∀ t ω, ‖h t ω‖ ≤ B)
    {σ : Ω → ℚ≥0} (hσ : IsStoppingTime F fun ω ↦ ((σ ω : ℝ≥0) : WithTop ℝ≥0))
    (hfin : (range σ).Finite) {T : ℝ≥0} {u : ℚ≥0} (hσT : ∀ ω, σ ω + u ≤ T)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ‖∫ ω, h (σ ω) ω * (g (σ ω + u) ω - g (σ ω) ω) ∂μ‖ₑ ≤
      B * (2 * ∫⁻ ω, ⨆ (q : ℚ≥0) (_ : (q : ℝ≥0) ≤ T), ‖Y q ω - g q ω‖ₑ ∂μ +
        (∫⁻ ω, eLpNorm (Z · ω) p (nnvolume.restrict (Iic T)) ∂μ) *
          ((u : ℝ≥0) : ℝ≥0∞) ^ (1 - 1 / p.toReal)) := by
  by_cases hG : Integrable (fun ω ↦ h (σ ω) ω * (g (σ ω + u) ω - g (σ ω) ω)) μ
  swap
  · simp [integral_undef hG]
  set D : Ω → ℝ≥0∞ := fun ω ↦ ⨆ (q : ℚ≥0) (_ : (q : ℝ≥0) ≤ T), ‖Y q ω - g q ω‖ₑ
  set I : Ω → ℝ≥0∞ := fun ω ↦
    eLpNorm (Z · ω) p (nnvolume.restrict (Iic T)) * ((u : ℝ≥0) : ℝ≥0∞) ^ (1 - 1 / p.toReal)
  obtain ⟨hNi, hN0⟩ := integral_mul_martingale_sub hY.martingale hσ
    (range_comp ((↑) : ℚ≥0 → ℝ≥0) σ ▸ hfin.image _) hh hB u
  have hD : AEMeasurable D μ := .iSup fun q ↦ .iSup fun _ ↦
    ((hY.aestronglyMeasurable q).sub (hg q)).eNorm
  -- Outcome by outcome, replacing `g` by the martingale part of `Y` costs `B * (2 * D + I)`.
  have hpt (ω : Ω) : ‖h (σ ω) ω * (g (σ ω + u) ω - g (σ ω) ω) -
      h (σ ω) ω * ((Y (σ ω + u) ω - ∫ s in Iic (σ ω + u : ℝ≥0), Z s ω ∂nnvolume) -
        (Y (σ ω) ω - ∫ s in Iic (σ ω : ℝ≥0), Z s ω ∂nnvolume))‖ₑ ≤ B * (2 * D ω + I ω) := by
    have hle {q : ℚ≥0} (hq : (q : ℝ≥0) ≤ T) : ‖Y q ω - g q ω‖ₑ ≤ D ω :=
      le_iSup₂ (f := fun (q : ℚ≥0) (_ : (q : ℝ≥0) ≤ T) ↦ ‖Y q ω - g q ω‖ₑ) q hq
    have h₁ : ‖Y (σ ω) ω - g (σ ω) ω‖ₑ ≤ D ω := hle (le_self_add.trans (hσT ω))
    have h₂ : ‖Y (σ ω + u) ω - g (σ ω + u) ω‖ₑ ≤ D ω := by
      simpa using hle (q := σ ω + u) (by simpa using hσT ω)
    have h₃ : ‖∫ s in Iic (σ ω + u : ℝ≥0), Z s ω ∂nnvolume -
        ∫ s in Iic (σ ω : ℝ≥0), Z s ω ∂nnvolume‖ₑ ≤ I ω := by
      have hΔ : Iic (σ ω + u : ℝ≥0) ∆ Iic (σ ω : ℝ≥0) = Ioc (σ ω : ℝ≥0) (σ ω + u) := by
        simp [symmDiff_def]
      rw [← eDist_eq_eNorm_sub]
      refine (edist_setIntegral_le_eLpNorm_symmDiff_mul hp measurableSet_Iic
        measurableSet_Iic).trans ?_
      rw [hΔ, nnvolume_Ioc, add_tsub_cancel_left]
      simp only [I]
      gcongr
      exact Ioc_subset_Iic_self.trans (Iic_subset_Iic.2 (hσT ω))
    have hBe : ‖h (σ ω) ω‖ₑ ≤ B := eNorm_le_coe.2 (hB (σ ω) ω)
    calc _ = ‖h (σ ω) ω‖ₑ * ‖(Y (σ ω) ω - g (σ ω) ω) - (Y (σ ω + u) ω - g (σ ω + u) ω) +
          (∫ s in Iic (σ ω + u : ℝ≥0), Z s ω ∂nnvolume -
            ∫ s in Iic (σ ω : ℝ≥0), Z s ω ∂nnvolume)‖ₑ := by
          rw [← eNorm_mul]; congr 1; ring
      _ ≤ _ := by
          rw [two_mul]
          gcongr
          exact (eNorm_add_le _ _).trans (add_le_add (eNorm_sub_le.trans (add_le_add h₁ h₂)) h₃)
  calc ‖∫ ω, h (σ ω) ω * (g (σ ω + u) ω - g (σ ω) ω) ∂μ‖ₑ ≤ ∫⁻ ω, B * (2 * D ω + I ω) ∂μ := by
        rw [← sub_zero (∫ ω, _ ∂μ), ← hN0, ← integral_sub hG hNi]
        exact (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono hpt)
    _ = B * (2 * ∫⁻ ω, D ω ∂μ + ∫⁻ ω, I ω ∂μ) := by
        rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_add_left' (hD.const_mul 2),
          lintegral_const_mul' _ _ (by simp)]
    _ = _ := by
        rw [lintegral_mul_const' _ _ (ENNReal.rpow_ne_top_of_nonneg
          (ENNReal.one_sub_one_div_toReal_nonneg hp) ENNReal.coe_ne_top)]

end Drift

/-- A family of real processes `g i`, on spaces with filtrations `F i` and measures `μ i` which may
depend on `i`, is martingale approximable along a filter `l` on the index set if for all `T` and
`ε > 0` there are processes `Y i` and `Z i`, an exponent `p ∈ (1, ∞]` and a constant `C < ∞` such
that, for eventually every `i` along `l`,

* `Y i` has martingale drift `Z i`;
* the mean of `sup |Y i q - g i q|` over the rational times `q ≤ T` is at most `ε`; and
* the mean of the `L^p` norm of `Z i` on `[0, T]` is at most `C`.

The processes, the exponent, the constant and the exceptional indices may depend on `T` and `ε`, but
`p` and `C` do not depend on `i`. For `l = ⊤` the bounds hold for all `i`. For a sequence and
`l = atTop` they are bounds on upper limits (`TauCeti.isMartingaleApproximable_iff_limsup`). Along
`l = ⊥` every family is martingale approximable. Ethier and Kurtz moreover take `Y i` and `Z i`
progressive, with first moments bounded in time. -/
def IsMartingaleApproximable {ι : Type*} {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)}
    (F : ∀ i, Filtration ℝ≥0 (m i)) (μ : ∀ i, Measure (Ω i)) (g : ∀ i, ℝ≥0 → Ω i → ℝ)
    (l : Filter ι) : Prop :=
  ∀ T : ℝ≥0, ∀ ε : ℝ≥0∞, 0 < ε → ∃ (Y Z : ∀ i, ℝ≥0 → Ω i → ℝ) (p C : ℝ≥0∞), 1 < p ∧ C ≠ ∞ ∧
    ∀ᶠ i in l, HasMartingaleDrift (F i) (μ i) (Y i) (Z i) ∧
      ∫⁻ ω, ⨆ (q : ℚ≥0) (_ : (q : ℝ≥0) ≤ T), ‖Y i q ω - g i q ω‖ₑ ∂μ i ≤ ε ∧
      ∫⁻ ω, eLpNorm (Z i · ω) p (nnvolume.restrict (Iic T)) ∂μ i ≤ C

variable {ι : Type*} {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)}
  {F : ∀ i, Filtration ℝ≥0 (m i)} {μ : ∀ i, Measure (Ω i)} {g : ∀ i, ℝ≥0 → Ω i → ℝ}
  {l l' : Filter ι}

/-- Characterization of martingale approximability by the approximating processes, their drifts, the
exponent and the constant. -/
theorem isMartingaleApproximable_iff : IsMartingaleApproximable F μ g l ↔
    ∀ T : ℝ≥0, ∀ ε : ℝ≥0∞, 0 < ε → ∃ (Y Z : ∀ i, ℝ≥0 → Ω i → ℝ) (p C : ℝ≥0∞), 1 < p ∧ C ≠ ∞ ∧
      ∀ᶠ i in l, HasMartingaleDrift (F i) (μ i) (Y i) (Z i) ∧
        ∫⁻ ω, ⨆ (q : ℚ≥0) (_ : (q : ℝ≥0) ≤ T), ‖Y i q ω - g i q ω‖ₑ ∂μ i ≤ ε ∧
        ∫⁻ ω, eLpNorm (Z i · ω) p (nnvolume.restrict (Iic T)) ∂μ i ≤ C :=
  Iff.rfl

/-- **Martingale approximability through upper limits** (the conditions of Ethier and Kurtz, Remark
9.5(b)). A family is martingale approximable along `l` if and only if for all `T` and `ε > 0` there
are processes `Y i`, eventually with martingale drifts `Z i`, and an exponent `p ∈ (1, ∞]` such that
the upper limit along `l` of the mean of `sup |Y i q - g i q|` over the rational times `q ≤ T` is
less than `ε`, and that of the mean of the `L^p` norm of `Z i` on `[0, T]` is finite. For `l = ⊤`
the upper limits are suprema. -/
theorem isMartingaleApproximable_iff_limsup : IsMartingaleApproximable F μ g l ↔
    ∀ T : ℝ≥0, ∀ ε : ℝ≥0∞, 0 < ε → ∃ (Y Z : ∀ i, ℝ≥0 → Ω i → ℝ) (p : ℝ≥0∞), 1 < p ∧
      (∀ᶠ i in l, HasMartingaleDrift (F i) (μ i) (Y i) (Z i)) ∧
      limsup (fun i ↦ ∫⁻ ω, ⨆ (q : ℚ≥0) (_ : (q : ℝ≥0) ≤ T), ‖Y i q ω - g i q ω‖ₑ ∂μ i) l < ε ∧
      limsup (fun i ↦ ∫⁻ ω, eLpNorm (Z i · ω) p (nnvolume.restrict (Iic T)) ∂μ i) l < ∞ := by
  refine ⟨fun h T ε hε ↦ ?_, fun h T ε hε ↦ ?_⟩
  · obtain ⟨ε', hε', hlt⟩ := exists_between hε
    obtain ⟨Y, Z, p, C, hp, hC, hY⟩ := h T ε' hε'
    exact ⟨Y, Z, p, hp, hY.mono fun i hi ↦ hi.1,
      (limsup_le_of_le (h := hY.mono fun i hi ↦ hi.2.1)).trans_lt hlt,
      (limsup_le_of_le (h := hY.mono fun i hi ↦ hi.2.2)).trans_lt hC.lt_top⟩
  · obtain ⟨Y, Z, p, hp, hY, hYε, hZ⟩ := h T ε hε
    obtain ⟨C, hZC, hC⟩ := exists_between hZ
    refine ⟨Y, Z, p, C, hp, hC.ne, ?_⟩
    filter_upwards [hY, eventually_lt_of_limsup_lt hYε, eventually_lt_of_limsup_lt hZC]
      with i hi hiε hiC using ⟨hi, hiε.le, hiC.le⟩

namespace IsMartingaleApproximable

/-- Martingale approximability along a filter passes to smaller filters. In particular it holds
along every filter if it holds along `⊤`, that is, uniformly in the index. -/
theorem mono (hg : IsMartingaleApproximable F μ g l) (h : l' ≤ l) :
    IsMartingaleApproximable F μ g l' := fun T ε hε ↦
  let ⟨Y, Z, p, C, hp, hC, hY⟩ := hg T ε hε
  ⟨Y, Z, p, C, hp, hC, hY.filter_mono h⟩

/-- Processes `g i` which eventually along `l` have martingale drifts `Z i` themselves are
martingale approximable along `l` if for every `T` the means of the `L^p` norms of the `Z i` on
`[0, T]` are eventually bounded along `l`, for some `p > 1`. -/
theorem of_hasMartingaleDrift {Z : ∀ i, ℝ≥0 → Ω i → ℝ}
    (hg : ∀ᶠ i in l, HasMartingaleDrift (F i) (μ i) (g i) (Z i))
    (hZ : ∀ T : ℝ≥0, ∃ p C : ℝ≥0∞, 1 < p ∧ C ≠ ∞ ∧
      ∀ᶠ i in l, ∫⁻ ω, eLpNorm (Z i · ω) p (nnvolume.restrict (Iic T)) ∂μ i ≤ C) :
    IsMartingaleApproximable F μ g l := fun T _ _ ↦
  let ⟨p, C, hp, hC, h⟩ := hZ T
  ⟨g, Z, p, C, hp, hC, (hg.and h).mono fun i hi ↦ ⟨hi.1, by simp, hi.2⟩⟩

/-- Processes which eventually along `l` are martingales are martingale approximable along `l`. In
particular, so are constants, if the measures are finite. -/
theorem of_martingale (hg : ∀ᶠ i in l, Martingale (g i) (F i) (μ i)) :
    IsMartingaleApproximable F μ g l :=
  of_hasMartingaleDrift (hg.mono fun _ hi ↦ hi.hasMartingaleDrift_zero) fun _ ↦
    ⟨∞, 0, ENNReal.one_lt_top, ENNReal.zero_ne_top, .of_forall fun i ↦ by simp⟩

/-- Under probability measures, `g` is martingale approximable along `l` if for every `ε > 0` there
is a family which is martingale approximable along `l` and which, for eventually every index along
`l`, is within `ε` of `g` at all times and outcomes. -/
theorem of_forall_exists_dist_le [∀ i, IsProbabilityMeasure (μ i)]
    (h : ∀ ε > 0, ∃ g', IsMartingaleApproximable F μ g' l ∧
      ∀ᶠ i in l, ∀ t ω, dist (g i t ω) (g' i t ω) ≤ ε) :
    IsMartingaleApproximable F μ g l := by
  intro T ε hε
  obtain ⟨r, hr, hrε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (ENNReal.half_pos hε.ne')
  obtain ⟨g', hg', hgg'⟩ := h r (by exact_mod_cast hr)
  obtain ⟨Y, Z, p, C, hp, hC, hY⟩ := hg' T (ε / 2) (ENNReal.half_pos hε.ne')
  refine ⟨Y, Z, p, C, hp, hC, (hY.and hgg').mono fun i ⟨hYi, hi⟩ ↦ ⟨hYi.1, ?_, hYi.2.2⟩⟩
  calc ∫⁻ ω, ⨆ (q : ℚ≥0) (_ : (q : ℝ≥0) ≤ T), ‖Y i q ω - g i q ω‖ₑ ∂μ i
      ≤ ∫⁻ ω, (⨆ (q : ℚ≥0) (_ : (q : ℝ≥0) ≤ T), ‖Y i q ω - g' i q ω‖ₑ) + r ∂μ i := by
        refine lintegral_mono fun ω ↦ iSup₂_le fun q hq ↦ ?_
        rw [← sub_add_sub_cancel _ (g' i q ω)]
        refine (eNorm_add_le _ _).trans (add_le_add ?_ ?_)
        · exact le_iSup₂ (f := fun (q : ℚ≥0) (_ : (q : ℝ≥0) ≤ T) ↦ ‖Y i q ω - g' i q ω‖ₑ) q hq
        · rw [← eDist_eq_eNorm_sub, edist_comm, edist_le_coe]
          exact hi q ω
    _ ≤ ε / 2 + ε / 2 := by
        rw [lintegral_add_right _ measurable_const]
        simpa using add_le_add hYi.2.1 hrε.le
    _ = ε := ENNReal.add_halves ε

/-- For processes `X i` with values in a topological space `E`, under probability measures, the
bounded continuous functions `f` for which the family `f (X i)` is martingale approximable along `l`
form a closed set for uniform convergence. -/
theorem isClosed_setOf_comp [∀ i, IsProbabilityMeasure (μ i)] {E : Type*} [TopologicalSpace E]
    (X : ∀ i, ℝ≥0 → Ω i → E) :
    IsClosed {f : E →ᵇ ℝ | IsMartingaleApproximable F μ (fun i t ω ↦ f (X i t ω)) l} := by
  refine isClosed_of_closure_subset fun f hf ↦
    mem_ofPred.2 <| of_forall_exists_dist_le fun ε hε ↦ ?_
  obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.1 hf ε hε
  exact ⟨_, hg, .of_forall fun i t ω ↦
    (BoundedContinuousFunction.dist_coe_le_dist _).trans hfg.le⟩

/-- For a family martingale approximable along `l`, the mean of a bounded adapted factor times the
next increment is small, uniformly over eventually every index along `l`, over the adapted factors
bounded by `B`, over the stopping times `σ` with finitely many rational values, and over short
rational increments `u`, as long as `σ + u ≤ T`. -/
private theorem exists_eventually_eNorm_integral_mul_sub_le [∀ i, IsFiniteMeasure (μ i)]
    (hg : IsMartingaleApproximable F μ g l) (hgm : ∀ i t, AEStronglyMeasurable (g i t) (μ i))
    (T B : ℝ≥0) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ᶠ i in l,
      ∀ h : ℝ≥0 → Ω i → ℝ, StronglyAdapted (F i) h → (∀ t ω, ‖h t ω‖ ≤ B) →
      ∀ σ : Ω i → ℚ≥0, IsStoppingTime (F i) (fun ω ↦ ((σ ω : ℝ≥0) : WithTop ℝ≥0)) →
        (range σ).Finite → ∀ u : ℚ≥0, (u : ℝ≥0) ≤ δ → (∀ ω, σ ω + u ≤ T) →
          ‖∫ ω, h (σ ω) ω * (g i (σ ω + u) ω - g i (σ ω) ω) ∂μ i‖ₑ ≤ η := by
  obtain ⟨ε, hε0, hε⟩ := ENNReal.exists_nnreal_pos_mul_lt
    (a := B * 2) (by finiteness) (ENNReal.half_pos hη.ne').ne'
  obtain ⟨Y, Z, p, C, hp, hC, hY⟩ := hg T ε (by exact_mod_cast hε0)
  have h₂ : Tendsto (fun u : ℝ≥0 ↦ B * C * (u : ℝ≥0∞) ^ (1 - 1 / p.toReal)) (𝓝[>] 0) (𝓝 0) :=
    ((ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos (ENNReal.mul_ne_top ENNReal.coe_ne_top hC)
      (by simpa using ENNReal.one_sub_toReal_div_toReal_pos hp)).comp
      (ENNReal.continuous_coe.tendsto' 0 0 ENNReal.coe_zero)).mono_left nhdsWithin_le_nhds
  obtain ⟨δ, hδ, hδ0⟩ := ((h₂.eventually_le_const (ENNReal.half_pos hη.ne')).and
    self_mem_nhdsWithin).exists
  refine ⟨δ, hδ0, hY.mono fun i ⟨hYi, hYε, hZC⟩ h hh hB σ hσ hfin u hu hT ↦ ?_⟩
  have hθ := ENNReal.one_sub_one_div_toReal_nonneg hp.le
  calc _ ≤ _ := hYi.eNorm_integral_mul_sub_le (hgm i) hh hB hσ hfin hT hp.le
    _ ≤ B * (2 * ε + C * (δ : ℝ≥0∞) ^ (1 - 1 / p.toReal)) := by gcongr
    _ = ε * (B * 2) + B * C * (δ : ℝ≥0∞) ^ (1 - 1 / p.toReal) := by ring
    _ ≤ η / 2 + η / 2 := add_le_add hε.le hδ
    _ = η := ENNReal.add_halves η

/-- If a uniformly bounded adapted family and the family of its squares are martingale approximable
along `l`, then the mean squares of the increments are small, uniformly over eventually every index
along `l`, over the stopping times `σ` with finitely many rational values, and over short rational
increments `u`, as long as `σ + u ≤ T`. -/
private theorem exists_eventually_lintegral_sq_le [∀ i, IsFiniteMeasure (μ i)]
    (hg : IsMartingaleApproximable F μ g l)
    (hg2 : IsMartingaleApproximable F μ (fun i t ω ↦ g i t ω ^ 2) l)
    (hgF : ∀ i, StronglyAdapted (F i) (g i)) {K : ℝ≥0} (hK : ∀ i t ω, ‖g i t ω‖ ≤ K)
    (T : ℝ≥0) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ᶠ i in l,
      ∀ σ : Ω i → ℚ≥0, IsStoppingTime (F i) (fun ω ↦ ((σ ω : ℝ≥0) : WithTop ℝ≥0)) →
        (range σ).Finite → ∀ u : ℚ≥0, (u : ℝ≥0) ≤ δ → (∀ ω, σ ω + u ≤ T) →
          ∫⁻ ω, ‖g i (σ ω + u) ω - g i (σ ω) ω‖ₑ ^ 2 ∂μ i ≤ η := by
  have hgm (i t) : Measurable (g i t) := (hgF i).stronglyMeasurable.measurable
  obtain ⟨δ₁, hδ₁, h₁⟩ := hg.exists_eventually_eNorm_integral_mul_sub_le
    (fun i t ↦ (hgm i t).aestronglyMeasurable) T (2 * K) (ENNReal.half_pos hη.ne')
  obtain ⟨δ₂, hδ₂, h₂⟩ := hg2.exists_eventually_eNorm_integral_mul_sub_le
    (fun i t ↦ ((hgm i t).pow_const 2).aestronglyMeasurable) T 1 (ENNReal.half_pos hη.ne')
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, (h₁.and h₂).mono fun i ⟨h₁, h₂⟩ σ hσ hfin u hu hT ↦ ?_⟩
  -- The increments `Δ` of `g` and `Δ₂` of its square, and the value `G` of `g` at time `σ`.
  set G : Ω i → ℝ := fun ω ↦ g i (σ ω) ω
  set Δ : Ω i → ℝ := fun ω ↦ g i (σ ω + u) ω - g i (σ ω) ω
  set Δ₂ : Ω i → ℝ := fun ω ↦ g i (σ ω + u) ω ^ 2 - g i (σ ω) ω ^ 2
  have h₁' : ‖∫ ω, -2 * G ω * Δ ω ∂μ i‖ₑ ≤ η / 2 :=
    h₁ (fun t ω ↦ -2 * g i t ω) (fun t ↦ (hgF i t).const_mul _)
      (fun t ω ↦ by simpa using hK i t ω) σ hσ hfin u (hu.trans (min_le_left _ _)) hT
  have h₂' : ‖∫ ω, Δ₂ ω ∂μ i‖ₑ ≤ η / 2 := by
    simpa using h₂ (fun _ _ ↦ 1) (fun _ ↦ stronglyMeasurable_const) (by simp) σ hσ hfin u
      (hu.trans (min_le_right _ _)) hT
  have hm (v : ℝ≥0) := measurable_apply_add (hgm i) hσ hfin v
  have hG : Measurable G := by simpa using hm 0
  have hi₁ : Integrable (fun ω ↦ -2 * G ω * Δ ω) (μ i) := by
    refine .of_bound ((hG.const_mul _).mul ((hm u).sub hG)).aestronglyMeasurable
      (2 * K * (K + K)) (ae_of_all _ fun ω ↦ ?_)
    rw [norm_mul, norm_mul, norm_neg, Real.norm_ofNat]
    gcongr
    · exact hK ..
    · exact norm_sub_le_of_le (hK ..) (hK ..)
  have hi₂ : Integrable Δ₂ (μ i) := by
    refine .of_bound (((hm u).pow_const 2).sub (hG.pow_const 2)).aestronglyMeasurable
      (K ^ 2 + K ^ 2) (ae_of_all _ fun ω ↦ norm_sub_le_of_le ?_ ?_) <;>
    · rw [norm_pow]
      gcongr
      exact hK ..
  have hsq (ω : Ω i) : Δ ω ^ 2 = Δ₂ ω + -2 * G ω * Δ ω := by simp only [Δ, Δ₂, G]; ring
  have hi : Integrable (fun ω ↦ Δ ω ^ 2) (μ i) :=
    (hi₂.add hi₁).congr (ae_of_all _ fun ω ↦ (hsq ω).symm)
  calc ∫⁻ ω, ‖Δ ω‖ₑ ^ 2 ∂μ i
      = ENNReal.ofReal (∫ ω, Δ ω ^ 2 ∂μ i) := by
        rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun ω ↦ sq_nonneg _)]
        simp only [← Real.eNorm_of_nonneg (sq_nonneg _), eNorm_pow]
    _ = ENNReal.ofReal (∫ ω, Δ₂ ω ∂μ i + ∫ ω, -2 * G ω * Δ ω ∂μ i) := by
        simp only [hsq, integral_add hi₂ hi₁]
    _ ≤ η / 2 + η / 2 :=
        (Real.ofReal_le_eNorm _).trans <| (eNorm_add_le _ _).trans (add_le_add h₂' h₁')
    _ = η := ENNReal.add_halves η

/-- Let the processes `g i` be uniformly bounded, adapted and right-continuous under finite
measures, and let both `g i` and `(g i) ^ 2` be martingale approximable along `l`. Then for all `N`
and `η > 0` there is a `δ > 0` such that, for eventually every `i` along `l`, all stopping times
`τ ≤ N` and all `u ≤ δ`, the mean square of the increment of `g i` over `[τ, τ + u]` is at most `η`.
-/
theorem exists_eventually_lintegral_eNorm_sub_sq_le [∀ i, IsFiniteMeasure (μ i)]
    (hg : IsMartingaleApproximable F μ g l)
    (hg2 : IsMartingaleApproximable F μ (fun i t ω ↦ g i t ω ^ 2) l)
    (hgF : ∀ i, StronglyAdapted (F i) (g i)) (hc : ∀ i ω, IsRightContinuous (g i · ω))
    {K : ℝ≥0} (hK : ∀ i t ω, ‖g i t ω‖ ≤ K) (N : ℝ≥0) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ᶠ i in l,
      ∀ τ : Ω i → ℝ≥0, IsStoppingTime (F i) (fun ω ↦ (τ ω : WithTop ℝ≥0)) →
      (∀ ω, τ ω ≤ N) → ∀ u ≤ δ,
        ∫⁻ ω, ‖g i (τ ω + u) ω - g i (τ ω) ω‖ₑ ^ 2 ∂μ i ≤ η := by
  have hgm (i t) : Measurable (g i t) := (hgF i).stronglyMeasurable.measurable
  obtain ⟨δ, hδ, h⟩ := hg.exists_eventually_lintegral_sq_le hg2 hgF hK (N + 1 + 1) hη
  refine ⟨min δ 1 / 2, by positivity, h.mono fun i h τ hτ hτN u hu ↦ ?_⟩
  -- Approximate `τ` and `u` from above by rational times.
  obtain ⟨σ, hσ, hτσ, hσ1, hfin, hσlim⟩ := hτ.exists_seq_nnrat_tendsto
  replace hfin := hfin ⟨N, forall_mem_range.2 hτN⟩
  obtain ⟨v, -, huv, hvlim⟩ :=
    NNRat.denseRange_cast_nnreal.exists_seq_strictAnti_tendsto NNRat.cast_strictMono.monotone u
  let Δ (k : ℕ) (ω : Ω i) : ℝ := g i (σ k ω + v k) ω - g i (σ k ω) ω
  have hΔm (k) : Measurable (Δ k) :=
    (measurable_apply_add (hgm i) (hσ k) (hfin k) _).sub <| by
      simpa using measurable_apply_add (hgm i) (hσ k) (hfin k) 0
  have hrc (ω : Ω i) {a : ℕ → ℝ≥0} {s : ℝ≥0} (ha : Tendsto a atTop (𝓝 s)) (hs : ∀ k, s ≤ a k) :
      Tendsto (fun k ↦ g i (a k) ω) atTop (𝓝 (g i s ω)) :=
    (continuousWithinAt_Ioi_iff_Ici.1 (hc i ω s)).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨ha, .of_forall hs⟩)
  have hΔ (ω : Ω i) : Tendsto (Δ · ω) atTop (𝓝 (g i (τ ω + u) ω - g i (τ ω) ω)) :=
    (hrc ω ((hσlim ω).add hvlim) fun k ↦ add_le_add (hτσ k ω) (huv k).le).sub
      (hrc ω (hσlim ω) fun k ↦ hτσ k ω)
  calc ∫⁻ ω, ‖g i (τ ω + u) ω - g i (τ ω) ω‖ₑ ^ 2 ∂μ i
      = ∫⁻ ω, liminf (fun k ↦ ‖Δ k ω‖ₑ ^ 2) atTop ∂μ i :=
        lintegral_congr fun ω ↦ (((ENNReal.continuous_pow 2).tendsto _).comp
          (hΔ ω).eNorm).liminf_eq.symm
    _ ≤ liminf (fun k ↦ ∫⁻ ω, ‖Δ k ω‖ₑ ^ 2 ∂μ i) atTop :=
        lintegral_liminf_le fun k ↦ (hΔm k).eNorm.pow_const 2
    _ ≤ η := by
        refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
        filter_upwards [hvlim.eventually_le_const
          (hu.trans_lt (half_lt_self (lt_min hδ one_pos)))] with k hk
        refine h (σ k) (hσ k) (hfin k) (v k) (hk.trans (min_le_left _ _)) fun ω ↦ ?_
        exact add_le_add ((hσ1 k ω).trans (by gcongr; exact hτN ω)) (hk.trans (min_le_right _ _))

/-- **Uniformly small increments from martingale approximations.** Let the processes `g i` be
uniformly bounded, adapted and right-continuous under finite measures, and let both `g i` and
`(g i) ^ 2` be martingale approximable along `l`. Then for all `N` and `ε, η > 0` there is a `δ > 0`
such that, for eventually every `i` along `l`, all stopping times `τ ≤ N` and all `u ≤ δ`, the
increment of `g i` over `[τ, τ + u]` is at least `ε` with measure at most `η`. -/
theorem exists_eventually_measure_le_dist_le [∀ i, IsFiniteMeasure (μ i)]
    (hg : IsMartingaleApproximable F μ g l)
    (hg2 : IsMartingaleApproximable F μ (fun i t ω ↦ g i t ω ^ 2) l)
    (hgF : ∀ i, StronglyAdapted (F i) (g i)) (hc : ∀ i ω, IsRightContinuous (g i · ω))
    {K : ℝ≥0} (hK : ∀ i t ω, ‖g i t ω‖ ≤ K)
    (N : ℝ≥0) {ε : ℝ} (hε : 0 < ε) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ᶠ i in l,
      ∀ τ : Ω i → ℝ≥0, IsStoppingTime (F i) (fun ω ↦ (τ ω : WithTop ℝ≥0)) →
      (∀ ω, τ ω ≤ N) → ∀ u ≤ δ, μ i {ω | ε ≤ dist (g i (τ ω + u) ω) (g i (τ ω) ω)} ≤ η := by
  have hε2 : ENNReal.ofReal ε ^ 2 ≠ 0 := by simpa using hε
  obtain ⟨δ, hδ, h⟩ := hg.exists_eventually_lintegral_eNorm_sub_sq_le hg2 hgF hc hK N
    (η := η * ENNReal.ofReal ε ^ 2) (ENNReal.mul_pos hη.ne' hε2)
  refine ⟨δ, hδ, h.mono fun i h τ hτ hτN u hu ↦ ?_⟩
  have hm (v : ℝ≥0) : AEMeasurable (fun ω ↦ g i (τ ω + v) ω) (μ i) := by
    simpa only [← WithTop.coe_add, stoppedValue_coe] using
      (hτ.add_const_of_nonneg (zero_le (a := v))).aemeasurable_stoppedValue (U := g i)
        (fun _ ↦ (hgF i).stronglyMeasurable.measurable)
        (ae_of_all _ fun ω _ ↦ continuousWithinAt_Ioi_iff_Ici.1 (hc i ω _))
  have hm₀ : AEMeasurable (fun ω ↦ g i (τ ω) ω) (μ i) := by simpa using hm 0
  calc μ i {ω | ε ≤ dist (g i (τ ω + u) ω) (g i (τ ω) ω)}
      = μ i {ω | ENNReal.ofReal ε ^ 2 ≤ ‖g i (τ ω + u) ω - g i (τ ω) ω‖ₑ ^ 2} := by
        simp only [ENNReal.pow_le_pow_left_iff two_ne_zero, ← eDist_eq_eNorm_sub, edist_dist,
          ENNReal.ofReal_le_ofReal_iff dist_nonneg]
    _ ≤ (η * ENNReal.ofReal ε ^ 2) / ENNReal.ofReal ε ^ 2 :=
        (meas_ge_le_lintegral_div (((hm u).sub hm₀).eNorm.pow_const 2) hε2 (by simp)).trans <| by
          gcongr
          exact h τ hτ hτN u hu
    _ = η := ENNReal.mul_div_cancel_right hε2 (by simp)

end IsMartingaleApproximable

end TauCeti
