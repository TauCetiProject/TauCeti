/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LevyProcesses.StrongMarkov
public import TauCeti.Probability.Process.Poisson.Filtered
import TauCeti.Probability.Independence.Filtration
import TauCeti.Probability.Independence.Process.HasIndepIncrements
import TauCeti.Probability.LevyProcesses.Poisson.Basic
import TauCeti.Probability.Process.Filtration.Natural
import TauCeti.Probability.Process.Poisson.Existence
import TauCeti.Probability.Process.Stopping

/-!
# Examples: the strong Markov property of Lévy processes

Worked instances of `TauCeti.IsLevyProcessInLaw.strongMarkov`.

* At a fixed time `s`, a constant stopping time, it is the Markov property at `s`.
* The stopping time must be almost surely finite. Let `N` be a rate-one Poisson process relative to
  a filtration `ℱ` and `Z` a fair coin known at time `0`. Then `τ = 0` where `Z` shows `false` and
  `τ = ∞` where it shows `true` is a stopping time. Where `τ = ∞`, the restarted process `Y` starts
  from a fixed time `c`. The event `A` that `Z` shows `true` and `N (c + 1) - N c ≥ 1`
  belongs to the σ-algebra of `τ`, which contains every event of `⨆ t, ℱ t` disjoint from
  `{τ < ∞}`. With `p = 1 - e⁻¹`, the event `A ∩ {Y 1 ≥ 1}` has probability `p / 2`, whereas
  `P(A) P(Y 1 ≥ 1) = p² / 2`: the restarted process is not independent of the past.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped NNReal ENNReal

namespace TauCeti.Examples.LevyStrongMarkov

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

-- The Markov property at a fixed time `s` is the case of the constant stopping time `s`. The
-- hypotheses `hXm` and `hrc` are those of `strongMarkov`. At a fixed time the conclusion holds
-- without them, by `IsLevyProcessInLaw.shift`, `IsLevyProcessInLaw.hasLaw_shift` and
-- `Adapted.indep_comap_shift_sub`.
example {X : ℝ≥0 → Ω → ℝ} (hX : IsLevyProcessInLaw X P) (hXm : Measurable (Function.uncurry X))
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) (hℱ : StronglyAdapted ℱ X)
    (hindep : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → Indep (.comap (X t - X s) inferInstance) (ℱ s) P)
    (s : ℝ≥0) :
    IsLevyProcessInLaw (fun t ω ↦ X (s + t) ω - X s ω) P ∧
      P.map (fun ω t ↦ X (s + t) ω - X s ω) = P.map (fun ω t ↦ X t ω) ∧
      Indep (.comap (fun ω t ↦ X (s + t) ω - X s ω) inferInstance) (ℱ s) P := by
  have h := hX.strongMarkov hXm hrc hℱ hindep (isStoppingTime_const ℱ s)
    (ae_of_all _ fun _ ↦ WithTop.coe_ne_top)
  rw [IsStoppingTime.measurableSpace_const] at h
  simpa only [WithTop.untopD_coe] using h

/-! ### A stopping time that is infinite with probability `1 / 2` -/

variable {N : ℝ≥0 → Ω → ℝ} {Z : Ω → Bool}

/-- The random time equal to `∞` where the coin `Z` shows `true` and to `0` elsewhere. -/
def coinTime (Z : Ω → Bool) : Ω → WithTop ℝ≥0 :=
  {ω | Z ω = false}.piecewise (fun _ ↦ ((0 : ℝ≥0) : WithTop ℝ≥0)) fun _ ↦ ⊤

lemma coinTime_of_false {ω : Ω} (h : Z ω = false) : coinTime Z ω = (0 : ℝ≥0) := by
  simp [coinTime, h]

@[simp]
lemma coinTime_eq_top_iff {ω : Ω} : coinTime Z ω = ⊤ ↔ Z ω = true := by
  cases h : Z ω <;> simp [coinTime, h]

/-- If the coin is known at time `0`, its random time is a stopping time. -/
lemma isStoppingTime_coinTime (hZ : Measurable[ℱ 0] Z) : IsStoppingTime ℱ (coinTime Z) :=
  (isStoppingTime_const ℱ 0).piecewise_top <| by
    rw [IsStoppingTime.measurableSpace_const]
    exact hZ (measurableSet_singleton false)

/-- The fixed time from which the process is restarted where `coinTime Z = ∞`. -/
def fallbackTime : ℝ≥0 := (⊤ : WithTop ℝ≥0).untopA

lemma untopA_top : (⊤ : WithTop ℝ≥0).untopA = fallbackTime := by rw [fallbackTime]

/-- The event `A` that the coin shows `true` and `N` increases by at least `1` over the unit
interval after the fixed time. -/
def lateEvent (N : ℝ≥0 → Ω → ℝ) (Z : Ω → Bool) : Set Ω :=
  Z ⁻¹' {true} ∩ {ω | 1 ≤ N (fallbackTime + 1) ω - N fallbackTime ω}

@[simp]
lemma mem_lateEvent {ω : Ω} :
    ω ∈ lateEvent N Z ↔ Z ω = true ∧ 1 ≤ N (fallbackTime + 1) ω - N fallbackTime ω := by
  simp [lateEvent]

/-- The event `{Y 1 ≥ 1}` for the process `Y` restarted at `coinTime Z`. -/
def restartEvent (N : ℝ≥0 → Ω → ℝ) (Z : Ω → Bool) : Set Ω :=
  {ω | 1 ≤ N ((coinTime Z ω).untopA + 1) ω - N (coinTime Z ω).untopA ω}

@[simp]
lemma mem_restartEvent {ω : Ω} :
    ω ∈ restartEvent N Z ↔ 1 ≤ N ((coinTime Z ω).untopA + 1) ω - N (coinTime Z ω).untopA ω := by
  simp [restartEvent]

/-- The restarted process has `Y 1 ≥ 1` in two cases, according to the coin. -/
private lemma restartEvent_eq (N : ℝ≥0 → Ω → ℝ) (Z : Ω → Bool) :
    restartEvent N Z = Z ⁻¹' {false} ∩ {ω | 1 ≤ N (0 + 1) ω - N 0 ω} ∪ lateEvent N Z := by
  ext ω
  cases h : Z ω with
  | true => simp [mem_restartEvent, mem_lateEvent, coinTime_eq_top_iff.2 h, ← untopA_top, h]
  | false => simp [mem_restartEvent, mem_lateEvent, coinTime_of_false h, h]

private lemma lateEvent_inter_restartEvent (N : ℝ≥0 → Ω → ℝ) (Z : Ω → Bool) :
    lateEvent N Z ∩ restartEvent N Z = lateEvent N Z := by
  rw [restartEvent_eq, Set.inter_eq_left]
  exact Set.subset_union_right

/-- The event `A` belongs to the σ-algebra of the stopping time, since it does not meet
`{coinTime Z < ∞}`. -/
lemma measurableSet_lateEvent (hN : Adapted ℱ N) (hZ : Measurable[ℱ 0] Z) :
    MeasurableSet[(isStoppingTime_coinTime hZ).measurableSpace] (lateEvent N Z) := by
  refine (isStoppingTime_coinTime hZ).measurableSet_of_disjoint_lt_top ?_ ?_
  · rw [lateEvent]
    exact (le_iSup ℱ 0 _ (hZ (measurableSet_singleton true))).inter
      (hN.comap_sub_le_iSup _ _ _ ⟨Set.Ici 1, measurableSet_Ici, rfl⟩)
  · simp +contextual [Set.disjoint_left, lt_top_iff_ne_top]

/-- The event that the coin shows `b` and `N (s + 1) - N s ≥ 1` has probability
`P(Z = b) (1 - e⁻¹)`. -/
private lemma measureReal_coin_inter (h : IsFilteredPoissonProcess ℱ 1 N P)
    (hZ : Measurable[ℱ 0] Z) (b : Bool) (s : ℝ≥0) :
    P.real (Z ⁻¹' {b} ∩ {ω | 1 ≤ N (s + 1) ω - N s ω}) =
      P.real (Z ⁻¹' {b}) * (1 - exp (-1)) := by
  have hs : s ≤ s + 1 := le_self_add
  have hD : MeasurableSet[.comap (N (s + 1) - N s) inferInstance]
      {ω | 1 ≤ N (s + 1) ω - N s ω} := ⟨Set.Ici 1, measurableSet_Ici, rfl⟩
  have hp : P.real {ω | 1 ≤ N (s + 1) ω - N s ω} = 1 - exp (-1) := by
    simpa using h.measureReal_one_le_sub hs
  have hind := (Indep_iff _ _ _).1 (h.indep_sub hs).symm _ _
    (ℱ.mono zero_le _ (hZ (measurableSet_singleton b))) hD
  rw [measureReal_def, hind, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, hp]

/-- `P(A) = q p`, with `q = P(Z = true)` and `p = 1 - e⁻¹`. -/
private lemma measureReal_lateEvent (h : IsFilteredPoissonProcess ℱ 1 N P)
    (hZ : Measurable[ℱ 0] Z) :
    P.real (lateEvent N Z) = P.real (Z ⁻¹' {true}) * (1 - exp (-1)) := by
  rw [lateEvent, measureReal_coin_inter h hZ]

/-- `P(Y 1 ≥ 1) = p` with `p = 1 - e⁻¹`, as for `N 1`. -/
private lemma measureReal_restartEvent (h : IsFilteredPoissonProcess ℱ 1 N P)
    (hZ : Measurable[ℱ 0] Z) :
    P.real (restartEvent N Z) = 1 - exp (-1) := by
  have := h.isProbabilityMeasure
  have hZm : MeasurableSet (Z ⁻¹' {true}) := ℱ.le 0 _ (hZ (measurableSet_singleton true))
  have hD : MeasurableSet {ω | 1 ≤ N (fallbackTime + 1) ω - N fallbackTime ω} :=
    ((h.measurable _).sub (h.measurable _)) measurableSet_Ici
  have hcompl : Z ⁻¹' {false} = (Z ⁻¹' {true})ᶜ := by
    rw [← Set.preimage_compl, Bool.compl_singleton, Bool.not_true]
  have hfalse : P.real (Z ⁻¹' {false}) = 1 - P.real (Z ⁻¹' {true}) := by
    rw [hcompl, probReal_compl_eq_one_sub hZm]
  have hsplit : P.real (restartEvent N Z) =
      P.real (Z ⁻¹' {false} ∩ {ω | 1 ≤ N (0 + 1) ω - N 0 ω}) + P.real (lateEvent N Z) := by
    rw [restartEvent_eq, lateEvent]
    refine measureReal_union ?_ (hZm.inter hD)
    rw [hcompl]
    exact disjoint_compl_left.mono Set.inter_subset_left Set.inter_subset_left
  rw [hsplit, measureReal_lateEvent h hZ, measureReal_coin_inter h hZ, hfalse]
  ring

/-- For a fair coin, `P(A ∩ {Y 1 ≥ 1}) = p / 2`, whereas `P(A) P(Y 1 ≥ 1) = p² / 2`, with
`p = 1 - e⁻¹`. -/
theorem measureReal_lateEvent_inter_restartEvent (h : IsFilteredPoissonProcess ℱ 1 N P)
    (hZ : Measurable[ℱ 0] Z) (hhalf : P.real (Z ⁻¹' {true}) = 1 / 2) :
    P.real (lateEvent N Z ∩ restartEvent N Z) = (1 - exp (-1)) / 2 ∧
      P.real (lateEvent N Z) * P.real (restartEvent N Z) = (1 - exp (-1)) ^ 2 / 2 := by
  rw [lateEvent_inter_restartEvent, measureReal_lateEvent h hZ, measureReal_restartEvent h hZ,
    hhalf]
  exact ⟨by ring, by ring⟩

/-- **The strong Markov property fails at a stopping time that is not almost surely finite**: the
process restarted at `coinTime Z` is not independent of the σ-algebra of `coinTime Z`, unless the
coin almost surely shows `false`. -/
theorem not_indep_restart (h : IsFilteredPoissonProcess ℱ 1 N P) (hZ : Measurable[ℱ 0] Z)
    (htrue : P.real (Z ⁻¹' {true}) ≠ 0) :
    ¬ Indep (.comap (fun ω (t : ℝ≥0) ↦
        N ((coinTime Z ω).untopA + t) ω - N (coinTime Z ω).untopA ω) inferInstance)
      (isStoppingTime_coinTime hZ).measurableSpace P := by
  intro hind
  have hR : MeasurableSet[.comap (fun ω (t : ℝ≥0) ↦
      N ((coinTime Z ω).untopA + t) ω - N (coinTime Z ω).untopA ω) inferInstance]
      (restartEvent N Z) :=
    ⟨{x | 1 ≤ x 1}, measurable_pi_apply 1 measurableSet_Ici, by ext ω; simp⟩
  have hmul := congrArg ENNReal.toReal
    ((Indep_iff _ _ _).1 hind.symm _ _ (measurableSet_lateEvent h.adapted hZ) hR)
  rw [ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, ← measureReal_def,
    lateEvent_inter_restartEvent, measureReal_restartEvent h hZ] at hmul
  -- `P(A) = P(A) p` is impossible, since `P(A) ≠ 0` and `0 < p < 1`.
  have hp : exp (-1) < 1 := by simp
  have hA : P.real (lateEvent N Z) ≠ 0 := by
    rw [measureReal_lateEvent h hZ]
    exact mul_ne_zero htrue (sub_pos.2 hp).ne'
  linarith [(mul_eq_left₀ hA).1 hmul.symm, exp_pos (-1)]

/-- **Almost sure finiteness cannot be dropped from `TauCeti.IsLevyProcessInLaw.strongMarkov`**:
there are a Lévy process in law with right-continuous paths, adapted to a filtration whose past is
independent of later increments, and a stopping time `τ` of that filtration such that the process
restarted at `τ` is not independent of the σ-algebra of `τ`. -/
theorem exists_not_indep_restart :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (X : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime ℱ τ),
      IsLevyProcessInLaw X P ∧ (∀ ω, IsRightContinuous (X · ω)) ∧ StronglyAdapted ℱ X ∧
        (∀ ⦃s t : ℝ≥0⦄, s ≤ t → Indep (.comap (X t - X s) inferInstance) (ℱ s) P) ∧
        ¬ Indep (.comap (fun ω (t : ℝ≥0) ↦ X ((τ ω).untopA + t) ω - X (τ ω).untopA ω)
          inferInstance) hτ.measurableSpace P := by
  obtain ⟨Ω, _, P, K, hK, hP, hpath⟩ := exists_isFilteredPoissonProcess 1
  have := hP.isProbabilityMeasure
  -- Adjoin a fair coin, known from time `0`, to the probability space.
  let Q : Measure (Ω × Bool) := P.prod (uniformOn Set.univ)
  let N : ℝ≥0 → Ω × Bool → ℝ := fun t z ↦ K t z.1
  have hfst : HasLaw Prod.fst P Q := measurePreserving_fst.hasLaw
  have hN (t : ℝ≥0) : StronglyMeasurable (N t) := (hK t).comp_measurable measurable_fst
  have hKm : Measurable fun ω t ↦ (K t ω : ℝ) := .of_eval fun t ↦ (hK t).measurable
  -- `N` has the path law of the given Poisson process.
  have hlaw := hasLaw_map (P := P) hKm.aemeasurable
  have hNP : IsFilteredPoissonProcess (Filtration.natural N hN) 1 N Q :=
    (hP.hasIndepIncrements.of_identDistrib
      (hlaw.identDistrib (hlaw.comp hfst))).isFilteredPoissonProcess_natural hN
      (Measure.quasiMeasurePreserving_fst.ae hP.eval_zero_ae_eq_zero)
      fun s t hst ↦ (hP.hasLaw_sub hst).comp hfst
  let 𝒢 : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Ω × Bool)) :=
    .const ℝ≥0 (.comap Prod.snd inferInstance) measurable_snd.comap_le
  have hind : Indep (⨆ t, Filtration.natural N hN t) (⨆ t, 𝒢 t) Q := by
    simp only [Filtration.iSup_natural_eq_comap, 𝒢, Filtration.const_apply, ciSup_const]
    exact (IndepFun_iff_Indep _ _ _).1 (indepFun_prod hKm measurable_id)
  have h := hNP.sup_of_indep hind
  have hZ : Measurable[(Filtration.natural N hN ⊔ 𝒢) 0] (Prod.snd : Ω × Bool → Bool) :=
    Measurable.of_comap_le ((le_sup_right : 𝒢 ≤ Filtration.natural N hN ⊔ 𝒢) 0)
  refine ⟨Ω × Bool, _, Q, Filtration.natural N hN ⊔ 𝒢, N, _, isStoppingTime_coinTime hZ,
    h.isLevyProcessInLaw, fun z ↦ (hpath z.1).isCadlag_natCast.isRightContinuous,
    h.stronglyAdapted, h.indep_sub, not_indep_restart h hZ ?_⟩
  -- The coin is fair, so it shows `true` with positive probability.
  rw [measurePreserving_snd.measureReal_preimage (measurableSet_singleton true).nullMeasurableSet,
    measureReal_def, uniformOn_univ]
  simp

end TauCeti.Examples.LevyStrongMarkov
