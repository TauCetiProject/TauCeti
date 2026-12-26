/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.MarkovChain.StrongStationaryTime
import TauCeti.MeasureTheory.Measure.Restrict
import TauCeti.Probability.Independence.Thinning
import TauCeti.Probability.MarkovChain.Filtered.Independent
import TauCeti.Probability.MarkovChain.Filtered.Path
import TauCeti.Probability.Process.HittingTime.Basic
import TauCeti.Probability.Process.Stopping.Basic
import TauCeti.Probability.ProductMeasure.Prod

/-!
# An optimal strong stationary time

For a strong stationary time `τ` of a chain started at `x` with an invariant probability `π` that
charges every state, the separation distance `s_x(t)` from `π` is at most `P(τ > t)`
(`TauCeti.Probability.IsStrongStationaryTime.sepDist_le`). The bound is sharp: some chain from `x`
has a `τ` with `P(τ > t) = s_x(t)` for every `t` at once
(`TauCeti.Probability.exists_strongStationaryTime_measureReal_eq_sepDist`). The source has a finite
space, but measurable singletons suffice. If `π` misses a state, `τ = ∞` a.s., maybe not optimal.

If `τ` is a strong stationary time, `a t = P(τ ≤ t)` is nondecreasing and `a t • π` is at most the
law of `X t` (`TauCeti.Probability.IsStrongStationaryTime.smul_le_map`). Conversely, given a fresh
uniform variable `U t` at each time `t`, every such `a`, for instance `a t = 1 - s_x(t)`, is the
distribution function of a strong stationary time on any state space
(`TauCeti.Probability.IsMarkovChain.exists_isStrongStationaryTime_measure_eq`): stop at the first
`t` with `U t < q t (X t)`. Here `q t` is the density of `(a t - a (t - 1)) • π` relative to the law
of `X t` minus `a (t - 1) • π`, the law of `X t` before stopping, and `a (-1) = 0`.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, Section 6.7 and Proposition 6.21, p. 85.
* D. Aldous and P. Diaconis, *Strong uniform times and finite random walks*, Advances in Applied
  Mathematics 8 (1987), 69–97, to which the Notes to Chapter 6 of the book attribute the result.
-/

public section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal

namespace TauCeti.Probability

variable {Ω S : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace S] {μ : Measure Ω}
  {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → S} {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S}
  {U : ℕ → Ω → ℝ} {a : ℕ → ℝ≥0∞}

/-- **The stopping events.** For a chain `X` with invariant measure `π`, fresh uniform variables
`U t` and a nondecreasing `a` with `a t • π` at most the law of `X t`, there are events `H t`, known
at time `t`, such that the law of `X t` is a multiple of `π` on the event that `H t` is the first of
them to occur, and its whole law without the part `a t • π` if none of `H 0, …, H t` occurs. -/
private theorem exists_stoppingEvents (hX : IsMarkovChain ℱ X κ μ) (hπ : κ.Invariant π)
    (hUℱ : Adapted ℱ U) (hU : ∀ t, HasLaw (U t) (uniformMeasure 0 1) μ)
    (hind : ∀ t, Indep (MeasurableSpace.comap (X t) inferInstance ⊔ ⨆ s < t, ℱ s)
      (MeasurableSpace.comap (U t) inferInstance) μ)
    (ha : Monotone a) (hdom : ∀ t, a t • π ≤ μ.map (X t)) :
    ∃ H : ℕ → Set Ω, (∀ t, MeasurableSet[ℱ t] (H t)) ∧ ∀ t,
      (∃ c : ℝ≥0∞, (μ.restrict ({ω | ∀ s < t, ω ∉ H s} ∩ H t)).map (X t) = c • π) ∧
      (μ.restrict {ω | ∀ s < t + 1, ω ∉ H s}).map (X t) + a t • π = μ.map (X t) := by
  -- `b t` is the mass to be stopped before time `t`.
  obtain ⟨b, hb_zero, hb_succ⟩ : ∃ b : ℕ → ℝ≥0∞, b 0 = 0 ∧ ∀ t, b (t + 1) = a t :=
    ⟨fun t ↦ Nat.casesOn t 0 a, rfl, fun _ ↦ rfl⟩
  have hb (t : ℕ) : b t ≤ a t := by cases t <;> simp [hb_zero, hb_succ, ha (Nat.le_succ _)]
  let H (t : ℕ) : Set Ω :=
    {ω | U t ω < (((a t - b t) • π).rnDeriv (μ.map (X t) - b t • π) (X t ω)).toReal}
  have hH (t : ℕ) : MeasurableSet[ℱ t] (H t) := measurableSet_lt (hUℱ t)
    ((Measure.measurable_rnDeriv _ _).ennreal_toReal.comp (hX.adapted t))
  let E (t : ℕ) : Set Ω := {ω | ∀ s < t, ω ∉ H s}
  have hE (t : ℕ) : MeasurableSet[⨆ s < t, ℱ s] (E t) := by
    simp only [E, ofPred_forall]
    exact .iInter fun s ↦ .iInter fun hs ↦
      le_iSup₂ (f := fun s (_ : s < t) ↦ (ℱ s : MeasurableSpace Ω)) s hs _ (hH s).compl
  have hrec (t : ℕ) : E (t + 1) = E t \ H t := by ext; simp [E, le_iff_lt_or_eq, or_imp, forall_and]
  have := hX.isFiniteMeasure
  -- One stopping decision: the event `H t` takes the part `(a t - b t) • π` from the law on `E t`.
  have hstep (t : ℕ) (h : (μ.restrict (E t)).map (X t) + b t • π = μ.map (X t)) :
      (μ.restrict (E t ∩ H t)).map (X t) = (a t - b t) • π ∧
        (μ.restrict (E (t + 1))).map (X t) + a t • π = μ.map (X t) := by
    have : IsFiniteMeasure (b t • π) := isFiniteMeasure_of_le _ (h ▸ Measure.le_add_left le_rfl)
    have e : (a t - b t) • π + b t • π = a t • π := by rw [← add_smul, tsub_add_cancel_of_le (hb t)]
    have hstop : (μ.restrict (E t ∩ H t)).map (X t) = (a t - b t) • π := by
      simp only [H, ← h, Measure.add_sub_cancel]
      exact map_restrict_inter_setOf_lt_rnDeriv (sup_le hX.adapted.measurable.comap_le
          (iSup₂_le fun s _ ↦ ℱ.le s)) (.of_comap_le le_sup_left) hUℱ.measurable (hU t) (hind t)
        (le_sup_right (a := MeasurableSpace.comap (X t) inferInstance) _ (hE t))
        (Measure.le_of_add_le_add_left (μ := b t • π) <| by
          rw [add_comm, e, add_comm, h]; exact hdom t)
    have hsplit : (a t - b t) • π + (μ.restrict (E (t + 1))).map (X t) =
        (μ.restrict (E t)).map (X t) := by
      rw [← hstop, hrec, ← Measure.map_add _ _ hX.adapted.measurable,
        Measure.restrict_inter_add_sdiff _ (ℱ.le t _ (hH t))]
    exact ⟨hstop, by rw [← h, ← hsplit, ← e]; abel⟩
  have hinv (t : ℕ) : (μ.restrict (E t)).map (X t) + b t • π = μ.map (X t) := by
    induction t with
    | zero => simp [E, hb_zero]
    | succ t ih =>
      -- One step of the chain, on the event of not stopping up to time `t` and on the whole space.
      have hEt : MeasurableSet[ℱ t] (E (t + 1)) :=
        iSup₂_le (fun s (hs : s < t + 1) ↦ ℱ.mono (Nat.lt_succ_iff.1 hs)) _ (hE (t + 1))
      calc _ = κ ∘ₘ ((μ.restrict (E (t + 1))).map (X t) + a t • π) := by
            simp [hX.map_restrict_add t 1 hEt, Measure.comp_add, Measure.comp_smul, hπ.def, hb_succ]
        _ = μ.map (X (t + 1)) := by
            simpa [(hstep t ih).2] using (hX.map_restrict_add t 1 .univ).symm
  exact ⟨H, hH, fun t ↦ ⟨⟨_, (hstep t (hinv t)).1⟩, (hstep t (hinv t)).2⟩⟩

/-- **Strong stationary times with a prescribed distribution.** Let `X` be a Markov chain relative
to `ℱ` with invariant probability measure `π`. Let `U` be adapted to `ℱ`, with each `U t` uniform on
`[0, 1]` and independent of `X t` and the levels `ℱ s` with `s < t` together. If `a` is
nondecreasing and `a t • π` is at most the law of `X t` for every `t`, then some strong stationary
time `τ` for `π` has `μ (τ ≤ t) = a t` for every `t`. -/
theorem IsMarkovChain.exists_isStrongStationaryTime_measure_eq [IsProbabilityMeasure π]
    (hX : IsMarkovChain ℱ X κ μ) (hπ : κ.Invariant π) (hUℱ : Adapted ℱ U)
    (hU : ∀ t, HasLaw (U t) (uniformMeasure 0 1) μ)
    (hind : ∀ t, Indep (MeasurableSpace.comap (X t) inferInstance ⊔ ⨆ s < t, ℱ s)
      (MeasurableSpace.comap (U t) inferInstance) μ)
    (ha : Monotone a) (hdom : ∀ t, a t • π ≤ μ.map (X t)) :
    ∃ τ : Ω → WithTop ℕ, IsStrongStationaryTime ℱ X π τ μ ∧ ∀ t : ℕ, μ {ω | τ ω ≤ t} = a t := by
  have : IsProbabilityMeasure μ := (hU 0).isProbabilityMeasure_iff.2 inferInstance
  obtain ⟨H, hH, hlaw⟩ := exists_stoppingEvents hX hπ hUℱ hU hind ha hdom
  -- Stop at the first time `t` at which `H t` occurs.
  let τ (ω : Ω) : WithTop ℕ := hittingAfter (fun t ↦ ω ∈ H t) {True} 0
  have hτ_eq (t : ℕ) : {ω | τ ω = t} = {ω | ∀ s < t, ω ∉ H s} ∩ H t := by
    simp only [τ, Nat.cast_withTop, hittingAfter_eq_iff]; ext; simp [and_comm]
  have hτ_le (t : ℕ) : {ω | τ ω ≤ t}ᶜ = {ω | ∀ s < t + 1, ω ∉ H s} := by
    simp only [τ, Nat.cast_withTop, Function.hittingAfter_le_iff]; ext; simp
  have hτ : IsStoppingTime ℱ τ := Adapted.isStoppingTime_hittingAfter
    (fun t ↦ (@measurable_mem _ _ (ℱ t)).2 (hH t)) (measurableSet_singleton _)
  refine ⟨τ, ⟨hτ, fun t B hB ↦ ?_⟩, fun t ↦ ?_⟩
  · obtain ⟨c, hc⟩ := (hlaw t).1
    have h := (map_restrict_eq_smul_iff hX.adapted.measurable).1 (hτ_eq t ▸ hc)
    rw [inter_comm, h B hB, show μ {ω | τ ω = t} = c by simpa using h univ .univ]
  · have h := congrArg (· univ) (hlaw t).2
    simp only [add_apply, Measure.map_apply hX.adapted.measurable .univ, preimage_univ, ← hτ_le,
      Measure.restrict_apply_univ, smul_apply, smul_eq_mul, measure_univ, mul_one] at h
    rw [← ENNReal.add_right_inj (measure_ne_top μ {ω | τ ω ≤ t}ᶜ), h, add_comm,
      measure_add_measure_compl (ℱ.le t _ (hτ.measurableSet_le_natCast t)), measure_univ]

/-- **A strong stationary time whose tail is the separation distance.** Let `κ` be a Markov kernel
on a space with measurable singletons, `π` an invariant probability measure and `x` a state. Then
there are a probability measure `P` on `(ℕ → S) × (ℕ → ℝ)`, a filtration `ℱ` and a strong stationary
time `τ` for `π` such that the first coordinate is a Markov chain with kernel `κ` relative to `ℱ`,
started at `x`, and `P(τ > t) = s_x(t)` for every `t`. If `π` charges every state, it is optimal. -/
theorem exists_strongStationaryTime_measureReal_eq_sepDist [MeasurableSingletonClass S]
    (κ : Kernel S S) [IsMarkovKernel κ] (π : Measure S) [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) (x : S) :
    ∃ (P : Measure ((ℕ → S) × (ℕ → ℝ))) (ℱ : Filtration ℕ inferInstance)
      (τ : (ℕ → S) × (ℕ → ℝ) → WithTop ℕ),
      IsProbabilityMeasure P ∧ IsMarkovChain ℱ (fun n ω ↦ ω.1 n) κ P ∧
      (∀ᵐ ω ∂P, ω.1 0 = x) ∧ IsStrongStationaryTime ℱ (fun n ω ↦ ω.1 n) π τ P ∧
      ∀ t : ℕ, P.real {ω | t < τ ω} = κ.sepDist π x t := by
  obtain ⟨ℱ, -, hX, hUℱ, hind⟩ := (isMarkovChain_markovChainLaw (.dirac x)
    κ).exists_filtration_prod_infinitePi fun _ ↦ uniformMeasure 0 1
  have h₀ := (Measure.quasiMeasurePreserving_fst (ν := Measure.infinitePi fun _ : ℕ ↦
    uniformMeasure 0 1)).ae (markovChainLaw_dirac_ae_apply_zero κ x)
  obtain ⟨τ, hτ, hτ_le⟩ := hX.exists_isStrongStationaryTime_measure_eq
    (a := fun t ↦ ENNReal.ofReal (1 - κ.sepDist π x t)) (hind := hind) hπ hUℱ
    (fun t ↦ (measurePreserving_eval_snd_prod_infinitePi (fun _ ↦ uniformMeasure 0 1) t).hasLaw)
    (fun _ _ hst ↦ ENNReal.ofReal_le_ofReal (sub_le_sub_left (Kernel.sepDist_antitone hπ x hst) 1))
    fun t ↦ Kernel.ofReal_one_sub_sepDist_smul_le.trans_eq (hX.map_eq_pow_apply h₀ t).symm
  refine ⟨_, ℱ, τ, inferInstance, hX, h₀, hτ, fun t ↦ ?_⟩
  rw [hτ.isStoppingTime.measureReal_setOf_lt_eq_one_sub t, measureReal_def, hτ_le,
    ENNReal.toReal_ofReal (sub_nonneg.2 Kernel.sepDist_le_one), sub_sub_cancel]

end TauCeti.Probability
