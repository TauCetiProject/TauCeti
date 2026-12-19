/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.HiddenMarkovModel.Forward
public import TauCeti.Probability.HiddenMarkovModel.PathLaw
public import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.MeasureTheory.Measure.Restrict

/-!
# The finite-dimensional laws of a hidden Markov model

Under the path law `M.jointLaw` of a hidden Markov model, the observations up to time `n` are
conditionally independent given the states up to time `n`, and the `i`-th observation has the
emission law of the `i`-th state. The independent emission laws of a state record form the Markov
kernel `M.emitPiKernel ι` from `ι → S` to `ι → Y`. We prove:

* `TauCeti.HMM.jointLaw_restrict_map_obs`: on the event that the states up to time `n` are `x`, the
  observations up to time `n` have the law `M.emitPiKernel _ x`, scaled by the probability
  `M.init (x 0) * ∏ M.trans (x i) (x (i + 1))` of the event;
* `TauCeti.HMM.jointLaw_map_prefix`: the joint law of the state record and the observation record
  up to time `n` is the law of the state record composed with `M.emitPiKernel`; hence this kernel
  is the conditional law of the observation record given the state record
  (`TauCeti.HMM.condDistrib_obsRecord_states_ae_eq`).

For a σ-finite reference measure, take the product `Measure.pi fun _ ↦ M.ref` as the reference
measure on observation records. Then:

* `TauCeti.HMM.jointLaw_prefix_apply`: the probability that the states up to time `n` are given
  and the observation record lies in `B` is the integral of the joint density over `B`;
* `TauCeti.HMM.jointLaw_state_obs_eq_lintegral_forward`: the probability that the state at time
  `n` is `s` and the observation record lies in `B` is the integral of the forward variable over
  `B`;
* `TauCeti.HMM.jointLaw_map_obs`: the observation record has density the likelihood, which is
  therefore finite almost everywhere (`TauCeti.HMM.ae_likelihood_lt_top`).

These are the finite-dimensional laws through which the filter, the smoothing laws and the
posterior of the state path are identified with conditional laws.

## References

* R. van Handel, *Hidden Markov models*, lecture notes, Princeton University (2008),
  Definition 1.6, Lemma 1.8 and the display before Definition 2.8.
* L. R. Rabiner, *A tutorial on hidden Markov models and selected applications in speech
  recognition*, Proc. IEEE 77 (1989), equations (12)–(21).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace TauCeti

namespace HMM

/-- Clamping the value of `i : Fin (n + 1)` to `n` returns `i`. -/
private theorem clamp_val_self {n : ℕ} (i : Fin (n + 1)) : Fin.clamp i n = i :=
  Fin.ext (by simp [i.is_le])

variable {S Y : Type*} [MeasurableSpace S] [Countable S] [DiscreteMeasurableSpace S]
  [MeasurableSpace Y] (M : HMM S Y)

/-- The emission kernel on records indexed by a finite type `ι`: from the state record `x`, the
observations are independent and the `i`-th one has the emission law of the state `x i`. -/
def emitPiKernel (ι : Type*) [Fintype ι] : Kernel (ι → S) (ι → Y) :=
  Kernel.ofFunOfCountable fun x ↦ Measure.pi fun i ↦ M.emitKernel (x i)

@[simp]
theorem emitPiKernel_apply {ι : Type*} [Fintype ι] (x : ι → S) :
    M.emitPiKernel ι x = Measure.pi fun i ↦ M.emitKernel (x i) :=
  (rfl)

instance (ι : Type*) [Fintype ι] : IsMarkovKernel (M.emitPiKernel ι) :=
  ⟨fun x ↦ by rw [emitPiKernel_apply]; infer_instance⟩

omit [Countable S] [DiscreteMeasurableSpace S] in
/-- The observation record up to time `n` is measurable. -/
private theorem measurable_obsRecord (n : ℕ) :
    Measurable fun (ω : ℕ → S × Y) (i : Fin (n + 1)) ↦ (ω i).2 := by
  fun_prop

/-- The probability that the states up to time `n` are `x` and the observations lie in the box
`univ.pi C`. -/
private theorem jointLaw_states_obs_pi (n : ℕ) (x : Fin (n + 1) → S) {C : Fin (n + 1) → Set Y}
    (hC : ∀ i, MeasurableSet (C i)) :
    M.jointLaw ((fun ω (i : Fin (n + 1)) ↦ (ω i).1) ⁻¹' {x} ∩
        (fun ω (i : Fin (n + 1)) ↦ (ω i).2) ⁻¹' univ.pi C) =
      M.init (x 0) * (∏ i : Fin n, M.trans (x i.castSucc) (x i.succ)) *
        ∏ i, M.emitKernel (x i) (C i) := by
  induction n with
  | zero =>
    have hset : (fun ω (i : Fin 1) ↦ (ω i).1) ⁻¹' {x} ∩
        (fun ω (i : Fin 1) ↦ (ω i).2) ⁻¹' univ.pi C =
          (fun ω : ℕ → S × Y ↦ ω 0) ⁻¹' ({x 0} ×ˢ C 0) := by
      ext ω
      simp [funext_iff, Fin.forall_fin_one]
    rw [hset, ← Measure.map_apply (measurable_pi_apply (0 : ℕ))
      ((measurableSet_singleton (x 0)).prod (hC 0)), jointLaw_map_eval_zero,
      Measure.compProd_apply_prod (measurableSet_singleton _) (hC 0), lintegral_singleton,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    simp [mul_comm]
  | succ n ih =>
    set A : Set (Fin (n + 1) → S × Y) := (fun z i ↦ (z i).1) ⁻¹' {Fin.init x} ∩
      (fun z i ↦ (z i).2) ⁻¹' univ.pi (Fin.init C)
    have hA : MeasurableSet A :=
      (measurableSet_singleton _).preimage (by fun_prop) |>.inter
        ((MeasurableSet.univ_pi fun i ↦ hC _).preimage (by fun_prop))
    have hset : (fun (ω : ℕ → S × Y) (i : Fin (n + 2)) ↦ (ω i).1) ⁻¹' {x} ∩
        (fun (ω : ℕ → S × Y) (i : Fin (n + 2)) ↦ (ω i).2) ⁻¹' univ.pi C =
          (fun ω : ℕ → S × Y ↦ ((fun i : Fin (n + 1) ↦ ω i), ω (n + 1))) ⁻¹'
            (A ×ˢ ({x (Fin.last (n + 1))} ×ˢ C (Fin.last (n + 1)))) := by
      ext ω
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_univ_pi, mem_prod, A,
        funext_iff, Fin.init, Fin.forall_fin_succ' (n := n + 1)]
      simp only [Fin.val_castSucc, Fin.val_last]
      tauto
    -- Markov step: the last pair is drawn from the pair kernel at the state before it.
    rw [hset, ← Measure.map_apply (by fun_prop)
      (hA.prod ((measurableSet_singleton _).prod (hC _))), jointLaw_map_prefix_succ,
      Measure.compProd_apply_prod hA ((measurableSet_singleton _).prod (hC _))]
    -- On `A` the state before the last one is `x (Fin.last n).castSucc`, so the integrand is
    -- constant.
    have hlast : ∀ z ∈ A, (z (Fin.last n)).1 = x (Fin.last n).castSucc := fun z hz ↦ by
      simpa [Fin.init] using congrFun hz.1 (Fin.last n)
    rw [setLIntegral_congr_fun hA (g := fun _ ↦ M.trans (x (Fin.last n).castSucc)
      (x (Fin.last (n + 1))) * M.emitKernel (x (Fin.last (n + 1))) (C (Fin.last (n + 1))))
      fun z hz ↦ by
        rw [Kernel.comap_apply, pairKernel_apply_singleton_prod _ _ _ (hC _), hlast z hz]]
    -- The mass of `A` is given by the induction hypothesis.
    rw [setLIntegral_const, Measure.map_apply (by fun_prop) hA]
    simp only [A, preimage_inter, preimage_preimage]
    rw [ih (Fin.init x) (C := Fin.init C) fun i ↦ hC _]
    simp only [Fin.prod_univ_castSucc, Fin.init, Fin.castSucc_zero, Fin.succ_castSucc,
      Fin.succ_last]
    ring

/-- **The observations given a state record.** On the event that the states up to time `n` are
`x`, the observations up to time `n` are distributed as independent draws from the emission laws of
the states `x i`, scaled by the probability `M.init (x 0) * ∏ M.trans (x i) (x (i + 1))` of that
event. -/
theorem jointLaw_restrict_map_obs (n : ℕ) (x : Fin (n + 1) → S) :
    (M.jointLaw.restrict ((fun ω (i : Fin (n + 1)) ↦ (ω i).1) ⁻¹' {x})).map
        (fun ω (i : Fin (n + 1)) ↦ (ω i).2) =
      (M.init (x 0) * ∏ i : Fin n, M.trans (x i.castSucc) (x i.succ)) •
        M.emitPiKernel (Fin (n + 1)) x := by
  have hO := measurable_obsRecord (S := S) (Y := Y) n
  have hbox (C : Fin (n + 1) → Set Y) (hC : ∀ i, MeasurableSet (C i)) :
      (M.jointLaw.restrict ((fun ω (i : Fin (n + 1)) ↦ (ω i).1) ⁻¹' {x})).map
          (fun ω (i : Fin (n + 1)) ↦ (ω i).2) (univ.pi C) =
        ((M.init (x 0) * ∏ i : Fin n, M.trans (x i.castSucc) (x i.succ)) •
          M.emitPiKernel (Fin (n + 1)) x) (univ.pi C) := by
    rw [Measure.map_apply hO (MeasurableSet.univ_pi hC), Measure.restrict_apply
      (hO (MeasurableSet.univ_pi hC)), inter_comm, jointLaw_states_obs_pi M n x hC,
      smul_apply, emitPiKernel_apply, Measure.pi_pi, smul_eq_mul]
  refine ext_of_generate_finite _ generateFrom_pi.symm isPiSystem_pi ?_ ?_
  · rintro _ ⟨C, hC, rfl⟩
    exact hbox C fun i ↦ hC i (mem_univ i)
  · simpa using hbox (fun _ ↦ univ) fun _ ↦ MeasurableSet.univ

/-- The probability that the states up to time `n` are `x` and the observations up to time `n` lie
in a measurable set `B` is the probability of the state record times the probability of `B` under
the independent emission laws of the states `x i`. -/
theorem jointLaw_states_obs_apply (n : ℕ) (x : Fin (n + 1) → S) {B : Set (Fin (n + 1) → Y)}
    (hB : MeasurableSet B) :
    M.jointLaw ((fun ω (i : Fin (n + 1)) ↦ (ω i).1) ⁻¹' {x} ∩
        (fun ω (i : Fin (n + 1)) ↦ (ω i).2) ⁻¹' B) =
      M.init (x 0) * (∏ i : Fin n, M.trans (x i.castSucc) (x i.succ)) *
        M.emitPiKernel (Fin (n + 1)) x B := by
  have hO := measurable_obsRecord (S := S) (Y := Y) n
  rw [inter_comm, ← Measure.restrict_apply (hO hB), ← Measure.map_apply hO hB,
    jointLaw_restrict_map_obs, smul_apply, smul_eq_mul]

/-- The probability that the states up to time `n` are `x` is
`M.init (x 0) * ∏ M.trans (x i) (x (i + 1))`. -/
theorem jointLaw_states_apply (n : ℕ) (x : Fin (n + 1) → S) :
    M.jointLaw ((fun ω (i : Fin (n + 1)) ↦ (ω i).1) ⁻¹' {x}) =
      M.init (x 0) * ∏ i : Fin n, M.trans (x i.castSucc) (x i.succ) := by
  simpa using M.jointLaw_states_obs_apply n x MeasurableSet.univ

/-- **The observations are conditionally independent given the states.** The joint law of the
states and the observations up to time `n` is the law of the states composed with the kernel that
draws the `i`-th observation from the emission law of the `i`-th state, independently. -/
theorem jointLaw_map_prefix (n : ℕ) :
    M.jointLaw.map (fun ω ↦ ((fun i : Fin (n + 1) ↦ (ω i).1), fun i : Fin (n + 1) ↦ (ω i).2)) =
      (M.jointLaw.map fun ω (i : Fin (n + 1)) ↦ (ω i).1) ⊗ₘ M.emitPiKernel (Fin (n + 1)) := by
  set X := fun (ω : ℕ → S × Y) (i : Fin (n + 1)) ↦ (ω i).1
  set O := fun (ω : ℕ → S × Y) (i : Fin (n + 1)) ↦ (ω i).2
  have hX : Measurable X := by fun_prop
  have hO : Measurable O := measurable_obsRecord n
  ext A hA
  -- Split the event according to the value of the state record.
  rw [Measure.map_apply (hX.prodMk hO) hA,
    ← tsum_measure_inter_preimage_singleton (μ := M.jointLaw) hX, Measure.compProd_apply hA,
    lintegral_countable']
  refine tsum_congr fun x ↦ ?_
  have hset : (fun ω ↦ (X ω, O ω)) ⁻¹' A ∩ X ⁻¹' {x} = X ⁻¹' {x} ∩ O ⁻¹' (Prod.mk x ⁻¹' A) := by
    ext ω
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨rfl, h⟩
    · rintro ⟨rfl, h⟩
      exact ⟨h, rfl⟩
  rw [hset, jointLaw_states_obs_apply M n x (measurable_prodMk_left hA), Measure.map_apply hX
    (measurableSet_singleton x), jointLaw_states_apply, mul_comm]

/-- **The conditional law of the observations given the states.** Given the states up to time `n`,
the observations up to time `n` are independent and the `i`-th has the emission law of the `i`-th
state. -/
theorem condDistrib_obsRecord_states_ae_eq [StandardBorelSpace Y] [Nonempty Y] (n : ℕ) :
    condDistrib (fun ω (i : Fin (n + 1)) ↦ (ω i).2) (fun ω (i : Fin (n + 1)) ↦ (ω i).1) M.jointLaw
      =ᵐ[M.jointLaw.map fun ω (i : Fin (n + 1)) ↦ (ω i).1] M.emitPiKernel (Fin (n + 1)) :=
  condDistrib_ae_eq_of_measure_eq_compProd (Measurable.aemeasurable (by fun_prop))
    (Measurable.aemeasurable (by fun_prop)) (M.jointLaw_map_prefix n)

/-- **The finite-dimensional densities.** For a σ-finite reference measure, the probability that
the states up to time `n` are those of the path `x` and the observations up to time `n` lie in a
measurable set `B` is the integral over `B` of the joint density, with respect to the product of
the reference measures. -/
theorem jointLaw_prefix_apply [SigmaFinite M.ref] (n : ℕ) (x : ℕ → S)
    {B : Set (Fin (n + 1) → Y)} (hB : MeasurableSet B) :
    M.jointLaw ((fun ω (i : Fin (n + 1)) ↦ (ω i).1) ⁻¹' {fun i : Fin (n + 1) ↦ x i} ∩
        (fun ω (i : Fin (n + 1)) ↦ (ω i).2) ⁻¹' B) =
      ∫⁻ w in B, M.jointDensity x (fun i ↦ w (Fin.clamp i n)) n ∂(Measure.pi fun _ ↦ M.ref) := by
  have hfin (s : S) : SigmaFinite (M.ref.withDensity fun y ↦ (M.dens s y : ℝ≥0∞)) := by
    rw [← emitKernel_apply]
    infer_instance
  rw [jointLaw_states_obs_apply M n _ hB, emitPiKernel_apply]
  simp_rw [emitKernel_apply]
  rw [pi_withDensity _ fun i ↦ (M.measurable_dens _).coe_nnreal_ennreal, withDensity_apply _ hB,
    ← lintegral_const_mul _ (by fun_prop)]
  refine setLIntegral_congr_fun hB fun w _ ↦ ?_
  rw [jointDensity_eq_prod, ← Fin.prod_univ_eq_prod_range (fun t ↦ M.trans (x t) (x (t + 1))),
    ← Fin.prod_univ_eq_prod_range (fun t ↦ (M.dens (x t) (w (Fin.clamp t n)) : ℝ≥0∞))]
  simp [clamp_val_self]

/-- The probability that the state at time `n` is `s` and the observations up to time `n` lie in a
measurable set `B` is the integral over `B` of the forward variable at `s`, with respect to the
product of the reference measures. -/
theorem jointLaw_state_obs_eq_lintegral_forward [SigmaFinite M.ref] (n : ℕ) (s : S)
    {B : Set (Fin (n + 1) → Y)} (hB : MeasurableSet B) :
    M.jointLaw ((fun ω ↦ (ω n).1) ⁻¹' {s} ∩ (fun ω (i : Fin (n + 1)) ↦ (ω i).2) ⁻¹' B) =
      ∫⁻ w in B, M.forward (fun i ↦ w (Fin.clamp i n)) n s ∂(Measure.pi fun _ ↦ M.ref) := by
  set X := fun (ω : ℕ → S × Y) (i : Fin (n + 1)) ↦ (ω i).1
  set O := fun (ω : ℕ → S × Y) (i : Fin (n + 1)) ↦ (ω i).2
  have hX : Measurable X := by fun_prop
  -- Split the event according to the states before time `n`.
  rw [← tsum_measure_inter_preimage_singleton (μ := M.jointLaw) (a := fun ω ↦ Fin.init (X ω))
    (by fun_prop)]
  simp_rw [forward_eq_tsum]
  rw [lintegral_tsum fun x ↦ (M.measurable_jointDensity_clamp _ n).aemeasurable]
  refine tsum_congr fun x ↦ ?_
  have hset : (fun ω : ℕ → S × Y ↦ (ω n).1) ⁻¹' {s} ∩ O ⁻¹' B ∩
      (fun ω ↦ Fin.init (X ω)) ⁻¹' {x} = X ⁻¹' {Fin.snoc x s} ∩ O ⁻¹' B := by
    ext ω
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
    constructor
    · rintro ⟨⟨h, hω⟩, rfl⟩
      refine ⟨?_, hω⟩
      conv_lhs => rw [← Fin.snoc_init_self (X ω)]
      simp [X, h]
    · rintro ⟨h, hω⟩
      exact ⟨⟨by simpa [X] using congrFun h (Fin.last n), hω⟩, by simp [h]⟩
  rw [hset, ← jointLaw_prefix_apply M n _ hB]
  simp [X, O, clamp_val_self]

/-- **The density of the observations.** For a σ-finite reference measure, the observations up to
time `n` have density `w ↦ M.likelihood (fun i ↦ w (Fin.clamp i n)) n` with respect to the product
of the reference measures. -/
theorem jointLaw_map_obs [SigmaFinite M.ref] (n : ℕ) :
    M.jointLaw.map (fun ω (i : Fin (n + 1)) ↦ (ω i).2) =
      (Measure.pi fun _ ↦ M.ref).withDensity
        fun w ↦ M.likelihood (fun i ↦ w (Fin.clamp i n)) n := by
  ext B hB
  have hO := measurable_obsRecord (S := S) (Y := Y) n
  simp_rw [Measure.map_apply hO hB, withDensity_apply _ hB, likelihood_def]
  -- Split the event according to the state at time `n`.
  rw [← tsum_measure_inter_preimage_singleton (μ := M.jointLaw)
      (a := fun ω : ℕ → S × Y ↦ (ω n).1) (by fun_prop),
    lintegral_tsum fun s ↦ (by fun_prop : Measurable fun w : Fin (n + 1) → Y ↦
      M.forward (fun i ↦ w (Fin.clamp i n)) n s).aemeasurable]
  exact tsum_congr fun s ↦ by rw [inter_comm, M.jointLaw_state_obs_eq_lintegral_forward n s hB]

/-- The likelihood of the observations up to time `n` is finite for almost every observation record,
with respect to the product of the reference measures. -/
theorem ae_likelihood_lt_top [SigmaFinite M.ref] (n : ℕ) :
    ∀ᵐ w ∂(Measure.pi fun _ ↦ M.ref), M.likelihood (fun i ↦ w (Fin.clamp i n)) n < ∞ := by
  refine ae_lt_top (by fun_prop) ?_
  rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← M.jointLaw_map_obs n,
    Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ, measure_univ]
  exact ENNReal.one_ne_top

end HMM

end TauCeti
