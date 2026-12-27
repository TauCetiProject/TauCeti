/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.HiddenMarkovModel.Forward
public import TauCeti.Probability.HiddenMarkovModel.PathLaw
public import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Restrict
import TauCeti.Order.Fin.Clamp
import TauCeti.Probability.Kernel.Disintegration.Countable
import TauCeti.Probability.MarkovChain.MarkovProperty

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

For any reference measure, take the product `Measure.pi fun _ ↦ M.ref` as the reference measure on
observation records. Then:

* `TauCeti.HMM.jointLaw_prefix_apply`: the probability that the states up to time `n` are given
  and the observation record lies in an arbitrary set `B` is the integral of the joint density
  over `B`, with no measurability assumption on `B` and no σ-finiteness assumption on `M.ref`;
* `TauCeti.HMM.jointLaw_state_obs_eq_lintegral_forward`: the probability that the state at time
  `n` is `s` and the observation record lies in an arbitrary set `B` is the integral of the forward
  variable over `B`;
* `TauCeti.HMM.jointLaw_map_obs`: the observation record has density the likelihood, which is
  therefore finite almost everywhere (`TauCeti.HMM.ae_likelihood_lt_top`).

These are the finite-dimensional laws through which the filter, the smoothing laws and the
posterior of the state path are identified with conditional laws.

## References

* R. van Handel, *Hidden Markov models*, lecture notes, Princeton University (2008),
  Definition 1.6, Lemma 1.8 and the display before Definition 2.8.
* L. R. Rabiner, *A tutorial on hidden Markov models and selected applications in speech
  recognition*, Proc. IEEE **77** (1989), equations (12)–(21).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace TauCeti

namespace HMM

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

/-- Under `M.jointLaw`, splitting a path into its prefix through time `n` and its tail from time
`n + 1` onwards produces the prefix law composed with the Markov chain kernel out of `M.pairKernel`
at the state at time `n`. -/
private theorem jointLaw_map_prefixSplitEquiv (n : ℕ) :
    M.jointLaw.map (TauCeti.Probability.prefixSplitEquiv (α := S × Y) (n + 1)) =
      (M.jointLaw.map fun ω (i : Fin (n + 1)) ↦ ω i) ⊗ₘ
        (M.pairKernel.markovChainKernel ∘ₖ
          (M.transKernel ⊗ₖ M.emitKernel.comap Prod.snd measurable_snd)).comap
          (fun w : Fin (n + 1) → S × Y ↦ (w (Fin.last n)).1) (by fun_prop) := by
  have hsplit : ⇑(TauCeti.Probability.prefixSplitEquiv (α := S × Y) (n + 1)) =
      Prod.map id (TauCeti.Probability.shift (S × Y)) ∘
        fun ω : ℕ → S × Y ↦
          ((fun i : Fin (n + 1) ↦ ω i), (TauCeti.Probability.shift (S × Y))^[n] ω) := by
    funext ω
    rw [TauCeti.Probability.prefixSplitEquiv_apply]
    refine Prod.ext rfl (funext fun j ↦ ?_)
    simp only [Function.comp_apply, Prod.map_apply, TauCeti.Probability.shift_apply,
      TauCeti.Probability.shift_iterate_apply]
    congr 1; omega
  have hpair_meas : Measurable fun ω : ℕ → S × Y ↦
      ((fun i : Fin (n + 1) ↦ ω i), (TauCeti.Probability.shift (S × Y))^[n] ω) :=
    (measurable_pi_iff.2 fun i ↦ measurable_pi_apply _).prodMk
      (TauCeti.Probability.measurable_shift_iterate n)
  rw [hsplit, ← Measure.map_map (measurable_id.prodMap TauCeti.Probability.measurable_shift)
    hpair_meas, jointLaw_def, Measure.markovChainLaw_map_prefix_shift_iterate_eq_compProd,
    ← Measure.compProd_map TauCeti.Probability.measurable_shift, ← jointLaw_def]
  congr 1
  ext1 w
  rw [Kernel.map_apply _ TauCeti.Probability.measurable_shift, Kernel.comap_apply,
    Kernel.comap_apply, Kernel.markovChainKernel_apply, Kernel.comp_apply,
    Kernel.compProd_apply_eq_compProd_sectR,
    show TauCeti.Probability.shift (S × Y) = (TauCeti.Probability.shift (S × Y))^[1] from rfl,
    TauCeti.Probability.markovChainLaw_dirac_map_shift_iterate, pow_one, M.pairKernel_apply]
  congr 2

/-- Restricted to a fixed state prefix `x` through time `n`, the prefix through time `n` and the
tail from time `n + 1` onwards are independent under `M.jointLaw`. -/
private theorem jointLaw_restrict_map_prefixSplitEquiv (n : ℕ) (x : Fin (n + 1) → S) :
    (M.jointLaw.restrict ((fun ω (i : Fin (n + 1)) ↦ (ω i).1) ⁻¹' {x})).map
        (TauCeti.Probability.prefixSplitEquiv (α := S × Y) (n + 1)) =
      ((M.jointLaw.restrict ((fun ω (i : Fin (n + 1)) ↦ (ω i).1) ⁻¹' {x})).map
        fun ω (i : Fin (n + 1)) ↦ ω i).prod
        ((M.pairKernel.markovChainKernel ∘ₖ
          (M.transKernel ⊗ₖ M.emitKernel.comap Prod.snd measurable_snd)) (x (Fin.last n))) := by
  let K : Kernel S (ℕ → S × Y) :=
    M.pairKernel.markovChainKernel ∘ₖ (M.transKernel ⊗ₖ M.emitKernel.comap Prod.snd measurable_snd)
  let e₁ := TauCeti.Probability.prefixSplitEquiv (α := S × Y) (n + 1)
  let E_pre : Set (Fin (n + 1) → S × Y) := (fun w i ↦ (w i).1) ⁻¹' {x}
  have hE_pre : MeasurableSet E_pre := (measurableSet_singleton x).preimage (by fun_prop)
  have he₁_pre : e₁ ⁻¹' (E_pre ×ˢ univ) = (fun ω (i : Fin (n + 1)) ↦ (ω i).1) ⁻¹' {x} := by
    ext ω; simp [e₁, E_pre]
  have hE_eq : (fun (ω : ℕ → S × Y) (i : Fin (n + 1)) ↦ ω i) ⁻¹' E_pre =
      (fun ω (i : Fin (n + 1)) ↦ (ω i).1) ⁻¹' {x} := rfl
  rw [← he₁_pre, ← Measure.restrict_map e₁.measurable (hE_pre.prod .univ),
    M.jointLaw_map_prefixSplitEquiv n, ← Measure.compProd_restrict_left _ _ hE_pre,
    Measure.restrict_map (f := fun (ω : ℕ → S × Y) (i : Fin (n + 1)) ↦ ω i) (by fun_prop) hE_pre,
    hE_eq, he₁_pre]
  have hconst : K.comap (fun w : Fin (n + 1) → S × Y ↦ (w (Fin.last n)).1) (by fun_prop)
      =ᵐ[(M.jointLaw.restrict ((fun ω (i : Fin (n + 1)) ↦ (ω i).1) ⁻¹' {x})).map
          fun ω (i : Fin (n + 1)) ↦ ω i]
        Kernel.const _ (K (x (Fin.last n))) := by
    rw [← hE_eq, ← Measure.restrict_map (f := fun (ω : ℕ → S × Y) (i : Fin (n + 1)) ↦ ω i)
      (by fun_prop) hE_pre]
    filter_upwards [ae_restrict_mem hE_pre] with w hw
    simp [Kernel.comap_apply, congrFun hw (Fin.last n)]
  rw [Measure.compProd_congr hconst, Measure.compProd_const]

/-- The probability that the states up to time `n` are `x` and the observations up to time `n` lie
in an arbitrary (not necessarily measurable) set `B` is the probability of the state record times
the probability of `B` under the independent emission laws of the states `x i`. -/
theorem jointLaw_states_obs_apply (n : ℕ) (x : Fin (n + 1) → S) (B : Set (Fin (n + 1) → Y)) :
    M.jointLaw ((fun ω (i : Fin (n + 1)) ↦ (ω i).1) ⁻¹' {x} ∩
        (fun ω (i : Fin (n + 1)) ↦ (ω i).2) ⁻¹' B) =
      M.init (x 0) * (∏ i : Fin n, M.trans (x i.castSucc) (x i.succ)) *
        M.emitPiKernel (Fin (n + 1)) x B := by
  let e₁ := TauCeti.Probability.prefixSplitEquiv (α := S × Y) (n + 1)
  let e₀ := MeasurableEquiv.arrowProdEquivProdArrow S Y (Fin (n + 1))
  let e := e₁.trans (e₀.prodCongr (MeasurableEquiv.refl (ℕ → S × Y)))
  -- `arrowProdEquivProdArrow` and `prodCongr` have no `_apply` simp lemmas; unfold directly.
  have hsplit : ⇑e₀ ∘ (fun (ω : ℕ → S × Y) (i : Fin (n + 1)) ↦ ω i) =
      fun ω ↦ ((fun i : Fin (n + 1) ↦ (ω i).1), fun i : Fin (n + 1) ↦ (ω i).2) := rfl
  have he₂ : ⇑(e₀.prodCongr (MeasurableEquiv.refl (ℕ → S × Y))) = Prod.map ⇑e₀ id := rfl
  have hmap_e : (M.jointLaw.restrict ((fun ω (i : Fin (n + 1)) ↦ (ω i).1) ⁻¹' {x})).map e =
      ((Measure.dirac x).prod ((M.init (x 0) * ∏ i : Fin n, M.trans (x i.castSucc) (x i.succ)) •
        M.emitPiKernel (Fin (n + 1)) x)).prod
        ((M.pairKernel.markovChainKernel ∘ₖ
          (M.transKernel ⊗ₖ M.emitKernel.comap Prod.snd measurable_snd)) (x (Fin.last n))) := by
    rw [show ⇑e = ⇑(e₀.prodCongr (MeasurableEquiv.refl _)) ∘ ⇑e₁ from rfl,
      ← Measure.map_map (e₀.prodCongr _).measurable e₁.measurable,
      M.jointLaw_restrict_map_prefixSplitEquiv n x, he₂,
      ← Measure.map_prod_map _ _ e₀.measurable measurable_id, Measure.map_id,
      Measure.map_map e₀.measurable (by fun_prop), hsplit]
    congr 1
    have hae : (fun ω : ℕ → S × Y ↦ ((fun i : Fin (n + 1) ↦ (ω i).1),
          fun i : Fin (n + 1) ↦ (ω i).2))
        =ᵐ[M.jointLaw.restrict ((fun ω (i : Fin (n + 1)) ↦ (ω i).1) ⁻¹' {x})]
        Prod.mk x ∘ fun ω (i : Fin (n + 1)) ↦ (ω i).2 :=
      (ae_restrict_mem ((measurableSet_singleton x).preimage (by fun_prop))).mono fun _ hω ↦
        Prod.ext hω rfl
    rw [Measure.map_congr hae, ← Measure.map_map measurable_prodMk_left (by fun_prop),
      M.jointLaw_restrict_map_obs n x, Measure.dirac_prod]
  have hval := congrArg (fun μ ↦ μ (({x} ×ˢ B) ×ˢ univ)) hmap_e
  rw [MeasurableEquiv.map_apply, Measure.restrict_apply'
      ((measurableSet_singleton x).preimage (by fun_prop)),
    Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one,
    Measure.dirac_apply_of_mem (mem_singleton x), one_mul, smul_apply, smul_eq_mul] at hval
  have hpre : e ⁻¹' (({x} ×ˢ B) ×ˢ univ) ∩ (fun ω (i : Fin (n + 1)) ↦ (ω i).1) ⁻¹' {x} =
      (fun ω (i : Fin (n + 1)) ↦ (ω i).1) ⁻¹' {x} ∩
        (fun ω (i : Fin (n + 1)) ↦ (ω i).2) ⁻¹' B := by
    ext ω
    have heω : (e ω).1 = ((fun i : Fin (n + 1) ↦ (ω i).1), fun i : Fin (n + 1) ↦ (ω i).2) := by
      rw [MeasurableEquiv.trans_apply, he₂, TauCeti.Probability.prefixSplitEquiv_apply]
      exact congrFun hsplit ω
    simp [mem_preimage, mem_prod, heω, and_comm]
  rwa [hpre] at hval

/-- The probability that the states up to time `n` are `x` is
`M.init (x 0) * ∏ M.trans (x i) (x (i + 1))`. -/
theorem jointLaw_states_apply (n : ℕ) (x : Fin (n + 1) → S) :
    M.jointLaw ((fun ω (i : Fin (n + 1)) ↦ (ω i).1) ⁻¹' {x}) =
      M.init (x 0) * ∏ i : Fin n, M.trans (x i.castSucc) (x i.succ) := by
  simpa using M.jointLaw_states_obs_apply n x univ

/-- **The observations are conditionally independent given the states.** The joint law of the
states and the observations up to time `n` is the law of the states composed with the kernel that
draws the `i`-th observation from the emission law of the `i`-th state, independently. -/
theorem jointLaw_map_prefix (n : ℕ) :
    M.jointLaw.map (fun ω ↦ ((fun i : Fin (n + 1) ↦ (ω i).1), fun i : Fin (n + 1) ↦ (ω i).2)) =
      (M.jointLaw.map fun ω (i : Fin (n + 1)) ↦ (ω i).1) ⊗ₘ M.emitPiKernel (Fin (n + 1)) :=
  Measure.map_prodMk_eq_compProd_of_countable (Measurable.aemeasurable (by fun_prop))
    (measurable_obsRecord n).aemeasurable
    fun x B _ ↦ by rw [M.jointLaw_states_obs_apply n x B, M.jointLaw_states_apply]

/-- **The conditional law of the observations given the states.** Given the states up to time `n`,
the observations up to time `n` are independent and the `i`-th has the emission law of the `i`-th
state. -/
theorem condDistrib_obsRecord_states_ae_eq [StandardBorelSpace Y] [Nonempty Y] (n : ℕ) :
    condDistrib (fun ω (i : Fin (n + 1)) ↦ (ω i).2) (fun ω (i : Fin (n + 1)) ↦ (ω i).1) M.jointLaw
      =ᵐ[M.jointLaw.map fun ω (i : Fin (n + 1)) ↦ (ω i).1] M.emitPiKernel (Fin (n + 1)) :=
  condDistrib_ae_eq_of_measure_eq_compProd (Measurable.aemeasurable (by fun_prop))
    (Measurable.aemeasurable (by fun_prop)) (M.jointLaw_map_prefix n)

/-- **The finite-dimensional densities.** The probability that the states up to time `n` are those
of the path `x` and the observations up to time `n` lie in an arbitrary (not necessarily
measurable) set `B` is the integral over `B` of the joint density, with respect to the product of
the reference measures, with no σ-finiteness assumption on `M.ref`. -/
theorem jointLaw_prefix_apply (n : ℕ) (x : ℕ → S) (B : Set (Fin (n + 1) → Y)) :
    M.jointLaw ((fun ω (i : Fin (n + 1)) ↦ (ω i).1) ⁻¹' {fun i : Fin (n + 1) ↦ x i} ∩
        (fun ω (i : Fin (n + 1)) ↦ (ω i).2) ⁻¹' B) =
      ∫⁻ w in B, M.jointDensity x (fun i ↦ w (Fin.clamp i n)) n ∂(Measure.pi fun _ ↦ M.ref) := by
  let A : Set Y := ⋃ s : S, {y | 0 < (M.dens s y : ℝ≥0∞)}
  have hA : MeasurableSet A :=
    MeasurableSet.iUnion fun s ↦ measurableSet_lt measurable_const (by fun_prop)
  have hbox : MeasurableSet (univ.pi fun _ : Fin (n + 1) ↦ A) := MeasurableSet.univ_pi fun _ ↦ hA
  have : SigmaFinite (M.ref.restrict A) := by
    simpa [A] using M.sigmaFinite_restrict_biUnion_dens_pos (Set.to_countable univ)
  have hemit (s : S) : M.emitKernel s =
      (M.ref.restrict A).withDensity fun y ↦ (M.dens s y : ℝ≥0∞) := by
    rw [emitKernel_apply, ← withDensity_indicator hA,
      Set.indicator_eq_self.mpr fun _ hy ↦ mem_iUnion.2 ⟨s, pos_iff_ne_zero.mpr hy⟩]
  have hfin (s : S) : SigmaFinite ((M.ref.restrict A).withDensity fun y ↦ (M.dens s y : ℝ≥0∞)) := by
    rw [← hemit s]; infer_instance
  rw [← setLIntegral_eq_of_support_subset (M.support_jointDensity_clamp_subset x n),
    Measure.restrict_restrict hbox, inter_comm (univ.pi fun _ ↦ A) B,
    ← Measure.restrict_restrict' hbox, Measure.restrict_pi_pi_of_measurableSet _ fun _ ↦ hA,
    M.jointLaw_states_obs_apply n _ B, emitPiKernel_apply]
  simp_rw [hemit]
  rw [pi_withDensity _ fun i ↦ (M.measurable_dens _).coe_nnreal_ennreal, withDensity_apply',
    ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr fun w ↦ ?_
  rw [jointDensity_eq_prod, ← Fin.prod_univ_eq_prod_range (fun t ↦ M.trans (x t) (x (t + 1))),
    ← Fin.prod_univ_eq_prod_range (fun t ↦ (M.dens (x t) (w (Fin.clamp t n)) : ℝ≥0∞))]
  simp

/-- The probability that the state at time `n` is `s` and the observations up to time `n` lie in an
arbitrary (not necessarily measurable) set `B` is the integral over `B` of the forward variable at
`s`, with respect to the product of the reference measures, with no σ-finiteness assumption on
`M.ref`. -/
theorem jointLaw_state_obs_eq_lintegral_forward (n : ℕ) (s : S) (B : Set (Fin (n + 1) → Y)) :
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
  rw [hset, ← jointLaw_prefix_apply M n _ B]
  simp [X, O]

/-- **The density of the observations.** The observations up to time `n` have density
`w ↦ M.likelihood (fun i ↦ w (Fin.clamp i n)) n` with respect to the product of the reference
measures, with no σ-finiteness assumption on `M.ref`. -/
theorem jointLaw_map_obs (n : ℕ) :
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
  exact tsum_congr fun s ↦ by rw [inter_comm, M.jointLaw_state_obs_eq_lintegral_forward n s B]

/-- The likelihood of the observations up to time `n` is finite for almost every observation record,
with respect to the product of the reference measures, with no σ-finiteness assumption on
`M.ref`. -/
theorem ae_likelihood_lt_top (n : ℕ) :
    ∀ᵐ w ∂(Measure.pi fun _ ↦ M.ref), M.likelihood (fun i ↦ w (Fin.clamp i n)) n < ∞ := by
  refine ae_lt_top (by fun_prop) ?_
  rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← M.jointLaw_map_obs n,
    Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ, measure_univ]
  exact ENNReal.one_ne_top

end HMM

end TauCeti
