/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Lumpability
public import Mathlib.Probability.Kernel.Invariance
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import TauCeti.MeasureTheory.Function.AEEqOfLIntegral.Mul
import TauCeti.MeasureTheory.OuterMeasure.Basic
import TauCeti.Probability.Kernel.Invariance
import TauCeti.Probability.MarkovChain.Cylinder

/-!
# Lumping a Markov chain from a specified initial law

`ProbabilityTheory.Kernel.IsLumpableFrom` asks for a homogeneous Markov law for the observed
path from one initial measure. Its transition kernel may depend on that measure.
`ProbabilityTheory.Kernel.IsLumping.isLumpableFrom` gives this for every initial measure
from a Markov lumping on a countable target with measurable singletons along a measurable map.
`ProbabilityTheory.Kernel.IsStronglyLumpable.isLumpableFrom` specializes strong lumpability
to any initial probability measure.
`ProbabilityTheory.Kernel.IsLumpableFrom.exists_invariant` gives a stationary realization
when the original measure is invariant.

`ProbabilityTheory.Kernel.isLumpableFrom_of_reversal` gives a sufficient condition on
countable spaces. If the reversed transition probabilities into each block depend only on
the current block, observing a word leaves the hidden state distributed proportionally to
the stationary measure on the final block. This lets us compute the next observation using
just that block. The proportionality argument also covers words of probability zero.

For a chain reversible with respect to a finite measure `π`, lumping from `π` has a converse. If
`η` realizes the lumped path law, then `κ x (f ⁻¹' A) = η (f x) A` for `π`-almost every `x`, on
arbitrary measurable spaces
(`ProbabilityTheory.Kernel.IsReversible.ae_apply_preimage_eq_of_map_markovChainLaw_eq`): by the
joint laws of the observed states at the times `0` and `1` and at the times `0` and `2`, the second
moments of the two sides, as functions of `x`, and their mixed moment are all equal. On countable
spaces the chain therefore lumps from `π` exactly when the block condition holds on the states
charged by `π` (`ProbabilityTheory.Kernel.IsReversible.isLumpableFrom_iff`). When `π` charges every
state this is strong lumpability, the Burke–Rosenblatt theorem
(`ProbabilityTheory.Kernel.IsReversible.isLumpableFrom_iff_isStronglyLumpable`).

## References

* E. Crane, Á. Gutiérrez, E. Russell and M. Wildon, *Weak lumping of left-invariant random
  walks on left cosets of finite groups*, arXiv:2412.19742v1, Definition 2.19, Theorem 2.23 (the
  Burke–Rosenblatt theorem) and Corollary 10.2 (the full-support case).
* C. J. Burke and M. Rosenblatt, *A Markovian function of a Markov chain*, Ann. Math. Statist. 29
  (1958), 1112–1122.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

namespace ProbabilityTheory.Kernel

variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]

/-- Lumping from `ν` means that the image path under `f` has the law of a homogeneous
Markov chain started from the image of `ν`. -/
def IsLumpableFrom (κ : Kernel S S) [IsMarkovKernel κ] (f : S → T) (ν : Measure S) : Prop :=
  ∃ (η : Kernel T T) (_ : IsMarkovKernel η),
    (markovChainLaw ν κ).map (fun ω n ↦ f (ω n)) = markovChainLaw (ν.map f) η

variable {κ : Kernel S S} [IsMarkovKernel κ] {f : S → T} {π : Measure S}

/-- The path-law characterization of lumping from a specified initial measure. -/
theorem isLumpableFrom_def :
    κ.IsLumpableFrom f π ↔ ∃ (η : Kernel T T) (_ : IsMarkovKernel η),
      (markovChainLaw π κ).map (fun ω n ↦ f (ω n)) = markovChainLaw (π.map f) η :=
  (Iff.rfl)

/-- A Markov lumping along a measurable map works for every initial measure. -/
theorem IsLumping.isLumpableFrom [Countable T] [MeasurableSingletonClass T]
    {η : Kernel T T} [IsMarkovKernel η] (h : κ.IsLumping f η) (hf : Measurable f)
    (ν : Measure S) : κ.IsLumpableFrom f ν :=
  ⟨η, inferInstance, h.map_markovChainLaw hf ν⟩

/-- Strong lumpability gives lumpability from each initial probability measure. -/
theorem IsStronglyLumpable.isLumpableFrom (h : κ.IsStronglyLumpable f)
    (ν : Measure S) [IsProbabilityMeasure ν] : κ.IsLumpableFrom f ν := by
  obtain ⟨η, hη, hlaw⟩ := isStronglyLumpable_def.mp h
  exact ⟨η, hη, hlaw ν inferInstance⟩

/-- When the initial measure is invariant, the image measure is invariant for a kernel
realizing the lumped path law. -/
theorem IsLumpableFrom.exists_invariant (h : κ.IsLumpableFrom f π) (hf : Measurable f)
    (hπ : κ.Invariant π) :
    ∃ (η : Kernel T T) (_ : IsMarkovKernel η), η.Invariant (π.map f) ∧
      (markovChainLaw π κ).map (fun ω n ↦ f (ω n)) = markovChainLaw (π.map f) η := by
  obtain ⟨η, hη, heq⟩ := h
  refine ⟨η, hη, ?_, heq⟩
  have heval := congrArg (Measure.map fun ω : ℕ → T ↦ ω 1) heq
  have hcomp : ((fun ω : ℕ → T ↦ ω 1) ∘ fun ω n ↦ f (ω n)) =
      f ∘ (fun ω : ℕ → S ↦ ω 1) := rfl
  rw [Measure.map_map (measurable_pi_apply 1) (by fun_prop), hcomp,
    ← Measure.map_map hf (measurable_pi_apply 1), Measure.markovChainLaw_map_eval,
    Measure.markovChainLaw_map_eval, pow_one, pow_one, hπ.def] at heval
  exact heval.symm

/-! ### The reversed block condition -/

section Reversal

variable [IsFiniteMeasure π]

-- Normalize the outgoing flow from each block. A null block still gets a probability row.
private theorem exists_block_transition [Countable T] [MeasurableSingletonClass T]
    (κ : Kernel S S) [IsMarkovKernel κ]
    (π : Measure S) [IsFiniteMeasure π] (hf : Measurable f) :
    ∃ (η : Kernel T T) (_ : IsMarkovKernel η), ∀ a b,
      (κ ∘ₘ π.restrict (f ⁻¹' {a})) (f ⁻¹' {b}) = π (f ⁻¹' {a}) * η a {b} := by
  let flow (a : T) : FiniteMeasure T :=
    ⟨(κ ∘ₘ π.restrict (f ⁻¹' {a})).map f, inferInstance⟩
  let row (a : T) : ProbabilityMeasure T :=
    letI : Nonempty T := ⟨a⟩
    (flow a).normalize
  let η := Kernel.ofFunOfCountable fun a ↦ (row a : Measure T)
  have happ (a : T) : η a = (row a : Measure T) := by simp [η, Kernel.ofFunOfCountable]
  refine ⟨η, ⟨fun a ↦ by rw [happ]; infer_instance⟩, fun a b ↦ ?_⟩
  let : Nonempty T := ⟨a⟩
  have hmass : ((flow a).mass : ℝ≥0∞) = π (f ⁻¹' {a}) := by
    rw [FiniteMeasure.ennreal_mass]
    simp [flow, Measure.map_apply hf, Measure.comp_apply_univ]
  have hrow : (↑(flow a) : Measure T) {b} =
      (flow a).mass • (row a : Measure T) {b} := by
    simpa only [FiniteMeasure.toMeasure_smul, smul_apply,
      ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure, row] using
      congrArg (fun μ : FiniteMeasure T ↦ (μ : Measure T) {b})
        (flow a).self_eq_mass_smul_normalize
  rw [ENNReal.smul_def, smul_eq_mul] at hrow
  rw [happ, ← hmass, ← hrow]
  simp only [flow, FiniteMeasure.toMeasure_mk, Measure.map_apply hf (measurableSet_singleton b)]

variable [Countable S] [MeasurableSingletonClass S]

-- The incoming flow from a fixed block is proportional to π on each destination block.
omit [MeasurableSpace T] [IsMarkovKernel κ] in
private theorem exists_restrict_comp_eq_smul (hπ : κ.Invariant π)
    (hrev : ∀ y y', f y = f y' → ∀ t,
      π {y'} * (∫⁻ x in f ⁻¹' {t}, κ x {y} ∂π) =
        π {y} * (∫⁻ x in f ⁻¹' {t}, κ x {y'} ∂π)) (a b : T) :
    ∃ c : ℝ≥0∞, (κ ∘ₘ π.restrict (f ⁻¹' {a})).restrict (f ⁻¹' {b}) =
      c • π.restrict (f ⁻¹' {b}) := by
  let μ := κ ∘ₘ π.restrict (f ⁻¹' {a})
  have hac : μ ≪ π := by
    have h : μ ≪ κ ∘ₘ π := Measure.absolutelyContinuous_restrict.comp_right κ
    rwa [hπ.def] at h
  by_cases hb : π (f ⁻¹' {b}) = 0
  · exact ⟨0, by rw [zero_smul, Measure.restrict_eq_zero.mpr (hac hb)]⟩
  · obtain ⟨z, hz, hz0⟩ := exists_mem_measure_singleton_ne_zero (Set.to_countable _) hb
    refine ⟨(π {z})⁻¹ * μ {z}, Measure.ext_of_singleton fun y ↦ ?_⟩
    rw [smul_apply, smul_eq_mul]
    by_cases hy : f y = b
    · have h : π {z} * μ {y} = π {y} * μ {z} := by
        simp only [μ, Measure.bind_apply (measurableSet_singleton _) κ.aemeasurable]
        exact hrev y z (hy.trans (Set.mem_singleton_iff.mp hz).symm) a
      have hsub : {y} ⊆ f ⁻¹' {b} := Set.singleton_subset_iff.mpr hy
      rw [Measure.restrict_eq_self _ hsub, Measure.restrict_eq_self _ hsub,
        mul_assoc, mul_comm (μ {z}), ← h, ENNReal.inv_mul_cancel_left hz0 (measure_ne_top π _)]
    · simp [Measure.restrict_apply, Set.singleton_inter_of_notMem, hy]

-- Keep track of the hidden state at the end of an observed word.
private noncomputable def endpointLaw (π : Measure S) (κ : Kernel S S) [IsMarkovKernel κ]
    (f : S → T) {n : ℕ} (w : Fin (n + 1) → T) : Measure S :=
  ((markovChainLaw π κ).restrict {ω | ∀ i : Fin (n + 1), f (ω i) = w i}).map
    (fun ω ↦ ω n)

omit [MeasurableSpace T] in
private theorem endpointLaw_succ (π : Measure S)
    (κ : Kernel S S) [IsMarkovKernel κ] (f : S → T) {n : ℕ} (w : Fin (n + 2) → T) :
    endpointLaw π κ f w = (κ ∘ₘ endpointLaw π κ f (fun i ↦ w i.castSucc)).restrict
      (f ⁻¹' {w (Fin.last (n + 1))}) := by
  let B := {ω : ℕ → S | ∀ i : Fin (n + 1), f (ω i) = w i.castSucc}
  let C := f ⁻¹' {w (Fin.last (n + 1))}
  have hB : MeasurableSet[Filtration.piLE n] B := by
    rw [Filtration.piLE_eq_comap_prefix]
    exact ⟨{v | ∀ i : Fin (n + 1), f (v i) = w i.castSucc}, .of_discrete, rfl⟩
  have hevent : {ω : ℕ → S | ∀ i : Fin (n + 2), f (ω i) = w i} =
      B ∩ (fun ω ↦ ω (n + 1)) ⁻¹' C := by
    ext ω
    simp [B, C, Fin.forall_fin_succ']
  have hnext : ((markovChainLaw π κ).restrict B).map (fun ω ↦ ω (n + 1)) =
      κ ∘ₘ endpointLaw π κ f (fun i ↦ w i.castSucc) := by
    ext1 s hs
    rw [Measure.map_apply (measurable_pi_apply _) hs,
      Measure.restrict_apply (hs.preimage (measurable_pi_apply _)), Set.inter_comm,
      Measure.markovChainLaw_inter_preimage_eval_add π κ n 1 hB hs, pow_one,
      Measure.bind_apply hs κ.aemeasurable, endpointLaw,
      MeasureTheory.lintegral_map (κ.measurable_coe hs) (measurable_pi_apply _)]
  rw [← hnext, Measure.restrict_map (measurable_pi_apply _) .of_discrete,
    Measure.restrict_restrict (MeasurableSet.of_discrete.preimage (measurable_pi_apply _)),
    Set.inter_comm, endpointLaw, hevent]

-- Along with the conditional shape of the endpoint law, propagate its total mass.
private theorem endpointLaw_eq_smul (hπ : κ.Invariant π)
    (hrev : ∀ y y', f y = f y' → ∀ t,
      π {y'} * (∫⁻ x in f ⁻¹' {t}, κ x {y} ∂π) =
        π {y} * (∫⁻ x in f ⁻¹' {t}, κ x {y'} ∂π))
    (η : Kernel T T) (hη : ∀ a b,
      (κ ∘ₘ π.restrict (f ⁻¹' {a})) (f ⁻¹' {b}) = π (f ⁻¹' {a}) * η a {b})
    (n : ℕ) (w : Fin (n + 1) → T) :
    ∃ c : ℝ≥0∞, endpointLaw π κ f w = c • π.restrict (f ⁻¹' {w (Fin.last n)}) ∧
      c * π (f ⁻¹' {w (Fin.last n)}) =
        π (f ⁻¹' {w 0}) * ∏ i : Fin n, η (w i.castSucc) {w i.succ} := by
  induction n with
  | zero =>
    refine ⟨1, ?_, by simp⟩
    have hzero : {ω : ℕ → S | ∀ i : Fin 1, f (ω i) = w i} =
        (fun ω ↦ ω 0) ⁻¹' (f ⁻¹' {w (Fin.last 0)}) := by
      ext ω
      simp [Fin.forall_fin_one]
    rw [endpointLaw, hzero, ← Measure.restrict_map (measurable_pi_apply 0) .of_discrete,
      markovChainLaw_map_eval_zero, one_smul]
  | succ n ih =>
    let a := w (Fin.last n).castSucc
    let b := w (Fin.last (n + 1))
    obtain ⟨c, hc, hmass⟩ := ih (fun i ↦ w i.castSucc)
    obtain ⟨d, hd⟩ := exists_restrict_comp_eq_smul hπ hrev a b
    refine ⟨c * d, ?_, ?_⟩
    · rw [endpointLaw_succ, hc, Measure.comp_smul, Measure.restrict_smul, hd, smul_smul]
    · have hstep := congrArg (fun μ : Measure S ↦ μ Set.univ) hd
      simp only [Measure.restrict_apply_univ, smul_apply, smul_eq_mul, hη] at hstep
      rw [mul_assoc, ← hstep, ← mul_assoc, hmass, Fin.prod_univ_castSucc, mul_assoc]
      simp only [Fin.succ_castSucc, Fin.succ_last, Fin.castSucc_zero, a, b]

/-- If the reversal of a stationary chain has constant block probabilities on each
fibre, the chain lumps from its stationary measure. The cross-multiplied hypothesis
requires no choice of reverse transitions at states of mass zero. -/
theorem isLumpableFrom_of_reversal [Countable T] [MeasurableSingletonClass T]
    (hπ : κ.Invariant π)
    (hrev : ∀ y y', f y = f y' → ∀ t,
      π {y'} * (∫⁻ x in f ⁻¹' {t}, κ x {y} ∂π) =
        π {y} * (∫⁻ x in f ⁻¹' {t}, κ x {y'} ∂π)) :
    κ.IsLumpableFrom f π := by
  have hf : Measurable f := .of_discrete
  obtain ⟨η, hη, hstep⟩ := exists_block_transition κ π hf
  refine ⟨η, hη, ?_⟩
  have hm (n : ℕ) : Measurable (fun ω : ℕ → S ↦ f (ω n)) :=
    hf.comp (measurable_pi_apply n)
  apply HasLaw.map_eq
  refine (hasLaw_markovChainLaw_iff_prefixLaw_singleton (π.map f) η
    (X := fun n (ω : ℕ → S) ↦ f (ω n)) (fun n ↦ (hm n).aemeasurable)).2 fun n w ↦ ?_
  obtain ⟨c, hc, hmass⟩ := endpointLaw_eq_smul hπ hrev η hstep n w
  rw [prefixLaw_singleton_eq_measure (fun i ↦ (hm i).aemeasurable),
    Measure.map_apply hf (measurableSet_singleton _), ← hmass]
  have h := congrArg (fun μ : Measure S ↦ μ Set.univ) hc
  simpa only [endpointLaw, Measure.map_apply (measurable_pi_apply n) .univ,
    Set.preimage_univ, Measure.restrict_apply_univ, smul_apply, smul_eq_mul] using h

end Reversal

/-! ### Reversible chains -/

section Reversible

variable [IsFiniteMeasure π]

-- The law of the observed pair at times `0` and `k`.
private theorem map_prodMap_compProd_pow_of_map_markovChainLaw_eq {η : Kernel T T}
    [IsMarkovKernel η] (hf : Measurable f)
    (h : (markovChainLaw π κ).map (fun ω n ↦ f (ω n)) = markovChainLaw (π.map f) η) (k : ℕ) :
    (π ⊗ₘ (κ ^ k)).map (Prod.map f f) = π.map f ⊗ₘ (η ^ k) := by
  have hpair := congrArg (Measure.map fun ω : ℕ → T ↦ (ω 0, ω (0 + k))) h
  have hcomp : ((fun ω : ℕ → T ↦ (ω 0, ω (0 + k))) ∘ fun ω n ↦ f (ω n)) =
      Prod.map f f ∘ fun ω : ℕ → S ↦ (ω 0, ω (0 + k)) := rfl
  rw [Measure.map_map (by fun_prop) (by fun_prop), hcomp,
    ← Measure.map_map (hf.prodMap hf) (by fun_prop), Measure.markovChainLaw_map_pair_add,
    Measure.markovChainLaw_map_pair_add, ← Measure.markovChainLaw_map_eval,
    ← Measure.markovChainLaw_map_eval, markovChainLaw_map_eval_zero,
    markovChainLaw_map_eval_zero] at hpair
  exact hpair

/-- Start a chain reversible with respect to a finite measure `π` from `π`. If its image path under
`f` is the chain of a Markov kernel `η`, then for `π`-almost every state `x` the probability of
stepping from `x` into `f ⁻¹' A` is `η (f x) A`. The state spaces are arbitrary measurable
spaces. -/
theorem IsReversible.ae_apply_preimage_eq_of_map_markovChainLaw_eq (hrev : κ.IsReversible π)
    {η : Kernel T T} [IsMarkovKernel η] (hf : Measurable f)
    (h : (markovChainLaw π κ).map (fun ω n ↦ f (ω n)) = markovChainLaw (π.map f) η)
    {A : Set T} (hA : MeasurableSet A) :
    ∀ᵐ x ∂π, κ x (f ⁻¹' A) = η (f x) A := by
  have hone : (π ⊗ₘ κ).map (Prod.map f f) = π.map f ⊗ₘ η := by
    simpa only [pow_one] using map_prodMap_compProd_pow_of_map_markovChainLaw_eq hf h 1
  have hηA := η.measurable_coe hA
  -- The observed pair at times `0` and `1` is exchangeable, so `η` is reversible too.
  have hη : η.IsReversible (π.map f) := by
    rw [isReversible_iff_map_swap_compProd_eq, ← hone,
      Measure.map_map measurable_swap (hf.prodMap hf), ← Prod.map_comp_swap,
      ← Measure.map_map (hf.prodMap hf) measurable_swap, hrev.measurePreserving_swap.map_eq]
  -- The second moments of `x ↦ κ x (f ⁻¹' A)` and `x ↦ η (f x) A` and their mixed moment are all
  -- the integral of `η t A ^ 2`, so the two functions agree almost everywhere.
  refine TauCeti.ae_eq_of_lintegral_mul_eq (T := ∫⁻ t, η t A ^ 2 ∂π.map f)
    (κ.measurable_coe (hf hA)).aemeasurable (hηA.comp hf).aemeasurable ?_ ?_ ?_ ?_
  · refine ((lintegral_mono fun t ↦ pow_le_one₀ zero_le
      (prob_le_one (μ := η t) (s := A))).trans_lt ?_).ne
    simp
  · -- Both sides are the mass of the paths that are in `A` at the times `0` and `2`.
    have hpre : Prod.map f f ⁻¹' (A ×ˢ A) = (f ⁻¹' A) ×ˢ (f ⁻¹' A) := rfl
    have htwo := congrArg (fun μ : Measure (T × T) ↦ μ (A ×ˢ A))
      (map_prodMap_compProd_pow_of_map_markovChainLaw_eq hf h 2)
    rw [Measure.map_apply (hf.prodMap hf) (hA.prod hA), hpre,
      Measure.compProd_apply_prod (hf hA) (hf hA), Measure.compProd_apply_prod hA hA, pow_two,
      pow_two, mul_def, mul_def, hrev.setLIntegral_comp κ (hf hA) (hf hA),
      hη.setLIntegral_comp η hA hA] at htwo
    simpa only [sq] using htwo
  · -- Both sides are the integral of `η t A` over the observed transitions from `t` into `A`.
    have hw : Measurable fun p : T × T ↦ η p.1 A := hηA.comp measurable_fst
    have hpre : Prod.map f f ⁻¹' (Set.univ ×ˢ A) = Set.univ ×ˢ (f ⁻¹' A) := rfl
    have hint := congrArg
      (fun μ : Measure (T × T) ↦ ∫⁻ p in Set.univ ×ˢ A, η p.1 A ∂μ) hone
    rw [setLIntegral_map (MeasurableSet.univ.prod hA) hw (hf.prodMap hf), hpre,
      Measure.setLIntegral_compProd (f := fun p ↦ η (Prod.map f f p).1 A)
        (hw.comp (hf.prodMap hf)) .univ (hf hA),
      Measure.setLIntegral_compProd hw .univ hA] at hint
    simpa only [Prod.map_fst, MeasureTheory.setLIntegral_const, Measure.restrict_univ, sq,
      mul_comm] using hint
  · simp_rw [← sq]
    exact (MeasureTheory.lintegral_map (hηA.pow_const 2) hf).symm

variable [Countable S] [MeasurableSingletonClass S] [Countable T] [MeasurableSingletonClass T]

/-- A chain on a countable space that is reversible with respect to a finite measure `π` lumps from
`π` exactly when any two states of the same block charged by `π` have the same probability of
stepping into each block. -/
theorem IsReversible.isLumpableFrom_iff (hrev : κ.IsReversible π) :
    κ.IsLumpableFrom f π ↔ ∀ x x', π {x} ≠ 0 → π {x'} ≠ 0 → f x = f x' →
      ∀ t, κ x (f ⁻¹' {t}) = κ x' (f ⁻¹' {t}) := by
  constructor
  · rintro ⟨η, _, h⟩ x x' hx hx' hfx t
    have hae := ae_iff_of_countable.1 (hrev.ae_apply_preimage_eq_of_map_markovChainLaw_eq
      .of_discrete h (measurableSet_singleton t))
    rw [hae x hx, hae x' hx', hfx]
  · intro hblock
    refine isLumpableFrom_of_reversal hrev.invariant fun y y' hy t ↦ ?_
    -- By reversibility the flow from a block into `y` is the flow from `y` into the block.
    have hflow (z : S) : ∫⁻ x in f ⁻¹' {t}, κ x {z} ∂π = κ z (f ⁻¹' {t}) * π {z} := by
      rw [hrev .of_discrete (measurableSet_singleton z), lintegral_singleton]
    rw [hflow, hflow]
    by_cases h0 : π {y} = 0
    · simp [h0]
    by_cases h0' : π {y'} = 0
    · simp [h0']
    rw [hblock y y' h0 h0' hy t]
    ring

/-- **The Burke–Rosenblatt theorem.** A chain on a countable space that is reversible with respect
to a finite measure `π` charging every state lumps from `π` exactly when it is strongly lumpable,
that is, when it lumps from every initial law with one common kernel. -/
theorem IsReversible.isLumpableFrom_iff_isStronglyLumpable (hrev : κ.IsReversible π)
    (hπ : ∀ x, π {x} ≠ 0) : κ.IsLumpableFrom f π ↔ κ.IsStronglyLumpable f := by
  rw [hrev.isLumpableFrom_iff, isStronglyLumpable_iff κ .of_discrete]
  simp [hπ]

end Reversible

end ProbabilityTheory.Kernel
