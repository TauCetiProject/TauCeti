/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Posterior
public import TauCeti.Probability.HiddenMarkovModel.ConditionalLaw
import TauCeti.MeasureTheory.Measure.Restrict

/-!
# Prediction and the time-zero posterior in hidden Markov models

For a hidden Markov model `M : HMM S Y` with a countable discrete state space,
`TauCeti.HMM.condDistrib_state_ae_eq_filter` identifies the filter at time `t` with the conditional
law of the state at time `t` given the observations up to time `t`. This file establishes the
companion prediction laws and the Bayes interpretation at time `0`:

* **`k`-step state prediction** (`TauCeti.HMM.condDistrib_state_eq_predict`): the conditional law
  of the state at time `t + k` given the observations up to time `t` is the filter at time `t`
  propagated `k` steps by `M.transKernel ^ k`. At `k = 1`
  (`TauCeti.HMM.condDistrib_state_add_one_eq_predict`) this is the one-step predictive vector
  `s' ↦ ∑' s, M.filter y t s * M.trans s s'` weighted by `M.dens` in the normalized filter
  recursion.
* **Normalizer as conditional density** (`TauCeti.HMM.condDistrib_obs_succ_apply_ae_eq_lintegral`,
  `TauCeti.HMM.condDistrib_obs_succ_apply_ae_eq_lintegral_normalizer`): given the observations up
  to time `t`, the conditional law of the next observation has density
  `v ↦ ∑' s', (∑' s, M.filter y t s * M.trans s s') * M.dens s' v` with respect to `M.ref`.
* **Time-zero posterior** (`TauCeti.HMM.posterior_emitKernel_apply_singleton`,
  `TauCeti.HMM.posterior_emitKernel_ae_eq_withDensity`): at time `0`, the filter coincides almost
  surely with Mathlib's posterior kernel `(M.emitKernel)†(M.init.toMeasure)` of the emission kernel
  with prior `M.init`.

None of these results assumes that the reference measure `M.ref` is σ-finite. The prediction laws
follow directly from the Markov property of the pair chain (`jointLaw_map_prefix_state_succ` and
`jointLaw_map_prefix_obs_succ`) together with `condDistrib_state_ae_eq_filter`, and the time-zero
posterior identity follows from `jointLaw_map_eval_zero`.

## References

* R. van Handel, *Hidden Markov models*, lecture notes, Princeton University (2008),
  Theorems 2.7, 2.9, 2.14 and Corollary 2.10.
* L. R. Rabiner, *A tutorial on hidden Markov models and selected applications in speech
  recognition*, Proc. IEEE **77** (1989), equations (18)–(21) and (91)–(103).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace TauCeti.HMM

variable {S Y : Type*} [MeasurableSpace Y] [MeasurableSpace S]
  [DiscreteMeasurableSpace S] [Countable S] (M : HMM S Y)

/-! ### Multi-step state prediction -/

omit [Countable S] in
private theorem isMarkovKernel_transKernel_pow (k : ℕ) : IsMarkovKernel (M.transKernel ^ k) := by
  induction k with
  | zero =>
    change IsMarkovKernel Kernel.id
    infer_instance
  | succ k ih =>
    rw [pow_succ]
    exact Kernel.IsMarkovKernel.comp _ _

private theorem transKernel_pow_succ_apply_singleton (k : ℕ) (s s' : S) :
    (M.transKernel ^ (k + 1)) s {s'} = ∑' r, (M.transKernel ^ k) s {r} * M.trans r s' := by
  rw [Kernel.pow_succ_apply_eq_lintegral _ _ _ (measurableSet_singleton s'), lintegral_countable']
  exact tsum_congr fun r ↦ by rw [M.transKernel_apply_singleton, mul_comm]

/-- Disintegrating an integral over a measurable event by the value of a countable state. -/
private theorem setLIntegral_comp_state (n : ℕ) {E : Set (ℕ → S × Y)} (hE : MeasurableSet E)
    (f : S → ℝ≥0∞) :
    ∫⁻ ω in E, f (ω n).fst ∂M.jointLaw =
      ∑' r, M.jointLaw (E ∩ (fun ω ↦ (ω n).fst) ⁻¹' {r}) * f r := by
  have hdisj : Pairwise (Function.onFun Disjoint fun r : S ↦
      (fun ω : ℕ → S × Y ↦ (ω n).fst) ⁻¹' {r}) := fun r₁ r₂ hr ↦
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hr (h₁.symm.trans h₂)
  have hunion : (⋃ r : S, (fun ω : ℕ → S × Y ↦ (ω n).fst) ⁻¹' {r}) = Set.univ := by
    ext ω; simp
  rw [← lintegral_indicator hE, ← setLIntegral_univ, ← hunion,
    lintegral_iUnion (fun r ↦ (measurableSet_singleton r).preimage (by fun_prop)) hdisj]
  refine tsum_congr fun r ↦ ?_
  rw [lintegral_indicator hE, Measure.restrict_restrict hE, setLIntegral_congr_fun
    (hE.inter ((measurableSet_singleton r).preimage (by fun_prop))) (g := fun _ ↦ f r)
    fun ω hω ↦ congrArg f (Set.mem_singleton_iff.mp hω.right), setLIntegral_const, mul_comm]

/-- One Markov step for the joint event of the observation record up to time `t` and a future
hidden state at time `t + k + 1`. -/
private theorem jointLaw_obs_state_succ_apply (t k : ℕ) {B : Set (Fin (t + 1) → Y)}
    (hB : MeasurableSet B) (s' : S) :
    M.jointLaw ((fun ω (i : Fin (t + 1)) ↦ (ω i).snd) ⁻¹' B ∩
        (fun ω ↦ (ω (t + k + 1)).fst) ⁻¹' {s'}) =
      ∑' r, M.jointLaw ((fun ω (i : Fin (t + 1)) ↦ (ω i).snd) ⁻¹' B ∩
          (fun ω ↦ (ω (t + k)).fst) ⁻¹' {r}) * M.trans r s' := by
  let proj : (Fin (t + k + 1) → S × Y) → Fin (t + 1) → Y :=
    fun w i ↦ (w (i.castLE (by omega))).snd
  have hproj : Measurable proj := by fun_prop
  have hpre : (fun (ω : ℕ → S × Y) (i : Fin (t + 1)) ↦ (ω i).snd) ⁻¹' B ∩
      (fun (ω : ℕ → S × Y) ↦ (ω (t + k + 1)).fst) ⁻¹' {s'} =
        (fun (ω : ℕ → S × Y) ↦ ((fun i : Fin (t + k + 1) ↦ ω i), (ω (t + k + 1)).fst)) ⁻¹'
          ((proj ⁻¹' B) ×ˢ {s'}) := by
    ext ω; simp [proj]
  rw [hpre, ← Measure.map_apply (by fun_prop) ((hproj hB).prod (measurableSet_singleton s')),
    M.jointLaw_map_prefix_state_succ (t + k),
    Measure.compProd_apply_prod (hproj hB) (measurableSet_singleton s')]
  simp only [Kernel.comap_apply, M.transKernel_apply_singleton]
  rw [setLIntegral_map (hproj hB) (by fun_prop) (by fun_prop)]
  have hset : (fun (ω : ℕ → S × Y) (i : Fin (t + k + 1)) ↦ ω i) ⁻¹' (proj ⁻¹' B) =
      (fun (ω : ℕ → S × Y) (i : Fin (t + 1)) ↦ (ω i).snd) ⁻¹' B := by
    ext ω; simp [proj]
  rw [hset]
  exact M.setLIntegral_comp_state (t + k) (hB.preimage (by fun_prop)) (fun r ↦ M.trans r s')

/-- The probability that the observations up to time `t` lie in `B` and the hidden state at time
`t + k` is `s'` is the sum over `s` of the probability of `B` with state `s` at time `t`, weighted
by the `k`-step transition probability from `s` to `s'`. -/
theorem jointLaw_obs_state_add_apply (t k : ℕ) {B : Set (Fin (t + 1) → Y)}
    (hB : MeasurableSet B) (s' : S) :
    M.jointLaw ((fun ω (i : Fin (t + 1)) ↦ (ω i).snd) ⁻¹' B ∩
        (fun ω ↦ (ω (t + k)).fst) ⁻¹' {s'}) =
      ∑' s, M.jointLaw ((fun ω (i : Fin (t + 1)) ↦ (ω i).snd) ⁻¹' B ∩
          (fun ω ↦ (ω t).fst) ⁻¹' {s}) * (M.transKernel ^ k) s {s'} := by
  induction k generalizing s' with
  | zero =>
    classical
    rw [add_zero, pow_zero]
    have hdirac (s : S) : (1 : Kernel S S) s {s'} = if s = s' then 1 else 0 := by
      change Measure.dirac s {s'} = _
      rw [Measure.dirac_apply' _ (measurableSet_singleton s'), Set.indicator_apply]
      simp [eq_comm]
    simp_rw [hdirac, mul_ite, mul_one, mul_zero, tsum_ite_eq]
  | succ k ih =>
    rw [← add_assoc, M.jointLaw_obs_state_succ_apply t k hB s']
    simp_rw [ih, ← ENNReal.tsum_mul_right]
    rw [tsum_comm]
    refine tsum_congr fun s ↦ ?_
    rw [M.transKernel_pow_succ_apply_singleton, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun r ↦ mul_assoc _ _ _

/-- Helper expanding the composition of `M.transKernel ^ k` with a Markov kernel into a countable
sum of singleton weights. -/
private theorem comp_transKernel_pow_apply_singleton {α : Type*} [MeasurableSpace α]
    (κ : Kernel α S) (k : ℕ) (a : α) (s' : S) :
    ((M.transKernel ^ k) ∘ₖ κ) a {s'} = ∑' s, κ a {s} * (M.transKernel ^ k) s {s'} := by
  rw [Kernel.comp_apply' _ _ _ (measurableSet_singleton s'), lintegral_countable']
  exact tsum_congr fun s ↦ mul_comm _ _

/-- Expanding a kernel with countable discrete target applied to a product slice into a sum of
indicator-weighted singleton masses. -/
private theorem kernel_apply_prodMk_preimage {α : Type*} [MeasurableSpace α]
    (κ : Kernel α S) {A : Set (α × S)} (hA : MeasurableSet A) (a : α) :
    κ a (Prod.mk a ⁻¹' A) =
      ∑' s', ((fun a' ↦ (a', s')) ⁻¹' A).indicator (fun a' ↦ κ a' {s'}) a := by
  rw [← lintegral_indicator_one (measurable_prodMk_left hA), lintegral_countable']
  refine tsum_congr fun s' ↦ ?_
  by_cases h : (a, s') ∈ A
  · rw [Set.indicator_of_mem (show s' ∈ Prod.mk a ⁻¹' A from h),
      Set.indicator_of_mem (show a ∈ (fun a' ↦ (a', s')) ⁻¹' A from h), Pi.one_apply, one_mul]
  · rw [Set.indicator_of_notMem (show s' ∉ Prod.mk a ⁻¹' A from h),
      Set.indicator_of_notMem (show a ∉ (fun a' ↦ (a', s')) ⁻¹' A from h), zero_mul]

/-- The joint law of the observations up to time `t` and the state at time `t + k` is the law of
the observations composed with the `k`-step transition kernel applied to the conditional law of the
state at time `t`. -/
theorem jointLaw_map_obs_state_add [Nonempty S] (t k : ℕ) :
    M.jointLaw.map (fun ω ↦ ((fun i : Fin (t + 1) ↦ (ω i).snd), (ω (t + k)).fst)) =
      (M.jointLaw.map fun ω (i : Fin (t + 1)) ↦ (ω i).snd) ⊗ₘ
        ((M.transKernel ^ k) ∘ₖ
          condDistrib (fun ω ↦ (ω t).fst) (fun ω (i : Fin (t + 1)) ↦ (ω i).snd) M.jointLaw) := by
  have := M.isMarkovKernel_transKernel_pow k
  set obs : (ℕ → S × Y) → Fin (t + 1) → Y := fun ω i ↦ (ω i).snd
  set κ := condDistrib (fun ω ↦ (ω t).fst) obs M.jointLaw
  have hobs : Measurable obs := by fun_prop
  ext A hA
  rw [Measure.map_apply (by fun_prop) hA,
    ← tsum_measure_inter_preimage_singleton (μ := M.jointLaw)
      (a := fun ω : ℕ → S × Y ↦ (ω (t + k)).fst) (by fun_prop),
    Measure.compProd_apply hA]
  simp_rw [kernel_apply_prodMk_preimage ((M.transKernel ^ k) ∘ₖ κ) hA]
  rw [lintegral_tsum fun s' ↦ (Kernel.measurable_coe _ (measurableSet_singleton s')).indicator
    (measurable_prodMk_right hA) |>.aemeasurable]
  refine tsum_congr fun s' ↦ ?_
  have hB : MeasurableSet ((fun w' : Fin (t + 1) → Y ↦ (w', s')) ⁻¹' A) :=
    measurable_prodMk_right hA
  have hset : (fun ω ↦ (obs ω, (ω (t + k)).fst)) ⁻¹' A ∩ (fun ω ↦ (ω (t + k)).fst) ⁻¹' {s'} =
      obs ⁻¹' ((fun w' ↦ (w', s')) ⁻¹' A) ∩ (fun ω ↦ (ω (t + k)).fst) ⁻¹' {s'} := by
    ext ω
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2 ▸ h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h2.symm ▸ h1, h2⟩⟩
  rw [hset, M.jointLaw_obs_state_add_apply t k hB s', lintegral_indicator hB,
    setLIntegral_map hB (Kernel.measurable_coe _ (measurableSet_singleton s')) hobs]
  simp_rw [M.comp_transKernel_pow_apply_singleton κ k _ s']
  rw [lintegral_tsum (f := fun s x ↦ κ (obs x) {s} * (M.transKernel ^ k) s {s'})
    fun s ↦ (((Kernel.measurable_coe _ (measurableSet_singleton s)).comp hobs).mul_const
      _).aemeasurable]
  refine tsum_congr fun s ↦ ?_
  rw [lintegral_mul_const _ (show Measurable fun x ↦ κ (obs x) {s} from
      (Kernel.measurable_coe _ (measurableSet_singleton s)).comp hobs),
    setLIntegral_preimage_condDistrib hobs (measurable_pi_apply t).fst.aemeasurable
      (measurableSet_singleton s) hB]

/-- The conditional distribution of the state at time `t + k` given the observations up to time `t`
is almost surely the `k`-step transition kernel composed with the filtering conditional
distribution at time `t`. -/
theorem condDistrib_state_add_ae_eq_comp [Nonempty S] (t k : ℕ) :
    condDistrib (fun ω ↦ (ω (t + k)).fst) (fun ω (i : Fin (t + 1)) ↦ (ω i).snd) M.jointLaw
      =ᵐ[M.jointLaw.map fun ω (i : Fin (t + 1)) ↦ (ω i).snd]
        (M.transKernel ^ k) ∘ₖ
          condDistrib (fun ω ↦ (ω t).fst) (fun ω (i : Fin (t + 1)) ↦ (ω i).snd) M.jointLaw := by
  have := M.isMarkovKernel_transKernel_pow k
  exact condDistrib_ae_eq_of_measure_eq_compProd
    (Measurable.aemeasurable (by fun_prop))
    (measurable_pi_apply (t + k)).fst.aemeasurable
    (M.jointLaw_map_obs_state_add t k)

/-- **Multi-step state prediction**: the conditional probability that the state at time `t + k` is
`s'` given the observations up to time `t` is almost surely the filter at time `t` moved `k` steps
by the transition kernel. -/
theorem condDistrib_state_eq_predict [Nonempty S] (t k : ℕ) (s' : S) :
    ∀ᵐ ω ∂M.jointLaw,
      condDistrib (fun ω ↦ (ω (t + k)).fst) (fun ω (i : Fin (t + 1)) ↦ (ω i).snd) M.jointLaw
          (fun i ↦ (ω i).snd) {s'} =
        ∑' s, M.filter (fun i ↦ (ω i).snd) t s * (M.transKernel ^ k) s {s'} := by
  have hcomp := ae_of_ae_map (Measurable.aemeasurable (by fun_prop))
    (M.condDistrib_state_add_ae_eq_comp t k)
  have hfilt : ∀ᵐ ω ∂M.jointLaw, ∀ s : S,
      condDistrib (fun ω ↦ (ω t).fst) (fun ω (i : Fin (t + 1)) ↦ (ω i).snd) M.jointLaw
          (fun i ↦ (ω i).snd) {s} =
        M.filter (fun i ↦ (ω i).snd) t s :=
    ae_all_iff.mpr (M.condDistrib_state_ae_eq_filter t)
  filter_upwards [hcomp, hfilt] with ω hω hωf
  rw [hω, M.comp_transKernel_pow_apply_singleton _ k _ s']
  exact tsum_congr fun s ↦ by rw [hωf s]

/-- **One-step state prediction**: the conditional probability that the state at time `t + 1` is
`s'` given the observations up to time `t` is almost surely `∑' s, M.filter y t s * M.trans s s'`,
the vector weighted by the next emission density in the filter recursion. -/
theorem condDistrib_state_add_one_eq_predict [Nonempty S] (t : ℕ) (s' : S) :
    ∀ᵐ ω ∂M.jointLaw,
      condDistrib (fun ω ↦ (ω (t + 1)).fst) (fun ω (i : Fin (t + 1)) ↦ (ω i).snd) M.jointLaw
          (fun i ↦ (ω i).snd) {s'} =
        ∑' s, M.filter (fun i ↦ (ω i).snd) t s * M.trans s s' := by
  filter_upwards [M.condDistrib_state_eq_predict t 1 s'] with ω hω
  simpa only [pow_one, M.transKernel_apply_singleton] using hω

/-! ### The normalizer as a conditional density -/

/-- The joint law of the observations up to time `t` and the observation at time `t + 1` is the
law of the observations up to time `t` composed with the emission kernel, the transition kernel
and the filtering conditional distribution at time `t`. -/
theorem jointLaw_map_obs_obs_succ [Nonempty S] (t : ℕ) :
    M.jointLaw.map (fun ω ↦ ((fun i : Fin (t + 1) ↦ (ω i).snd), (ω (t + 1)).snd)) =
      (M.jointLaw.map fun ω (i : Fin (t + 1)) ↦ (ω i).snd) ⊗ₘ
        (M.emitKernel ∘ₖ M.transKernel ∘ₖ
          condDistrib (fun ω ↦ (ω t).fst) (fun ω (i : Fin (t + 1)) ↦ (ω i).snd) M.jointLaw) := by
  let obs : (ℕ → S × Y) → Fin (t + 1) → Y := fun ω i ↦ (ω i).snd
  let φ : ((Fin (t + 1) → S × Y) × S) × Y → ((Fin (t + 1) → Y) × S) × Y :=
    fun p ↦ (((fun i ↦ (p.fst.fst i).snd), p.fst.snd), p.snd)
  let ψ : ((Fin (t + 1) → Y) × S) × Y → (Fin (t + 1) → Y) × Y := fun p ↦ (p.fst.fst, p.snd)
  ext A hA
  have hpre : (fun ω ↦ (obs ω, (ω (t + 1)).snd)) ⁻¹' A =
      (fun ω ↦ (((fun i : Fin (t + 1) ↦ ω i), (ω (t + 1)).fst), (ω (t + 1)).snd)) ⁻¹'
        ((ψ ∘ φ) ⁻¹' A) := rfl
  rw [Measure.map_apply (by fun_prop) hA, hpre,
    ← Measure.map_apply (by fun_prop) (hA.preimage (by fun_prop)),
    M.jointLaw_map_prefix_obs_succ t, Measure.compProd_apply (hA.preimage (by fun_prop))]
  have hmeas : Measurable fun p : (Fin (t + 1) → Y) × S ↦
      M.emitKernel p.snd (Prod.mk p.fst ⁻¹' A) :=
    Kernel.measurable_kernel_prodMk_left (κ := M.emitKernel.comap Prod.snd measurable_snd)
      (hA.preimage (show Measurable ψ by fun_prop))
  simp only [Kernel.comap_apply]
  have hmap1 : ∫⁻ p, M.emitKernel p.snd (Prod.mk p ⁻¹' ((ψ ∘ φ) ⁻¹' A))
        ∂(M.jointLaw.map fun ω ↦ ((fun i : Fin (t + 1) ↦ ω i), (ω (t + 1)).fst)) =
      ∫⁻ ω, M.emitKernel (ω (t + 1)).fst (Prod.mk (obs ω) ⁻¹' A) ∂M.jointLaw :=
    lintegral_map
      (hmeas.comp (show Measurable fun p : (Fin (t + 1) → S × Y) × S ↦
        ((fun i ↦ (p.fst i).snd), p.snd) by fun_prop))
      (by fun_prop)
  have hmap2 : ∫⁻ q, M.emitKernel q.snd (Prod.mk q.fst ⁻¹' A)
        ∂(M.jointLaw.map fun ω ↦ (obs ω, (ω (t + 1)).fst)) =
      ∫⁻ ω, M.emitKernel (ω (t + 1)).fst (Prod.mk (obs ω) ⁻¹' A) ∂M.jointLaw :=
    lintegral_map hmeas (by fun_prop)
  rw [hmap1, ← hmap2, M.jointLaw_map_obs_state_add t 1, pow_one,
    Measure.lintegral_compProd hmeas, Measure.compProd_apply hA]
  refine lintegral_congr fun w ↦ ?_
  rw [Kernel.comp_assoc, Kernel.comp_apply' _ _ _ (measurable_prodMk_left hA)]

/-- Expanding `(M.emitKernel ∘ₖ M.transKernel ∘ₖ κ) w C` as an integral of the predictive density
with respect to `M.ref` once the singleton weights of `κ w` are identified with `M.filter`. -/
private theorem emitKernel_comp_transKernel_apply {α : Type*} [MeasurableSpace α]
    (κ : Kernel α S) {a : α} {y : ℕ → Y} {t : ℕ}
    (hκ : ∀ s : S, κ a {s} = M.filter y t s) {C : Set Y} (hC : MeasurableSet C) :
    (M.emitKernel ∘ₖ M.transKernel ∘ₖ κ) a C =
      ∫⁻ v in C, ∑' s', (∑' s, M.filter y t s * M.trans s s') * M.dens s' v ∂M.ref := by
  rw [Kernel.comp_assoc, Kernel.comp_apply' _ _ _ hC, lintegral_countable']
  trans ∑' s', ∫⁻ v in C, (M.transKernel ∘ₖ κ) a {s'} * M.dens s' v ∂M.ref
  · refine tsum_congr fun s' ↦ ?_
    rw [M.emitKernel_apply' s' hC, mul_comm,
      ← lintegral_const_mul _ ((M.measurable_dens s').coe_nnreal_ennreal)]
  rw [← lintegral_tsum fun s' ↦
    (((M.measurable_dens s').coe_nnreal_ennreal).const_mul _).aemeasurable]
  refine setLIntegral_congr_fun hC fun v _ ↦ tsum_congr fun s' ↦ ?_
  congr 1
  rw [Kernel.comp_apply' _ _ _ (measurableSet_singleton s'), lintegral_countable']
  exact tsum_congr fun s ↦ by rw [M.transKernel_apply_singleton, hκ s, mul_comm]

/-- Without assuming that `Y` is standard Borel, the probability that the observations up to time
`t` lie in `B` and the observation at time `t + 1` lies in `C` is obtained by integrating the
normalizer predictive density over `C` and then over `B`. -/
theorem jointLaw_obs_obs_succ_apply (t : ℕ) {B : Set (Fin (t + 1) → Y)} (hB : MeasurableSet B)
    {C : Set Y} (hC : MeasurableSet C) :
    M.jointLaw ((fun ω (i : Fin (t + 1)) ↦ (ω i).snd) ⁻¹' B ∩
        (fun ω ↦ (ω (t + 1)).snd) ⁻¹' C) =
      ∫⁻ ω in (fun ω (i : Fin (t + 1)) ↦ (ω i).snd) ⁻¹' B,
        ∫⁻ v in C,
          ∑' s', (∑' s, M.filter (fun i ↦ (ω i).snd) t s * M.trans s s') * M.dens s' v ∂M.ref
        ∂M.jointLaw := by
  have : Nonempty S := let ⟨s, _⟩ := M.init.support_nonempty; ⟨s⟩
  let obs : (ℕ → S × Y) → Fin (t + 1) → Y := fun ω i ↦ (ω i).snd
  have hobs : Measurable obs := by fun_prop
  have hpre : obs ⁻¹' B ∩ (fun ω ↦ (ω (t + 1)).snd) ⁻¹' C =
      (fun ω ↦ (obs ω, (ω (t + 1)).snd)) ⁻¹' (B ×ˢ C) := rfl
  rw [hpre, ← Measure.map_apply (by fun_prop) (hB.prod hC), M.jointLaw_map_obs_obs_succ t,
    Measure.compProd_apply_prod hB hC,
    setLIntegral_map hB (Kernel.measurable_coe _ hC) hobs]
  refine setLIntegral_congr_fun_ae (hobs hB) ?_
  filter_upwards [ae_all_iff.mpr (M.condDistrib_state_ae_eq_filter t)] with ω hω _
  exact M.emitKernel_comp_transKernel_apply _ hω hC

/-- The conditional distribution of the observation at time `t + 1` given the observations up to
time `t` is almost surely the emission kernel composed with the transition kernel and the
filtering conditional distribution at time `t`. -/
theorem condDistrib_obs_succ_ae_eq_comp [Nonempty S] [StandardBorelSpace Y] [Nonempty Y] (t : ℕ) :
    condDistrib (fun ω ↦ (ω (t + 1)).snd) (fun ω (i : Fin (t + 1)) ↦ (ω i).snd) M.jointLaw
      =ᵐ[M.jointLaw.map fun ω (i : Fin (t + 1)) ↦ (ω i).snd]
        M.emitKernel ∘ₖ M.transKernel ∘ₖ
          condDistrib (fun ω ↦ (ω t).fst) (fun ω (i : Fin (t + 1)) ↦ (ω i).snd) M.jointLaw :=
  condDistrib_ae_eq_of_measure_eq_compProd
    (Measurable.aemeasurable (by fun_prop))
    (measurable_pi_apply (t + 1)).snd.aemeasurable
    (M.jointLaw_map_obs_obs_succ t)

/-- The conditional law of the observation at time `t + 1` given the observations up to time `t`
has density `v ↦ ∑' s', (∑' s, M.filter y t s * M.trans s s') * M.dens s' v` with respect to
`M.ref`, almost surely under the path law. -/
theorem condDistrib_obs_succ_ae_eq_withDensity [Nonempty S] [StandardBorelSpace Y] [Nonempty Y]
    (t : ℕ) :
    ∀ᵐ ω ∂M.jointLaw,
      condDistrib (fun ω ↦ (ω (t + 1)).snd) (fun ω (i : Fin (t + 1)) ↦ (ω i).snd) M.jointLaw
          (fun i ↦ (ω i).snd) =
        M.ref.withDensity fun v ↦
          ∑' s', (∑' s, M.filter (fun i ↦ (ω i).snd) t s * M.trans s s') * M.dens s' v := by
  have hcomp := ae_of_ae_map (Measurable.aemeasurable (by fun_prop))
    (M.condDistrib_obs_succ_ae_eq_comp t)
  have hfilt := ae_all_iff.mpr (M.condDistrib_state_ae_eq_filter t)
  filter_upwards [hcomp, hfilt] with ω hω hωf
  ext C hC
  rw [hω, withDensity_apply _ hC]
  exact M.emitKernel_comp_transKernel_apply _ hωf hC

/-- **The normalizer is a conditional density**: for every measurable `C ⊆ Y`, the conditional
probability that the observation at time `t + 1` lies in `C` given the observations up to time `t`
is almost surely `∫⁻ v in C, ∑' s', (∑' s, M.filter y t s * M.trans s s') * M.dens s' v ∂M.ref`. -/
theorem condDistrib_obs_succ_apply_ae_eq_lintegral [Nonempty S] [StandardBorelSpace Y]
    [Nonempty Y] (t : ℕ) {C : Set Y} (hC : MeasurableSet C) :
    ∀ᵐ ω ∂M.jointLaw,
      condDistrib (fun ω ↦ (ω (t + 1)).snd) (fun ω (i : Fin (t + 1)) ↦ (ω i).snd) M.jointLaw
          (fun i ↦ (ω i).snd) C =
        ∫⁻ v in C,
          ∑' s', (∑' s, M.filter (fun i ↦ (ω i).snd) t s * M.trans s s') * M.dens s' v ∂M.ref := by
  filter_upwards [M.condDistrib_obs_succ_ae_eq_withDensity t] with ω hω
  rw [hω, withDensity_apply _ hC]

/-- Written directly in terms of `M.normalizer`, the conditional probability that the observation
at time `t + 1` lies in `C` given the observations up to time `t` is the integral over `C` of the
next normalizer evaluated at the updated observation sequence. -/
theorem condDistrib_obs_succ_apply_ae_eq_lintegral_normalizer [Nonempty S] [StandardBorelSpace Y]
    [Nonempty Y] (t : ℕ) {C : Set Y} (hC : MeasurableSet C) :
    ∀ᵐ ω ∂M.jointLaw,
      condDistrib (fun ω ↦ (ω (t + 1)).snd) (fun ω (i : Fin (t + 1)) ↦ (ω i).snd) M.jointLaw
          (fun i ↦ (ω i).snd) C =
        ∫⁻ v in C, M.normalizer (Function.update (fun i ↦ (ω i).snd) (t + 1) v) (t + 1)
          ∂M.ref := by
  filter_upwards [M.condDistrib_obs_succ_apply_ae_eq_lintegral t hC] with ω hω
  rw [hω]
  refine setLIntegral_congr_fun hC fun v _ ↦ ?_
  rw [normalizer_succ, Function.update_self,
    M.filter_congr (y := Function.update (fun i ↦ (ω i).snd) (t + 1) v)
      (y' := fun i ↦ (ω i).snd) fun i hi ↦
        Function.update_of_ne (Nat.ne_of_lt (Nat.lt_succ_of_le hi)) _ _]

/-! ### The time-zero filter as Mathlib's posterior kernel -/

/-- The marginal law of the observation at time `0` is `M.emitKernel ∘ₘ M.init.toMeasure`. -/
theorem emitKernel_comp_init :
    M.emitKernel ∘ₘ M.init.toMeasure = M.jointLaw.map fun ω ↦ (ω 0).snd := by
  rw [← Measure.snd_compProd, ← M.jointLaw_map_eval_zero, Measure.snd,
    Measure.map_map measurable_snd (measurable_pi_apply 0)]
  rfl

/-- Mathlib's posterior kernel `(M.emitKernel)†(M.init.toMeasure)` agrees almost surely with the
conditional distribution of the initial state given the initial observation under `M.jointLaw`. -/
theorem posterior_emitKernel_ae_eq_condDistrib [Nonempty S] :
    (M.emitKernel)†(M.init.toMeasure) =ᵐ[M.emitKernel ∘ₘ M.init.toMeasure]
      condDistrib (fun ω ↦ (ω 0).fst) (fun ω ↦ (ω 0).snd) M.jointLaw := by
  refine (ae_eq_posterior_of_compProd_eq ?_).symm
  rw [M.emitKernel_comp_init,
    compProd_map_condDistrib (measurable_pi_apply 0).snd.aemeasurable
      (measurable_pi_apply 0).fst.aemeasurable,
    ← M.jointLaw_map_eval_zero, Measure.map_map measurable_swap (measurable_pi_apply 0)]
  rfl

/-- Conditioning on the single observation `ω 0` agrees almost surely with conditioning on the
length-`1` observation record `fun i : Fin 1 ↦ (ω i).snd`. -/
private theorem condDistrib_state_zero_ae_eq_comap [Nonempty S] :
    condDistrib (fun ω ↦ (ω 0).fst) (fun ω ↦ (ω 0).snd) M.jointLaw
      =ᵐ[M.jointLaw.map fun ω ↦ (ω 0).snd]
        (condDistrib (fun ω ↦ (ω 0).fst) (fun ω (i : Fin 1) ↦ (ω i).snd) M.jointLaw).comap
          (fun v (_ : Fin 1) ↦ v) (by fun_prop) := by
  let constFin : Y → Fin 1 → Y := fun v _ ↦ v
  have hconst : Measurable constFin := by fun_prop
  refine condDistrib_ae_eq_of_measure_eq_compProd
    (measurable_pi_apply 0).snd.aemeasurable (measurable_pi_apply 0).fst.aemeasurable ?_
  ext A hA
  rw [Measure.map_apply (by fun_prop) hA, Measure.compProd_apply hA]
  have hcomp := compProd_map_condDistrib (μ := M.jointLaw)
    (X := fun ω (i : Fin 1) ↦ (ω i).snd) (Y := fun ω ↦ (ω 0).fst)
    (Measurable.aemeasurable (by fun_prop)) (measurable_pi_apply 0).fst.aemeasurable
  have hA' : MeasurableSet ((fun p : (Fin 1 → Y) × S ↦ (p.fst 0, p.snd)) ⁻¹' A) :=
    hA.preimage (by fun_prop)
  have heq := congrArg (fun μ ↦ μ ((fun p : (Fin 1 → Y) × S ↦ (p.fst 0, p.snd)) ⁻¹' A)) hcomp
  rw [Measure.compProd_apply hA', Measure.map_apply (by fun_prop) hA'] at heq
  have hmap : (M.jointLaw.map fun ω (i : Fin 1) ↦ (ω i).snd) =
      (M.jointLaw.map fun ω ↦ (ω 0).snd).map constFin := by
    rw [Measure.map_map hconst (measurable_pi_apply 0).snd]
    congr 1
    ext ω i
    simp [constFin, Fin.eq_zero i]
  rw [hmap, lintegral_map (Kernel.measurable_kernel_prodMk_left hA') hconst] at heq
  exact heq.symm

/-- **The time-zero filter is Mathlib's posterior kernel**: for
`(M.emitKernel ∘ₘ M.init.toMeasure)`-almost every observation `v`, the posterior mass of state `s`
given `v` is `M.filter (fun _ ↦ v) 0 s`. -/
theorem posterior_emitKernel_apply_singleton [Nonempty S] (s : S) :
    ∀ᵐ v ∂(M.emitKernel ∘ₘ M.init.toMeasure),
      ((M.emitKernel)†(M.init.toMeasure)) v {s} = M.filter (fun _ ↦ v) 0 s := by
  have hpost := M.posterior_emitKernel_ae_eq_condDistrib
  rw [M.emitKernel_comp_init] at hpost ⊢
  have hfilt : ∀ᵐ v ∂(M.jointLaw.map fun ω ↦ (ω 0).snd),
      condDistrib (fun ω ↦ (ω 0).fst) (fun ω (i : Fin 1) ↦ (ω i).snd) M.jointLaw
          (fun _ ↦ v) {s} =
        M.filter (fun _ ↦ v) 0 s := by
    rw [ae_map_iff (measurable_pi_apply 0).snd.aemeasurable]
    · filter_upwards [M.condDistrib_state_ae_eq_filter 0 s] with ω hω
      have hrec : (fun i : Fin 1 ↦ (ω i).snd) = fun _ : Fin 1 ↦ (ω 0).snd := by
        ext i
        simp [Fin.eq_zero i]
      rw [hrec] at hω
      refine hω.trans (congrFun (M.filter_congr fun i hi ↦ ?_) s)
      simp [Nat.le_zero.mp hi]
    · exact measurableSet_eq_fun
        ((Kernel.measurable_coe _ (measurableSet_singleton s)).comp (by fun_prop))
        ((M.measurable_filter 0 s).comp (by fun_prop))
  filter_upwards [hpost, M.condDistrib_state_zero_ae_eq_comap, hfilt] with v hv0 hv1 hvf
  rw [hv0, hv1, Kernel.comap_apply, hvf]

/-- Measure-valued Bayes formula at time `0`: for almost every initial observation `v`, the
posterior measure `((M.emitKernel)†(M.init.toMeasure)) v` has density
`s ↦ M.dens s v / M.likelihood (fun _ ↦ v) 0` with respect to the prior `M.init.toMeasure`. -/
theorem posterior_emitKernel_ae_eq_withDensity [Nonempty S] :
    ∀ᵐ v ∂(M.emitKernel ∘ₘ M.init.toMeasure),
      ((M.emitKernel)†(M.init.toMeasure)) v =
        M.init.toMeasure.withDensity fun s ↦ (M.dens s v : ℝ≥0∞) / M.likelihood (fun _ ↦ v) 0 := by
  filter_upwards [ae_all_iff.mpr M.posterior_emitKernel_apply_singleton] with v hv
  refine Measure.ext_of_singleton fun s ↦ ?_
  rw [hv s, withDensity_apply _ (measurableSet_singleton s), lintegral_singleton,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton s), filter_zero,
    div_eq_mul_inv, div_eq_mul_inv, mul_assoc, mul_comm (M.init s)]

/-! ### Checks and sharpness examples -/

/-- At `k = 0`, the prediction sum collapses to the filter itself. -/
example (y : ℕ → Y) (t : ℕ) (s' : S) :
    ∑' s, M.filter y t s * (M.transKernel ^ 0) s {s'} = M.filter y t s' := by
  classical
  rw [pow_zero]
  have hdirac (s : S) : (1 : Kernel S S) s {s'} = if s = s' then 1 else 0 := by
    change Measure.dirac s {s'} = _
    rw [Measure.dirac_apply' _ (measurableSet_singleton s'), Set.indicator_apply]
    simp [eq_comm]
  simp_rw [hdirac, mul_ite, mul_one, mul_zero, tsum_ite_eq]

/-- Sharpness of the almost-sure quantifier: in the deterministic model emitting `false`, the
observation `true` has probability `0`, so the filter and predictive densities vanish at `true`
while every conditional distribution and the posterior kernel remain probability measures. Thus
none of `condDistrib_state_eq_predict`, `condDistrib_obs_succ_apply_ae_eq_lintegral`, or
`posterior_emitKernel_apply_singleton` can hold pointwise for all paths or observations. -/
example (t k : ℕ) :
    let M : HMM Unit Bool := HMM.ofPMF (PMF.pure ()) (fun _ ↦ PMF.pure ()) (fun _ ↦ PMF.pure false)
    let ω : ℕ → Unit × Bool := fun _ ↦ ((), true)
    condDistrib (fun ω ↦ (ω (t + k)).fst) (fun ω (i : Fin (t + 1)) ↦ (ω i).snd) M.jointLaw
        (fun i ↦ (ω i).snd) {()} ≠
      ∑' s, M.filter (fun i ↦ (ω i).snd) t s * (M.transKernel ^ k) s {()} ∧
    condDistrib (fun ω ↦ (ω (t + 1)).snd) (fun ω (i : Fin (t + 1)) ↦ (ω i).snd) M.jointLaw
        (fun i ↦ (ω i).snd) Set.univ ≠
      ∫⁻ v in Set.univ,
        ∑' s', (∑' s, M.filter (fun i ↦ (ω i).snd) t s * M.trans s s') * M.dens s' v ∂M.ref ∧
    ((M.emitKernel)†(M.init.toMeasure)) true {()} ≠ M.filter (fun _ ↦ true) 0 () := by
  intro M ω
  have hdens : (M.dens () true : ℝ≥0∞) = 0 := by
    change ((HMM.ofPMF (PMF.pure ()) (fun _ ↦ PMF.pure ()) (fun _ ↦ PMF.pure false)).dens ()
      true : ℝ≥0∞) = 0
    rw [HMM.coe_ofPMF_dens]
    simp
  have hlik : M.likelihood (fun i ↦ (ω i).snd) t = 0 := by
    have h0 : M.likelihood (fun i ↦ (ω i).snd) 0 = 0 := by
      simp [likelihood_def, forward_zero, ω, hdens]
    exact M.likelihood_eq_zero_of_le h0 (Nat.zero_le t)
  have hfilt : M.filter (fun i ↦ (ω i).snd) t = 0 := (M.filter_eq_zero_iff _ _).mpr (.inl hlik)
  have hfilt0 : M.filter (fun _ ↦ true) 0 () = 0 := by
    have h0 : M.likelihood (fun _ ↦ true) 0 = 0 := by
      simp [likelihood_def, forward_zero, hdens]
    exact congrFun ((M.filter_eq_zero_iff _ _).mpr (.inl h0)) ()
  have huniv : ({()} : Set Unit) = Set.univ := Set.eq_univ_of_forall fun _ ↦ rfl
  refine ⟨?_, ?_, ?_⟩
  · simp [huniv, hfilt]
  · rw [measure_univ]; simp [hfilt]
  · simp [huniv, hfilt0]

/-- Non-σ-finite reference measure check: on `S = Unit` and `Y = ℕ → Bool` with counting measure
as reference and `dens () y = indicator {fun _ ↦ false} 1 y`, the reference measure is not
σ-finite, yet `condDistrib_state_eq_predict` still applies. -/
example (t k : ℕ) :
    ∃ M : HMM Unit (ℕ → Bool), ¬ SigmaFinite M.ref ∧
      ∀ᵐ ω ∂M.jointLaw,
        condDistrib (fun ω ↦ (ω (t + k)).fst) (fun ω (i : Fin (t + 1)) ↦ (ω i).snd) M.jointLaw
            (fun i ↦ (ω i).snd) {()} =
          ∑' s, M.filter (fun i ↦ (ω i).snd) t s * (M.transKernel ^ k) s {()} := by
  classical
  let z0 : ℕ → Bool := fun _ ↦ false
  let M : HMM Unit (ℕ → Bool) := {
    init := PMF.pure ()
    trans := fun _ ↦ PMF.pure ()
    ref := Measure.count
    dens := fun _ y ↦ if y = z0 then 1 else 0
    measurable_dens := fun _ ↦ Measurable.ite (measurableSet_singleton z0) measurable_const
      measurable_const
    lintegral_dens := fun _ ↦ by
      rw [lintegral_count, tsum_eq_single z0]
      · simp
      · intro y hy; simp [hy] }
  refine ⟨M, ?_, M.condDistrib_state_eq_predict t k ()⟩
  intro hσ
  have hcnt : Countable (ℕ → Bool) := by
    have hspan : (⋃ n : ℕ, spanningSets (Measure.count : Measure (ℕ → Bool)) n) = Set.univ :=
      iUnion_spanningSets _
    have hfin (n : ℕ) : (spanningSets (Measure.count : Measure (ℕ → Bool)) n).Finite :=
      Measure.count_apply_lt_top.mp (measure_spanningSets_lt_top _ n)
    have hcu : (Set.univ : Set (ℕ → Bool)).Countable :=
      hspan ▸ Set.countable_iUnion fun n ↦ (hfin n).countable
    exact Set.countable_univ_iff.mp hcu
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := hf (fun m ↦ !(f m m))
  have hdiag := congrFun hn n
  cases h : f n n <;> simp [h] at hdiag

private def exampleModelInit : PMF Bool :=
  PMF.ofFintype (fun _ ↦ ((1 / 2 : ℝ≥0) : ℝ≥0∞))
    (by simp only [Fintype.sum_bool, ← ENNReal.coe_add]; norm_cast; norm_num)

private def exampleModelKernel (s : Bool) : PMF Bool :=
  PMF.ofFintype (fun b ↦ if b = s then ((3 / 4 : ℝ≥0) : ℝ≥0∞) else ((1 / 4 : ℝ≥0) : ℝ≥0∞))
    (by
      cases s <;> simp only [Fintype.sum_bool, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
        ← ENNReal.coe_add] <;> norm_cast <;> norm_num)

private def exampleModel : HMM Bool Bool :=
  HMM.ofPMF exampleModelInit exampleModelKernel exampleModelKernel

private theorem exampleModel_filter_values :
    let y : ℕ → Bool := fun n ↦ decide (2 ≤ n)
    exampleModel.filter y 0 false = ((3 / 4 : ℝ≥0) : ℝ≥0∞) ∧
      exampleModel.filter y 0 true = ((1 / 4 : ℝ≥0) : ℝ≥0∞) ∧
      exampleModel.filter y 1 false = ((5 / 6 : ℝ≥0) : ℝ≥0∞) ∧
      exampleModel.filter y 1 true = ((1 / 6 : ℝ≥0) : ℝ≥0∞) := by
  intro y
  have hf0f : exampleModel.forward y 0 false = ((3 / 8 : ℝ≥0) : ℝ≥0∞) := by
    simp only [exampleModel, exampleModelInit, exampleModelKernel, y, forward_zero, HMM.ofPMF_init,
      HMM.coe_ofPMF_dens, PMF.ofFintype_apply, show decide (2 ≤ 0) = false from rfl, ↓reduceIte,
      ← ENNReal.coe_mul]
    norm_cast; norm_num
  have hf0t : exampleModel.forward y 0 true = ((1 / 8 : ℝ≥0) : ℝ≥0∞) := by
    simp only [exampleModel, exampleModelInit, exampleModelKernel, y, forward_zero, HMM.ofPMF_init,
      HMM.coe_ofPMF_dens, PMF.ofFintype_apply, show decide (2 ≤ 0) = false from rfl,
      Bool.false_eq_true, ↓reduceIte, ← ENNReal.coe_mul]
    norm_cast; norm_num
  have hl0 : exampleModel.likelihood y 0 = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [likelihood_def, tsum_bool, hf0f, hf0t, ← ENNReal.coe_add]; norm_cast; norm_num
  have hf1f : exampleModel.forward y 1 false = ((15 / 64 : ℝ≥0) : ℝ≥0∞) := by
    rw [forward_succ, tsum_bool, hf0f, hf0t]
    simp only [exampleModel, exampleModelKernel, y, HMM.ofPMF_trans, HMM.coe_ofPMF_dens,
      PMF.ofFintype_apply, show decide (2 ≤ 1) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      ← ENNReal.coe_mul, ← ENNReal.coe_add]
    norm_cast; norm_num
  have hf1t : exampleModel.forward y 1 true = ((3 / 64 : ℝ≥0) : ℝ≥0∞) := by
    rw [forward_succ, tsum_bool, hf0f, hf0t]
    simp only [exampleModel, exampleModelKernel, y, HMM.ofPMF_trans, HMM.coe_ofPMF_dens,
      PMF.ofFintype_apply, show decide (2 ≤ 1) = false from rfl, Bool.false_eq_true,
      Bool.true_eq_false, ↓reduceIte, ← ENNReal.coe_mul, ← ENNReal.coe_add]
    norm_cast; norm_num
  have hl1 : exampleModel.likelihood y 1 = ((9 / 32 : ℝ≥0) : ℝ≥0∞) := by
    rw [likelihood_def, tsum_bool, hf1f, hf1t, ← ENNReal.coe_add]; norm_cast; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [filter_def, hf0f, hl0, ← ENNReal.coe_div (by norm_num)]; norm_cast; norm_num
  · rw [filter_def, hf0t, hl0, ← ENNReal.coe_div (by norm_num)]; norm_cast; norm_num
  · rw [filter_def, hf1f, hl1, ← ENNReal.coe_div (by norm_num)]; norm_cast; norm_num
  · rw [filter_def, hf1t, hl1, ← ENNReal.coe_div (by norm_num)]; norm_cast; norm_num

/-- Concrete numerical check on the symmetric two-state model (`init = (1/2, 1/2)`,
`trans false = (3/4, 1/4)`, `trans true = (1/4, 3/4)`, same emission probabilities) along
`y = (false, false, true)`: at `t = 1` the filter is `(5/6, 1/6)`, one-step state prediction is
`2/3`, the next-observation predictive probability of `false` is `7/12`, whereas predicting from
time `0` gives `5/8 ≠ 5/6`. -/
example :
    let y : ℕ → Bool := fun n ↦ decide (2 ≤ n)
    (∑' s, exampleModel.filter y 1 s * exampleModel.trans s false) = ((2 / 3 : ℝ≥0) : ℝ≥0∞) ∧
      (∫⁻ v in ({false} : Set Bool),
        ∑' s', (∑' s, exampleModel.filter y 1 s * exampleModel.trans s s') *
          exampleModel.dens s' v ∂exampleModel.ref) = ((7 / 12 : ℝ≥0) : ℝ≥0∞) ∧
      (∑' s, exampleModel.filter y 0 s * exampleModel.trans s false) =
        ((5 / 8 : ℝ≥0) : ℝ≥0∞) := by
  intro y
  obtain ⟨hfl0f, hfl0t, hfl1f, hfl1t⟩ := exampleModel_filter_values
  refine ⟨?_, ?_, ?_⟩
  · rw [tsum_bool, hfl1f, hfl1t]
    simp only [exampleModel, exampleModelKernel, HMM.ofPMF_trans, PMF.ofFintype_apply,
      Bool.false_eq_true, ↓reduceIte, ← ENNReal.coe_mul, ← ENNReal.coe_add]
    norm_cast; norm_num
  · rw [lintegral_singleton, tsum_bool]
    dsimp only [y]
    simp only [tsum_bool, hfl1f, hfl1t]
    simp only [exampleModel, exampleModelKernel, HMM.ofPMF_ref, HMM.ofPMF_trans,
      HMM.coe_ofPMF_dens, Measure.count_singleton, mul_one, PMF.ofFintype_apply,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, ← ENNReal.coe_mul, ← ENNReal.coe_add]
    norm_cast; norm_num
  · rw [tsum_bool, hfl0f, hfl0t]
    simp only [exampleModel, exampleModelKernel, HMM.ofPMF_trans, PMF.ofFintype_apply,
      Bool.false_eq_true, ↓reduceIte, ← ENNReal.coe_mul, ← ENNReal.coe_add]
    norm_cast; norm_num

end TauCeti.HMM
