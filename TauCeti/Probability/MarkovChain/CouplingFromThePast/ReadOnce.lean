/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.CouplingFromThePast.Composition
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Kernel.Invariance
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Kernel.Composition.Power
import TauCeti.Probability.ProductMeasure

/-!
# Read-once coupling from the past

Wilson's read-once coupling from the past produces independent exact samples from the stationary
law of a Markov chain while reading the driving noise sequence only once, in the forward direction.

Let `f : S → ξ → S` be a jointly measurable random mapping representation of a Markov kernel `κ`
driven by i.i.d. noise `U : ℕ → Ω → ξ` with common law `ρ`, and let `C : Set ξ` be measurable with
`ρ C > 0`. Writing `v₀ < v₁ < ⋯` for the successive visit times of `U` to `C`
(`TauCeti.Probability.visitTime`), the `j`-th read-once sample
(`TauCeti.Probability.readOnceSample`) composes forward the maps over `[v_j, v_{j + 1})` at `x₀`.

Because `ρ C > 0`, `U` visits `C` infinitely often a.s., and the read-once samples are i.i.d.
without assuming constancy on `C`, a kernel `κ`, or countability of `S`. When `f (·) v` is constant
for all `v ∈ C`, the common sample law is the renewal series of `N x = (ρ.restrict Cᶜ).map (f x)`,
which is `κ`-invariant and equals every invariant probability measure `π` of `κ`.

## Main definitions and statements

* `TauCeti.Probability.visitTime`, `TauCeti.Probability.readOnceSample`
* `TauCeti.Probability.ae_visitTime_strictMono`, `TauCeti.Probability.ae_mem_visitTime`
* `TauCeti.Probability.iIndepFun_readOnceSample`, `TauCeti.Probability.identDistrib_readOnceSample`
* `TauCeti.Probability.invariant_map_readOnceSample`, `TauCeti.Probability.hasLaw_readOnceSample`
* `TauCeti.Probability.readOnceSample_iIndepFun_hasLaw`: Wilson's read-once CFTP theorem.

## References

* D. B. Wilson, *How to couple from the past using a read-once source of randomness*, Random
  Structures Algorithms 16 (2000), 85–113, Section 3.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Function Set
open scoped ENNReal Topology

namespace TauCeti.Probability

variable {S ξ Ω : Type*}

/-! ### Visit times and read-once samples -/

/-- The successive times `v₀ < v₁ < ⋯` at which the noise sequence `u` lies in `C`; `sInf ∅ = 0`
is the junk value when there is no further visit. -/
def visitTime (C : Set ξ) (u : ℕ → ξ) : ℕ → ℕ
  | 0 => sInf {k | u k ∈ C}
  | j + 1 => sInf {k | visitTime C u j < k ∧ u k ∈ C}

/-- The `j`-th read-once sample: the forward composition of the random maps with noise
`u (v_j), …, u (v_{j + 1} - 1)`, evaluated at `x₀`, where `v_j = visitTime C u j`. -/
def readOnceSample (f : S → ξ → S) (C : Set ξ) (u : ℕ → ξ) (x₀ : S) (j : ℕ) : S :=
  forwardMap f (fun k => u (visitTime C u j + k)) (visitTime C u (j + 1) - visitTime C u j) x₀

/-! ### Deterministic properties -/

section Deterministic

variable {C : Set ξ} {u : ℕ → ξ}

/-- The zeroth visit time is the least index where `u` lies in `C`. -/
@[simp] theorem visitTime_zero : visitTime C u 0 = sInf {k | u k ∈ C} := (rfl)

/-- The `(j + 1)`-st visit time is the least index strictly after the `j`-th in `C`. -/
@[simp] theorem visitTime_succ (j : ℕ) :
    visitTime C u (j + 1) = sInf {k | visitTime C u j < k ∧ u k ∈ C} := (rfl)

/-- If `u` visits `C` at least once, then `u` lies in `C` at the zeroth visit time. -/
theorem visitTime_zero_mem (h : ∃ k, u k ∈ C) : u (visitTime C u 0) ∈ C :=
  let ⟨k, hk⟩ := h; Nat.sInf_mem (s := {k | u k ∈ C}) ⟨k, hk⟩

/-- The noise does not lie in `C` strictly before the zeroth visit time. -/
theorem notMem_of_lt_visitTime_zero {k : ℕ} (hk : k < visitTime C u 0) : u k ∉ C :=
  fun hmem => hk.not_ge (Nat.sInf_le hmem)

/-- If `u` visits `C` at time `n` and not before, then the zeroth visit time is `n`. -/
theorem visitTime_zero_eq_of_forall_notMem {n : ℕ} (hpre : ∀ k < n, u k ∉ C) (hn : u n ∈ C) :
    visitTime C u 0 = n :=
  le_antisymm (Nat.sInf_le hn) <| le_csInf ⟨n, hn⟩ fun k hk => not_lt.mp fun hlt => hpre k hlt hk

/-- If `u 0 ∈ C`, then the zeroth visit time is `0`. -/
theorem visitTime_zero_eq_zero_of_mem (h0 : u 0 ∈ C) : visitTime C u 0 = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le h0)

/-- If there is a visit to `C` strictly after `visitTime C u j`, then the next visit time is
strictly larger and lands in `C`. -/
theorem visitTime_succ_gt_and_mem {j : ℕ} (h : ∃ k, visitTime C u j < k ∧ u k ∈ C) :
    visitTime C u j < visitTime C u (j + 1) ∧ u (visitTime C u (j + 1)) ∈ C :=
  let ⟨k, hlt, hk⟩ := h; Nat.sInf_mem (s := {k | visitTime C u j < k ∧ u k ∈ C}) ⟨k, hlt, hk⟩

/-- The noise does not lie in `C` strictly between two consecutive visit times. -/
theorem notMem_of_visitTime_lt_lt_succ {j k : ℕ} (hlo : visitTime C u j < k)
    (hhi : k < visitTime C u (j + 1)) : u k ∉ C :=
  fun hmem => hhi.not_ge (Nat.sInf_le ⟨hlo, hmem⟩)

private theorem sInf_gt_eq_add {v : ℕ} {p : ℕ → Prop} (h : ∃ r, p (v + 1 + r)) :
    sInf {k | v < k ∧ p k} = v + 1 + sInf {r | p (v + 1 + r)} := by
  have hr := Nat.sInf_mem (s := {r | p (v + 1 + r)}) h
  have h1 := Nat.sInf_le (s := {k | v < k ∧ p k}) ⟨by omega, hr⟩
  have hk := Nat.sInf_mem (s := {k | v < k ∧ p k}) ⟨_, by omega, hr⟩
  have hlt := hk.left
  have h2 : sInf {r | p (v + 1 + r)} ≤ sInf {k | v < k ∧ p k} - (v + 1) :=
    Nat.sInf_le (show p (v + 1 + (_ - (v + 1))) by rw [Nat.add_sub_cancel' hlt]; exact hk.right)
  omega

/-- If `u` visits `C` infinitely often, then every visit time lands in `C`. -/
theorem visitTime_mem_of_frequently (hinf : ∀ n, ∃ k ≥ n, u k ∈ C) (j : ℕ) :
    u (visitTime C u j) ∈ C := match j with
  | 0 => let ⟨k, _, hk⟩ := hinf 0; visitTime_zero_mem ⟨k, hk⟩
  | j + 1 => let ⟨k, hge, hk⟩ := hinf (visitTime C u j + 1)
    (visitTime_succ_gt_and_mem (j := j) ⟨k, by omega, hk⟩).right

/-- If `u` visits `C` infinitely often, then the visit times are strictly increasing. -/
theorem visitTime_strictMono_of_frequently (hinf : ∀ n, ∃ k ≥ n, u k ∈ C) :
    StrictMono (visitTime C u) :=
  strictMono_nat_of_lt_succ fun j =>
    let ⟨k, hge, hk⟩ := hinf (visitTime C u j + 1)
    (visitTime_succ_gt_and_mem (j := j) ⟨k, by omega, hk⟩).left

/-- Shifting by the `m`-th visit time shifts subsequent visit times accordingly. -/
theorem visitTime_add_eq_add_visitTime_shift (hinf : ∀ n, ∃ k ≥ n, u k ∈ C) (m j : ℕ) :
    visitTime C u (m + j) =
      visitTime C u m + visitTime C (fun k => u (visitTime C u m + k)) j := by
  set v := visitTime C u m; set w : ℕ → ξ := fun k => u (v + k)
  have hw0 : w 0 ∈ C := by simpa [w, v] using visitTime_mem_of_frequently hinf m
  induction j with
  | zero => simp [visitTime_zero_eq_zero_of_mem hw0, v]
  | succ j ih =>
    rw [← add_assoc, visitTime_succ, ih, visitTime_succ]
    obtain ⟨k, hge, hk⟩ := hinf (v + visitTime C w j + 1)
    have hne : ∃ r, u (v + visitTime C w j + 1 + r) ∈ C :=
      ⟨k - (v + visitTime C w j + 1), by simpa [Nat.add_sub_cancel' hge] using hk⟩
    rw [sInf_gt_eq_add hne,
      sInf_gt_eq_add (p := fun r => w r ∈ C) (by simpa [w, add_assoc] using hne)]
    simp only [w, add_assoc]

/-- If `u 0 ∈ C` and `u` visits `C` again at a positive time, `visitTime C u 1` equals
`1 + visitTime C (fun k => u (k + 1)) 0`. -/
theorem visitTime_one_eq_one_add_shift (h0 : u 0 ∈ C) (h1 : ∃ k, u (k + 1) ∈ C) :
    visitTime C u 1 = 1 + visitTime C (fun k => u (k + 1)) 0 := by
  rw [visitTime_succ, visitTime_zero_eq_zero_of_mem h0,
    sInf_gt_eq_add (v := 0) (p := fun k => u k ∈ C) (by simpa [add_comm] using h1)]
  simp only [visitTime_zero, zero_add, add_comm 1]

/-- Shifting the noise to its `m`-th visit time shifts the read-once sample index by `m`. -/
theorem readOnceSample_add_eq_shift (f : S → ξ → S) (hinf : ∀ n, ∃ k ≥ n, u k ∈ C)
    (x₀ : S) (m j : ℕ) :
    readOnceSample f C u x₀ (m + j) =
      readOnceSample f C (fun k => u (visitTime C u m + k)) x₀ j := by
  simp only [readOnceSample, visitTime_add_eq_add_visitTime_shift hinf m j,
    show m + j + 1 = m + (j + 1) by omega, visitTime_add_eq_add_visitTime_shift hinf m (j + 1),
    Nat.add_sub_add_left, add_assoc]

/-- When every update map with noise in `C` is constant, a read-once sample on a nonempty block
starting in `C` does not depend on `x₀`. -/
theorem readOnceSample_eq_of_const {f : S → ξ → S} (hC : ∀ v ∈ C, ∀ x y, f x v = f y v)
    {j : ℕ} (hmem : u (visitTime C u j) ∈ C) (hlt : visitTime C u j < visitTime C u (j + 1))
    (x₀ y₀ : S) : readOnceSample f C u x₀ j = readOnceSample f C u y₀ j := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hlt
  simp only [readOnceSample, show visitTime C u (j + 1) - visitTime C u j = k + 1 by omega,
    forwardMap_succ', add_zero, hC _ hmem x₀ y₀]

private theorem setOf_forall_lt_notMem (C : Set ξ) (m : ℕ) :
    {u : ℕ → ξ | ∀ i < m, u i ∉ C} = ((Finset.range m : Finset ℕ) : Set ℕ).pi fun _ => Cᶜ := by
  ext u; simp [Set.mem_pi]

end Deterministic

/-! ### Measurability -/

section Measurable

variable [MeasurableSpace S] [MeasurableSpace ξ]

private theorem measurable_sInf_nat {α : Type*} [MeasurableSpace α] {P : α → ℕ → Prop}
    (hP : ∀ k, MeasurableSet {a | P a k}) : Measurable fun a => sInf {k | P a k} := by
  refine measurable_to_countable' fun n => ?_
  cases n with
  | zero =>
    rw [show (fun a => sInf {k | P a k}) ⁻¹' {0} = {a | P a 0} ∪ ⋂ k, {a | P a k}ᶜ by
      ext a; simp [Nat.sInf_eq_zero, eq_empty_iff_forall_notMem]]
    exact (hP 0).union (MeasurableSet.iInter fun k => (hP k).compl)
  | succ n =>
    rw [show (fun a => sInf {k | P a k}) ⁻¹' {n + 1} =
        (⋂ k : Fin (n + 1), {a | P a k.val}ᶜ) ∩ {a | P a (n + 1)} by
      ext a; simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iInter, mem_compl_iff,
        mem_ofPred_eq]
      refine ⟨fun h => ⟨fun k hpk => (show k.val < sInf {k | P a k} from h.symm ▸ k.isLt).not_ge
          (Nat.sInf_le hpk),
        h ▸ Nat.sInf_mem (s := {k | P a k})
          (ne_empty_iff_nonempty.mp fun he => by rw [he, Nat.sInf_empty] at h; omega)⟩,
        fun ⟨hpre, hn⟩ => le_antisymm (Nat.sInf_le hn) <|
          le_csInf ⟨n + 1, hn⟩ fun k hk => not_lt.mp fun hlt => hpre ⟨k, hlt⟩ hk⟩]
    exact (MeasurableSet.iInter fun k : Fin (n + 1) => (hP k.val).compl).inter (hP (n + 1))

private theorem measurableSet_forall_lt_notMem {C : Set ξ} (hCm : MeasurableSet C) (m : ℕ) :
    MeasurableSet {u : ℕ → ξ | ∀ i < m, u i ∉ C} :=
  setOf_forall_lt_notMem C m ▸ MeasurableSet.pi (Finset.countable_toSet _) fun _ _ => hCm.compl

/-- The `j`-th visit time to a measurable set `C` depends measurably on the noise sequence. -/
@[fun_prop]
theorem measurable_visitTime {C : Set ξ} (hCm : MeasurableSet C) (j : ℕ) :
    Measurable fun u : ℕ → ξ => visitTime C u j := match j with
  | 0 => measurable_sInf_nat fun k => (measurable_pi_apply k) hCm
  | j + 1 => measurable_sInf_nat fun k =>
      ((measurable_visitTime hCm j) measurableSet_Iio).inter ((measurable_pi_apply k) hCm)

private theorem measurable_shift_visitTime {C : Set ξ} (hCm : MeasurableSet C) (j : ℕ) :
    Measurable fun u : ℕ → ξ => fun k => u (visitTime C u j + k) :=
  measurable_pi_iff.mpr fun k A hA => by
    rw [show (fun u : ℕ → ξ => u (visitTime C u j + k)) ⁻¹' A =
        ⋃ n : ℕ, ((fun u => visitTime C u j) ⁻¹' {n}) ∩ ((fun u => u (n + k)) ⁻¹' A) by ext u; simp]
    exact MeasurableSet.iUnion fun n =>
      ((measurable_visitTime hCm j) (.singleton n)).inter ((measurable_pi_apply (n + k)) hA)

/-- The forward composition of `t` maps is jointly measurable in the state and noise sequence. -/
@[fun_prop]
theorem measurable_forwardMap_uncurry {f : S → ξ → S} (hf : Measurable (uncurry f)) (t : ℕ) :
    Measurable fun p : S × (ℕ → ξ) => forwardMap f p.snd t p.fst := by
  induction t with
  | zero => simp only [forwardMap_zero, id_eq]; exact measurable_fst
  | succ t ih =>
    simp only [forwardMap_succ]
    exact hf.comp (ih.prodMk ((measurable_pi_apply t).comp measurable_snd))

/-- For a jointly measurable update `f` and measurable `C`, the `j`-th read-once sample depends
measurably on the noise sequence. -/
@[fun_prop]
theorem measurable_readOnceSample {f : S → ξ → S} (hf : Measurable (uncurry f))
    {C : Set ξ} (hCm : MeasurableSet C) (x₀ : S) (j : ℕ) :
    Measurable fun u : ℕ → ξ => readOnceSample f C u x₀ j := fun A hA => by
  rw [show (fun u => readOnceSample f C u x₀ j) ⁻¹' A =
      ⋃ p : ℕ × ℕ, ({u | visitTime C u j = p.fst ∧ visitTime C u (j + 1) = p.snd} ∩
        {u | forwardMap f (fun k => u (p.fst + k)) (p.snd - p.fst) x₀ ∈ A}) by
    ext u; simp only [mem_preimage, readOnceSample, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun hu => ⟨(_, _), ⟨rfl, rfl⟩, hu⟩, fun ⟨_, ⟨h1, h2⟩, hu⟩ => by rwa [h1, h2]⟩]
  exact MeasurableSet.iUnion fun p =>
    (((measurable_visitTime hCm j) (.singleton p.fst)).inter
      ((measurable_visitTime hCm (j + 1)) (.singleton p.snd))).inter <|
    ((measurable_forwardMap_uncurry hf (p.snd - p.fst)).comp
      (measurable_const.prodMk (measurable_pi_iff.mpr fun k => measurable_pi_apply (p.fst + k)))) hA

end Measurable

/-! ### Almost sure finiteness of visit times -/

section VisitFiniteness

variable [MeasurableSpace ξ] [MeasurableSpace Ω] {ρ : Measure ξ}

private theorem measure_compl_lt_one [IsProbabilityMeasure ρ] {C : Set ξ}
    (hCm : MeasurableSet C) (hCpos : 0 < ρ C) : ρ Cᶜ < 1 := by
  have hsum : ρ Cᶜ + ρ C = 1 := by rw [add_comm, measure_add_measure_compl hCm, measure_univ]
  exact hsum ▸ ENNReal.lt_add_right (measure_ne_top ρ Cᶜ) hCpos.ne'

/-- Under `Measure.infinitePi (fun _ => ρ)`, a measurable set `C` with `ρ C > 0` is visited
infinitely often almost surely. -/
theorem ae_frequently_mem_infinitePi [IsProbabilityMeasure ρ] {C : Set ξ}
    (hCm : MeasurableSet C) (hCpos : 0 < ρ C) :
    ∀ᵐ u ∂Measure.infinitePi (fun _ : ℕ => ρ), ∀ n, ∃ k ≥ n, u k ∈ C := by
  rw [ae_all_iff]; intro n; rw [ae_iff]
  refine le_antisymm (ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (measure_compl_lt_one hCm hCpos)) <| Eventually.of_forall fun m => ?_) bot_le
  calc Measure.infinitePi (fun _ : ℕ => ρ) {u | ¬∃ k ≥ n, u k ∈ C}
      ≤ Measure.infinitePi (fun _ : ℕ => ρ)
          (((Finset.Ico n (n + m) : Finset ℕ) : Set ℕ).pi fun _ => Cᶜ) :=
        measure_mono fun u hu k hk h => hu ⟨k, (Finset.mem_Ico.mp hk).left, h⟩
    _ = (ρ Cᶜ) ^ m := by
        rw [TauCeti.infinitePi_pi', Finset.prod_const, Nat.card_Ico, Nat.add_sub_cancel_left]

private theorem isProb_law {U : ℕ → Ω → ξ} {P : Measure Ω}
    (hindep : iIndepFun U P) (hlaw : ∀ i, HasLaw (U i) ρ P) : IsProbabilityMeasure ρ :=
  have := hindep.isProbabilityMeasure; (hlaw 0).isProbabilityMeasure_iff.mp inferInstance

/-- An i.i.d. sequence visits a measurable set of positive probability infinitely often a.s. -/
theorem ae_frequently_mem_of_iIndepFun {U : ℕ → Ω → ξ} {P : Measure Ω} (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) ρ P) {C : Set ξ} (hCm : MeasurableSet C) (hCpos : 0 < ρ C) :
    ∀ᵐ ω ∂P, ∀ n, ∃ k ≥ n, U k ω ∈ C := by
  have := hindep.isProbabilityMeasure; have := isProb_law hindep hlaw
  have hU := aemeasurable_pi_iff.mpr fun i => (hlaw i).aemeasurable
  exact ae_of_ae_map hU <| (hindep.hasLaw_infinitePi hlaw hU).map_eq ▸
    ae_frequently_mem_infinitePi hCm hCpos

/-- Under i.i.d. noise with `ρ C > 0`, the visit times to `C` are a.s. strictly increasing. -/
theorem ae_visitTime_strictMono {U : ℕ → Ω → ξ} {P : Measure Ω} (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) ρ P) {C : Set ξ} (hCm : MeasurableSet C) (hCpos : 0 < ρ C) :
    ∀ᵐ ω ∂P, StrictMono (visitTime C (fun i => U i ω)) :=
  (ae_frequently_mem_of_iIndepFun hindep hlaw hCm hCpos).mono fun _ =>
    visitTime_strictMono_of_frequently

/-- Under i.i.d. noise with `ρ C > 0`, the noise almost surely lies in `C` at every visit time. -/
theorem ae_mem_visitTime {U : ℕ → Ω → ξ} {P : Measure Ω} (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) ρ P) {C : Set ξ} (hCm : MeasurableSet C) (hCpos : 0 < ρ C) :
    ∀ᵐ ω ∂P, ∀ j, U (visitTime C (fun i => U i ω) j) ω ∈ C :=
  (ae_frequently_mem_of_iIndepFun hindep hlaw hCm hCpos).mono fun _ => visitTime_mem_of_frequently

end VisitFiniteness

/-! ### Renewal decomposition and block independence -/

private def renewalSlice (f : S → ξ → S) (C : Set ξ) (x₀ : S) (A : Set S) (B : Set (ℕ → ξ))
    (m : ℕ) : Set (ξ × (ℕ → ξ)) :=
  {p | (∀ i < m, p.snd i ∉ C) ∧ p.snd m ∈ C ∧
    forwardMap f p.snd m (f x₀ p.fst) ∈ A ∧ (fun k => p.snd (m + k)) ∈ B}

section Renewal

variable [MeasurableSpace ξ] {ρ : Measure ξ} {C : Set ξ}

/-- The law of an i.i.d. noise sequence conditioned on its zeroth coordinate lying in `C`. -/
private def firstVisitMeasure (ρ : Measure ξ) (C : Set ξ) : Measure (ℕ → ξ) :=
  (ρ C)⁻¹ • (Measure.infinitePi (fun _ : ℕ => ρ)).restrict {z | z 0 ∈ C}

private theorem infinitePi_inter_eval_zero_mem [IsProbabilityMeasure ρ]
    (hCpos : 0 < ρ C) {B : Set (ℕ → ξ)} (hB : MeasurableSet B) :
    Measure.infinitePi (fun _ : ℕ => ρ) ({z | z 0 ∈ C} ∩ B) = ρ C * firstVisitMeasure ρ C B := by
  rw [firstVisitMeasure, smul_apply, smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel hCpos.ne'
    (measure_ne_top ρ C), one_mul, Measure.restrict_apply hB, inter_comm]

private theorem isProbabilityMeasure_firstVisitMeasure [IsProbabilityMeasure ρ]
    (hCm : MeasurableSet C) (hCpos : 0 < ρ C) : IsProbabilityMeasure (firstVisitMeasure ρ C) :=
  ⟨by rw [firstVisitMeasure, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      show {z : ℕ → ξ | z 0 ∈ C} = (fun z => z 0) ⁻¹' C from rfl,
      ← Measure.map_apply (measurable_pi_apply 0) hCm, Measure.infinitePi_map_eval,
      ENNReal.inv_mul_cancel hCpos.ne' (measure_ne_top ρ C)]⟩

private theorem map_zero_succ_firstVisitMeasure [IsProbabilityMeasure ρ]
    (hCm : MeasurableSet C) (hCpos : 0 < ρ C) :
    (firstVisitMeasure ρ C).map (fun z => (z 0, fun k => z (k + 1))) =
      ((ρ C)⁻¹ • ρ.restrict C).prod (Measure.infinitePi (fun _ : ℕ => ρ)) := by
  have := isProbabilityMeasure_firstVisitMeasure hCm hCpos
  have : IsProbabilityMeasure ((ρ C)⁻¹ • ρ.restrict C) :=
    ⟨by simp [ENNReal.inv_mul_cancel hCpos.ne' (measure_ne_top ρ C)]⟩
  refine Measure.ext_prod fun {A B} hA hB => ?_
  rw [Measure.map_apply (by fun_prop) (hA.prod hB), Measure.prod_prod, firstVisitMeasure,
    smul_apply, smul_eq_mul, Measure.restrict_apply ((by fun_prop : Measurable fun z : ℕ → ξ =>
      (z 0, fun k => z (k + 1))) (hA.prod hB)), smul_apply, smul_eq_mul,
    Measure.restrict_apply hA, mul_assoc,
    show (fun z : ℕ → ξ => (z 0, fun k => z (k + 1))) ⁻¹' (A ×ˢ B) ∩ {z | z 0 ∈ C} =
      (fun z => (z 0, fun k => z (k + 1))) ⁻¹' ((A ∩ C) ×ˢ B) by ext z; simp [and_assoc, and_comm],
    ← Measure.map_apply (by fun_prop) ((hA.inter hCm).prod hB),
    TauCeti.MeasureTheory.Measure.infinitePi_map_zero_succ, Measure.prod_prod]

private theorem ae_zero_mem_and_frequently_firstVisitMeasure [IsProbabilityMeasure ρ]
    (hCm : MeasurableSet C) (hCpos : 0 < ρ C) :
    ∀ᵐ z ∂firstVisitMeasure ρ C, z 0 ∈ C ∧ ∀ n, ∃ k ≥ n, z k ∈ C := by
  have h0 : ∀ᵐ z ∂(Measure.infinitePi (fun _ : ℕ => ρ)).restrict {z | z 0 ∈ C},
      z 0 ∈ C ∧ ∀ n, ∃ k ≥ n, z k ∈ C :=
    (ae_restrict_mem ((measurable_pi_apply 0) hCm)).and
      (ae_restrict_of_ae (ae_frequently_mem_infinitePi hCm hCpos))
  rw [firstVisitMeasure, ae_iff, smul_apply, smul_eq_mul, ae_iff.mp h0, mul_zero]

private theorem infinitePi_forall_lt_notMem [IsProbabilityMeasure ρ] (C : Set ξ) (m : ℕ) :
    Measure.infinitePi (fun _ : ℕ => ρ) {u | ∀ i < m, u i ∉ C} = (ρ Cᶜ) ^ m := by
  rw [setOf_forall_lt_notMem, TauCeti.infinitePi_pi', Finset.prod_const, Finset.card_range]

private theorem map_shift_visitTime_zero [IsProbabilityMeasure ρ]
    (hCm : MeasurableSet C) (hCpos : 0 < ρ C) :
    (Measure.infinitePi (fun _ : ℕ => ρ)).map (fun u k => u (visitTime C u 0 + k)) =
      firstVisitMeasure ρ C := by
  set μ := Measure.infinitePi (fun _ : ℕ => ρ)
  ext B hB; rw [Measure.map_apply (measurable_shift_visitTime hCm 0) hB]
  let D (n : ℕ) : Set (ℕ → ξ) :=
    {u | ∀ i < n, u i ∉ C} ∩ (fun u k => u (n + k)) ⁻¹' ({z | z 0 ∈ C} ∩ B)
  have hdisj : Pairwise (Disjoint on D) := fun m n hmn => (lt_or_gt_of_ne hmn).elim
    (fun h => disjoint_left.mpr fun _ hm hn => hn.left m h (by simpa using hm.right.left))
    (fun h => disjoint_left.mpr fun _ hm hn => hm.left n h (by simpa using hn.right.left))
  have hae : ((fun u k => u (visitTime C u 0 + k)) ⁻¹' B : Set (ℕ → ξ)) =ᵐ[μ] ⋃ n, D n := by
    filter_upwards [ae_frequently_mem_infinitePi hCm hCpos] with u hu
    obtain ⟨k0, -, hk0⟩ := hu 0
    simp only [mem_preimage, mem_iUnion, D, mem_inter_iff, mem_ofPred_eq, add_zero]
    exact ⟨fun hB => ⟨_, fun _ => notMem_of_lt_visitTime_zero, visitTime_zero_mem ⟨k0, hk0⟩, hB⟩,
      fun ⟨_, hpre, hn, hBn⟩ => by rwa [visitTime_zero_eq_of_forall_notMem hpre hn]⟩
  rw [measure_congr hae, measure_iUnion hdisj fun n => (measurableSet_forall_lt_notMem hCm n).inter
    ((measurable_pi_iff.mpr fun k => measurable_pi_apply (n + k))
      (((measurable_pi_apply 0) hCm).inter hB))]
  simp_rw [show ∀ n, μ (D n) = (ρ Cᶜ) ^ n * (ρ C * firstVisitMeasure ρ C B) from fun n => by
      rw [TauCeti.infinitePi_inter_preimage_shift_eq_mul
        (fun _ _ huv => forall_congr' fun i => imp_congr_right fun hi => by rw [huv i hi]),
        infinitePi_inter_eval_zero_mem hCpos hB, infinitePi_forall_lt_notMem],
    ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
  rw [show 1 - ρ Cᶜ = ρ C by rw [← measure_univ (μ := ρ), ← measure_add_measure_compl hCm,
      ENNReal.add_sub_cancel_right (measure_ne_top ρ Cᶜ)],
    ← mul_assoc, ENNReal.inv_mul_cancel hCpos.ne' (measure_ne_top ρ C), one_mul]

variable {f : S → ξ → S} {x₀ : S} {A : Set S} {B : Set (ℕ → ξ)}

private theorem ae_eq_iUnion_renewalSlice [IsProbabilityMeasure ρ] (hCm : MeasurableSet C)
    (hCpos : 0 < ρ C) :
    ({z | readOnceSample f C z x₀ 0 ∈ A} ∩
        (fun z k => z (visitTime C z 1 + k)) ⁻¹' B : Set (ℕ → ξ)) =ᵐ[firstVisitMeasure ρ C]
      (fun z => (z 0, fun k => z (k + 1))) ⁻¹' (⋃ m, renewalSlice f C x₀ A B m) := by
  filter_upwards [ae_zero_mem_and_frequently_firstVisitMeasure hCm hCpos] with z ⟨hz0, hzf⟩
  obtain ⟨k1, hk1ge, hk1⟩ := hzf 1
  have h1 : ∃ k, z (k + 1) ∈ C := ⟨k1 - 1, by simpa [Nat.sub_add_cancel hk1ge] using hk1⟩
  have hv0 := visitTime_zero_eq_zero_of_mem hz0; have hv1 := visitTime_one_eq_one_add_shift hz0 h1
  simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_iUnion, renewalSlice]
  refine ⟨fun ⟨hAz, hBz⟩ => ⟨visitTime C (fun k => z (k + 1)) 0,
    fun _ => notMem_of_lt_visitTime_zero (u := fun k => z (k + 1)), visitTime_zero_mem h1,
    by simpa only [readOnceSample, hv0, hv1, zero_add, Nat.sub_zero, add_comm 1,
        forwardMap_succ'] using hAz,
    by simpa only [hv1, add_comm 1, add_assoc] using hBz⟩, fun ⟨m, hpre, hm, hAm, hBm⟩ => ?_⟩
  have hm_eq := visitTime_zero_eq_of_forall_notMem hpre hm
  exact ⟨by simpa only [readOnceSample, hv0, hv1, hm_eq, zero_add, Nat.sub_zero, add_comm 1,
      forwardMap_succ'] using hAm,
    by simpa only [hv1, hm_eq, add_comm 1, add_assoc] using hBm⟩

variable [MeasurableSpace S]

private theorem prod_renewalSlice_eq (hf : Measurable (uncurry f)) [IsProbabilityMeasure ρ]
    (hCm : MeasurableSet C) (hCpos : 0 < ρ C) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (m : ℕ) :
    MeasurableSet (renewalSlice f C x₀ A B m) ∧
      (((ρ C)⁻¹ • ρ.restrict C).prod (Measure.infinitePi (fun _ : ℕ => ρ)))
          (renewalSlice f C x₀ A B m) =
        (∫⁻ v in C, Measure.infinitePi (fun _ : ℕ => ρ)
          {w | (∀ i < m, w i ∉ C) ∧ forwardMap f w m (f x₀ v) ∈ A} ∂ρ) *
          firstVisitMeasure ρ C B := by
  have := isProbabilityMeasure_firstVisitMeasure hCm hCpos
  set μ := Measure.infinitePi (fun _ : ℕ => ρ)
  have hE : MeasurableSet (renewalSlice f C x₀ A B m) :=
    (measurable_snd (measurableSet_forall_lt_notMem hCm m)).inter <|
      (((measurable_pi_apply m).comp measurable_snd) hCm).inter <|
        (((measurable_forwardMap_uncurry hf m).comp
          ((hf.comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)) hA).inter <|
          ((measurable_pi_iff.mpr fun k => measurable_pi_apply (m + k)).comp measurable_snd) hB
  refine ⟨hE, ?_⟩
  rw [Measure.prod_apply hE]
  simp_rw [show ∀ v : ξ, μ (Prod.mk v ⁻¹' renewalSlice f C x₀ A B m) =
      μ {w | (∀ i < m, w i ∉ C) ∧ forwardMap f w m (f x₀ v) ∈ A} *
        (ρ C * firstVisitMeasure ρ C B) from fun v => by
    rw [show Prod.mk v ⁻¹' renewalSlice f C x₀ A B m =
          {w | (∀ i < m, w i ∉ C) ∧ forwardMap f w m (f x₀ v) ∈ A} ∩
            (fun w k => w (m + k)) ⁻¹' ({z | z 0 ∈ C} ∩ B) by
        ext w; simp only [mem_preimage, renewalSlice, mem_ofPred_eq, mem_inter_iff, add_zero]
        tauto,
      TauCeti.infinitePi_inter_preimage_shift_eq_mul (fun _ _ huw => by
        simp only [mem_ofPred_eq]; rw [forwardMap_congr huw]
        exact and_congr_left fun _ => forall_congr' fun i =>
          imp_congr_right fun hi => by rw [huw i hi]),
      infinitePi_inter_eval_zero_mem hCpos hB]]
  rw [lintegral_mul_const' _ _ (ENNReal.mul_ne_top (measure_ne_top ρ C) (measure_ne_top _ _)),
    lintegral_smul_measure, smul_eq_mul, mul_comm (ρ C)⁻¹, mul_assoc, ← mul_assoc (ρ C)⁻¹,
    ENNReal.inv_mul_cancel hCpos.ne' (measure_ne_top ρ C), one_mul]

private theorem measure_readOnceSample_zero_inter_shift_one (hf : Measurable (uncurry f))
    [IsProbabilityMeasure ρ] (hCm : MeasurableSet C) (hCpos : 0 < ρ C) (hA : MeasurableSet A)
    (hB : MeasurableSet B) :
    firstVisitMeasure ρ C
      ({z | readOnceSample f C z x₀ 0 ∈ A} ∩ (fun z k => z (visitTime C z 1 + k)) ⁻¹' B) =
      (∑' m : ℕ, ∫⁻ v in C, Measure.infinitePi (fun _ : ℕ => ρ)
        {w | (∀ i < m, w i ∉ C) ∧ forwardMap f w m (f x₀ v) ∈ A} ∂ρ) *
        firstVisitMeasure ρ C B := by
  have hslice (m : ℕ) := prod_renewalSlice_eq (x₀ := x₀) hf hCm hCpos hA hB m
  have hdisj : Pairwise (Disjoint on renewalSlice f C x₀ A B) := fun m n hmn =>
    (lt_or_gt_of_ne hmn).elim
      (fun h => disjoint_left.mpr fun _ hm hn => hn.left m h hm.right.left)
      (fun h => disjoint_left.mpr fun _ hm hn => hm.left n h hn.right.left)
  rw [measure_congr (ae_eq_iUnion_renewalSlice hCm hCpos),
    ← Measure.map_apply (by fun_prop) (MeasurableSet.iUnion fun m => (hslice m).left),
    map_zero_succ_firstVisitMeasure hCm hCpos, measure_iUnion hdisj fun m => (hslice m).left]
  simp_rw [fun m => (hslice m).right, ENNReal.tsum_mul_right]

private def readOnceLaw (f : S → ξ → S) (ρ : Measure ξ) (C : Set ξ) (x₀ : S) : Measure S :=
  (firstVisitMeasure ρ C).map fun z => readOnceSample f C z x₀ 0

private theorem readOnceLaw_apply (hf : Measurable (uncurry f)) [IsProbabilityMeasure ρ]
    (hCm : MeasurableSet C) (hCpos : 0 < ρ C) (x₀ : S) {A : Set S} (hA : MeasurableSet A) :
    readOnceLaw f ρ C x₀ A =
      ∑' m : ℕ, ∫⁻ v in C, Measure.infinitePi (fun _ : ℕ => ρ)
        {w | (∀ i < m, w i ∉ C) ∧ forwardMap f w m (f x₀ v) ∈ A} ∂ρ := by
  have := isProbabilityMeasure_firstVisitMeasure hCm hCpos
  rw [readOnceLaw, Measure.map_apply (measurable_readOnceSample hf hCm x₀ 0) hA]
  change firstVisitMeasure ρ C {z | readOnceSample f C z x₀ 0 ∈ A} = _
  simpa using measure_readOnceSample_zero_inter_shift_one (x₀ := x₀) hf hCm hCpos hA .univ

private theorem eq_infinitePi_of_map_zero_succ {Q : Measure (ℕ → S)} [IsProbabilityMeasure Q]
    {ν : Measure S} [IsProbabilityMeasure ν]
    (hsplit : Q.map (fun y => (y 0, fun j => y (j + 1))) = ν.prod Q) :
    Q = Measure.infinitePi (fun _ : ℕ => ν) := by
  let I (k : ℕ) : Set ℕ := Finset.range k
  have hrange : ∀ (N : ℕ) (t : ℕ → Set S), (∀ i < N, MeasurableSet (t i)) →
      Q ((I N).pi t) = ∏ i ∈ Finset.range N, ν (t i) := by
    intro N; induction N with
    | zero => intro _ _; simp [I]
    | succ N ih =>
      intro t ht
      rw [show (I (N + 1)).pi t = (fun y : ℕ → S => (y 0, fun j => y (j + 1))) ⁻¹'
            (t 0 ×ˢ ((I N).pi fun j => t (j + 1))) by
          ext y; simp only [I, Set.mem_pi, Finset.mem_coe, Finset.mem_range, mem_preimage, mem_prod]
          exact ⟨fun h => ⟨h 0 (Nat.zero_lt_succ N), fun j hj => h _ (Nat.succ_lt_succ hj)⟩,
            fun ⟨h0, hs⟩ => by rintro (_ | j) hi; exacts [h0, hs j (Nat.lt_of_succ_lt_succ hi)]⟩,
        ← Measure.map_apply (by fun_prop) ((ht 0 (Nat.zero_lt_succ N)).prod <|
          MeasurableSet.pi (Finset.countable_toSet _) fun j hj =>
            ht _ (Nat.succ_lt_succ (Finset.mem_range.mp hj))),
        hsplit, Measure.prod_prod, ih _ fun j hj => ht _ (Nat.succ_lt_succ hj),
        Finset.prod_range_succ', mul_comm]
  refine Measure.eq_infinitePi (fun _ : ℕ => ν) fun s t ht => ?_
  let N := s.sup id + 1; let t' : ℕ → Set S := fun i => if i ∈ s then t i else univ
  have hsub : ∀ i ∈ s, i < N := fun i hi => Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  rw [show (s : Set ℕ).pi t = (I N).pi t' by
      ext y; simp only [I, Set.mem_pi, Finset.mem_coe, Finset.mem_range, t']
      exact ⟨fun hy i _ => by by_cases hi : i ∈ s <;> simp [hi, hy],
        fun hy i hi => by simpa [hi] using hy i (hsub i hi)⟩,
    hrange N t' fun i _ => by by_cases hi : i ∈ s <;> simp [t', hi, ht],
    ← Finset.prod_subset (fun i hi => Finset.mem_range.mpr (hsub i hi))
      fun i _ hi => by simp [t', hi]]
  exact Finset.prod_congr rfl fun i hi => by simp [t', hi]

private theorem isProbabilityMeasure_readOnceLaw (hf : Measurable (uncurry f))
    [IsProbabilityMeasure ρ] (hCm : MeasurableSet C) (hCpos : 0 < ρ C) (x₀ : S) :
    IsProbabilityMeasure (readOnceLaw f ρ C x₀) :=
  have := isProbabilityMeasure_firstVisitMeasure hCm hCpos
  (Measure.isProbabilityMeasure_map_iff
    (measurable_readOnceSample hf hCm x₀ 0).aemeasurable).2 inferInstance

private theorem map_readOnceSample_firstVisitMeasure (hf : Measurable (uncurry f))
    [IsProbabilityMeasure ρ] (hCm : MeasurableSet C) (hCpos : 0 < ρ C) (x₀ : S) :
    (firstVisitMeasure ρ C).map (fun z j => readOnceSample f C z x₀ j) =
      Measure.infinitePi fun _ : ℕ => readOnceLaw f ρ C x₀ := by
  have := isProbabilityMeasure_firstVisitMeasure hCm hCpos
  have := isProbabilityMeasure_readOnceLaw hf hCm hCpos x₀
  let μC := firstVisitMeasure ρ C
  let Ψ : (ℕ → ξ) → (ℕ → S) := fun z j => readOnceSample f C z x₀ j
  let Φ : (ℕ → ξ) → S × (ℕ → ξ) := fun z =>
    (readOnceSample f C z x₀ 0, fun k => z (visitTime C z 1 + k))
  have hΨ : Measurable Ψ := measurable_pi_iff.mpr fun j => measurable_readOnceSample hf hCm x₀ j
  have hΦ : Measurable Φ :=
    (measurable_readOnceSample hf hCm x₀ 0).prodMk (measurable_shift_visitTime hCm 1)
  have : IsProbabilityMeasure (μC.map Ψ) :=
    (Measure.isProbabilityMeasure_map_iff hΨ.aemeasurable).2 inferInstance
  have hΦ_law : μC.map Φ = (readOnceLaw f ρ C x₀).prod μC :=
    Measure.ext_prod fun {A B} hA hB => by
      rw [Measure.map_apply hΦ (hA.prod hB), Measure.prod_prod,
        readOnceLaw_apply hf hCm hCpos x₀ hA]
      exact measure_readOnceSample_zero_inter_shift_one hf hCm hCpos hA hB
  have hae : ((fun y : ℕ → S => (y 0, fun j => y (j + 1))) ∘ Ψ) =ᵐ[μC] Prod.map id Ψ ∘ Φ := by
    filter_upwards [ae_zero_mem_and_frequently_firstVisitMeasure hCm hCpos] with z ⟨_, hzf⟩
    exact Prod.ext rfl (funext fun j => by
      simpa [Ψ, Φ, add_comm 1] using readOnceSample_add_eq_shift f hzf x₀ 1 j)
  exact eq_infinitePi_of_map_zero_succ <| by
    rw [Measure.map_map (by fun_prop) hΨ, Measure.map_congr hae,
      ← Measure.map_map (measurable_id.prodMap hΨ) hΦ, hΦ_law,
      ← Measure.map_prod_map _ _ measurable_id hΨ, Measure.map_id]

section WithOmega

variable [MeasurableSpace Ω] {U : ℕ → Ω → ξ} {P : Measure Ω}

private theorem map_readOnceSample_eq_infinitePi (hf : Measurable (uncurry f))
    (hindep : iIndepFun U P) (hlaw : ∀ i, HasLaw (U i) ρ P) (hCm : MeasurableSet C)
    (hCpos : 0 < ρ C) (x₀ : S) :
    P.map (fun ω j => readOnceSample f C (fun i => U i ω) x₀ j) =
      Measure.infinitePi fun _ : ℕ => readOnceLaw f ρ C x₀ := by
  have := hindep.isProbabilityMeasure; have := isProb_law hindep hlaw
  have hU := aemeasurable_pi_iff.mpr fun i => (hlaw i).aemeasurable
  let Ψ : (ℕ → ξ) → (ℕ → S) := fun u j => readOnceSample f C u x₀ j
  have hΨ : Measurable Ψ := measurable_pi_iff.mpr fun j => measurable_readOnceSample hf hCm x₀ j
  have hae : Ψ =ᵐ[Measure.infinitePi (fun _ : ℕ => ρ)] Ψ ∘ fun u k => u (visitTime C u 0 + k) :=
    (ae_frequently_mem_infinitePi hCm hCpos).mono fun _ hu =>
      funext fun j => by simpa [Ψ] using readOnceSample_add_eq_shift f hu x₀ 0 j
  rw [show (fun ω j => readOnceSample f C (fun i => U i ω) x₀ j) = Ψ ∘ fun ω i => U i ω from rfl,
    ← hΨ.aemeasurable.map_map_of_aemeasurable hU, (hindep.hasLaw_infinitePi hlaw hU).map_eq,
    Measure.map_congr hae, ← Measure.map_map hΨ (measurable_shift_visitTime hCm 0),
    map_shift_visitTime_zero hCm hCpos, map_readOnceSample_firstVisitMeasure hf hCm hCpos x₀]

private theorem map_readOnceSample_apply (hf : Measurable (uncurry f)) (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) ρ P) (hCm : MeasurableSet C) (hCpos : 0 < ρ C) (x₀ : S) (j : ℕ) :
    P.map (fun ω => readOnceSample f C (fun i => U i ω) x₀ j) = readOnceLaw f ρ C x₀ := by
  have := hindep.isProbabilityMeasure; have := isProb_law hindep hlaw
  have := isProbabilityMeasure_readOnceLaw hf hCm hCpos x₀
  have hseq : AEMeasurable (fun ω i => readOnceSample f C (fun k => U k ω) x₀ i) P :=
    (measurable_pi_iff.mpr fun i => measurable_readOnceSample hf hCm x₀ i).comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun i => (hlaw i).aemeasurable)
  rw [← Measure.infinitePi_map_eval (μ := fun _ : ℕ => readOnceLaw f ρ C x₀) j,
    ← map_readOnceSample_eq_infinitePi hf hindep hlaw hCm hCpos x₀,
    (measurable_pi_apply j).aemeasurable.map_map_of_aemeasurable hseq]; rfl

/-- **Block independence of read-once samples.** For any jointly measurable update `f` driven by
i.i.d. noise and any measurable set `C` of positive probability, the read-once samples are
mutually independent. Constancy on `C` is not required for independence. -/
theorem iIndepFun_readOnceSample (hf : Measurable (uncurry f)) (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) ρ P) (hCm : MeasurableSet C) (hCpos : 0 < ρ C) (x₀ : S) :
    iIndepFun (fun j ω => readOnceSample f C (fun i => U i ω) x₀ j) P := by
  have := hindep.isProbabilityMeasure; have := isProb_law hindep hlaw
  have := isProbabilityMeasure_readOnceLaw hf hCm hCpos x₀
  refine (iIndepFun_eval_infinitePi (fun _ : ℕ => readOnceLaw f ρ C x₀)).of_identDistrib
    ⟨measurable_id.aemeasurable,
      (measurable_pi_iff.mpr fun j => measurable_readOnceSample hf hCm x₀ j).comp_aemeasurable
        (aemeasurable_pi_iff.mpr fun i => (hlaw i).aemeasurable),
      by rw [show (fun (ω : ℕ → S) (i : ℕ) => ω i) = id from rfl, Measure.map_id]
         exact (map_readOnceSample_eq_infinitePi hf hindep hlaw hCm hCpos x₀).symm⟩

/-- All read-once samples have the same law. Constancy on `C` is not required. -/
theorem identDistrib_readOnceSample (hf : Measurable (uncurry f)) (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) ρ P) (hCm : MeasurableSet C) (hCpos : 0 < ρ C) (x₀ : S) (j k : ℕ) :
    IdentDistrib (fun ω => readOnceSample f C (fun i => U i ω) x₀ j)
      (fun ω => readOnceSample f C (fun i => U i ω) x₀ k) P P :=
  let hU := aemeasurable_pi_iff.mpr fun i => (hlaw i).aemeasurable
  ⟨(measurable_readOnceSample hf hCm x₀ j).comp_aemeasurable hU,
    (measurable_readOnceSample hf hCm x₀ k).comp_aemeasurable hU,
    (map_readOnceSample_apply hf hindep hlaw hCm hCpos x₀ j).trans
      (map_readOnceSample_apply hf hindep hlaw hCm hCpos x₀ k).symm⟩

end WithOmega

end Renewal

/-! ### Identification of the sample law with the stationary measure -/

section StationaryLaw

variable [MeasurableSpace S] [MeasurableSpace ξ] {f : S → ξ → S} {ρ : Measure ξ} {C : Set ξ}

/-- The sub-Markov kernel of a non-coalescing step: `N x = (ρ.restrict Cᶜ).map (f x)`. -/
private def nonCoalescentKernel (f : S → ξ → S) (ρ : Measure ξ) (C : Set ξ) : Kernel S S :=
  (Kernel.id ×ₖ Kernel.const S (ρ.restrict Cᶜ)).map (uncurry f)

private theorem nonCoalescentKernel_apply (hf : Measurable (uncurry f)) [IsProbabilityMeasure ρ]
    (C : Set ξ) (x : S) : nonCoalescentKernel f ρ C x = (ρ.restrict Cᶜ).map (f x) := by
  have hfx : Measurable (f x) := hf.comp (measurable_const.prodMk measurable_id)
  ext A hA
  rw [nonCoalescentKernel, Kernel.map_apply' _ hf _ hA, Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.prod_apply (hf hA),
    lintegral_dirac' _ (measurable_measure_prodMk_left (hf hA)), Measure.map_apply hfx hA]; rfl

private theorem comp_eq_init_add_nonCoalescent (hf : Measurable (uncurry f))
    [IsProbabilityMeasure ρ] {κ : Kernel S S} (hrep : ∀ x, ρ.map (f x) = κ x)
    (hCm : MeasurableSet C) (hC : ∀ v ∈ C, ∀ x y, f x v = f y v) (x₀ : S) (η : Measure S)
    [IsProbabilityMeasure η] :
    κ ∘ₘ η = (ρ.restrict C).map (f x₀) + nonCoalescentKernel f ρ C ∘ₘ η := by
  have hfm (x : S) : Measurable (f x) := hf.comp (measurable_const.prodMk measurable_id)
  have hsplit (x : S) : κ x = (ρ.restrict C).map (f x₀) + nonCoalescentKernel f ρ C x := by
    ext A hA
    rw [← hrep x, add_apply, nonCoalescentKernel_apply hf C x, Measure.map_apply (hfm x) hA,
      Measure.map_apply (hfm x₀) hA, Measure.map_apply (hfm x) hA,
      Measure.restrict_apply (hfm x₀ hA), Measure.restrict_apply (hfm x hA),
      show f x₀ ⁻¹' A ∩ C = f x ⁻¹' A ∩ C by
        ext v; exact and_congr_left fun hv => by simp [hC v hv x₀ x],
      ← sdiff_eq, measure_inter_add_sdiff (f x ⁻¹' A) hCm]
  ext A hA; rw [Measure.bind_apply hA κ.aemeasurable]; simp_rw [hsplit, add_apply]
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    ← Measure.bind_apply hA (nonCoalescentKernel f ρ C).aemeasurable]

private theorem pow_nonCoalescentKernel_apply (hf : Measurable (uncurry f))
    [IsProbabilityMeasure ρ] (hCm : MeasurableSet C) (m : ℕ) (x : S) {A : Set S}
    (hA : MeasurableSet A) :
    (nonCoalescentKernel f ρ C ^ m) x A =
      Measure.infinitePi (fun _ : ℕ => ρ)
        {w | (∀ i < m, w i ∉ C) ∧ forwardMap f w m x ∈ A} := by
  classical
  induction m generalizing x with
  | zero =>
    rw [pow_zero, Kernel.one_apply, Measure.dirac_apply' x hA]; by_cases hx : x ∈ A <;> simp [hx]
  | succ m ih =>
    have hfx : Measurable (f x) := hf.comp (measurable_const.prodMk measurable_id)
    rw [pow_succ, Kernel.mul_def, Kernel.comp_apply' _ _ _ hA, nonCoalescentKernel_apply hf C x,
      lintegral_map ((nonCoalescentKernel f ρ C ^ m).measurable_coe hA) hfx]
    simp_rw [ih]
    let E : Set (ξ × (ℕ → ξ)) :=
      {p | p.fst ∉ C ∧ (∀ i < m, p.snd i ∉ C) ∧ forwardMap f p.snd m (f x p.fst) ∈ A}
    have hE : MeasurableSet E := (measurable_fst hCm).compl.inter <|
      (measurable_snd (measurableSet_forall_lt_notMem hCm m)).inter <|
        ((measurable_forwardMap_uncurry hf m).comp
          ((hfx.comp measurable_fst).prodMk measurable_snd)) hA
    rw [show {w : ℕ → ξ | (∀ i < m + 1, w i ∉ C) ∧ forwardMap f w (m + 1) x ∈ A} =
          (fun w => (w 0, fun k => w (k + 1))) ⁻¹' E by
        ext w; simp only [mem_ofPred_eq, mem_preimage, E, forwardMap_succ']
        exact ⟨fun ⟨h, hA'⟩ =>
            ⟨h 0 (Nat.zero_lt_succ m), fun i hi => h (i + 1) (Nat.succ_lt_succ hi), hA'⟩,
          fun ⟨h0, hs, hA'⟩ =>
            ⟨by rintro (_ | j) hi; exacts [h0, hs j (Nat.lt_of_succ_lt_succ hi)], hA'⟩⟩,
      ← Measure.map_apply (by fun_prop) hE,
      TauCeti.MeasureTheory.Measure.infinitePi_map_zero_succ (fun _ : ℕ => ρ),
      Measure.prod_apply hE]
    simp_rw [show ∀ v : ξ, Measure.infinitePi (fun _ : ℕ => ρ) (Prod.mk v ⁻¹' E) = Cᶜ.indicator
        (fun v => Measure.infinitePi (fun _ : ℕ => ρ)
          {w | (∀ i < m, w i ∉ C) ∧ forwardMap f w m (f x v) ∈ A}) v from fun v => by
      by_cases hv : v ∈ Cᶜ
      · simp only [indicator_of_mem hv]; congr 1; ext w; simp [E, show v ∉ C from hv]
      · simp [indicator_of_notMem hv, show Prod.mk v ⁻¹' E = ∅ by ext w; simp [E, not_not.mp hv]]]
    exact (lintegral_indicator hCm.compl _).symm

private theorem readOnceLaw_apply_eq_tsum (hf : Measurable (uncurry f)) [IsProbabilityMeasure ρ]
    (hCm : MeasurableSet C) (hCpos : 0 < ρ C) (x₀ : S) {A : Set S} (hA : MeasurableSet A) :
    readOnceLaw f ρ C x₀ A =
      ∑' m : ℕ, ((nonCoalescentKernel f ρ C ^ m : Kernel S S) ∘ₘ (ρ.restrict C).map (f x₀)) A := by
  have hfx₀ : Measurable (f x₀) := hf.comp (measurable_const.prodMk measurable_id)
  rw [readOnceLaw_apply hf hCm hCpos x₀ hA]
  refine tsum_congr fun m => ?_
  simp_rw [← pow_nonCoalescentKernel_apply hf hCm m _ hA]
  rw [Measure.bind_apply hA (Kernel.aemeasurable _),
    lintegral_map ((nonCoalescentKernel f ρ C ^ m).measurable_coe hA) hfx₀]

private theorem invariant_readOnceLaw (hf : Measurable (uncurry f)) [IsProbabilityMeasure ρ]
    {κ : Kernel S S} (hrep : ∀ x, ρ.map (f x) = κ x) (hCm : MeasurableSet C) (hCpos : 0 < ρ C)
    (hC : ∀ v ∈ C, ∀ x y, f x v = f y v) (x₀ : S) : κ.Invariant (readOnceLaw f ρ C x₀) := by
  have := isProbabilityMeasure_readOnceLaw hf hCm hCpos x₀
  let N := nonCoalescentKernel f ρ C; let μ₀ := (ρ.restrict C).map (f x₀)
  have hsum : readOnceLaw f ρ C x₀ = Measure.sum fun m : ℕ => (N ^ m : Kernel S S) ∘ₘ μ₀ :=
    Measure.ext fun A hA => by
      rw [Measure.sum_apply _ hA]; exact readOnceLaw_apply_eq_tsum hf hCm hCpos x₀ hA
  rw [Kernel.Invariant]; ext A hA
  rw [comp_eq_init_add_nonCoalescent hf hrep hCm hC x₀ (readOnceLaw f ρ C x₀), add_apply, hsum,
    Measure.bind_apply hA N.aemeasurable, lintegral_sum_measure, Measure.sum_apply _ hA]
  conv_rhs => rw [tsum_eq_zero_add' CompleteLattice.summable]
  simp only [N, μ₀, pow_zero, Kernel.one_def, Measure.id_comp]; congr 1
  refine tsum_congr fun m => ?_
  rw [← Measure.bind_apply hA N.aemeasurable, Measure.comp_assoc, ← Kernel.mul_def, ← pow_succ']

private theorem readOnceLaw_eq_of_invariant (hf : Measurable (uncurry f))
    [IsProbabilityMeasure ρ] {κ : Kernel S S} (hrep : ∀ x, ρ.map (f x) = κ x)
    (hCm : MeasurableSet C) (hCpos : 0 < ρ C) (hC : ∀ v ∈ C, ∀ x y, f x v = f y v)
    {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π) (x₀ : S) :
    readOnceLaw f ρ C x₀ = π := by
  let N := nonCoalescentKernel f ρ C; let μ₀ := (ρ.restrict C).map (f x₀)
  have hstep := hπ.def.symm.trans (comp_eq_init_add_nonCoalescent hf hrep hCm hC x₀ π)
  ext A hA; rw [readOnceLaw_apply_eq_tsum hf hCm hCpos x₀ hA]
  have hdecomp (K : ℕ) : (∑ m ∈ Finset.range K, ((N ^ m : Kernel S S) ∘ₘ μ₀) A) +
      ((N ^ K : Kernel S S) ∘ₘ π) A = π A := by
    induction K with
    | zero => simp [Kernel.one_def]
    | succ K ih =>
      rw [Finset.sum_range_succ, add_assoc, ← ih]; congr 1; conv_rhs => rw [hstep]
      rw [Measure.comp_add, Measure.comp_assoc, ← Kernel.mul_def, ← pow_succ, add_apply]
  have hrem_le (K : ℕ) : ((N ^ K : Kernel S S) ∘ₘ π) A ≤ (ρ Cᶜ) ^ K := by
    calc ((N ^ K : Kernel S S) ∘ₘ π) A ≤ ((N ^ K : Kernel S S) ∘ₘ π) univ :=
          measure_mono (subset_univ A)
      _ = ∫⁻ x, (N ^ K) x univ ∂π := Measure.bind_apply .univ (Kernel.aemeasurable _)
      _ = (ρ Cᶜ) ^ K := by
          simp only [N, pow_nonCoalescentKernel_apply hf hCm K _ .univ, mem_univ, and_true,
            infinitePi_forall_lt_notMem, lintegral_const, measure_univ, mul_one]
  have hadd := (ENNReal.tendsto_nat_tsum fun m => ((N ^ m : Kernel S S) ∘ₘ μ₀) A).add <|
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (measure_compl_lt_one hCm hCpos))
      (fun _ => bot_le) hrem_le
  rw [add_zero] at hadd; exact (tendsto_nhds_unique tendsto_const_nhds (hadd.congr hdecomp)).symm

/-- **Invariance of the read-once sample law.** Without assuming an invariant measure in advance,
if every map with noise in `C` is constant and `ρ C > 0`, then the law of every read-once sample
is invariant for `κ`. -/
theorem invariant_map_readOnceSample [MeasurableSpace Ω] (hf : Measurable (uncurry f))
    {U : ℕ → Ω → ξ} {P : Measure Ω} (hindep : iIndepFun U P) (hlaw : ∀ i, HasLaw (U i) ρ P)
    {κ : Kernel S S} (hrep : ∀ x, ρ.map (f x) = κ x) (hCm : MeasurableSet C) (hCpos : 0 < ρ C)
    (hC : ∀ v ∈ C, ∀ x y, f x v = f y v) (x₀ : S) (j : ℕ) :
    κ.Invariant (P.map fun ω => readOnceSample f C (fun i => U i ω) x₀ j) :=
  have := hindep.isProbabilityMeasure; have := isProb_law hindep hlaw
  map_readOnceSample_apply hf hindep hlaw hCm hCpos x₀ j ▸
    invariant_readOnceLaw hf hrep hCm hCpos hC x₀

/-- **Exactness of read-once coupling from the past.** Each read-once sample has law `π` for every
invariant probability measure `π` of `κ`. -/
theorem hasLaw_readOnceSample [MeasurableSpace Ω] (hf : Measurable (uncurry f))
    {U : ℕ → Ω → ξ} {P : Measure Ω} (hindep : iIndepFun U P) (hlaw : ∀ i, HasLaw (U i) ρ P)
    {κ : Kernel S S} (hrep : ∀ x, ρ.map (f x) = κ x) (hCm : MeasurableSet C) (hCpos : 0 < ρ C)
    (hC : ∀ v ∈ C, ∀ x y, f x v = f y v) {π : Measure S} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) (x₀ : S) (j : ℕ) :
    HasLaw (fun ω => readOnceSample f C (fun i => U i ω) x₀ j) π P :=
  have := hindep.isProbabilityMeasure; have := isProb_law hindep hlaw
  ⟨(measurable_readOnceSample hf hCm x₀ j).comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun i => (hlaw i).aemeasurable),
    (map_readOnceSample_apply hf hindep hlaw hCm hCpos x₀ j).trans <|
      readOnceLaw_eq_of_invariant hf hrep hCm hCpos hC hπ x₀⟩

/-- **Wilson's read-once coupling from the past.** Let `f` be a jointly measurable random mapping
representation of `κ` driven by independent identically distributed noise `U` with common law `ρ`,
and let `C` be a measurable set with `ρ C > 0` such that `f (·) v` is constant for every `v ∈ C`.
Then for every invariant probability measure `π` of `κ` and every starting state `x₀`, the read-once
samples `readOnceSample f C (fun i => U i ω) x₀ j` (`j = 0, 1, …`) are independent and each has
law `π`. -/
theorem readOnceSample_iIndepFun_hasLaw [MeasurableSpace Ω] (hf : Measurable (uncurry f))
    {U : ℕ → Ω → ξ} {P : Measure Ω} (hindep : iIndepFun U P) (hlaw : ∀ i, HasLaw (U i) ρ P)
    {κ : Kernel S S} (hrep : ∀ x, ρ.map (f x) = κ x) (hCm : MeasurableSet C) (hCpos : 0 < ρ C)
    (hC : ∀ v ∈ C, ∀ x y, f x v = f y v) {π : Measure S} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) (x₀ : S) :
    iIndepFun (fun j ω => readOnceSample f C (fun i => U i ω) x₀ j) P ∧
      ∀ j, HasLaw (fun ω => readOnceSample f C (fun i => U i ω) x₀ j) π P :=
  ⟨iIndepFun_readOnceSample hf hindep hlaw hCm hCpos x₀,
    fun j => hasLaw_readOnceSample hf hindep hlaw hrep hCm hCpos hC hπ x₀ j⟩

end StationaryLaw

/-! ### Concrete checks and sharpness examples -/

section Examples

private def twoStateUpdate (x v : Bool) : Bool := if v then !x else false
private def fairBool : Measure Bool := (1 / 2 : ℝ≥0∞) • .dirac false + (1 / 2 : ℝ≥0∞) • .dirac true
private def twoStateStat : Measure Bool :=
  (2 / 3 : ℝ≥0∞) • Measure.dirac false + (1 / 3 : ℝ≥0∞) • Measure.dirac true
private def twoStateKernel : Kernel Bool Bool :=
  Kernel.ofFunOfCountable fun x => fairBool.map (twoStateUpdate x)

private theorem isProbabilityMeasure_fairBool : IsProbabilityMeasure fairBool :=
  ⟨by simpa [fairBool] using ENNReal.add_halves 1⟩

private theorem isProbabilityMeasure_twoStateStat : IsProbabilityMeasure twoStateStat :=
  ⟨by simp only [twoStateStat, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
      rw [← ENNReal.add_div, show (2 : ℝ≥0∞) + 1 = 3 by norm_num, ENNReal.div_self] <;> norm_num⟩

private theorem twoStateStat_invariant : twoStateKernel.Invariant twoStateStat := by
  have h23 : (2 / 3 : ℝ≥0∞) * 2⁻¹ = 3⁻¹ := by
    rw [div_eq_mul_inv, mul_right_comm, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  have h13 : (3⁻¹ : ℝ≥0∞) + 3⁻¹ = 2 / 3 := by rw [← one_div, ← ENNReal.add_div]; norm_num
  have hrep (x : Bool) : twoStateKernel x = fairBool.map (twoStateUpdate x) := rfl
  rw [Kernel.Invariant]; ext A hA; rw [Measure.bind_apply hA twoStateKernel.aemeasurable]
  simp only [twoStateStat, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac,
    smul_eq_mul, add_apply, smul_apply, hrep, Measure.map_apply .of_discrete hA, fairBool,
    Measure.dirac_apply' _ hA]
  by_cases hf : false ∈ A <;> by_cases ht : true ∈ A <;>
    simp [twoStateUpdate, hf, ht, ENNReal.inv_two_add_inv_two, h23, h13]

/-- Concrete check on `{false, true}`: with `C = {false}` (constant map `false`) and fair coins,
the read-once samples are independent with stationary law `(2/3, 1/3)`. -/
example (x₀ : Bool) :
    let μ := Measure.infinitePi (fun _ : ℕ => fairBool)
    iIndepFun (fun j u => readOnceSample twoStateUpdate {false} u x₀ j) μ ∧
      ∀ j, HasLaw (fun u => readOnceSample twoStateUpdate {false} u x₀ j) twoStateStat μ := by
  have := isProbabilityMeasure_fairBool; have := isProbabilityMeasure_twoStateStat
  exact readOnceSample_iIndepFun_hasLaw .of_discrete (iIndepFun_eval_infinitePi _)
    (fun i => ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩)
    (fun _ => rfl) (.singleton false) (by simp [fairBool])
    (fun v hv _ _ => by simp [Set.mem_singleton_iff.mp hv, twoStateUpdate])
    twoStateStat_invariant x₀

/-- Exclusive upper endpoint check: including the closing map at `visitTime {false} u (j + 1)`
produces `false` almost surely, rather than `twoStateStat`. -/
example (x₀ : Bool) (j : ℕ) :
    ∀ᵐ u ∂Measure.infinitePi (fun _ : ℕ => fairBool),
      forwardMap twoStateUpdate (fun k => u (visitTime {false} u j + k))
        (visitTime {false} u (j + 1) - visitTime {false} u j + 1) x₀ = false := by
  have := isProbabilityMeasure_fairBool
  filter_upwards [ae_frequently_mem_infinitePi (ρ := fairBool) (.singleton false)
    (by simp [fairBool])] with u hu
  rw [forwardMap_succ, Nat.add_sub_cancel'
    (visitTime_strictMono_of_frequently hu (Nat.lt_succ_self j)).le,
    Set.mem_singleton_iff.mp (visitTime_mem_of_frequently hu (j + 1))]; rfl

/-- Sharpness of constancy on `C`: with `C = {true}` (swap map, not constant), starting from `true`
the read-once sample is almost surely `false`, rather than `twoStateStat`. -/
example :
    ¬ HasLaw (fun u => readOnceSample twoStateUpdate {true} u true 0) twoStateStat
        (Measure.infinitePi (fun _ : ℕ => fairBool)) := by
  have := isProbabilityMeasure_fairBool; intro hlaw
  have hae : (fun u => readOnceSample twoStateUpdate {true} u true 0) =ᵐ[
      Measure.infinitePi (fun _ : ℕ => fairBool)] fun _ => false := by
    filter_upwards [ae_frequently_mem_infinitePi (ρ := fairBool) (.singleton true)
      (by simp [fairBool])] with u hu
    have h0 : u (visitTime {true} u 0) = true := visitTime_mem_of_frequently hu 0
    have hlt := visitTime_strictMono_of_frequently hu Nat.zero_lt_one
    unfold readOnceSample
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with heq | hlt2
    · rw [show visitTime {true} u 1 - visitTime {true} u 0 = 1 by omega,
        forwardMap_one, add_zero, h0]; rfl
    · set d := visitTime {true} u 1 - visitTime {true} u 0 - 1
      have hlast : u (visitTime {true} u 0 + d) = false := Bool.eq_false_iff.mpr fun h =>
        notMem_of_visitTime_lt_lt_succ (j := 0) (by omega)
          (show _ < visitTime {true} u 1 by omega) h
      rw [show visitTime {true} u 1 - visitTime {true} u 0 = d + 1 by omega,
        forwardMap_succ, hlast]; rfl
  have h := congrArg (fun m : Measure Bool => m {true})
    ((Measure.map_congr hae).symm.trans hlaw.map_eq)
  simp [twoStateStat] at h; exact absurd h.symm (by norm_num)

/-- Sharpness of `0 < ρ C`: with `C = ∅`, all visit times take the junk value `0`, so the
read-once sample equals the starting state identically and does not have law `twoStateStat`. -/
example :
    ¬ HasLaw (fun u => readOnceSample twoStateUpdate ∅ u true 0) twoStateStat
        (Measure.infinitePi (fun _ : ℕ => fairBool)) := by
  have := isProbabilityMeasure_fairBool; intro hlaw
  have h := congrArg (fun m : Measure Bool => m {false}) <|
    (show (fun u : ℕ → Bool => readOnceSample twoStateUpdate ∅ u true 0) = fun _ => true by
      ext u; simp [readOnceSample, visitTime]) ▸ hlaw.map_eq
  simp [twoStateStat] at h; exact absurd h.symm (by norm_num)

end Examples

end TauCeti.Probability
