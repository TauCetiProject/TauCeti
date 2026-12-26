/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Renewal.Restart.Exponential
public import TauCeti.LinearAlgebra.Matrix.TwoStateGenerator
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.Matrix.Exponential.StochasticSemigroup
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.TangentCone.Real
import TauCeti.Analysis.Calculus.Deriv.Slope
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.MeasureTheory.Measure.Restrict

/-!
# The two-state Markov chain built from exponential holding times

Let `T 0, T 1, …` be holding times and `N_t = renewalCountNat T t` the number of renewals up to
time `t`. The two-state process `TauCeti.Probability.twoStateProcess T t` is the parity of `N_t`,
an element of `Fin 2`: it is in state `0` before the first renewal and changes state at every
renewal. When the holding
times are independent, exponential of rate `a` at even and of rate `b` at odd indices, this is the
construction of the continuous-time Markov chain on two states from its jump chain and holding
times, and its finite-dimensional laws are given by the transition matrices
`exp (t • twoStateGenerator a b)`: the probability of visiting the states `i₀, …, iₙ` at the times
`0 ≤ t₀ ≤ ⋯ ≤ tₙ` is `exp(t₀ Q)_(0 i₀) ∏_k exp((t_(k+1) - t_k) Q)_(i_k i_(k+1))`
(`TauCeti.Probability.measureReal_twoStateProcess_eq`).

The proof restarts the holding times at the first observation time `t₀`. Conditionally on the event
that `m` renewals have occurred by `t₀`, the restarted holding times have the law of
`T m, T (m + 1), …` (`TauCeti.Probability.map_renewalRestart_restrict_prefix_count_of_expMeasure`),
and those are the holding times of the chain started in the state `m mod 2`. This reduces the
finite-dimensional laws to the laws at one time, and shows that the matrices `P(t)` of these
one-time laws form a semigroup. Comparing the probability of an odd number of renewals by a small
time `h` with that of `T 0 ≤ h` shows that the right derivative of `P` at `0` is the rate matrix
`twoStateGenerator a b`; since a continuous matrix semigroup is the exponential of its generator
(`Matrix.existsUnique_forall_eq_exp_smul`), `P(t) = exp (t • twoStateGenerator a b)`.

## Main definitions

* `TauCeti.Probability.twoStateProcess T t ω`: the parity of the number of renewals up to time `t`.

## Main statements

* `TauCeti.Probability.twoStateProcess_add`: after a restart at time `t`, the process moves by the
  two-state process of the restarted holding times.
* `TauCeti.Probability.measureReal_twoStateProcess_eq`: the finite-dimensional laws of the
  two-state process are products of entries of `exp (t • twoStateGenerator a b)`.

## References

* Rick Durrett, *Essentials of Stochastic Processes*, version 3.9 (May 2021), author's page,
  https://sites.math.duke.edu/~rtd/EOSP/EOSP2021.pdf, Section 4.1, Formal construction,
  pp. 127–128, and Section 4.2, Example 4.8, p. 132.
* J. R. Norris, *Markov Chains*, Cambridge University Press, 1997, Sections 2.6 and 2.8.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology NormedSpace
open scoped ENNReal NNReal
open Fin.NatCast

namespace TauCeti.Probability

variable {Ω : Type*}

/-- The two-state process driven by the holding times `T`: the parity, in `Fin 2`, of the number
of renewals up to time `t`. It is in state `0` before the first renewal, so at time `0` when
`0 < T 0 ω` (`TauCeti.Probability.twoStateProcess_eq_zero_of_lt`), and changes state at every
renewal. The real time `t` is passed to the count through `Real.toNNReal`. -/
def twoStateProcess (T : ℕ → Ω → ℝ≥0) (t : ℝ) (ω : Ω) : Fin 2 :=
  (renewalCountNat T t.toNNReal ω : Fin 2)

lemma twoStateProcess_def (T : ℕ → Ω → ℝ≥0) (t : ℝ) (ω : Ω) :
    twoStateProcess T t ω = (renewalCountNat T t.toNNReal ω : Fin 2) := (rfl)

/-- The state at time `t`, as a natural number, is the number of renewals up to `t` modulo `2`. -/
@[simp]
lemma val_twoStateProcess (T : ℕ → Ω → ℝ≥0) (t : ℝ) (ω : Ω) :
    (twoStateProcess T t ω : ℕ) = renewalCountNat T t.toNNReal ω % 2 :=
  Fin.val_natCast _ _

/-- The process is in state `0` exactly when the number of renewals is even. -/
lemma twoStateProcess_eq_zero_iff {T : ℕ → Ω → ℝ≥0} {t : ℝ} {ω : Ω} :
    twoStateProcess T t ω = 0 ↔ Even (renewalCountNat T t.toNNReal ω) := by
  rw [twoStateProcess_def, Fin.natCast_eq_zero, even_iff_two_dvd]

/-- The process is in state `1` exactly when the number of renewals is odd. -/
lemma twoStateProcess_eq_one_iff {T : ℕ → Ω → ℝ≥0} {t : ℝ} {ω : Ω} :
    twoStateProcess T t ω = 1 ↔ Odd (renewalCountNat T t.toNNReal ω) := by
  rw [Fin.ext_iff, val_twoStateProcess, Fin.val_one, Nat.odd_iff]

/-- Before the first renewal the process is in state `0`. -/
lemma twoStateProcess_eq_zero_of_lt {T : ℕ → Ω → ℝ≥0} {t : ℝ} {ω : Ω}
    (ht : t.toNNReal < T 0 ω) : twoStateProcess T t ω = 0 := by
  simp [twoStateProcess_def, renewalCountNat_eq_zero_of_lt ht]

/-- Forming the two-state process commutes with a change of sample space. -/
@[simp]
lemma twoStateProcess_comp {Ω' : Type*} (T : ℕ → Ω → ℝ≥0) (f : Ω' → Ω) (t : ℝ) (ω : Ω') :
    twoStateProcess (fun n ω ↦ T n (f ω)) t ω = twoStateProcess T t (f ω) := by
  simp [twoStateProcess_def]

/-- **Restart of the two-state process.** On a nonexplosive path, for times `t, u ≥ 0` the state
at time `t + u` is the state at time `t` moved by the state at time `u` of the two-state process
driven by the holding times restarted at `t`. -/
lemma twoStateProcess_add {T : ℕ → Ω → ℝ≥0} {ω : Ω}
    (hω : Tendsto (fun n ↦ arrival T n ω) atTop atTop) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    twoStateProcess T (t + u) ω =
      twoStateProcess T t ω + twoStateProcess (renewalRestart T t.toNNReal) u ω := by
  have hmono : renewalCountNat T t.toNNReal ω ≤
      renewalCountNat T (t.toNNReal + u.toNNReal) ω :=
    monotone_renewalCountNat T ω le_self_add
  rw [twoStateProcess_def, twoStateProcess_def, twoStateProcess_def, Real.toNNReal_add ht hu,
    renewalCountNat_renewalRestart hω, ← Nat.cast_add, Nat.add_sub_cancel' hmono]

variable [MeasurableSpace Ω]

/-- The state at a fixed time is measurable when the holding times are. -/
@[fun_prop]
lemma measurable_twoStateProcess {T : ℕ → Ω → ℝ≥0} (hT : ∀ n, Measurable (T n)) (t : ℝ) :
    Measurable (twoStateProcess T t) :=
  (measurable_from_nat (f := (Nat.cast : ℕ → Fin 2))).comp (measurable_renewalCountNat hT _)

variable {P : Measure Ω} {a b : ℝ≥0}

/-- The hypotheses on the holding times of the two-state chain started in the state `s`: they are
measurable and independent, and the `n`-th one is exponential of the rate of the state `s + n`,
which is `a` for the state `0` and `b` for the state `1`. -/
private structure IsTwoStateClock (P : Measure Ω) (a b : ℝ≥0) (s : Fin 2)
    (T : ℕ → Ω → ℝ≥0) : Prop where
  measurable : ∀ n, Measurable (T n)
  indep : iIndepFun T P
  hasLaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure (![a, b] (s + n) : ℝ≥0)) P

namespace IsTwoStateClock

variable {s : Fin 2} {T T' : ℕ → Ω → ℝ≥0}

/-- The holding times from index `m` on are those of the chain started in `s + m`. -/
private lemma shift (h : IsTwoStateClock P a b s T) (m : ℕ) :
    IsTwoStateClock P a b (s + m) (fun n ↦ T (m + n)) where
  measurable n := h.measurable _
  indep := h.indep.precomp (add_right_injective m)
  hasLaw n := by simpa [Nat.cast_add, add_assoc] using h.hasLaw (m + n)

private lemma ae_tendsto (h : IsTwoStateClock P a b s T) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ arrival T n ω) atTop atTop :=
  ae_tendsto_arrival_atTop_of_expMeasure_of_le (M := max a b) h.hasLaw fun n ↦ by
    generalize s + (n : Fin 2) = i
    fin_cases i <;> simp

/-- Two sequences of holding times of the chain started in the same state have the same law. -/
private lemma measure_preimage_eq (h : IsTwoStateClock P a b s T)
    (h' : IsTwoStateClock P a b s T') {G : Set (ℕ → ℝ≥0)} (hG : MeasurableSet G) :
    P ((fun ω n ↦ T n ω) ⁻¹' G) = P ((fun ω n ↦ T' n ω) ⁻¹' G) :=
  (IdentDistrib.pi (fun n ↦ (h.hasLaw n).identDistrib_nnreal (h'.hasLaw n)) h.indep
    h'.indep).measure_mem_eq hG

/-- **Markov property at a fixed time: given the current state `i`, the restarted holding times
are distributed as those of the chain started in `i`.** The event that the chain started in `s` is
in the state `i` at time `t` and the holding times restarted at `t` lie in `G` has the probability
of the first event times the probability that the holding times of a chain started in `i` lie in
`G`. -/
private lemma measure_inter_preimage_renewalRestart {i : Fin 2} (h : IsTwoStateClock P a b s T)
    (h' : IsTwoStateClock P a b i T') (t : ℝ≥0) {G : Set (ℕ → ℝ≥0)} (hG : MeasurableSet G) :
    P ({ω | s + (renewalCountNat T t ω : Fin 2) = i} ∩
        (fun ω n ↦ renewalRestart T t n ω) ⁻¹' G) =
      P {ω | s + (renewalCountNat T t ω : Fin 2) = i} * P ((fun ω n ↦ T' n ω) ⁻¹' G) := by
  set F := {ω | s + (renewalCountNat T t ω : Fin 2) = i}
  have hN := measurable_renewalCountNat h.measurable t
  have hR : Measurable fun ω n ↦ renewalRestart T t n ω :=
    Measurable.of_eval fun n ↦ measurable_renewalRestart h.measurable t n
  -- Split along the value of the count at `t`.
  have hsum (D : Set Ω) : P D = ∑' m, P (D ∩ renewalCountNat T t ⁻¹' {m}) :=
    (tsum_measure_inter_preimage_singleton hN D).symm
  have hslice (m : ℕ) : P (F ∩ (fun ω n ↦ renewalRestart T t n ω) ⁻¹' G ∩
      renewalCountNat T t ⁻¹' {m}) =
      P (F ∩ renewalCountNat T t ⁻¹' {m}) * P ((fun ω n ↦ T' n ω) ⁻¹' G) := by
    by_cases hm : s + (m : Fin 2) = i
    · have hsub : F ∩ renewalCountNat T t ⁻¹' {m} = renewalCountNat T t ⁻¹' {m} :=
        inter_eq_right.2 fun ω hω ↦ by simp_all [F]
      have hH : {ω | (fun j : Fin m ↦ T j ω) ∈ univ ∧ renewalCountNat T t ω = m} =
          renewalCountNat T t ⁻¹' {m} := by
        ext ω
        simp
      have hres := measure_preimage_inter_eq_of_map_restrict_eq_smul hR hG
        (map_renewalRestart_restrict_prefix_count_of_expMeasure h.measurable h.indep
          h.ae_tendsto m (h.hasLaw m) MeasurableSet.univ t)
      rw [hH, Measure.map_apply (Measurable.of_eval fun n ↦ h.measurable (m + n)) hG] at hres
      have hs : IsTwoStateClock P a b i (fun n ↦ T (m + n)) := hm ▸ h.shift m
      rw [inter_right_comm, hsub, inter_comm, hres, hs.measure_preimage_eq h' hG]
    · have hempty : F ∩ renewalCountNat T t ⁻¹' {m} = ∅ :=
        eq_empty_of_forall_notMem fun ω ⟨h1, h2⟩ ↦ hm (by
          simp only [F, mem_ofPred_eq, mem_preimage, mem_singleton_iff] at h1 h2
          rwa [h2] at h1)
      rw [inter_right_comm, hempty, empty_inter, measure_empty, zero_mul]
  rw [hsum (F ∩ _), hsum F, ← ENNReal.tsum_mul_right]
  exact tsum_congr hslice

/-- The real form of the restart at a fixed time. -/
private lemma measureReal_inter_preimage_renewalRestart {i : Fin 2}
    (h : IsTwoStateClock P a b s T) (h' : IsTwoStateClock P a b i T') (t : ℝ≥0)
    {G : Set (ℕ → ℝ≥0)} (hG : MeasurableSet G) :
    P.real ({ω | s + (renewalCountNat T t ω : Fin 2) = i} ∩
        (fun ω n ↦ renewalRestart T t n ω) ⁻¹' G) =
      P.real {ω | s + (renewalCountNat T t ω : Fin 2) = i} *
        P.real ((fun ω n ↦ T' n ω) ⁻¹' G) := by
  simp only [measureReal_def, measure_inter_preimage_renewalRestart h h' t hG,
    ENNReal.toReal_mul]

end IsTwoStateClock

omit [MeasurableSpace Ω] in
/-- The state of the process driven by `T` is that of the process driven by the coordinates of the
sequence `n ↦ T n ω`. -/
private lemma twoStateProcess_eq_coord (T : ℕ → Ω → ℝ≥0) (t : ℝ) (ω : Ω) :
    twoStateProcess T t ω = twoStateProcess (fun n (w : ℕ → ℝ≥0) ↦ w n) t (fun n ↦ T n ω) :=
  twoStateProcess_comp (fun n (w : ℕ → ℝ≥0) ↦ w n) (fun ω n ↦ T n ω) t ω

private lemma measurableSet_twoStateProcess_coord (s j : Fin 2) (t : ℝ) :
    MeasurableSet {w : ℕ → ℝ≥0 | s + twoStateProcess (fun n w ↦ w n) t w = j} :=
  ((Measurable.of_discrete (f := fun i : Fin 2 ↦ s + i)).comp
    (measurable_twoStateProcess (fun n ↦ measurable_pi_apply n) t)) (measurableSet_singleton j)

omit [MeasurableSpace Ω] in
private lemma setOf_twoStateProcess_eq_preimage (T : ℕ → Ω → ℝ≥0) (s j : Fin 2) (t : ℝ) :
    {ω | s + twoStateProcess T t ω = j} =
      (fun ω n ↦ T n ω) ⁻¹' {w | s + twoStateProcess (fun n w ↦ w n) t w = j} := by
  ext ω
  simp only [mem_ofPred_eq, mem_preimage]
  rw [twoStateProcess_eq_coord T t ω]

namespace IsTwoStateClock

variable {s : Fin 2} {T T' : ℕ → Ω → ℝ≥0}

/-- Almost surely, for times `t, u ≥ 0` the state at time `t + u` of the chain started in `s` is
its state at time `t` moved by the state at time `u` of the process driven by the coordinates of
the holding times restarted at `t`. -/
private lemma ae_add_twoStateProcess_add (h : IsTwoStateClock P a b s T) {t u : ℝ} (ht : 0 ≤ t)
    (hu : 0 ≤ u) :
    ∀ᵐ ω ∂P, s + twoStateProcess T (t + u) ω =
      s + (renewalCountNat T t.toNNReal ω : Fin 2) +
        twoStateProcess (fun n w ↦ w n) u (fun n ↦ renewalRestart T t.toNNReal n ω) := by
  filter_upwards [h.ae_tendsto] with ω hω
  rw [twoStateProcess_add hω ht hu, ← add_assoc, twoStateProcess_def T t,
    twoStateProcess_eq_coord (renewalRestart T t.toNNReal)]

/-- At time `0` the chain is almost surely in its starting state. -/
private lemma measureReal_zero (h : IsTwoStateClock P a b s T) (j : Fin 2) :
    P.real {ω | s + twoStateProcess T 0 ω = j} = (1 : Matrix (Fin 2) (Fin 2) ℝ) s j := by
  have := h.indep.isProbabilityMeasure
  have hae : {ω | s + twoStateProcess T 0 ω = j} =ᵐ[P] {_ω | s = j} := by
    filter_upwards [ae_pos_of_hasLaw_expMeasure (h.hasLaw 0)] with ω hω
    simp [twoStateProcess_eq_zero_of_lt (t := 0) (by simpa using hω)]
  rw [measureReal_congr hae, Matrix.one_apply]
  by_cases hsj : s = j <;> simp [hsj]

/-- **Chapman–Kolmogorov equation.** For holding times `C k` of the chain started in each state
`k`, the probability of moving from `k` to `j` in time `t + u` is the sum over `i` of the
probabilities of moving from `k` to `i` in time `t` and from `i` to `j` in time `u`. -/
private lemma measureReal_add {C : Fin 2 → ℕ → Ω → ℝ≥0}
    (hC : ∀ k, IsTwoStateClock P a b k (C k)) (k j : Fin 2) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    P.real {ω | k + twoStateProcess (C k) (t + u) ω = j} =
      ∑ i, P.real {ω | k + twoStateProcess (C k) t ω = i} *
        P.real {ω | i + twoStateProcess (C i) u ω = j} := by
  have := (hC k).indep.isProbabilityMeasure
  have hY := measurable_twoStateProcess (hC k).measurable
  have hset (v : ℝ) (i : Fin 2) : MeasurableSet {ω | k + twoStateProcess (C k) v ω = i} :=
    ((Measurable.of_discrete (f := fun l : Fin 2 ↦ k + l)).comp (hY v)) (measurableSet_singleton i)
  -- Split along the state at time `t`.
  rw [← sum_measureReal_preimage_singleton_inter (X := fun ω ↦ k + twoStateProcess (C k) t ω)
    (hset t)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  -- On the event that the chain is in `i` at time `t`, it moves on as the chain started in `i`
  -- driven by the restarted holding times.
  have hslice : (fun ω ↦ k + twoStateProcess (C k) t ω) ⁻¹' {i} ∩
      {ω | k + twoStateProcess (C k) (t + u) ω = j} =ᵐ[P]
      {ω | k + (renewalCountNat (C k) t.toNNReal ω : Fin 2) = i} ∩
        (fun ω n ↦ renewalRestart (C k) t.toNNReal n ω) ⁻¹'
          {w | i + twoStateProcess (fun n w ↦ w n) u w = j} := by
    filter_upwards [(hC k).ae_add_twoStateProcess_add ht hu] with ω hω
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_singleton_iff]
    rw [hω, twoStateProcess_def (C k) t]
    constructor
    · rintro ⟨hi, hj⟩
      exact ⟨hi, by rwa [hi] at hj⟩
    · rintro ⟨hi, hj⟩
      exact ⟨hi, by rwa [hi]⟩
  rw [measureReal_congr hslice, (hC k).measureReal_inter_preimage_renewalRestart (hC i) _
    (measurableSet_twoStateProcess_coord i j u), ← setOf_twoStateProcess_eq_preimage]
  simp only [twoStateProcess_def]

/-- The distribution function of an exponential holding time. -/
private lemma measureReal_le_eq (h : IsTwoStateClock P a b s T) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    P.real {ω | (T n ω : ℝ) ≤ x} = 1 - Real.exp (-((![a, b] (s + n) : ℝ≥0) * x)) := by
  have := h.indep.isProbabilityMeasure
  have hr : (0 : ℝ) < (![a, b] (s + n) : ℝ≥0) := pos_of_hasLaw_expMeasure (h.hasLaw n)
  have := isProbabilityMeasure_expMeasure hr
  rw [(h.hasLaw n).measureReal_le_eq_cdf x, cdf_expMeasure_eq hr, ite_eq_left hx]

/-- An odd number of renewals by time `x` needs `T 0 ≤ x`. -/
private lemma measureReal_twoStateProcess_eq_one_le (h : IsTwoStateClock P a b s T) {x : ℝ}
    (hx : 0 ≤ x) :
    P.real {ω | twoStateProcess T x ω = 1} ≤ P.real {ω | (T 0 ω : ℝ) ≤ x} := by
  have := h.indep.isProbabilityMeasure
  refine measureReal_mono fun ω hω ↦ ?_
  by_contra hlt
  have h0 : twoStateProcess T x ω = 0 := twoStateProcess_eq_zero_of_lt (by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hx]
    exact lt_of_not_ge hlt)
  simp [h0] at hω

/-- If `T 0 ≤ x`, then either exactly one renewal occurred by `x`, or `T 1 ≤ x`; so the
probability of an odd number of renewals by `x` is at least `P(T 0 ≤ x) - P(T 0 ≤ x) P(T 1 ≤ x)`.
-/
private lemma measureReal_sub_le_measureReal_twoStateProcess_eq_one
    (h : IsTwoStateClock P a b s T) {x : ℝ} (hx : 0 ≤ x) :
    P.real {ω | (T 0 ω : ℝ) ≤ x} - P.real {ω | (T 0 ω : ℝ) ≤ x} * P.real {ω | (T 1 ω : ℝ) ≤ x} ≤
      P.real {ω | twoStateProcess T x ω = 1} := by
  have := h.indep.isProbabilityMeasure
  have hind : P.real ({ω | (T 0 ω : ℝ) ≤ x} ∩ {ω | (T 1 ω : ℝ) ≤ x}) =
      P.real {ω | (T 0 ω : ℝ) ≤ x} * P.real {ω | (T 1 ω : ℝ) ≤ x} := by
    have hi := (h.indep.indepFun (show (0 : ℕ) ≠ 1 by decide)).comp
      measurable_coe_nnreal_real measurable_coe_nnreal_real
    have hset (k : ℕ) : {ω | (T k ω : ℝ) ≤ x} = (NNReal.toReal ∘ T k) ⁻¹' Iic x := by
      ext ω
      simp
    simp only [hset, measureReal_def, hi.measure_inter_preimage_eq_mul (Iic x) (Iic x)
      measurableSet_Iic measurableSet_Iic, ENNReal.toReal_mul]
  have hsub : ∀ᵐ ω ∂P, (T 0 ω : ℝ) ≤ x →
      twoStateProcess T x ω = 1 ∨ ((T 0 ω : ℝ) ≤ x ∧ (T 1 ω : ℝ) ≤ x) := by
    filter_upwards [h.ae_tendsto] with ω hω hle
    have hx' : T 0 ω ≤ x.toNNReal := Real.le_toNNReal_iff_coe_le hx |>.2 hle
    have h1 : 1 ≤ renewalCountNat T x.toNNReal ω :=
      (le_renewalCountNat_iff hω).2 (by simpa [arrival_succ] using hx')
    rcases h1.eq_or_lt with h1 | h2
    · left
      exact twoStateProcess_eq_one_iff.2 (h1 ▸ odd_one)
    · right
      have h2' := (le_renewalCountNat_iff hω).1 h2
      simp only [arrival_succ, arrival_zero, zero_add] at h2'
      exact ⟨hle, (Real.le_toNNReal_iff_coe_le hx).1 (le_trans le_add_self h2')⟩
  have hmono : P.real {ω | (T 0 ω : ℝ) ≤ x} ≤ P.real ({ω | twoStateProcess T x ω = 1} ∪
      ({ω | (T 0 ω : ℝ) ≤ x} ∩ {ω | (T 1 ω : ℝ) ≤ x})) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae (hsub.mono fun _ h ↦ h))
  have := hmono.trans (measureReal_union_le _ _)
  rw [hind] at this
  linarith

/-- **The jump rate.** The probability that the chain started in `s` is in the other state at time
`t` has right derivative at `0` equal to the rate of `s`. Indeed it lies between
`P(T 0 ≤ t) - P(T 0 ≤ t) P(T 1 ≤ t)` and `P(T 0 ≤ t)`. -/
private lemma hasDerivWithinAt_measureReal_eq_one (h : IsTwoStateClock P a b s T) :
    HasDerivWithinAt (fun t ↦ P.real {ω | twoStateProcess T t ω = 1})
      ((![a, b] s : ℝ≥0) : ℝ) (Ici 0) 0 := by
  set α : ℝ := ((![a, b] s : ℝ≥0) : ℝ)
  set β : ℝ := ((![a, b] (s + 1) : ℝ≥0) : ℝ)
  let g (r x : ℝ) : ℝ := 1 - Real.exp (-(r * x))
  have hT0 (x : ℝ) (hx : 0 ≤ x) : P.real {ω | (T 0 ω : ℝ) ≤ x} = g α x := by
    simpa using h.measureReal_le_eq 0 hx
  have hT1 (x : ℝ) (hx : 0 ≤ x) : P.real {ω | (T 1 ω : ℝ) ≤ x} = g β x := by
    simpa using h.measureReal_le_eq 1 hx
  have hg (r : ℝ) : HasDerivAt (g r) r 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).const_mul r).neg.exp.const_sub 1
    simpa [g] using this
  have hupper (x : ℝ) (hx : 0 ≤ x) : P.real {ω | twoStateProcess T x ω = 1} ≤ g α x :=
    hT0 x hx ▸ h.measureReal_twoStateProcess_eq_one_le hx
  have hlower (x : ℝ) (hx : 0 ≤ x) :
      g α x - g α x * g β x ≤ P.real {ω | twoStateProcess T x ω = 1} :=
    hT0 x hx ▸ hT1 x hx ▸ h.measureReal_sub_le_measureReal_twoStateProcess_eq_one hx
  refine TauCeti.hasDerivWithinAt_of_le_of_le
    (((hg α).sub ((hg α).mul (hg β))).hasDerivWithinAt.congr_deriv (by simp [g]))
    (hg α).hasDerivWithinAt ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx using hlower x hx
  · filter_upwards [self_mem_nhdsWithin] with x hx using hupper x hx
  all_goals
    have h1 := hupper 0 le_rfl
    have h2 := hlower 0 le_rfl
    simp only [g, Pi.sub_apply, Pi.mul_apply, mul_zero, neg_zero, Real.exp_zero,
      sub_self] at h1 h2 ⊢
    linarith

/-- The probability of moving from `s` to `j` in time `t` has right derivative at `0` equal to the
`(s, j)` entry of the rate matrix. -/
private lemma hasDerivWithinAt_measureReal (h : IsTwoStateClock P a b s T) (j : Fin 2) :
    HasDerivWithinAt (fun t ↦ P.real {ω | s + twoStateProcess T t ω = j})
      (twoStateGenerator a b s j) (Ici 0) 0 := by
  have := h.indep.isProbabilityMeasure
  have hd := h.hasDerivWithinAt_measureReal_eq_one
  have hmeas (x : ℝ) : MeasurableSet {ω | twoStateProcess T x ω = 1} :=
    measurable_twoStateProcess h.measurable x (measurableSet_singleton 1)
  by_cases hj : j = s
  · subst hj
    have heq (x : ℝ) : P.real {ω | j + twoStateProcess T x ω = j} =
        1 - P.real {ω | twoStateProcess T x ω = 1} := by
      rw [← probReal_compl_eq_one_sub (hmeas x)]
      congr 1
      ext ω
      simp only [mem_ofPred_eq, mem_compl_iff, add_eq_left]
      generalize twoStateProcess T x ω = v
      fin_cases v <;> simp
    simp_rw [heq]
    convert (hd.const_sub 1) using 1
    fin_cases j <;> simp
  · have hj' : j = s + 1 := by fin_cases j <;> fin_cases s <;> simp_all
    subst hj'
    have heq (x : ℝ) : {ω | s + twoStateProcess T x ω = s + 1} =
        {ω | twoStateProcess T x ω = 1} := by
      ext ω
      simp
    simp_rw [heq]
    convert hd using 1
    fin_cases s <;> simp

/-- **The transition probabilities at one time.** The probability that the chain started in `s`
is in the state `j` at time `t ≥ 0` is the `(s, j)` entry of `exp (t • twoStateGenerator a b)`. -/
private lemma measureReal_eq_exp (h : IsTwoStateClock P a b s T) {t : ℝ} (ht : 0 ≤ t)
    (j : Fin 2) :
    P.real {ω | s + twoStateProcess T t ω = j} = exp (t • twoStateGenerator a b) s j := by
  -- Holding times of the chain started in either state, cut out of `T`.
  let C (k : Fin 2) : ℕ → Ω → ℝ≥0 := fun n ↦ T ((k - s).val + n)
  have hC (k : Fin 2) : IsTwoStateClock P a b k (C k) := by
    simpa using h.shift (k - s).val
  let M (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun k j ↦ P.real {ω | k + twoStateProcess (C k) t ω = j}
  have h0 : M 0 = 1 := by
    ext k j
    exact (hC k).measureReal_zero j
  have hadd (t u : ℝ) (ht : 0 ≤ t) (hu : 0 ≤ u) : M (t + u) = M t * M u := by
    ext k j
    simp only [M, Matrix.of_apply, Matrix.mul_apply]
    exact measureReal_add hC k j ht hu
  have hderiv (k j : Fin 2) :
      HasDerivWithinAt (fun t ↦ M t k j) (twoStateGenerator a b k j) (Ici 0) 0 :=
    (hC k).hasDerivWithinAt_measureReal j
  have hcont : ContinuousWithinAt M (Ici 0) 0 :=
    continuousWithinAt_pi.2 fun k ↦ continuousWithinAt_pi.2 fun j ↦
      (hderiv k j).continuousWithinAt
  obtain ⟨Q, hQ, -⟩ := Matrix.existsUnique_forall_eq_exp_smul h0 hadd hcont
  have hQeq : Q = twoStateGenerator a b := by
    ext k j
    exact (uniqueDiffWithinAt_Ici 0).eq_deriv _
      (Matrix.hasDerivWithinAt_apply_zero_of_forall_eq_exp_smul hQ k j) (hderiv k j)
  have hM : P.real {ω | s + twoStateProcess T t ω = j} = M t s j := by
    simp [M, C]
  rw [hM, hQ t ht, hQeq]

/-- The finite-dimensional laws of the chain started in `s`, for times `0 ≤ t₀ ≤ ⋯ ≤ tₙ`. -/
private lemma measureReal_forall_eq (n : ℕ) :
    ∀ {s : Fin 2} {T : ℕ → Ω → ℝ≥0}, IsTwoStateClock P a b s T →
    ∀ (t : Fin (n + 1) → ℝ), 0 ≤ t 0 → Monotone t → ∀ i : Fin (n + 1) → Fin 2,
    P.real {ω | ∀ k, s + twoStateProcess T (t k) ω = i k} =
      exp (t 0 • twoStateGenerator a b) s (i 0) *
        ∏ k : Fin n, exp ((t k.succ - t k.castSucc) • twoStateGenerator a b)
          (i k.castSucc) (i k.succ) := by
  induction n with
  | zero =>
    intro s T h t ht₀ _ i
    simpa [Fin.forall_fin_one] using h.measureReal_eq_exp ht₀ (i 0)
  | succ n ih =>
    intro s T h t ht₀ ht i
    -- Restart at the first observation time `t 0`; the remaining observations are those of the
    -- chain started in `i 0` at the times `t (k + 1) - t 0`.
    let d : ℕ := (i 0 - s).val
    have hd : IsTwoStateClock P a b (i 0) (fun m ↦ T (d + m)) := by
      simpa [d] using h.shift d
    let t' : Fin (n + 1) → ℝ := fun k ↦ t k.succ - t 0
    have ht'₀ : 0 ≤ t' 0 := sub_nonneg.2 (ht (Fin.zero_le _))
    have ht' : Monotone t' := fun k l hkl ↦ sub_le_sub_right (ht (Fin.succ_le_succ_iff.2 hkl)) _
    let G : Set (ℕ → ℝ≥0) :=
      {w | ∀ k, i 0 + twoStateProcess (fun n w ↦ w n) (t' k) w = i k.succ}
    have hG : MeasurableSet G := by
      simp only [G, ofPred_forall]
      exact MeasurableSet.iInter fun k ↦ measurableSet_twoStateProcess_coord _ _ _
    have hevent : {ω | ∀ k, s + twoStateProcess T (t k) ω = i k} =ᵐ[P]
        {ω | s + (renewalCountNat T (t 0).toNNReal ω : Fin 2) = i 0} ∩
          (fun ω n ↦ renewalRestart T (t 0).toNNReal n ω) ⁻¹' G := by
      filter_upwards [ae_all_iff.2 fun k ↦
        h.ae_add_twoStateProcess_add ht₀ (ht'₀.trans (ht' (Fin.zero_le k)))] with ω hω
      simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, G]
      rw [Fin.forall_fin_succ, twoStateProcess_def T (t 0)]
      refine and_congr_right fun h0 ↦ forall_congr' fun k ↦ ?_
      have htk : t k.succ = t 0 + t' k := by simp [t']
      rw [htk, hω k, h0]
    rw [measureReal_congr hevent, h.measureReal_inter_preimage_renewalRestart hd (t 0).toNNReal hG]
    have hfirst : P.real {ω | s + (renewalCountNat T (t 0).toNNReal ω : Fin 2) = i 0} =
        exp (t 0 • twoStateGenerator a b) s (i 0) := by
      simpa [twoStateProcess_def] using h.measureReal_eq_exp ht₀ (i 0)
    have hrest : P.real ((fun ω n ↦ T (d + n) ω) ⁻¹' G) =
        P.real {ω | ∀ k, i 0 + twoStateProcess (fun m ↦ T (d + m)) (t' k) ω = i k.succ} := by
      congr 1
      ext ω
      simp only [mem_preimage, mem_ofPred_eq, G]
      exact forall_congr' fun k ↦ by rw [twoStateProcess_eq_coord (fun m ↦ T (d + m))]
    rw [hfirst, hrest, ih hd t' ht'₀ ht' (fun k ↦ i k.succ), Fin.prod_univ_succ]
    simp only [t', Fin.succ_zero_eq_one, Fin.castSucc_zero, sub_sub_sub_cancel_right,
      Fin.succ_castSucc]

end IsTwoStateClock

/-- **Finite-dimensional laws of the two-state process.** Let the holding times be independent,
exponential of rate `a` at even and of rate `b` at odd indices. For times `0 ≤ t₀ ≤ t₁ ≤ ⋯ ≤ tₙ`
and states `i₀, …, iₙ`, the probability that the two-state process is in `i_k` at time `t_k` for
every `k` is `exp(t₀ Q)_(0 i₀) ∏_k exp((t_(k+1) - t_k) Q)_(i_k i_(k+1))`, where
`Q = twoStateGenerator a b`. -/
theorem measureReal_twoStateProcess_eq {T : ℕ → Ω → ℝ≥0} (hT : ∀ n, Measurable (T n))
    (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure (if Even n then (a : ℝ) else b)) P)
    (n : ℕ) (t : Fin (n + 1) → ℝ) (ht₀ : 0 ≤ t 0) (ht : Monotone t) (i : Fin (n + 1) → Fin 2) :
    P.real {ω | ∀ k, twoStateProcess T (t k) ω = i k} =
      exp (t 0 • twoStateGenerator a b) 0 (i 0) *
        ∏ k : Fin n, exp ((t k.succ - t k.castSucc) • twoStateGenerator a b)
          (i k.castSucc) (i k.succ) := by
  have h : IsTwoStateClock P a b 0 T := by
    refine ⟨hT, hindep, fun m ↦ ?_⟩
    convert hlaw m using 3
    rcases Nat.even_or_odd m with hm | hm
    · have : (m : Fin 2) = 0 := Fin.natCast_eq_zero.2 (even_iff_two_dvd.1 hm)
      simp [this, hm]
    · have : (m : Fin 2) = 1 := by
        rw [Fin.ext_iff, Fin.val_natCast, Nat.odd_iff.1 hm, Fin.val_one]
      simp [this, Nat.not_even_iff_odd.2 hm]
  simpa using h.measureReal_forall_eq n t ht₀ ht i

end TauCeti.Probability
