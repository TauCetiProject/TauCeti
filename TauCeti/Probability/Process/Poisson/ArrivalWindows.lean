/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.Poisson.JumpTimes
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Poisson.Tail
import TauCeti.Probability.Process.HittingTime.Monotone

/-!
# Joint arrival probabilities of a filtered Poisson process

For ordered disjoint windows `(a i, b i]`, we compute the probability that arrival `i`
falls in its window for every `i ≤ k`, numbering arrivals from zero. Each earlier window
must contain exactly one arrival and each gap none. The final window may contain any
positive number of arrivals. Adjacent windows may share an endpoint.

## References

* P. E. Protter, *Stochastic Integration and Differential Equations*, Chapter I, §3.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal

namespace TauCeti.Probability.IsFilteredPoissonProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {α : ℝ≥0} {M : ℝ≥0 → Ω → ℕ} {P : Measure Ω}

/-- On a past event where the count is `k`, the future count is distributed as `k` plus
a Poisson increment. The formula also applies to null events. -/
theorem measureReal_inter_eval_mem
    (h : IsFilteredPoissonProcess ℱ α (fun t ω ↦ (M t ω : ℝ)) P) {s t : ℝ≥0} (hst : s ≤ t)
    {A : Set Ω} (hA : MeasurableSet[ℱ s] A) {k : ℕ} (hk : ∀ ω ∈ A, M s ω = k)
    (S : Set ℕ) :
    P.real (A ∩ M t ⁻¹' S) =
      P.real A * (poissonMeasure (α * (t - s))).real {j | k + j ∈ S} := by
  let X := (fun ω ↦ (M t ω : ℝ)) - (fun ω ↦ (M s ω : ℝ))
  let B := (fun x : ℝ ↦ ⌊x + k⌋₊) ⁻¹' S
  have hB : MeasurableSet B := (measurable_id.add_const (k : ℝ)).nat_floor .of_discrete
  have he : A ∩ M t ⁻¹' S = A ∩ X ⁻¹' B := by
    ext ω
    by_cases hω : ω ∈ A
    · simp [X, B, hω, hk ω hω]
    · simp [hω]
  have hi := (Indep_iff _ _ _).mp (h.indep_sub hst).symm A (X ⁻¹' B) hA ⟨B, hB, rfl⟩
  have hmap : P.real (X ⁻¹' B) = (poissonMeasure (α * (t - s))).real {j | k + j ∈ S} := by
    rw [← map_measureReal_apply ((h.measurable t).sub (h.measurable s)) hB,
      (h.hasLaw_sub hst).map_eq, map_measureReal_apply (by fun_prop) hB]
    congr 1
    ext j
    simp [B, ← Nat.cast_add, add_comm j k]
  rw [he, ← hmap]
  simp only [measureReal_def, hi, ENNReal.toReal_mul]

variable {a b : ℕ → ℝ≥0}

/-- Counts recording the first `k` completed windows and the empty gaps through `a k`. -/
private def history (M : ℝ≥0 → Ω → ℕ) (a b : ℕ → ℝ≥0) (k : ℕ) : Set Ω :=
  {ω | (∀ i < k, M (a i) ω = i ∧ M (b i) ω = i + 1) ∧ M (a k) ω = k}

private theorem history_succ (M : ℝ≥0 → Ω → ℕ) (a b : ℕ → ℝ≥0) (k : ℕ) :
    history M a b (k + 1) =
      (history M a b k ∩ M (b k) ⁻¹' {k + 1}) ∩ M (a (k + 1)) ⁻¹' {k + 1} := by
  ext ω
  simp only [history, mem_ofPred_eq, Nat.forall_lt_succ_right, mem_inter_iff, mem_preimage,
    mem_singleton_iff, and_assoc]

private theorem measureReal_history
    (h : IsFilteredPoissonProcess ℱ α (fun t ω ↦ (M t ω : ℝ)) P) (k : ℕ)
    (hab : ∀ i < k, a i ≤ b i) (hba : ∀ i < k, b i ≤ a (i + 1)) :
    MeasurableSet[ℱ (a k)] (history M a b k) ∧
      P.real (history M a b k) = (α : ℝ) ^ k *
        (∏ i ∈ Finset.range k, ((b i : ℝ) - a i)) * exp (-(α * a k)) := by
  induction k with
  | zero =>
    have he : history M a b 0 = M (a 0) ⁻¹' {0} := by ext; simp [history]
    rw [he]
    refine ⟨h.adapted_nat _ .of_discrete, ?_⟩
    rw [← map_measureReal_apply (h.measurable_eval_nat _) .of_discrete,
      (h.hasLaw_eval_nat _).map_eq, poissonMeasure_real_singleton_zero]
    simp
  | succ k ih =>
    obtain ⟨hm, hp⟩ := ih (fun i hi ↦ hab i (by omega)) (fun i hi ↦ hba i (by omega))
    have hs := hab k (by omega)
    have ht := hba k (by omega)
    have hm' : MeasurableSet[ℱ (b k)] (history M a b k ∩ M (b k) ⁻¹' {k + 1}) :=
      (ℱ.mono hs _ hm).inter (h.adapted_nat _ .of_discrete)
    rw [history_succ]
    refine ⟨(ℱ.mono ht _ hm').inter (h.adapted_nat _ .of_discrete), ?_⟩
    rw [h.measureReal_inter_eval_mem ht hm' (k := k + 1) (fun _ hω ↦ hω.2),
      h.measureReal_inter_eval_mem hs hm (k := k) (fun _ hω ↦ hω.2), hp]
    have h₁ : {j : ℕ | k + j ∈ ({k + 1} : Set ℕ)} = {1} := by ext; simp
    have h₀ : {j : ℕ | k + 1 + j ∈ ({k + 1} : Set ℕ)} = {0} := by ext; simp
    rw [h₁, h₀, poissonMeasure_real_singleton_zero, poissonMeasure_real_singleton,
      Finset.prod_range_succ, pow_succ]
    simp only [NNReal.coe_mul, NNReal.coe_sub hs, NNReal.coe_sub ht,
      Nat.factorial_one, Nat.cast_one, div_one]
    rw [show -((α : ℝ) * a (k + 1)) = -(α * a k) + -(α * ((b k : ℝ) - a k)) +
      -(α * ((a (k + 1) : ℝ) - b k)) by ring, exp_add, exp_add]
    ring

private theorem hittingAfter_mem_windows_iff {ω : Ω} (hm : Monotone (M · ω))
    (hrc : IsRightContinuous (M · ω)) (k : ℕ) (hba : ∀ i < k, b i ≤ a (i + 1)) :
    (∀ i ≤ k, Function.hittingAfter (M · ω) (Ici (i + 1)) 0 ∈
      Ioc (a i : WithTop ℝ≥0) (b i)) ↔ ω ∈ history M a b k ∩ M (b k) ⁻¹' Ioi k := by
  simp only [mem_Ioc, ← @not_le (WithTop ℝ≥0) _,
    hm.hittingAfter_le_iff hrc isClosed_Ici (IsUpperSet.Ici _),
    zero_le, true_and, mem_Ici, history, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Ioi]
  constructor
  · intro hw
    have ha (i : ℕ) (hi : i ≤ k) : M (a i) ω = i := by
      have hu := (hw i hi).1
      cases i with
      | zero => omega
      | succ j =>
        have hl : j + 1 ≤ M (a (j + 1)) ω := (hw j (by omega)).2.trans (hm (hba j hi))
        omega
    refine ⟨⟨fun i hi ↦ ⟨ha i hi.le, ?_⟩, ha k le_rfl⟩, (hw k le_rfl).2⟩
    exact le_antisymm ((hm (hba i hi)).trans_eq (ha _ hi)) (hw i hi.le).2
  · rintro ⟨⟨hw, hk⟩, hlast⟩ i hi
    rcases hi.eq_or_lt with rfl | hi
    · omega
    · obtain ⟨ha, hb⟩ := hw i hi
      omega

/-- Joint probability that each of the first `k + 1` arrivals falls in its prescribed
half-open window, for ordered, nonoverlapping windows. Permits zero rate, zero-length
windows and an arbitrary filtration. -/
theorem measureReal_forall_hittingAfter_Ici_mem_Ioc
    (h : IsFilteredPoissonProcess ℱ α (fun t ω ↦ (M t ω : ℝ)) P)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous (M · ω)) (k : ℕ)
    (hab : ∀ i ≤ k, a i ≤ b i) (hba : ∀ i < k, b i ≤ a (i + 1)) :
    P.real {ω | ∀ i ≤ k, Function.hittingAfter (M · ω) (Ici (i + 1)) 0 ∈
      Ioc (a i : WithTop ℝ≥0) (b i)} =
      (α : ℝ) ^ k * (∏ i ∈ Finset.range k, ((b i : ℝ) - a i)) *
        (exp (-(α * a k)) - exp (-(α * b k))) := by
  have he : {ω | ∀ i ≤ k, Function.hittingAfter (M · ω) (Ici (i + 1)) 0 ∈
      Ioc (a i : WithTop ℝ≥0) (b i)} =ᵐ[P] history M a b k ∩ M (b k) ⁻¹' Ioi k := by
    filter_upwards [h.ae_monotone_of_isRightContinuous hrc, hrc] with ω hm hc
    exact hittingAfter_mem_windows_iff hm hc k hba
  obtain ⟨hm, hp⟩ := h.measureReal_history k (fun i hi ↦ hab i hi.le) hba
  have hk := hab k le_rfl
  have hpos : {j : ℕ | k + j ∈ Ioi k} = {j | 0 < j} := by ext; simp
  rw [measureReal_congr he, h.measureReal_inter_eval_mem hk hm (k := k) (fun _ hω ↦ hω.2),
    hp, hpos, poissonMeasure_real_tail_zero, NNReal.coe_mul, NNReal.coe_sub hk,
    show -((α : ℝ) * b k) = -(α * a k) + -(α * ((b k : ℝ) - a k)) by ring, exp_add]
  ring

end TauCeti.Probability.IsFilteredPoissonProcess
