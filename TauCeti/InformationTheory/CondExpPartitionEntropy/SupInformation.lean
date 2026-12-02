/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.CondExpPartitionEntropy.MaximalInequality
public import TauCeti.InformationTheory.ConditionalLabelEntropy
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The supremum of conditional information is integrable

Let `a : X → ι` be a label with finitely many values and measurable atoms, and let `ℱ` be a
filtration. The conditional information of `a` at `x` given `ℱ n` is
`I_n x = atomInformation (condAtomProb μ (ℱ n) a (a x) x)`, the information `-log p` of the
conditional probability `p` of the atom of `a` containing `x`, with value `∞` at `p = 0`. Its
supremum over `n` has finite integral, at most `card ι * (1 - exp (-1))⁻¹ * μ univ`
(`TauCeti.lintegral_iSup_condInformation_le`).

The supremum exceeds `m` only where some conditional probability drops below `exp (-m)`, which
by the maximal inequality `TauCeti.measure_setOf_exists_condAtomProb_lt_le` happens on a set of
measure at most `card ι * exp (-m) * μ univ`. Bounding a function by the number of natural
numbers below it and summing the geometric series gives the bound. No measurability of the
supremum is needed: the level sets are replaced by measurable hulls of the same measure. The
integrability of the supremum is the domination step of the martingale proof of the
Shannon–McMillan–Breiman theorem.

## Main definitions

* `TauCeti.condInformation μ m a x`: the conditional information of the label `a` at `x` given
  the σ-algebra `m`.

## Main results

* `TauCeti.measure_lt_iSup_condInformation_le`: the supremum exceeds `λ ≥ 0` on a set of measure
  at most `card ι * exp (-λ) * μ univ`.
* `TauCeti.lintegral_iSup_condInformation_le`: the integral bound on the supremum.
* `TauCeti.lintegral_iSup_condInformation_lt_top`: for a finite measure the supremum has finite
  integral.

## References

* K. L. Chung, *A note on the ergodic theorem of information theory*, Ann. Math. Statist. 32
  (1961), 612–614, the maximal lemma.
* O. Sarig, *Lecture Notes on Ergodic Theory* (author notes dated 3 April 2023), proof of
  Theorem 4.3.
-/

public section

open MeasureTheory Set Real
open scoped ENNReal

namespace TauCeti

variable {X ι : Type*} {mX : MeasurableSpace X} {μ : Measure X}

/-- The *conditional information* of a label `a` at `x` given a σ-algebra `m`: the information
`-log p` of the conditional probability `p = condAtomProb μ m a (a x) x` of the atom of `a`
containing `x`, with value `∞` at `p = 0` (and for negative representatives). -/
noncomputable def condInformation (μ : Measure X) (m : MeasurableSpace X) (a : X → ι) (x : X) :
    ℝ≥0∞ :=
  atomInformation (ENNReal.ofReal (condAtomProb μ m a (a x) x))

theorem condInformation_def (μ : Measure X) (m : MeasurableSpace X) (a : X → ι) (x : X) :
    condInformation μ m a x = atomInformation (ENNReal.ofReal (condAtomProb μ m a (a x) x)) :=
  (rfl)

/-- The conditional information exceeds `λ ≥ 0` only where the conditional probability of the
atom is below `exp (-λ)`. -/
theorem condAtomProb_lt_exp_neg_of_lt_condInformation {m : MeasurableSpace X} {a : X → ι}
    {x : X} {t : ℝ} (ht : 0 ≤ t) (h : ENNReal.ofReal t < condInformation μ m a x) :
    condAtomProb μ m a (a x) x < exp (-t) := by
  set p := condAtomProb μ m a (a x) x
  rcases le_or_gt p 0 with hp | hp
  · exact hp.trans_lt (exp_pos _)
  rw [condInformation_def, atomInformation_of_ne_zero (ENNReal.ofReal_pos.2 hp).ne',
    ENNReal.toReal_ofReal hp.le, ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht] at h
  rw [← log_lt_iff_lt_exp hp]
  linarith

/-- **The supremum of the conditional information has exponential tails.** For a label `a` with
finitely many values and measurable atoms, a filtration `ℱ` and `λ ≥ 0`, the set where the
conditional information given some `ℱ n` exceeds `λ` has measure at most
`card ι * exp (-λ) * μ univ`. -/
theorem measure_lt_iSup_condInformation_le [IsFiniteMeasure μ] [Fintype ι] {a : X → ι}
    (ha : ∀ i, MeasurableSet (a ⁻¹' {i})) (ℱ : Filtration ℕ mX) {t : ℝ} (ht : 0 ≤ t) :
    μ {x | ENNReal.ofReal t < ⨆ n, condInformation μ (ℱ n) a x} ≤
      Fintype.card ι * ENNReal.ofReal (exp (-t)) * μ univ := by
  refine (measure_mono fun x hx ↦ ?_).trans (measure_setOf_exists_condAtomProb_lt_le ha ℱ _)
  have hx' : ENNReal.ofReal t < ⨆ n, condInformation μ (ℱ n) a x := hx
  obtain ⟨n, hn⟩ := lt_iSup_iff.1 hx'
  exact ⟨n, condAtomProb_lt_exp_neg_of_lt_condInformation ht hn⟩

/-- An extended nonnegative number is at most the number of natural numbers below it. -/
private theorem le_tsum_indicator_natCast_lt {f : X → ℝ≥0∞} {s : ℕ → Set X}
    (hs : ∀ m : ℕ, {x | (m : ℝ≥0∞) < f x} ⊆ s m) (x : X) :
    f x ≤ ∑' m : ℕ, (s m).indicator 1 x := by
  have hmem {m : ℕ} (hm : (m : ℝ≥0∞) < f x) : (s m).indicator (1 : X → ℝ≥0∞) x = 1 :=
    indicator_of_mem (hs m hm) 1
  rcases eq_or_ne (f x) ∞ with htop | htop
  · rw [htop, top_le_iff]
    calc ∑' m : ℕ, (s m).indicator 1 x = ∑' _m : ℕ, (1 : ℝ≥0∞) :=
          tsum_congr fun m ↦ hmem (htop ▸ ENNReal.natCast_lt_top m)
      _ = ∞ := ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
  -- Every `m < ⌈f x⌉₊` lies below `f x`, so the sum is at least `⌈f x⌉₊ ≥ f x`.
  set N := ⌈(f x).toReal⌉₊
  calc f x = ENNReal.ofReal (f x).toReal := (ENNReal.ofReal_toReal htop).symm
    _ ≤ (N : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal (Nat.le_ceil _)
    _ = ∑ m ∈ Finset.range N, (s m).indicator 1 x := by
        rw [Finset.sum_congr rfl fun m hm ↦ hmem ?_]
        · simp
        · rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_natCast]
          exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Nat.cast_nonneg m)).2
            (Nat.lt_ceil.1 (Finset.mem_range.1 hm))
    _ ≤ ∑' m : ℕ, (s m).indicator 1 x := sum_le_tsum _

/-- **The supremum of the conditional information is integrable.** For a label `a` with finitely
many values and measurable atoms and a filtration `ℱ`, the supremum over `n` of the conditional
information given `ℱ n` has integral at most `card ι * (1 - exp (-1))⁻¹ * μ univ`. -/
theorem lintegral_iSup_condInformation_le [IsFiniteMeasure μ] [Fintype ι] {a : X → ι}
    (ha : ∀ i, MeasurableSet (a ⁻¹' {i})) (ℱ : Filtration ℕ mX) :
    ∫⁻ x, ⨆ n, condInformation μ (ℱ n) a x ∂μ ≤
      Fintype.card ι * (1 - ENNReal.ofReal (exp (-1)))⁻¹ * μ univ := by
  set F : X → ℝ≥0∞ := fun x ↦ ⨆ n, condInformation μ (ℱ n) a x
  set s : ℕ → Set X := fun m ↦ toMeasurable μ {x | (m : ℝ≥0∞) < F x}
  have hexp (m : ℕ) : ENNReal.ofReal (exp (-(m : ℝ))) = ENNReal.ofReal (exp (-1)) ^ m := by
    rw [← ENNReal.ofReal_pow (exp_pos _).le, ← exp_natCast_mul, mul_neg_one]
  calc ∫⁻ x, F x ∂μ ≤ ∫⁻ x, ∑' m : ℕ, (s m).indicator 1 x ∂μ :=
        lintegral_mono fun x ↦ le_tsum_indicator_natCast_lt (fun m ↦ subset_toMeasurable _ _) x
    _ = ∑' m : ℕ, μ (s m) := by
        rw [lintegral_tsum fun m ↦
          (measurable_one.indicator (measurableSet_toMeasurable _ _)).aemeasurable]
        exact tsum_congr fun m ↦ lintegral_indicator_one (measurableSet_toMeasurable _ _)
    _ ≤ ∑' m : ℕ, Fintype.card ι * ENNReal.ofReal (exp (-1)) ^ m * μ univ := by
        refine tsum_le_tsum fun m ↦ ?_
        rw [measure_toMeasurable, ← hexp m, ← ENNReal.ofReal_natCast]
        exact measure_lt_iSup_condInformation_le ha ℱ (Nat.cast_nonneg m)
    _ = Fintype.card ι * (1 - ENNReal.ofReal (exp (-1)))⁻¹ * μ univ := by
        simp_rw [mul_comm _ (μ univ), ← mul_assoc, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]

/-- For a finite measure, the supremum of the conditional information over a filtration has
finite integral. -/
theorem lintegral_iSup_condInformation_lt_top [IsFiniteMeasure μ] [Finite ι] {a : X → ι}
    (ha : ∀ i, MeasurableSet (a ⁻¹' {i})) (ℱ : Filtration ℕ mX) :
    ∫⁻ x, ⨆ n, condInformation μ (ℱ n) a x ∂μ < ∞ := by
  have := Fintype.ofFinite ι
  refine (lintegral_iSup_condInformation_le ha ℱ).trans_lt ?_
  have h₁ : ENNReal.ofReal (exp (-1)) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (exp_pos _).le).2
      (exp_lt_one_iff.2 (by norm_num))
  refine ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) ?_)
    (measure_lt_top μ univ)
  exact ENNReal.inv_lt_top.2 (tsub_pos_of_lt h₁)

end TauCeti
