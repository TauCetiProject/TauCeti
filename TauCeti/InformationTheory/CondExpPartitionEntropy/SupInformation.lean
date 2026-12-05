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
import TauCeti.InformationTheory.CondExpPartitionEntropy.CountableLabel
import TauCeti.MeasureTheory.Integral.Lebesgue.Encard
import TauCeti.MeasureTheory.Measure.Real

/-!
# The supremum of conditional information has finite lower integral

Let `a : X → ι` be a label with finitely many values and measurable atoms, and let `ℱ` be a
filtration. The conditional information of `a` at `x` given `ℱ n` is
`I_n x = atomInformation (ENNReal.ofReal (condAtomProb μ (ℱ n) a (a x) x))`, the information
`-log p` of the conditional probability `p` of the atom of `a` containing `x`, with value `∞` at
`p = 0`. Its supremum over `n` has finite lower integral, at most
`card ι * (1 - exp (-1))⁻¹ * μ univ` (`TauCeti.lintegral_iSup_condInformation_le`).

The supremum exceeds `m` only where some conditional probability drops below `exp (-m)`, which
by the maximal inequality `TauCeti.measure_setOf_exists_condAtomProb_lt_le` happens on a set of
measure at most `card ι * exp (-m) * μ univ`. Bounding a function by the number of natural
numbers below it and summing the geometric series gives the bound
(`MeasureTheory.lintegral_le_tsum_measure_natCast_lt`). No measurability of the supremum is
needed: the level sets are replaced by measurable hulls of the same measure. This finite lower
integral of the supremum is the domination step of the martingale proof of the
Shannon–McMillan–Breiman theorem.

## Main definitions

* `TauCeti.condInformation μ m a x`: the conditional information of the label `a` at `x` given
  the σ-algebra `m`.

## Main results

* `TauCeti.condInformation_of_pos`, `TauCeti.condInformation_eq_top_iff`: the conditional
  information is `-log p` for `p > 0`, and is `∞` exactly when `p ≤ 0`.
* `TauCeti.ae_atomInformation_inter_eq_add_condInformation`: the chain rule for information,
  `-log μ(A ∩ B) = -log μ(B) + condInformation μ σ(b) a` almost everywhere on the atoms `A` of `a`
  and `B` of a countable label `b`.
* `TauCeti.measurable_condInformation`: the conditional information is measurable.
* `TauCeti.measure_lt_iSup_condInformation_le`: the supremum exceeds `λ ≥ 0` on a set of measure
  at most `card ι * exp (-λ) * μ univ`.
* `TauCeti.lintegral_iSup_condInformation_le`: the lower integral bound on the supremum.
* `TauCeti.lintegral_iSup_condInformation_lt_top`: for a finite measure the supremum has finite
  lower integral.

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

/-- Where the conditional probability `p` of the atom is positive, the conditional information is
`-log p`. -/
theorem condInformation_of_pos {m : MeasurableSpace X} {a : X → ι} {x : X}
    (h : 0 < condAtomProb μ m a (a x) x) :
    condInformation μ m a x = ENNReal.ofReal (-log (condAtomProb μ m a (a x) x)) := by
  rw [condInformation_def, atomInformation_ofReal_of_pos h]

/-- Where the conditional probability of the atom is not positive, the conditional information
is `∞`. -/
theorem condInformation_of_nonpos {m : MeasurableSpace X} {a : X → ι} {x : X}
    (h : condAtomProb μ m a (a x) x ≤ 0) : condInformation μ m a x = ∞ := by
  rw [condInformation_def, atomInformation_ofReal_of_nonpos h]

/-- The conditional information is `∞` exactly where the conditional probability of the atom is
not positive. -/
@[simp]
theorem condInformation_eq_top_iff {m : MeasurableSpace X} {a : X → ι} {x : X} :
    condInformation μ m a x = ∞ ↔ condAtomProb μ m a (a x) x ≤ 0 := by
  rw [condInformation_def, atomInformation_eq_top_iff, ENNReal.ofReal_eq_zero]

/-- **Chain rule for information.** For a probability measure, a label `a` with measurable atoms
and a measurable countable label `b`, almost everywhere the information of the atom
`a ⁻¹' {a x} ∩ b ⁻¹' {b x}` of the join is the information of the atom `b ⁻¹' {b x}` plus the
conditional information of `a` given the σ-algebra generated by `b`. -/
theorem ae_atomInformation_inter_eq_add_condInformation {κ : Type*} [IsProbabilityMeasure μ]
    [mκ : MeasurableSpace κ] [MeasurableSingletonClass κ] [Countable κ] {b : X → κ}
    (hb : Measurable b) {a : X → ι} (ha : ∀ i, MeasurableSet (a ⁻¹' {i})) :
    ∀ᵐ x ∂μ, atomInformation (μ (a ⁻¹' {a x} ∩ b ⁻¹' {b x})) =
      atomInformation (μ (b ⁻¹' {b x})) + condInformation μ (mκ.comap b) a x := by
  filter_upwards [ae_measureReal_preimage_ne_zero (μ := μ) (b := b)] with x hx
  have hB0 : μ (b ⁻¹' {b x}) ≠ 0 := fun h ↦ hx (by simp [Measure.real, h])
  have hq : ENNReal.ofReal (μ.real (a ⁻¹' {a x} ∩ b ⁻¹' {b x}) / μ.real (b ⁻¹' {b x})) =
      μ (a ⁻¹' {a x} ∩ b ⁻¹' {b x}) / μ (b ⁻¹' {b x}) := by
    rw [ENNReal.ofReal_div_of_pos (measureReal_nonneg.lt_of_ne' hx), ofReal_measureReal,
      ofReal_measureReal]
  rw [condInformation_def, condAtomProb_comap_eq hb (ha _).nullMeasurableSet hx, hq,
    ← atomInformation_mul prob_le_one ?_, ENNReal.mul_div_cancel hB0 (measure_ne_top _ _)]
  exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact measure_mono inter_subset_right)

/-- The conditional information agrees on the atom `a ⁻¹' {i}` with the information of the
conditional probability of that atom. -/
theorem condInformation_of_mem {m : MeasurableSpace X} {a : X → ι} {i : ι} {x : X}
    (hx : x ∈ a ⁻¹' {i}) :
    condInformation μ m a x = atomInformation (ENNReal.ofReal (condAtomProb μ m a i x)) := by
  rw [condInformation_def, show a x = i from hx]

/-- The information of the conditional probability of an atom is measurable, for a
sub-σ-algebra `m`. -/
theorem measurable_atomInformation_condAtomProb {m : MeasurableSpace X} (a : X → ι) (i : ι) :
    Measurable[m] fun x ↦ atomInformation (ENNReal.ofReal (condAtomProb μ m a i x)) :=
  measurable_atomInformation.comp
    (ENNReal.measurable_ofReal.comp (stronglyMeasurable_condAtomProb a i).measurable)

/-- For a label with countably many values and measurable atoms, the conditional information
given a sub-σ-algebra `m` is measurable. -/
theorem measurable_condInformation [Countable ι] {m : MeasurableSpace X} (hm : m ≤ mX)
    {a : X → ι} (ha : ∀ i, MeasurableSet[mX] (a ⁻¹' {i})) :
    Measurable[mX] (condInformation μ m a) := by
  intro s hs
  have : condInformation μ m a ⁻¹' s = ⋃ i, a ⁻¹' {i} ∩
      (fun x ↦ atomInformation (ENNReal.ofReal (condAtomProb μ m a i x))) ⁻¹' s := by
    ext x
    simp [condInformation_def]
  rw [this]
  exact MeasurableSet.iUnion fun i ↦
    (ha i).inter ((measurable_atomInformation_condAtomProb (μ := μ) a i).mono hm le_rfl hs)

/-- The conditional information exceeds `λ ≥ 0` only where the conditional probability of the
atom is below `exp (-λ)`. -/
theorem condAtomProb_lt_exp_neg_of_lt_condInformation {m : MeasurableSpace X} {a : X → ι}
    {x : X} {t : ℝ} (ht : 0 ≤ t) (h : ENNReal.ofReal t < condInformation μ m a x) :
    condAtomProb μ m a (a x) x < exp (-t) := by
  set p := condAtomProb μ m a (a x) x
  rcases le_or_gt p 0 with hp | hp
  · exact hp.trans_lt (exp_pos _)
  rw [condInformation_of_pos hp, ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht] at h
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

/-- **The supremum of the conditional information has finite lower integral.** For a label `a`
with finitely many values and measurable atoms and a filtration `ℱ`, the supremum over `n` of the
conditional information given `ℱ n` has lower integral at most
`card ι * (1 - exp (-1))⁻¹ * μ univ`. No measurability of the supremum is claimed or needed. -/
theorem lintegral_iSup_condInformation_le [IsFiniteMeasure μ] [Fintype ι] {a : X → ι}
    (ha : ∀ i, MeasurableSet (a ⁻¹' {i})) (ℱ : Filtration ℕ mX) :
    ∫⁻ x, ⨆ n, condInformation μ (ℱ n) a x ∂μ ≤
      Fintype.card ι * (1 - ENNReal.ofReal (exp (-1)))⁻¹ * μ univ := by
  have hexp (m : ℕ) : ENNReal.ofReal (exp (-(m : ℝ))) = ENNReal.ofReal (exp (-1)) ^ m := by
    rw [← ENNReal.ofReal_pow (exp_pos _).le, ← exp_natCast_mul, mul_neg_one]
  calc ∫⁻ x, ⨆ n, condInformation μ (ℱ n) a x ∂μ
        ≤ ∑' m : ℕ, μ {x | (m : ℝ≥0∞) < ⨆ n, condInformation μ (ℱ n) a x} :=
          lintegral_le_tsum_measure_natCast_lt μ _
    _ ≤ ∑' m : ℕ, Fintype.card ι * ENNReal.ofReal (exp (-1)) ^ m * μ univ := by
        refine tsum_le_tsum fun m ↦ ?_
        rw [← hexp m, ← ENNReal.ofReal_natCast]
        exact measure_lt_iSup_condInformation_le ha ℱ (Nat.cast_nonneg m)
    _ = Fintype.card ι * (1 - ENNReal.ofReal (exp (-1)))⁻¹ * μ univ := by
        simp_rw [mul_comm _ (μ univ), ← mul_assoc, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]

/-- For a finite measure, the supremum of the conditional information over a filtration has
finite lower integral. -/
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
