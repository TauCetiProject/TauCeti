/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Quantitative laws on integer partitions

`TauCeti.PartitionLaw` isolates the three distributional bounds used in the generalized
Łuczak–Pyber criterion. They control pairs of occurrences, subsums and downward deviations
of counts from a multiple of the harmonic mass. Probability normalization is separate.

See Bary-Soroker, Koukoulopoulos and Kozma, *Irreducibility of random polynomials:
general measures*, [Proposition 12.1](https://arxiv.org/abs/2007.14567v3), p. 59.
-/

public section

open MeasureTheory

/-- Integer partitions carry the discrete measurable structure. -/
instance Nat.Partition.instMeasurableSpace (n : ℕ) : MeasurableSpace (Nat.Partition n) := ⊤

namespace TauCeti

noncomputable section

/-- Reciprocal mass of the positive integers selected by `f` through the inclusive cutoff `m`. -/
def harmonicMass (f : ℕ → Bool) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 m, if f k then (k : ℝ)⁻¹ else 0

theorem harmonicMass_def (f : ℕ → Bool) (m : ℕ) :
    harmonicMass f m = ∑ k ∈ Finset.Icc 1 m, if f k then (k : ℝ)⁻¹ else 0 := (rfl)

@[simp] theorem harmonicMass_false (m : ℕ) : harmonicMass (fun _ ↦ false) m = 0 := by
  simp [harmonicMass_def]

@[simp] theorem harmonicMass_zero (f : ℕ → Bool) : harmonicMass f 0 = 0 := by
  simp [harmonicMass_def]

@[simp] theorem harmonicMass_singleton (a m : ℕ) :
    harmonicMass (fun k ↦ decide (k = a)) m =
      if a ∈ Finset.Icc 1 m then (a : ℝ)⁻¹ else 0 := by
  simp [harmonicMass_def]

theorem harmonicMass_nonneg (f : ℕ → Bool) (m : ℕ) : 0 ≤ harmonicMass f m := by
  rw [harmonicMass_def]
  exact Finset.sum_nonneg fun _ _ ↦ by split <;> positivity

/-- Only the indicator values inside the smaller interval need to be compared. -/
theorem harmonicMass_mono {f g : ℕ → Bool} {m n : ℕ} (hmn : m ≤ n)
    (hfg : ∀ k ∈ Finset.Icc 1 m, f k → g k) : harmonicMass f m ≤ harmonicMass g n := by
  rw [harmonicMass_def, harmonicMass_def]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hmn)
    (f := fun k ↦ if g k then (k : ℝ)⁻¹ else 0)
    (fun _ _ _ ↦ by split <;> positivity)).trans' ?_
  refine Finset.sum_le_sum fun k hk ↦ ?_
  by_cases hf : f k
  · simp [hf, hfg k hk hf]
  · simp only [ite_eq_right hf]
    split <;> positivity

end

/-- Pair, subsum and lower-tail estimates for a measure on partitions of `n`.
The pair condition counts two occurrences even on the diagonal. -/
structure PartitionLaw (n : ℕ) (ν : MeasureTheory.Measure (Nat.Partition n))
    (C t κ δ : ℝ) : Prop where
  constant : 1 ≤ C
  t_pos : 0 < t
  t_lt_one : t < 1
  kappa_pos : 0 < κ
  kappa_le_one : κ ≤ 1
  delta_pos : 0 < δ
  delta_le : δ ≤ 1 / 10
  pair : ∀ k l : ℕ, 2 ≤ k → 2 ≤ l → (k : ℝ) ≤ n / 4 → (l : ℝ) ≤ n / 4 →
    ν.real {ρ | ({k, l} : Multiset ℕ) ≤ ρ.parts} ≤ C / ((k : ℝ) * l)
  subset : ∀ k : ℕ, (n : ℝ) ^ (1 - δ / 2) ≤ k → (k : ℝ) ≤ n / 2 →
    ν.real {ρ | ∃ u ≤ ρ.parts, u.sum = k} ≤ C * (k : ℝ) ^ (-δ)
  lower : ∀ (f : ℕ → Bool) (m : ℕ), 1 ≤ m → (m : ℝ) ≤ n / Real.log n →
    ν.real {ρ | ((ρ.parts.filter (fun (k : ℕ) => k ≤ m ∧ f k = true)).card : ℝ) ≤
      t * harmonicMass f m} ≤ C * Real.exp (-κ * harmonicMass f m)

namespace PartitionLaw

variable {n : ℕ} {ν : Measure (Nat.Partition n)} {C D t κ κ' δ : ℝ}

/-- The diagonal of the pair estimate bounds the chance of a repeated part. -/
theorem measureReal_two_le_count_le (h : PartitionLaw n ν C t κ δ)
    {k : ℕ} (hk : 2 ≤ k) (hkn : (k : ℝ) ≤ n / 4) :
    ν.real {ρ | 2 ≤ ρ.parts.count k} ≤ C / (k : ℝ) ^ 2 := by
  simpa [Multiset.le_count_iff_replicate_le, Multiset.replicate_succ, sq] using
    h.pair k k hk hk hkn hkn

/-- Increasing the common constant preserves the three estimates. -/
theorem mono_const (h : PartitionLaw n ν C t κ δ) (hCD : C ≤ D) :
    PartitionLaw n ν D t κ δ where
  constant := h.constant.trans hCD
  pair k l hk hl hkn hln := (h.pair k l hk hl hkn hln).trans
    (div_le_div_of_nonneg_right hCD (by positivity))
  subset k hk hkn := (h.subset k hk hkn).trans (mul_le_mul_of_nonneg_right hCD (by positivity))
  lower f m hm hmn := (h.lower f m hm hmn).trans (mul_le_mul_of_nonneg_right hCD (by positivity))
  __ := h

/-- Decreasing the positive decay exponent weakens the lower-tail estimate. -/
theorem anti_kappa (h : PartitionLaw n ν C t κ δ) (hpos : 0 < κ') (hle : κ' ≤ κ) :
    PartitionLaw n ν C t κ' δ where
  kappa_pos := hpos
  kappa_le_one := hle.trans h.kappa_le_one
  lower f m hm hmn := (h.lower f m hm hmn).trans <|
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr <|
      mul_le_mul_of_nonneg_right (neg_le_neg hle) (harmonicMass_nonneg f m))
      (zero_le_one.trans h.constant)
  __ := h

end PartitionLaw

end TauCeti
