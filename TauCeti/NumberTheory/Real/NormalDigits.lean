/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Real.OfDigits
import TauCeti.Dynamics.Ergodic.AddCircle.Basic
public import TauCeti.MeasureTheory.Measure.Lebesgue.DigitCylinder

/-!
# Borel normality in every integer base

We count overlapping blocks of canonical digits at all starts below the cutoff. The last
block may extend beyond it. Half-open cylinders give exact agreement with fractional
parts of dilates, even at terminating expansions. The pointwise ergodic theorem on
the unit circle gives the frequency of each cylinder. Intersecting the resulting
full-measure sets over all words and bases gives simultaneous normality.

Glasscock, Merriman, Robertson and Smyth develop the digit-shift correspondence in
Lesson 1 and the ergodic visit-frequency argument in Lesson 5 (Theorem 11). The proof
here extends their ternary single-digit example to overlapping words of every finite
length in every integer base at least two.
-/

public section

open Filter Set MeasureTheory
open scoped Topology

namespace Real

variable {b k : ℕ} [NeZero b] {x : ℝ}

/-- Positions below the cutoff where every digit agrees with the given word.
Letters of a matching word may occur beyond the cutoff. -/
noncomputable def digitBlockStarts (x : ℝ) (w : Fin k → Fin b) (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter fun j ↦ ∀ i, digits x b (j + i.val) = w i

/-- The occurrence set is the range filtered by agreement at every word index. -/
theorem digitBlockStarts_def (x : ℝ) (w : Fin k → Fin b) (n : ℕ) :
    x.digitBlockStarts w n =
      (Finset.range n).filter fun j ↦ ∀ i, digits x b (j + i.val) = w i := by
  rw [digitBlockStarts]

/-- A start is below the cutoff and matches each letter. -/
@[simp] theorem mem_digitBlockStarts {w : Fin k → Fin b} {n j : ℕ} :
    j ∈ x.digitBlockStarts w n ↔ j < n ∧ ∀ i, digits x b (j + i.val) = w i := by
  simp [digitBlockStarts_def]

open Classical TauCeti.NormalDigits in
/-- For a nonnegative input, block starts are exactly the visits of the dilated
fractional parts to the word's half-open cylinder. -/
theorem digitBlockStarts_eq_filter_fract_pow_mul_mem_cylinder (hx : 0 ≤ x)
    (w : Fin k → Fin b) (n : ℕ) :
    x.digitBlockStarts w n =
      (Finset.range n).filter fun j ↦ Int.fract ((b : ℝ) ^ j * x) ∈ cylinder w := by
  classical
  ext j
  rw [mem_digitBlockStarts, Finset.mem_filter, Finset.mem_range,
    fract_pow_mul_mem_cylinder_iff hx w j]

/-- The empty word matches at every starting position. -/
@[simp] theorem digitBlockStarts_empty_word (x : ℝ) (w : Fin 0 → Fin b) (n : ℕ) :
    x.digitBlockStarts w n = Finset.range n := by
  simp [digitBlockStarts_def]

/-- The empty word has limiting frequency one for any input. -/
theorem tendsto_digitBlockStarts_empty_word (x : ℝ) (w : Fin 0 → Fin b) :
    Tendsto (fun n : ℕ ↦ ((x.digitBlockStarts w n).card : ℝ) / n) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [digitBlockStarts_empty_word, Finset.card_range, div_self (by positivity)]

end Real

namespace TauCeti.NormalDigits

section

variable {b k : ℕ} [NeZero b] {x : ℝ}

/-- An input is normal in base b if 2 ≤ b, it lies in [0,1), and every length-k word
has limiting overlapping frequency b⁻ᵏ. -/
def IsNormalBase (b : ℕ) [NeZero b] (x : ℝ) : Prop :=
  1 < b ∧ x ∈ Ico (0 : ℝ) 1 ∧ ∀ (k : ℕ) (w : Fin k → Fin b),
    Tendsto (fun n : ℕ ↦ ((x.digitBlockStarts w n).card : ℝ) / n) atTop (𝓝 ((b : ℝ) ^ k)⁻¹)

/-- Characterization by the base, the canonical unit interval, and all word frequencies. -/
theorem isNormalBase_iff : IsNormalBase b x ↔
    1 < b ∧ x ∈ Ico (0 : ℝ) 1 ∧ ∀ (k : ℕ) (w : Fin k → Fin b),
      Tendsto (fun n : ℕ ↦ ((x.digitBlockStarts w n).card : ℝ) / n) atTop (𝓝 ((b : ℝ) ^ k)⁻¹) :=
  Iff.rfl

/-- Every specified block has its expected limiting frequency. -/
theorem IsNormalBase.block (hx : IsNormalBase b x) (w : Fin k → Fin b) :
    Tendsto (fun n : ℕ ↦ ((x.digitBlockStarts w n).card : ℝ) / n) atTop (𝓝 ((b : ℝ) ^ k)⁻¹) :=
  (isNormalBase_iff.mp hx).2.2 k w

/-- Each individual digit has limiting frequency equal to the reciprocal of the base. -/
theorem IsNormalBase.digit (hx : IsNormalBase b x) (d : Fin b) :
    Tendsto (fun n : ℕ ↦ (((Finset.range n).filter fun i ↦ Real.digits x b i = d).card : ℝ) / n)
      atTop (𝓝 (b : ℝ)⁻¹) := by
  simpa [Real.digitBlockStarts_def, Fin.forall_fin_one] using hx.block (fun _ : Fin 1 ↦ d)

/-- A terminating expansion cannot be normal. -/
theorem not_normal_of_terminating (b : ℕ) [NeZero b] {a j : ℕ} (h : x * (b : ℝ) ^ j = a) :
    ¬ IsNormalBase b x := by
  intro hx
  let d : Fin b := ⟨1, (isNormalBase_iff.mp hx).1⟩
  have he := tendsto_nhds_unique (hx.digit d)
    (tendsto_digit_frequency_zero_of_terminating h (d := d) one_ne_zero)
  exact inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne b)) he

end

section

variable {b k : ℕ} [NeZero b]

/-- In base at least two, almost every real in the half-open unit interval has limiting
frequency b⁻ᵏ for the specified overlapping word of length k. -/
theorem ae_tendsto_block_frequency (hb : 1 < b) (w : Fin k → Fin b) :
    ∀ᵐ x ∂volume.restrict (Ico (0 : ℝ) 1),
      Tendsto (fun n : ℕ ↦ ((x.digitBlockStarts w n).card : ℝ) / n) atTop (𝓝 ((b : ℝ) ^ k)⁻¹) := by
  have ht := ae_tendsto_fract_frequency b hb (measurableSet_cylinder w).nullMeasurableSet
    (cylinder_subset_Ico w)
  filter_upwards [ht, ae_restrict_mem (measurableSet_Ico (a := (0 : ℝ)) (b := 1))] with x hx hx'
  rw [volume_real_cylinder] at hx
  classical
  refine hx.congr' (Eventually.of_forall fun n ↦ ?_)
  exact congrArg (fun s : Finset ℕ ↦ (s.card : ℝ) / n)
    (Real.digitBlockStarts_eq_filter_fract_pow_mul_mem_cylinder hx'.1 w n).symm

omit [NeZero b] in
/-- Almost every real in the unit interval is normal in the given integer base. -/
theorem borel_normal (hb : 1 < b) :
    ∀ᵐ x ∂volume.restrict (Ico (0 : ℝ) 1),
      letI : NeZero b := ⟨by omega⟩
      IsNormalBase b x := by
  let : NeZero b := ⟨by omega⟩
  filter_upwards [ae_restrict_mem measurableSet_Ico,
    ae_all_iff.mpr (fun k : ℕ ↦ ae_all_iff.mpr
      (fun w : Fin k → Fin b ↦ ae_tendsto_block_frequency hb w))] with x hx hw
  exact isNormalBase_iff.mpr ⟨hb, hx, hw⟩

/-- Almost every real in the unit interval is normal simultaneously in all integer bases. -/
theorem borel_normal_all_bases :
    ∀ᵐ x ∂volume.restrict (Ico (0 : ℝ) 1), ∀ b : ℕ, ∀ h : 1 < b,
      letI : NeZero b := ⟨by omega⟩
      IsNormalBase b x := by
  refine ae_all_iff.mpr fun b ↦ ae_all_iff.mpr fun hb ↦ ?_
  exact borel_normal hb

end

end TauCeti.NormalDigits
