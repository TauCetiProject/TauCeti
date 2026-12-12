/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Real.OfDigits
import TauCeti.Dynamics.Ergodic.AddCircle

/-!
# Borel normality in every integer base

We count overlapping blocks of canonical digits at all starts below the cutoff. The last
block may extend beyond it. Half-open cylinders give exact agreement with fractional
parts of dilates, even at terminating expansions. The pointwise ergodic theorem on
the unit circle gives the frequency of each cylinder. Intersecting the resulting
full-measure sets over all words and bases gives simultaneous normality.
-/

public section

open Filter Set MeasureTheory
open scoped Topology

namespace TauCeti.NormalDigits

section

/-- If multiplication by a base power makes the number a natural number, every nonzero
digit has limiting frequency zero in its canonical expansion. -/
theorem terminating {b : ℕ} [NeZero b] {x : ℝ} {a j : ℕ} (h : x * (b : ℝ) ^ j = a)
    {d : Fin b} (hd : d.val ≠ 0) :
    Tendsto (fun n : ℕ ↦ (((Finset.range n).filter (fun i ↦ Real.digits x b i = d)).card : ℝ) / n)
      atTop (𝓝 0) := by
  have hzero (i : ℕ) (hi : j ≤ i) : (Real.digits x b i).val = 0 := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hi
    have H : x * (b : ℝ) ^ (j + l + 1) = ((a * b ^ l * b : ℕ) : ℝ) := by
      rw [pow_succ, pow_add, ← mul_assoc, ← mul_assoc, h]
      push_cast
      rfl
    rw [digits_val, H, Nat.floor_natCast, Nat.mul_mod_left]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_const_div_atTop_nhds_zero_nat (j : ℝ))
  · intro n
    positivity
  · intro n
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    have hsub : ((Finset.range n).filter (fun i ↦ Real.digits x b i = d)) ⊆ Finset.range j := by
      intro i hi
      apply Finset.mem_range.mpr
      by_contra! hji
      exact hd ((Finset.mem_filter.mp hi).2 ▸ hzero i hji)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_range] at hc
    exact_mod_cast hc

end

section

variable {b k : ℕ} [NeZero b] {x : ℝ}

/-- Starting positions below the cutoff where every digit agrees with the given word. -/
noncomputable def starts (x : ℝ) (w : Fin k → Fin b) (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter fun j ↦ ∀ i, Real.digits x b (j + i.val) = w i

/-- A start is below the cutoff and matches every letter of the word. -/
@[simp] theorem mem_starts {w : Fin k → Fin b} {n j : ℕ} :
    j ∈ starts x w n ↔ j < n ∧ ∀ i, Real.digits x b (j + i.val) = w i := by
  simp [starts]

/-- Normality in an integer base via overlapping frequencies of all finite words. -/
def IsNormalBase (b : ℕ) [NeZero b] (x : ℝ) : Prop :=
  1 < b ∧ x ∈ Ico (0 : ℝ) 1 ∧ ∀ (k : ℕ) (w : Fin k → Fin b),
    Tendsto (fun n : ℕ ↦ ((starts x w n).card : ℝ) / n) atTop (𝓝 ((b : ℝ) ^ k)⁻¹)

/-- Characterization by the base, the canonical unit interval, and all word frequencies. -/
theorem isNormalBase_iff : IsNormalBase b x ↔
    1 < b ∧ x ∈ Ico (0 : ℝ) 1 ∧ ∀ (k : ℕ) (w : Fin k → Fin b),
      Tendsto (fun n : ℕ ↦ ((starts x w n).card : ℝ) / n) atTop (𝓝 ((b : ℝ) ^ k)⁻¹) :=
  Iff.rfl

/-- Every specified block has its expected limiting frequency. -/
theorem IsNormalBase.block (hx : IsNormalBase b x) (w : Fin k → Fin b) :
    Tendsto (fun n : ℕ ↦ ((starts x w n).card : ℝ) / n) atTop (𝓝 ((b : ℝ) ^ k)⁻¹) :=
  (isNormalBase_iff.mp hx).2.2 k w

/-- Each individual digit has limiting frequency equal to the reciprocal of the base. -/
theorem IsNormalBase.digit (hx : IsNormalBase b x) (d : Fin b) :
    Tendsto (fun n : ℕ ↦ (((Finset.range n).filter fun i ↦ Real.digits x b i = d).card : ℝ) / n)
      atTop (𝓝 (b : ℝ)⁻¹) := by
  simpa [starts, Fin.forall_fin_one] using hx.block (fun _ : Fin 1 ↦ d)

/-- The empty word matches at every starting position. -/
theorem empty_starts (x : ℝ) (w : Fin 0 → Fin b) (n : ℕ) : starts x w n = Finset.range n := by
  simp [starts]

/-- The empty word has frequency one for any input. -/
theorem IsNormalBase.empty_block (x : ℝ) (w : Fin 0 → Fin b) :
    Tendsto (fun n : ℕ ↦ ((starts x w n).card : ℝ) / n) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [empty_starts, Finset.card_range, div_self (by positivity)]

/-- A terminating expansion cannot be normal. -/
theorem not_normal_of_terminating (b : ℕ) [NeZero b] {a j : ℕ} (h : x * (b : ℝ) ^ j = a) :
    ¬ IsNormalBase b x := by
  intro hx
  let d : Fin b := ⟨1, hx.1⟩
  have he := tendsto_nhds_unique (hx.digit d) (terminating h (d := d) one_ne_zero)
  exact inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne b)) he

end

section

variable {b k : ℕ} [NeZero b]

/-- Almost every input has the expected frequency for this word. -/
theorem ae_block (hb : 1 < b) (w : Fin k → Fin b) :
    ∀ᵐ x ∂volume.restrict (Ico (0 : ℝ) 1),
      Tendsto (fun n : ℕ ↦ ((starts x w n).card : ℝ) / n) atTop (𝓝 ((b : ℝ) ^ k)⁻¹) := by
  have ht := ae_tendsto_fract_frequency b hb (measurableSet_cylinder w) (cylinder_subset_Ico w)
  filter_upwards [ht, ae_restrict_mem (measurableSet_Ico (a := (0 : ℝ)) (b := 1))] with x hx hx'
  rw [cylinder_volume] at hx
  classical
  refine hx.congr' (Eventually.of_forall fun n ↦ ?_)
  have hf : (Finset.range n).filter (fun j ↦ Int.fract ((b : ℝ) ^ j * x) ∈ cylinder w) =
      starts x w n := Finset.filter_congr fun j _ ↦ mem_cylinder hx' w j
  exact congrArg (fun s : Finset ℕ ↦ (s.card : ℝ) / n) hf

omit [NeZero b] in
/-- Almost every real in the unit interval is normal in the given integer base. -/
theorem borel_normal (hb : 1 < b) :
    ∀ᵐ x ∂volume.restrict (Ico (0 : ℝ) 1),
      letI : NeZero b := ⟨by omega⟩
      IsNormalBase b x := by
  let : NeZero b := ⟨by omega⟩
  filter_upwards [ae_restrict_mem measurableSet_Ico,
    ae_all_iff.mpr (fun k : ℕ ↦ ae_all_iff.mpr
      (fun w : Fin k → Fin b ↦ ae_block hb w))] with x hx hw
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
