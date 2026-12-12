/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.OfDigits
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Dynamics.Ergodic.AddCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Probability.Ergodic.PointwiseErgodic

/-!
# Borel normality in every integer base

We count overlapping blocks of canonical digits at all starts below the cutoff. The last
block may extend beyond it. Half-open cylinders give exact agreement with fractional
parts of dilates, even at terminating expansions. The pointwise ergodic theorem on
the unit circle gives the frequency of each cylinder. Intersecting the resulting
full-measure sets over all words and bases gives simultaneous normality.

## References

* Tau Ceti roadmap, *Probabilistic and Metric Number Theory*, §2.8.
-/

public section

open Filter Set MeasureTheory
open scoped Topology

namespace NormalDigits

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
    change ⌊x * (b : ℝ) ^ (j + l + 1)⌋₊ % b = 0
    rw [H, Nat.floor_natCast, Nat.mul_mod_left]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_const_div_atTop_nhds_zero_nat (j : ℝ))
  · intro n
    positivity
  · intro n
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    exact_mod_cast (show ((Finset.range n).filter (fun i ↦ Real.digits x b i = d)).card ≤ j from by
      rw [← Finset.card_range j]
      apply Finset.card_le_card
      intro i hi
      apply Finset.mem_range.mpr
      by_contra! hji
      exact hd ((Finset.mem_filter.mp hi).2 ▸ hzero i hji))

end

section

variable {b k : ℕ} [NeZero b] {x : ℝ}

/-- Starting positions below the cutoff where every digit agrees with the given word. -/
noncomputable def starts (x : ℝ) (w : Fin k → Fin b) (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter fun j ↦ ∀ i, Real.digits x b (j + i.val) = w i

/-- Normality in an integer base via overlapping frequencies of all finite words. -/
def IsNormalBase (b : ℕ) [NeZero b] (x : ℝ) : Prop :=
  1 < b ∧ x ∈ Ico (0 : ℝ) 1 ∧ ∀ (k : ℕ) (w : Fin k → Fin b),
    Tendsto (fun n : ℕ ↦ ((starts x w n).card : ℝ) / n) atTop (𝓝 ((b : ℝ) ^ k)⁻¹)

/-- Every specified block has its expected limiting frequency. -/
theorem IsNormalBase.block (hx : IsNormalBase b x) (w : Fin k → Fin b) :
    Tendsto (fun n : ℕ ↦ ((starts x w n).card : ℝ) / n) atTop (𝓝 ((b : ℝ) ^ k)⁻¹) :=
  hx.2.2 k w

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

/-- Taking the fractional part after multiplication by a base power drops that many
canonical digits, including for terminating expansions. -/
theorem shift {b : ℕ} [NeZero b] {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) (j i : ℕ) :
    Real.digits (Int.fract ((b : ℝ) ^ j * x)) b i = Real.digits x b (j + i) := by
  let y := (b : ℝ) ^ j * x
  have hy : 0 ≤ y := mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) hx.1
  have hsplit : Int.fract y + (⌊y⌋₊ : ℝ) = y := by
    rw [natCast_floor_eq_intCast_floor hy, add_comm, Int.floor_add_fract]
  have he : x * (b : ℝ) ^ (j + i + 1) =
      Int.fract y * (b : ℝ) ^ (i + 1) + ((⌊y⌋₊ * b ^ (i + 1) : ℕ) : ℝ) := by
    push_cast
    rw [← add_mul, hsplit, Nat.add_assoc, pow_add]
    dsimp [y]
    ring
  apply Fin.ext
  change ⌊Int.fract y * (b : ℝ) ^ (i + 1)⌋₊ % b = ⌊x * (b : ℝ) ^ (j + i + 1)⌋₊ % b
  rw [he, Nat.floor_add_natCast (mul_nonneg (Int.fract_nonneg _) (by positivity))]
  simp [pow_succ, ← Nat.mul_assoc]

end

section

variable {b k : ℕ} [NeZero b]

/-- Left endpoint of the word interval, evaluating positional notation from right to left. -/
noncomputable def left : {n : ℕ} → (Fin n → Fin b) → ℝ
  | 0, _ => 0
  | n + 1, w => ((w 0).val + left (n := n) (fun i ↦ w i.succ)) / (b : ℝ)

private theorem endpoints (w : Fin k → Fin b) :
    0 ≤ left w ∧ left w + ((b : ℝ) ^ k)⁻¹ ≤ 1 := by
  have hb : (0 : ℝ) < b := by exact_mod_cast NeZero.pos b
  induction k with
  | zero => simp [left]
  | succ k ih =>
    obtain ⟨hl, hu⟩ := ih (fun i ↦ w i.succ)
    have hw : ((w 0).val : ℝ) + 1 ≤ b := by exact_mod_cast (w 0).isLt
    rw [left]
    refine ⟨by positivity, ?_⟩
    rw [pow_succ, mul_inv, ← div_eq_mul_inv, ← add_div, div_le_iff₀ hb]
    linarith

private theorem first (w : Fin b) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    Real.digits x b 0 = w ↔ ⌊(b : ℝ) * x⌋ = w.val := by
  have hb : (0 : ℝ) < b := by exact_mod_cast NeZero.pos b
  have hy : 0 ≤ (b : ℝ) * x := mul_nonneg hb.le hx.1
  have hl : ⌊(b : ℝ) * x⌋₊ < b := (Nat.floor_lt hy).mpr (by simpa using
    (mul_lt_mul_of_pos_left hx.2 hb))
  rw [← Int.natCast_floor_eq_floor hy, Int.natCast_inj, Fin.ext_iff]
  change ⌊x * (b : ℝ) ^ (0 + 1)⌋₊ % b = w.val ↔ _
  rw [zero_add, pow_one, mul_comm, Nat.mod_eq_of_lt hl]

/-- The first digits specify a half-open interval, including its terminating left endpoint. -/
theorem initial_block (w : Fin k → Fin b) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    (∀ i, Real.digits x b i.val = w i) ↔ x ∈ Ico (left w) (left w + ((b : ℝ) ^ k)⁻¹) := by
  have hb : (0 : ℝ) < b := by exact_mod_cast NeZero.pos b
  induction k generalizing x with
  | zero => simp [left, hx]
  | succ k ih =>
    let v : Fin k → Fin b := fun i ↦ w i.succ
    have hh := ih v (x := Int.fract ((b : ℝ) * x)) ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    have hs (i : Fin k) : Real.digits x b i.succ.val =
        Real.digits (Int.fract ((b : ℝ) * x)) b i.val := by
      simpa [Nat.add_comm] using (shift hx 1 i.val).symm
    rw [Fin.forall_fin_succ, Fin.val_zero, first _ hx]
    simp_rw [hs]
    change (_ ∧ ∀ i : Fin k, Real.digits (Int.fract ((b : ℝ) * x)) b i.val = v i) ↔ _
    simp only [hh]
    rw [left, pow_succ, mul_inv, ← div_eq_mul_inv, ← add_div, mem_Ico,
      mem_Ico, div_le_iff₀ hb, lt_div_iff₀ hb]
    change _ ↔
      (↑(w 0).val + left v ≤ x * b ∧ x * b < ↑(w 0).val + left v + ((b : ℝ) ^ k)⁻¹)
    rw [mul_comm x]
    obtain ⟨hl, hu⟩ := endpoints v
    constructor
    · rintro ⟨he, h₁, h₂⟩
      rw [Int.fract, he, Int.cast_natCast] at h₁ h₂
      constructor <;> linarith
    · rintro ⟨h₁, h₂⟩
      have he : ⌊(b : ℝ) * x⌋ = (w 0).val := by
        rw [Int.floor_eq_iff, Int.cast_natCast]
        constructor <;> linarith
      refine ⟨he, ?_⟩
      rw [Int.fract, he, Int.cast_natCast]
      constructor <;> linarith

end

section

open Classical in
private theorem visits (b : ℕ) (hb : 1 < b) (T : Set (AddCircle (1 : ℝ))) (hT : MeasurableSet T) :
    ∀ᵐ u ∂volume,
      Tendsto (fun n : ℕ ↦ (((Finset.range n).filter
        (fun j ↦ (fun y : AddCircle (1 : ℝ) ↦ b • y)^[j] u ∈ T)).card : ℝ) / n)
        atTop (𝓝 (volume.real T)) := by
  let : IsProbabilityMeasure (volume : Measure (AddCircle (1 : ℝ))) := by
    constructor
    have hm := AddCircle.measurePreserving_mk (1 : ℝ) 0
    rw [← hm.measure_preimage (s := Set.univ) MeasurableSet.univ.nullMeasurableSet]
    simp
  have he : Ergodic (fun y : AddCircle (1 : ℝ) ↦ b • y) := AddCircle.ergodic_nsmul (T := (1 : ℝ)) hb
  exact Ergodic.ae_tendsto_card_filter_iterate_mem_div_of_isProbabilityMeasure
    (μ := volume) (s := T) (T := fun y : AddCircle (1 : ℝ) ↦ b • y) he hT.nullMeasurableSet

end

section

private theorem iterate_coe (b j : ℕ) (x : ℝ) :
    (fun y : AddCircle (1 : ℝ) ↦ b • y)^[j] (x : AddCircle (1 : ℝ)) =
      (((b : ℝ) ^ j * x : ℝ) : AddCircle (1 : ℝ)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, ← AddCircle.coe_nsmul, nsmul_eq_mul, pow_succ']
    simp [mul_assoc]

open Classical in
/-- Transfer circle orbit frequencies to the fractional parts of real dilates on the
half-open fundamental interval, including measurable sets containing zero. -/
private theorem ae_tendsto_fract_frequency (b : ℕ) (hb : 1 < b) {S : Set ℝ} (hS : MeasurableSet S)
    (hsub : S ⊆ Ico 0 1) :
    ∀ᵐ x ∂volume.restrict (Ico (0 : ℝ) 1), Tendsto (fun n : ℕ ↦
      (((Finset.range n).filter (fun j ↦ Int.fract ((b : ℝ) ^ j * x) ∈ S)).card : ℝ) / n)
      atTop (𝓝 (volume.real S)) := by
  let rep (u : AddCircle (1 : ℝ)) : ℝ := AddCircle.measurableEquivIco 1 0 u
  have hrep : Measurable rep :=
    measurable_subtypeVal.comp (AddCircle.measurableEquivIco 1 0).measurable
  have hfract (x : ℝ) : rep x = Int.fract x := by
    change (AddCircle.equivIco 1 0 (QuotientAddGroup.mk x) : ℝ) = _
    simp
  have hmap : MeasurePreserving ((↑) : ℝ → AddCircle (1 : ℝ))
      (volume.restrict (Ico 0 1)) volume := by
    rw [restrict_Ico_eq_restrict_Ioc]
    simpa using AddCircle.measurePreserving_mk 1 0
  let T := rep ⁻¹' S
  have hT : MeasurableSet T := hrep hS
  have hpre : ((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' T ∩ Ico 0 1 = S := by
    ext x
    change (rep x ∈ S ∧ x ∈ Ico 0 1) ↔ x ∈ S
    rw [hfract]
    constructor
    · rintro ⟨hx, hI⟩
      rwa [Int.fract_eq_self.mpr hI] at hx
    · intro hx
      exact ⟨by rwa [Int.fract_eq_self.mpr (hsub hx)], hsub hx⟩
  have heq : volume.real T = volume.real S := by
    simp only [Measure.real]
    rw [← hmap.measure_preimage hT.nullMeasurableSet,
      Measure.restrict_apply (hmap.measurable hT), hpre]
  filter_upwards [hmap.quasiMeasurePreserving.ae (visits b hb T hT)] with x hx
  rw [← heq]
  simpa only [iterate_coe, T, mem_preimage, hfract] using hx

end

section

variable {b k : ℕ} [NeZero b]

/-- The half-open interval corresponding to a finite digit word. -/
noncomputable def cylinder (w : Fin k → Fin b) : Set ℝ := Ico (left w) (left w + ((b : ℝ) ^ k)⁻¹)

omit [NeZero b] in
/-- The cylinder length is the reciprocal of the base raised to the word length. -/
theorem cylinder_volume (w : Fin k → Fin b) : volume.real (cylinder w) = ((b : ℝ) ^ k)⁻¹ := by
  rw [cylinder, Real.volume_real_Ico_of_le (by simp)]
  abel

/-- Membership of the fractional part detects a digit block at an arbitrary offset. -/
theorem mem_cylinder {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (w : Fin k → Fin b) (j : ℕ) :
    Int.fract ((b : ℝ) ^ j * x) ∈ cylinder w ↔ ∀ i, Real.digits x b (j + i.val) = w i := by
  rw [cylinder, ← initial_block w ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩]
  simp_rw [shift hx]

/-- Almost every input has the expected frequency for this word. -/
theorem ae_block (hb : 1 < b) (w : Fin k → Fin b) :
    ∀ᵐ x ∂volume.restrict (Ico (0 : ℝ) 1),
      Tendsto (fun n : ℕ ↦ ((starts x w n).card : ℝ) / n) atTop (𝓝 ((b : ℝ) ^ k)⁻¹) := by
  have hs : cylinder w ⊆ Ico 0 1 := Ico_subset_Ico (endpoints w).1 (endpoints w).2
  have ht := ae_tendsto_fract_frequency b hb (S := cylinder w) measurableSet_Ico hs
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
  exact ⟨hb, hx, hw⟩

/-- Almost every real in the unit interval is normal simultaneously in all integer bases. -/
theorem borel_normal_all_bases :
    ∀ᵐ x ∂volume.restrict (Ico (0 : ℝ) 1), ∀ b : ℕ, ∀ h : 1 < b,
      letI : NeZero b := ⟨by omega⟩
      IsNormalBase b x := by
  refine ae_all_iff.mpr fun b ↦ ae_all_iff.mpr fun hb ↦ ?_
  exact borel_normal hb

end

end NormalDigits
