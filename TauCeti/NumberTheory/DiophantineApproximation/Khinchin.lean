/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unrestricted rational approximation on the unit interval

Removing the open gaps between consecutive rational centers gives the exact
volume for each denominator, including radii for which adjacent intervals touch.
The first Borel–Cantelli lemma gives the convergence part of Khinchin's theorem.

## References

* D. Koukoulopoulos and J. Maynard, *On the Duffin–Schaeffer conjecture*,
  Annals of Mathematics **192** (2020), §1, equation (1.2).
-/

@[expose] public section

open MeasureTheory Finset Set Filter
open scoped ENNReal

namespace DuffinSchaeffer

/-- Points of `[0, 1]` within `ψ n / n` of some `a / n` with `0 ≤ a ≤ n`.
The numerator need not be coprime to the denominator. -/
def khinchinSet (ψ : ℕ → ℝ) (n : ℕ) : Set ℝ :=
  Set.Icc 0 1 ∩ {x | ∃ a : ℕ, a ≤ n ∧ |x - (a : ℝ) / n| ≤ ψ n / n}

/-- Points in infinitely many of the unrestricted approximation sets. -/
def khinchinLimsup (ψ : ℕ → ℝ) : Set ℝ := limsup (khinchinSet ψ) atTop

/-- At denominator zero, real division by zero leaves only the point zero. -/
@[simp] theorem khinchinSet_zero (ψ : ℕ → ℝ) : khinchinSet ψ 0 = {0} := by
  ext x
  simp [khinchinSet]

private noncomputable def gap (q : ℕ) (s : ℝ) (i : ℕ) : Set ℝ :=
  Set.Ioo (((i : ℝ) + s) / q) (((i : ℝ) + 1 - s) / q)

private theorem mem_scaled {ψ : ℕ → ℝ} {q : ℕ} (hq : 0 < q) (x : ℝ) :
    x ∈ khinchinSet ψ q ↔ x ∈ Set.Icc 0 1 ∧
      ∃ a : ℕ, a ≤ q ∧ (a : ℝ) - ψ q ≤ x * q ∧ x * q ≤ a + ψ q := by
  have h : (0 : ℝ) < q := by exact_mod_cast hq
  have he (a : ℕ) : |x - (a : ℝ) / q| ≤ ψ q / q ↔
      (a : ℝ) - ψ q ≤ x * q ∧ x * q ≤ a + ψ q := by
    rw [abs_le]
    constructor <;> rintro ⟨hl, hu⟩ <;> constructor <;> field_simp [h.ne'] at * <;> linarith
  simp only [khinchinSet, Set.mem_inter_iff, Set.mem_ofPred_eq, he]

private theorem mem_gap {q i : ℕ} (hq : 0 < q) (s x : ℝ) :
    x ∈ gap q s i ↔ (i : ℝ) + s < x * q ∧ x * q < i + 1 - s := by
  have h : (0 : ℝ) < q := by exact_mod_cast hq
  exact and_congr (div_lt_iff₀ h) (lt_div_iff₀ h)

private theorem set_eq_remove_gaps {ψ : ℕ → ℝ} {q : ℕ} (hq : 0 < q) (hs : 0 ≤ ψ q) :
    khinchinSet ψ q = Set.Icc 0 1 \ (⋃ i ∈ range q, gap q (ψ q) i) := by
  ext x
  rw [mem_scaled hq, Set.mem_sdiff]
  simp only [Set.mem_iUnion, Finset.mem_range, mem_gap hq]
  constructor
  · rintro ⟨hx, a, ha, hl, hu⟩
    refine ⟨hx, ?_⟩
    rintro ⟨i, hi, h₁, h₂⟩
    by_cases h : a ≤ i
    · have h' : (a : ℝ) ≤ i := by exact_mod_cast h
      linarith
    have h' : (i : ℝ) + 1 ≤ a := by exact_mod_cast (show i + 1 ≤ a by omega)
    linarith
  · rintro ⟨hx, hout⟩
    refine ⟨hx, ?_⟩
    have h : (0 : ℝ) < q := by exact_mod_cast hq
    have hx₀ : 0 ≤ x * q := mul_nonneg hx.1 h.le
    have hxq : x * q ≤ q := by simpa using mul_le_mul_of_nonneg_right hx.2 h.le
    let i := ⌊x * q⌋₊
    have hi : (i : ℝ) ≤ x * q := Nat.floor_le hx₀
    have hj : x * q < (i : ℝ) + 1 := Nat.lt_floor_add_one _
    have hiq : i ≤ q := by exact_mod_cast hi.trans hxq
    by_cases hb : x * q ≤ i + ψ q
    · exact ⟨i, hiq, by linarith, hb⟩
    have hiq' : i < q := by
      by_contra! hh
      have he : i = q := by omega
      rw [he] at hb
      linarith
    have h₂ : (i : ℝ) + 1 - ψ q ≤ x * q := by
      by_contra! hh
      exact hout ⟨i, hiq', lt_of_not_ge hb, hh⟩
    exact ⟨i + 1, by omega, by push_cast; linarith, by push_cast; linarith⟩

/-- For `q > 0` the unrestricted approximation set has length `min 1 (2 * ψ q)` if `0 ≤ ψ q`
and length zero otherwise. -/
theorem volume_khinchinSet (ψ : ℕ → ℝ) {q : ℕ} (hq : 0 < q) :
    volume (khinchinSet ψ q) = ENNReal.ofReal (min 1 (2 * ψ q)) := by
  have h : (0 : ℝ) < q := by exact_mod_cast hq
  by_cases hs : 0 ≤ ψ q
  · let U := ⋃ i ∈ range q, gap q (ψ q) i
    have hsub : U ⊆ Set.Icc 0 1 := by
      intro x hx
      obtain ⟨i, hi, hl, hu⟩ := (show ∃ i < q, (i : ℝ) + ψ q < x*q ∧ x*q < i+1-ψ q by
        simpa only [U, Set.mem_iUnion, Finset.mem_range, mem_gap hq, exists_prop] using hx)
      have hi' : (i : ℝ) + 1 ≤ q := by exact_mod_cast hi
      constructor
      · nlinarith [Nat.cast_nonneg (α := ℝ) i]
      · by_contra! hh
        nlinarith [mul_lt_mul_of_pos_right hh h]
    have hdis : (↑(range q) : Set ℕ).PairwiseDisjoint (gap q (ψ q)) := by
      intro i hi j hj hij
      apply Set.disjoint_left.mpr
      intro x hxi hxj
      obtain ⟨hil, hiu⟩ := (mem_gap hq _ _).mp hxi
      obtain ⟨hjl, hju⟩ := (mem_gap hq _ _).mp hxj
      rcases lt_or_gt_of_ne hij with hh | hh
      · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hh
        linarith
      · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast hh
        linarith
    have hvol : volume U = ENNReal.ofReal (1 - 2 * ψ q) := by
      rw [show volume U = ∑ i ∈ range q, volume (gap q (ψ q) i) from
        measure_biUnion_finset hdis (fun _ _ ↦ measurableSet_Ioo)]
      simp only [gap, Real.volume_Ioo, ← sub_div]
      simp only [show ∀ i : ℕ, (i : ℝ) + 1 - ψ q - (i + ψ q) = 1 - 2 * ψ q by
        intro i; ring, sum_const, card_range, nsmul_eq_mul]
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul h.le]
      congr 1
      field_simp
    have hm : MeasurableSet U := (range q).measurableSet_biUnion fun _ _ ↦ measurableSet_Ioo
    rw [set_eq_remove_gaps hq hs, measure_sdiff hsub hm.nullMeasurableSet
      (by rw [hvol]; exact ENNReal.ofReal_ne_top), hvol, Real.volume_Icc]
    by_cases hu : 2 * ψ q ≤ 1
    · rw [min_eq_right hu, ← ENNReal.ofReal_sub _ (by linarith)]
      congr 1
      ring
    · simp [min_eq_left (le_of_not_ge hu), ENNReal.ofReal_of_nonpos (by linarith : 1 - 2 * ψ q ≤ 0)]
  · have he : khinchinSet ψ q = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro x ⟨_, a, _, hh⟩
      exact (not_le_of_gt (div_neg_of_neg_of_pos (lt_of_not_ge hs) h)) ((abs_nonneg _).trans hh)
    rw [he, measure_empty, ENNReal.ofReal_of_nonpos ((min_le_right _ _).trans (by linarith))]

/-- A summable approximation function gives a null unrestricted limsup set. -/
theorem khinchin_convergence {ψ : ℕ → ℝ} (hs : Summable ψ) :
    volume (khinchinLimsup ψ) = 0 := by
  have he (n : ℕ) : volume (khinchinSet ψ n) ≤ ENNReal.ofReal (2 * ψ n) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    rw [volume_khinchinSet _ hn]
    exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
  apply measure_limsup_atTop_eq_zero
  exact ne_top_of_le_ne_top (hs.mul_left (2 : ℝ)).tsum_ofReal_ne_top
    (tsum_le_tsum (f := fun n ↦ volume (khinchinSet ψ n)) he)

end DuffinSchaeffer
