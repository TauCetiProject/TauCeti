/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Polynomial.Separated
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Small values of polynomial paths

A subset of a real interval with sufficiently large measure contains
enough separated points for interpolation. This applies to outer measure
and does not require measurability of the subset.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Polynomial

variable {s : Set ℝ} {d : ℕ} {r a b ε : ℝ}

private theorem separated_of_pos (hr : 0 < r)
    (h : ENNReal.ofReal (d * (2 * r)) < volume s) :
    ∃ S : Finset ℝ, S.card = d + 1 ∧ (∀ x ∈ S, x ∈ s) ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → r ≤ |x - y| := by
  classical
  induction d with
  | zero =>
    obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero
      (show volume s ≠ 0 from ne_of_gt (by simpa using h))
    exact ⟨{x}, rfl, by simpa, by simp⟩
  | succ d ih =>
    have h' : ENNReal.ofReal (d * (2 * r)) < volume s :=
      lt_of_le_of_lt (ENNReal.ofReal_mono (by push_cast; linarith)) h
    obtain ⟨S, hcard, hs, hsep⟩ := ih h'
    let V := fun y ↦ Icc (y - r) (y + r)
    have hvol : volume (⋃ y ∈ S, V y) ≤ ENNReal.ofReal (↑(d + 1) * (2 * r)) := by
      apply (measure_biUnion_finset_le S V).trans
      have he (y : ℝ) : volume (V y) = ENNReal.ofReal (2 * r) := by
        unfold V
        rw [Real.volume_Icc]
        ring_nf
      simp_rw [he]
      rw [Finset.sum_const, hcard, nsmul_eq_mul,
        ENNReal.ofReal_mul (p := ((d + 1 : ℕ) : ℝ)) (by positivity),
        ENNReal.ofReal_natCast]
    obtain ⟨x, hx, hx'⟩ := not_subset.mp
      (show ¬ s ⊆ ⋃ y ∈ S, V y from fun hh ↦ h.not_ge ((measure_mono hh).trans hvol))
    have hdist (y : ℝ) (hy : y ∈ S) : r ≤ |x - y| := by
      by_contra! hlt
      apply hx'
      exact mem_iUnion₂.mpr ⟨y, hy, by
        have := abs_lt.mp hlt
        exact ⟨by linarith, by linarith⟩⟩
    have hn : x ∉ S := fun hh ↦ hr.not_ge (by simpa using hdist x hh)
    refine ⟨insert x S, by rw [Finset.card_insert_of_notMem hn, hcard], ?_, ?_⟩
    · simpa only [Finset.forall_mem_insert] using And.intro hx hs
    intro y hy z hz hyz
    rcases Finset.mem_insert.mp hy with rfl | hy' <;>
      rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact (hyz rfl).elim
    · exact hdist _ hz'
    · rw [abs_sub_comm]
      exact hdist _ hy'
    · exact hsep _ hy' _ hz' hyz

/-- Select `d + 1` distinct points with pairwise distance at least `r`. -/
theorem _root_.MeasureTheory.exists_separated_finset
    (h : ENNReal.ofReal (d * (2 * r)) < volume s) :
    ∃ S : Finset ℝ, S.card = d + 1 ∧ (∀ x ∈ S, x ∈ s) ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → r ≤ |x - y| := by
  classical
  by_cases hr : 0 < r
  · exact separated_of_pos hr h
  have hi : s.Infinite := fun hf ↦ (ne_of_gt (bot_le.trans_lt h)) (hf.measure_zero volume)
  obtain ⟨S, hs, he⟩ := hi.exists_subset_card_eq (d + 1)
  exact ⟨S, he, fun _ hx ↦ hs hx, fun _ _ _ _ _ ↦ (not_lt.mp hr).trans (abs_nonneg _)⟩

variable (ι : Type*) [Fintype ι]

/-- A subset of relative measure greater than `ε` contains a finite sample
that controls every polynomial path of degree at most `d`. The sample can be
chosen before the path is known. -/
theorem exists_interpolation_scale (d : ℕ) (hε : 0 < ε) (hr : 0 < r) :
    ∃ δ ∈ Ioo 0 r, ∀ {a b : ℝ}, ∀ s ⊆ Icc a b,
      ENNReal.ofReal (ε * (b - a)) < volume s →
      ∃ S : Finset ℝ, S.Nonempty ∧ (∀ t ∈ S, t ∈ s) ∧
        ∀ Q : ℝ → ι → ℝ, IsPolynomialPath d Q → (∀ t ∈ S, ‖Q t‖ ≤ δ) →
          ∀ t ∈ Icc a b, ‖Q t‖ < r := by
  let η := ε / (2 * ((d : ℝ) + 1))
  have hη : 0 < η := by unfold η; positivity
  have hη' : (d : ℝ) * (2 * η) ≤ ε := by
    calc
      _ ≤ (d + 1 : ℝ) * (2 * η) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ε := by unfold η; field_simp
  let C := (d + 1 : ℝ) * η⁻¹ ^ d
  have hC : 0 < C := by unfold C; positivity
  let δ := min (r / 2) (r / 2 / C)
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ, ⟨hδ, (min_le_left _ _).trans_lt (half_lt_self hr)⟩, ?_⟩
  intro a b s hs hv
  have hlen : 0 < b - a := by
    apply ENNReal.ofReal_pos.mp
    rw [← Real.volume_Icc]
    exact bot_le.trans_lt (hv.trans_le (measure_mono hs))
  have hsep : ENNReal.ofReal (d * (2 * (η * (b - a)))) < volume s := by
    apply lt_of_le_of_lt (ENNReal.ofReal_mono _) hv
    rw [← mul_assoc 2, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hη' hlen.le
  obtain ⟨S, hcard, hS, h⟩ := exists_separated_finset hsep
  refine ⟨S, Finset.card_pos.mp (by rw [hcard]; omega), hS, ?_⟩
  intro Q hQ hsmall t ht
  apply (hQ.norm_le_of_separated hη (fun x hx ↦ hs (hS x hx)) h hcard
    hsmall ht).trans_lt
  calc
    _ = δ * C := by unfold C; ring
    _ ≤ r / 2 := (le_div_iff₀ hC).mp (min_le_right ..)
    _ < r := half_lt_self hr

/-- A real polynomial path which attains norm `r` or greater on an interval
can be small on at most a prescribed fraction of that interval. -/
theorem exists_polynomial_sublevel_bound (d : ℕ) (hε : 0 < ε) (hr : 0 < r) :
    ∃ δ ∈ Ioo 0 r, ∀ {a b : ℝ},
      ∀ Q : ℝ → ι → ℝ, IsPolynomialPath d Q → (∃ t ∈ Icc a b, r ≤ ‖Q t‖) →
        volume {t ∈ Icc a b | ‖Q t‖ < δ} ≤ ENNReal.ofReal (ε * (b - a)) := by
  obtain ⟨δ, hδ, h⟩ := exists_interpolation_scale ι d hε hr
  refine ⟨δ, hδ, ?_⟩
  rintro a b Q hQ ⟨t, ht, ht'⟩
  by_contra! hv
  obtain ⟨S, _, hs, hS⟩ := h {x ∈ Icc a b | ‖Q x‖ < δ} (fun _ hx ↦ hx.1) hv
  exact ht'.not_gt (hS Q hQ (fun x hx ↦ (hs x hx).2.le) t ht)

end Polynomial
