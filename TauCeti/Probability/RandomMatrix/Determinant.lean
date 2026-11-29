/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Codex
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.Independence.Process.Basic
import TauCeti.MeasureTheory.MeasurableSpace.Pi.SplitAt
import TauCeti.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Probability.Moments.SubGaussian.AntiConcentration
import TauCeti.Probability.Moments.SubGaussian.Basic

/-!
# Determinant lower bounds for random matrices

A single-entry anti-concentration bound transfers a determinant lower bound from a principal
minor to the full matrix. Induction gives a lower bound on the probability that the determinant
has large absolute value, with a uniform specialization for sub-Gaussian entries.
-/

public section

noncomputable section

open MeasureTheory Matrix Real Set
open scoped NNReal

namespace ProbabilityTheory.iIndepFun

private abbrev EntriesExceptTopLeft (n : ℕ) :=
  {ij : Fin (n + 1) × Fin (n + 1) // ij ≠ (0, 0)} → ℝ

/-- Reassemble the matrix by inserting its top-left entry. -/
private def fillTopLeft {n : ℕ} (p : EntriesExceptTopLeft n × ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦ (MeasurableEquiv.piSplitAt (0, 0) (fun _ ↦ ℝ)).symm (p.2, p.1) (i, j)

private theorem measurable_fillTopLeft {n : ℕ} : Measurable (@fillTopLeft n) := by
  apply Measurable.of_eval_matrix
  intro i j
  exact (measurable_pi_apply (i, j)).comp
    ((MeasurableEquiv.piSplitAt (0, 0) (fun _ ↦ ℝ)).symm.measurable.comp measurable_swap)

private theorem fillTopLeft_piSplitAt {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    fillTopLeft ((fun ij : {ij // ij ≠ (0, 0)} ↦ A ij.val.1 ij.val.2), A 0 0) = A := by
  ext i j
  let e := MeasurableEquiv.piSplitAt (0, 0) (fun _ : Fin (n + 1) × Fin (n + 1) ↦ ℝ)
  have h := e.symm_apply_apply (fun ij ↦ A ij.1 ij.2)
  rw [MeasurableEquiv.piSplitAt_apply] at h
  exact congrFun h (i, j)

private theorem indepFun_entriesExceptTopLeft_topLeft
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {A : Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hind : iIndepFun (fun ij : Fin (n + 1) × Fin (n + 1) ↦ fun ω ↦ A ω ij.1 ij.2) P)
    (hm : ∀ ij : Fin (n + 1) × Fin (n + 1), AEMeasurable (fun ω ↦ A ω ij.1 ij.2) P) :
    IndepFun (fun ω (ij : {ij // ij ≠ (0, 0)}) ↦ A ω ij.val.1 ij.val.2) (fun ω ↦ A ω 0 0) P := by
  let k : Fin (n + 1) × Fin (n + 1) := (0, 0)
  have hS : Disjoint {j | j ≠ k} {k} := by simp [disjoint_singleton_right]
  exact (hind.indepFun_set₀ hS hm).comp measurable_id
    (measurable_pi_apply ⟨k, mem_singleton k⟩)

private theorem updateRow_fillTopLeft {n : ℕ} (x : EntriesExceptTopLeft n) (z : ℝ) :
    let A := fillTopLeft (x, 0)
    A.updateRow 0 (Function.update (A 0) 0 z) = fillTopLeft (x, z) := by
  intro A
  ext i j
  by_cases hij : (i, j) = (0, 0)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hij
    simp only [updateRow_self, Function.update_self, fillTopLeft, Matrix.of_apply,
      MeasurableEquiv.piSplitAt_symm_apply_self]
  · have hrest : fillTopLeft (x, 0) i j = fillTopLeft (x, z) i j := by
      simp only [fillTopLeft, Matrix.of_apply]
      rw [MeasurableEquiv.piSplitAt_symm_apply_ne _ _ _ hij,
        MeasurableEquiv.piSplitAt_symm_apply_ne _ _ _ hij]
    rcases eq_or_ne i 0 with rfl | hi
    · have hj : j ≠ 0 := fun h ↦ hij (by simp [h])
      simpa only [updateRow_self, Function.update_of_ne hj, A] using hrest
    · simpa only [updateRow_ne hi, A] using hrest

private theorem submatrix_fillTopLeft {n : ℕ} (x : EntriesExceptTopLeft n) (z : ℝ)
    (f : Fin n → Fin (n + 1)) :
    (fillTopLeft (x, z)).submatrix Fin.succ f = (fillTopLeft (x, 0)).submatrix Fin.succ f := by
  rw [← updateRow_fillTopLeft x z]
  simpa only [Fin.succAbove_zero] using
    submatrix_updateRow_succAbove (fillTopLeft (x, 0))
      (Function.update (fillTopLeft (x, 0) 0) 0 z) f 0

private theorem det_fillTopLeft {n : ℕ} (x : EntriesExceptTopLeft n) (z : ℝ) :
    (fillTopLeft (x, z)).det =
      z * ((fillTopLeft (x, 0)).submatrix Fin.succ Fin.succ).det + (fillTopLeft (x, 0)).det := by
  simpa only [updateRow_fillTopLeft] using (fillTopLeft (x, 0)).det_updateRow_zero_update_zero z

private theorem abs_det_fillTopLeft_ge {n : ℕ} {x : EntriesExceptTopLeft n} {r u z : ℝ}
    (hu : 0 < u) :
    let a := ((fillTopLeft (x, 0)).submatrix Fin.succ Fin.succ).det
    u ≤ |a| → r ≤ |z - (-(fillTopLeft (x, 0)).det / a)| →
      r * u ≤ |(fillTopLeft (x, z)).det| := by
  intro a ha hz
  have ha0 : a ≠ 0 := abs_pos.mp (hu.trans_le ha)
  have hfactor : z * a + (fillTopLeft (x, 0)).det =
      (z - (-(fillTopLeft (x, 0)).det / a)) * a := by
    field_simp
    ring
  have hdet : (fillTopLeft (x, z)).det = z * a + (fillTopLeft (x, 0)).det :=
    det_fillTopLeft x z
  rw [hdet, hfactor, abs_mul]
  exact mul_le_mul hz ha hu.le (abs_nonneg _)

/-- A uniform lower bound on the probability that the top-left entry leaves an interval
transfers a lower bound on the probability of a large determinant from its complementary
minor to the full matrix with independent entries. -/
theorem mul_measureReal_abs_det_submatrix_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {A : Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hind : iIndepFun (fun ij : Fin (n + 1) × Fin (n + 1) ↦ fun ω ↦ A ω ij.1 ij.2) P)
    (hA : AEMeasurable A P) {b r u : ℝ} (hu : 0 ≤ u)
    (h : ∀ v : ℝ, b ≤ P.real {ω | r ≤ |A ω 0 0 - v|}) :
    b * P.real {ω | u ≤ |((A ω).submatrix Fin.succ Fin.succ).det|} ≤
      P.real {ω | r * u ≤ |(A ω).det|} := by
  have := hind.isProbabilityMeasure
  rcases hu.eq_or_lt with rfl | hu
  · simpa only [mul_zero, abs_nonneg, Set.ofPred_true, probReal_univ, mul_one] using
      (h 0).trans measureReal_le_one
  let ι := Fin (n + 1) × Fin (n + 1)
  let k : ι := (0, 0)
  let S := {j : ι // j ≠ k}
  let X (ω : Ω) (j : S) := A ω j.val.1 j.val.2
  let Y (ω : Ω) := A ω 0 0
  have hm (ij : ι) : AEMeasurable (fun ω ↦ A ω ij.1 ij.2) P :=
    Matrix.measurable_apply.comp_aemeasurable hA
  have hind' : IndepFun X Y P := indepFun_entriesExceptTopLeft_topLeft hind hm
  have heq (ω : Ω) : fillTopLeft (X ω, Y ω) = A ω := fillTopLeft_piSplitAt (A ω)
  -- Transport the determinant event and the minor event to the split coordinates.
  let a (x : S → ℝ) := ((fillTopLeft (x, 0)).submatrix Fin.succ Fin.succ).det
  let F : Set ((S → ℝ) × ℝ) := {p | r * u ≤ |(fillTopLeft p).det|}
  let G : Set (S → ℝ) := {x | u ≤ |a x|}
  have hF : MeasurableSet F := measurableSet_le measurable_const
    (by simpa only [Real.norm_eq_abs] using (Measurable.matrix_det measurable_fillTopLeft).norm)
  have hG : MeasurableSet G := by
    apply measurableSet_le measurable_const
    have h : Measurable a :=
      (continuous_id.matrix_submatrix Fin.succ Fin.succ).matrix_det.measurable.comp
        (measurable_fillTopLeft.comp (measurable_id.prodMk measurable_const))
    simpa only [Real.norm_eq_abs] using h.norm
  have hG_eq : X ⁻¹' G = {ω | u ≤ |((A ω).submatrix Fin.succ Fin.succ).det|} := by
    ext ω
    have he := submatrix_fillTopLeft (X ω) (Y ω) Fin.succ
    rw [heq] at he
    simp only [G, mem_preimage, mem_ofPred_eq, a, ← he]
  have hF_eq : (fun ω ↦ (X ω, Y ω)) ⁻¹' F = {ω | r * u ≤ |(A ω).det|} := by
    ext ω
    simp [F, heq]
  rw [← hG_eq, ← hF_eq]
  refine hind'.mul_measureReal_preimage_le (.of_eval fun j ↦ hm j) (hm k) hF hG ?_
  intro x hx
  exact (h (-(fillTopLeft (x, 0)).det / a x)).trans
    (measureReal_mono fun ω hω ↦ abs_det_fillTopLeft_ge hu hx hω)

/-- If every entry of an independent real square matrix has probability at least `b` of
lying outside any open interval of radius `r`, its determinant has absolute value at least
`r ^ n` with probability at least `b ^ n`. -/
theorem pow_le_measureReal_abs_det_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hind : iIndepFun (fun ij : Fin n × Fin n ↦ fun ω ↦ A ω ij.1 ij.2) P)
    (hA : AEMeasurable A P) {b r : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r)
    (h : ∀ i j v, b ≤ P.real {ω | r ≤ |A ω i j - v|}) :
    b ^ n ≤ P.real {ω | r ^ n ≤ |(A ω).det|} := by
  have := hind.isProbabilityMeasure
  induction n with
  | zero => simp
  | succ n ih =>
    rcases hr.eq_or_lt with rfl | hr
    · have hb₁ := (h 0 0 0).trans measureReal_le_one
      simpa only [zero_pow (Nat.succ_ne_zero n), abs_nonneg, Set.ofPred_true, probReal_univ] using
        (pow_le_one₀ hb hb₁ (n := n + 1))
    let B (ω : Ω) := (A ω).submatrix Fin.succ Fin.succ
    have hB : AEMeasurable B P :=
      (continuous_id.matrix_submatrix Fin.succ Fin.succ).measurable.comp_aemeasurable hA
    have hBi : iIndepFun (fun ij : Fin n × Fin n ↦ fun ω ↦ B ω ij.1 ij.2) P :=
      hind.precomp (g := fun p : Fin n × Fin n ↦ (p.1.succ, p.2.succ))
        ((Fin.succ_injective n).prodMap (Fin.succ_injective n))
    rw [pow_succ', pow_succ']
    exact (mul_le_mul_of_nonneg_left (ih hBi hB fun i j v ↦ h i.succ j.succ v) hb).trans
      (mul_measureReal_abs_det_submatrix_le hind hA (pow_nonneg hr.le _) (h 0 0))

/-- A real square matrix with independent sub-Gaussian entries of second moments
at least one has determinant of absolute value at least `(1 / 2) ^ n` with
probability at least `b ^ n`, with `b > 0` depending only on the variance proxy. -/
theorem pow_le_measureReal_abs_det_ge_of_subgaussian
    {Ω n : Type*} [MeasurableSpace Ω] [Fintype n] [DecidableEq n]
    {P : Measure Ω} {A : Ω → Matrix n n ℝ} {K : ℝ≥0}
    (hind : iIndepFun (fun ij : n × n ↦ fun ω ↦ A ω ij.1 ij.2) P)
    (hA : ∀ i j, HasSubgaussianMGF (fun ω ↦ A ω i j) K P)
    (hvar : ∀ i j, 1 ≤ ∫ ω, (A ω i j) ^ 2 ∂P) :
    let b := min (1 / 2) ((1 - (1 / 2 : ℝ) ^ 2) ^ 2 / (256 * √2 * ((K : ℝ) + 1) ^ 2))
    b ^ Fintype.card n ≤ P.real {ω | (1 / 2 : ℝ) ^ Fintype.card n ≤ |(A ω).det|} := by
  intro b
  have := hind.isProbabilityMeasure
  let e := (Fintype.equivFin n).symm
  let B (ω : Ω) := (A ω).submatrix e e
  have hB : AEMeasurable B P :=
    .of_eval fun i ↦ .of_eval fun j ↦ (hA (e i) (e j)).aemeasurable
  have hBi : iIndepFun (fun ij : Fin (Fintype.card n) × Fin (Fintype.card n) ↦
      fun ω ↦ B ω ij.1 ij.2) P :=
    hind.precomp (g := fun ij : Fin (Fintype.card n) × Fin (Fintype.card n) ↦ (e ij.1, e ij.2))
      (e.injective.prodMap e.injective)
  have hBdet (ω : Ω) : (B ω).det = (A ω).det := Matrix.det_submatrix_equiv_self e _
  simp_rw [← hBdet]
  refine hBi.pow_le_measureReal_abs_det_ge hB (by dsimp [b]; positivity) (by norm_num)
    fun i j v ↦ ?_
  let Z (ω : Ω) := A ω (e i) (e j)
  let E : Set Ω := {ω | |Z ω - v| ≤ 1 / 2}
  have hm : NullMeasurableSet E P :=
    nullMeasurableSet_le (by simpa only [Real.norm_eq_abs] using
      ((hA (e i) (e j)).aemeasurable.sub_const v).norm) aemeasurable_const
  have hsub := (hA (e i) (e j)).mono (le_add_of_nonneg_right zero_le_one)
  have hle := hsub.measureReal_abs_sub_le_le_one_sub_div (hvar (e i) (e j)) v
    (r := 1 / 2) (by norm_num)
  have hle' : P.real E ≤ 1 - b := by
    refine hle.trans (sub_le_sub_left ?_ 1)
    push_cast
    exact min_le_right _ _
  have hb' : b ≤ P.real Eᶜ := by
    rw [measureReal_compl₀ hm, probReal_univ]
    exact le_sub_comm.mp hle'
  refine hb'.trans (measureReal_mono fun ω hω ↦ ?_)
  have ht : ¬ |Z ω - v| ≤ 1 / 2 := by
    simpa only [E, mem_compl_iff, mem_ofPred_eq] using hω
  exact (not_le.mp ht).le

end ProbabilityTheory.iIndepFun
