/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.HaarBasis.Line.Geometry

/-!
# Cancellation of Haar pieces on the line

A Haar piece has integral zero and is constant on each half of its supporting interval.
On a compatible shifted dyadic grid, this gives idempotence of each piece and annihilation
between distinct pieces. Averaging at a grid generation retains exactly the pieces whose
splits have already occurred. Every piece belongs to every Bochner Lᵖ space, without any
integrability assumption on its input. All identities use half-open intervals and hold pointwise.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.2, pp. 287–289.
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A Haar piece is the difference of two constant indicators. -/
theorem haarPiece_eq_sub_indicator (a l : ℝ) (f : ℝ → E) :
    haarPiece a l f =
      (Ico a (a + l / 2)).indicator
        (fun _ ↦ l⁻¹ • ((∫ t in Ico a (a + l / 2), f t) -
          ∫ t in Ico (a + l / 2) (a + l), f t)) -
      (Ico (a + l / 2) (a + l)).indicator
        (fun _ ↦ l⁻¹ • ((∫ t in Ico a (a + l / 2), f t) -
          ∫ t in Ico (a + l / 2) (a + l), f t)) := by
  ext x
  simp only [haarPiece_def, Pi.sub_apply, indicator]
  split_ifs <;> simp_all only [sub_zero, zero_sub, sub_self]
  grind

/-- Every Haar piece is integrable, regardless of integrability of its input. -/
theorem integrable_haarPiece (a l : ℝ) (f : ℝ → E) : Integrable (haarPiece a l f) := by
  rw [haarPiece_eq_sub_indicator]
  apply Integrable.sub
  · apply (integrable_indicator_iff measurableSet_Ico).mpr
    exact integrableOn_const (by simp)
  · apply (integrable_indicator_iff measurableSet_Ico).mpr
    exact integrableOn_const (by simp)

/-- A Haar piece belongs to every Bochner Lᵖ space: it is a bounded step function
supported on a finite interval, even when its input is not integrable. -/
theorem memLp_haarPiece (p : ℝ≥0∞) (a l : ℝ) (f : ℝ → E) :
    MemLp (haarPiece a l f) p volume := by
  rw [haarPiece_eq_sub_indicator]
  exact (memLp_indicator_const p measurableSet_Ico.nullMeasurableSet _ (Or.inr (by simp))).sub
    (memLp_indicator_const p measurableSet_Ico.nullMeasurableSet _ (Or.inr (by simp)))

/-- Almost everywhere equal inputs have identical Haar pieces at every point. -/
theorem haarPiece_congr_ae {f g : ℝ → E} (hfg : f =ᵐ[volume] g) (a l : ℝ) :
    haarPiece a l f = haarPiece a l g := by
  simp only [haarPiece_eq_sub_indicator,
    integral_congr_ae (ae_restrict_of_ae hfg)]

/-- A Haar piece vanishes when its length is nonpositive. -/
theorem haarPiece_eq_zero_of_nonpos {a l : ℝ} (hl : l ≤ 0) (f : ℝ → E) :
    haarPiece a l f = 0 := by
  ext x
  apply haarPiece_of_notMem _ f
  rw [mem_Ico]
  rintro ⟨h₁, h₂⟩
  linarith

/-- The Bochner integral convention makes every Haar piece zero in an incomplete fibre. -/
theorem haarPiece_eq_zero_of_not_completeSpace (hE : ¬CompleteSpace E)
    (a l : ℝ) (f : ℝ → E) : haarPiece a l f = 0 := by
  ext x
  simp [haarPiece_def, integral_of_not_completeSpace hE]

/-- A Haar piece has integral zero. -/
@[simp]
theorem integral_haarPiece (a l : ℝ) (f : ℝ → E) :
    ∫ x, haarPiece a l f x = 0 := by
  by_cases hE : CompleteSpace E
  · let : CompleteSpace E := hE
    simp only [haarPiece_eq_sub_indicator, Pi.sub_apply]
    rw [integral_sub]
    · simp [integral_indicator_const, Real.volume_real_Ico, sub_half]
    · apply (integrable_indicator_iff measurableSet_Ico).mpr
      exact integrableOn_const (by simp)
    · apply (integrable_indicator_iff measurableSet_Ico).mpr
      exact integrableOn_const (by simp)
  · exact integral_of_not_completeSpace hE

/-- A set containing the supporting interval sees the entire, zero integral of a Haar piece. -/
theorem setIntegral_haarPiece_of_subset {a l : ℝ}
    (f : ℝ → E) {s : Set ℝ} (hsub : Ico a (a + l) ⊆ s) :
    ∫ x in s, haarPiece a l f x = 0 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx ↦ haarPiece_of_notMem (fun h ↦ hx (hsub h)) f), integral_haarPiece a l]

/-- A set disjoint from the supporting interval sees zero integral of a Haar piece. -/
theorem setIntegral_haarPiece_of_disjoint {a l : ℝ} (f : ℝ → E) {s : Set ℝ}
    (hd : Disjoint s (Ico a (a + l))) : ∫ x in s, haarPiece a l f x = 0 := by
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro x hx
  exact haarPiece_of_notMem (fun h ↦ disjoint_left.mp hd hx h) f

/-- A function constant on an interval has zero cancellative Haar piece there. -/
theorem haarPiece_eq_zero_of_eqOn_const {a l : ℝ}
    {f : ℝ → E} {v : E} (hf : EqOn f (fun _ ↦ v) (Ico a (a + l))) :
    haarPiece a l f = 0 := by
  by_cases hE : CompleteSpace E
  swap
  · exact haarPiece_eq_zero_of_not_completeSpace hE a l f
  let : CompleteSpace E := hE
  by_cases hl : 0 < l
  swap
  · exact haarPiece_eq_zero_of_nonpos (le_of_not_gt hl) f
  have hL : ∫ t in Ico a (a + l / 2), f t = (l / 2) • v := by
    rw [setIntegral_congr_fun measurableSet_Ico (fun x hx ↦ hf ⟨hx.1, by linarith [hx.2]⟩),
      setIntegral_const, Real.volume_real_Ico_of_le (by linarith : a ≤ a + l / 2)]
    simp
  have hR : ∫ t in Ico (a + l / 2) (a + l), f t = (l / 2) • v := by
    rw [setIntegral_congr_fun measurableSet_Ico (fun x hx ↦ hf ⟨by linarith [hx.1], hx.2⟩),
      setIntegral_const, Real.volume_real_Ico_of_le (by linarith : a + l / 2 ≤ a + l)]
    simp [sub_half]
  ext x
  simp [haarPiece_def, hL, hR]

/-- A Haar piece is idempotent for every real length. -/
@[simp]
theorem haarPiece_haarPiece (a l : ℝ) (f : ℝ → E) :
    haarPiece a l (haarPiece a l f) = haarPiece a l f := by
  by_cases hE : CompleteSpace E
  swap
  · simp [haarPiece_eq_zero_of_not_completeSpace hE]
  let : CompleteSpace E := hE
  by_cases hl : 0 < l
  swap
  · simp [haarPiece_eq_zero_of_nonpos (le_of_not_gt hl)]
  let v := l⁻¹ • ((∫ t in Ico a (a + l / 2), f t) -
    ∫ t in Ico (a + l / 2) (a + l), f t)
  have hL : ∫ t in Ico a (a + l / 2), haarPiece a l f t = (l / 2) • v := by
    rw [setIntegral_congr_fun (g := fun _ ↦ v) measurableSet_Ico
      (fun x hx ↦ by simp [haarPiece_def, hx, v]),
      setIntegral_const, Real.volume_real_Ico_of_le (by linarith : a ≤ a + l / 2)]
    simp
  have hR : ∫ t in Ico (a + l / 2) (a + l), haarPiece a l f t = (l / 2) • -v := by
    rw [setIntegral_congr_fun (g := fun _ ↦ -v) measurableSet_Ico (fun x hx ↦ by
      have hxL : x ∉ Ico a (a + l / 2) := fun h ↦ (not_lt_of_ge hx.1) h.2
      simp [haarPiece_def, hxL, hx, v]),
      setIntegral_const, Real.volume_real_Ico_of_le (by linarith : a + l / 2 ≤ a + l)]
    simp [sub_half]
  have hv : l⁻¹ • ((l / 2) • v - (l / 2) • -v) = v := by
    rw [smul_neg, sub_neg_eq_add, ← add_smul, add_halves, inv_smul_smul₀ hl.ne']
  rw [haarPiece_eq_sub_indicator a l (haarPiece a l f), hL, hR, hv]
  exact (haarPiece_eq_sub_indicator a l f).symm

/-- Almost everywhere equal inputs give exactly equal pointwise grid pieces. -/
theorem gridPiece_congr_ae {f g : ℝ → E} (hfg : f =ᵐ[volume] g) (b : ℤ → ℝ) (i : ℤ × ℤ) :
    gridPiece b i f = gridPiece b i g := by
  rw [gridPiece_def, gridPiece_def, haarPiece_congr_ae hfg]

/-- The integral of a Haar piece on any cell of an earlier generation is zero. -/
theorem IsDyadicOffset.setIntegral_gridPiece_eq_zero {b : ℤ → ℝ}
    (hb : IsDyadicOffset b) {k l : ℤ} (hkl : k ≤ l) (i j : ℤ) (f : ℝ → E) :
    ∫ x in dyadicGridCell b k i, gridPiece b (l, j) f x = 0 := by
  rcases hb.dyadicGridCell_subset_or_disjoint hkl i j with h | h
  · rw [gridPiece_def]
    exact setIntegral_haarPiece_of_subset f
      (by simpa only [← dyadicGridCell_eq_Ico] using h)
  · rw [gridPiece_def]
    exact setIntegral_haarPiece_of_disjoint f
      (by simpa only [← dyadicGridCell_eq_Ico] using h.symm)

/-- A Haar piece is constant on every cell of a strictly later generation. -/
theorem IsDyadicOffset.exists_eqOn_gridPiece_const {b : ℤ → ℝ} (hb : IsDyadicOffset b)
    {k l : ℤ} (hkl : k < l) (i j : ℤ) (f : ℝ → E) :
    ∃ v : E, EqOn (gridPiece b (k, i) f) (fun _ ↦ v) (dyadicGridCell b l j) := by
  let v := ((2 : ℝ) ^ (-k))⁻¹ •
    ((∫ t in Ico (dyadicGridPoint b k i) (dyadicGridPoint b k i + (2 : ℝ) ^ (-k) / 2), f t) -
      ∫ t in Ico (dyadicGridPoint b k i + (2 : ℝ) ^ (-k) / 2)
        (dyadicGridPoint b k i + (2 : ℝ) ^ (-k)), f t)
  rcases hb.dyadicGridCell_subset_half_or_disjoint hkl i j with h | h | h
  · refine ⟨v, fun x hx ↦ ?_⟩
    rw [gridPiece_def, haarPiece_def, ite_eq_left (h hx)]
  · refine ⟨-v, fun x hx ↦ ?_⟩
    have hxL : x ∉ Ico (dyadicGridPoint b k i)
        (dyadicGridPoint b k i + (2 : ℝ) ^ (-k) / 2) :=
      fun hL ↦ (not_lt_of_ge (h hx).1) hL.2
    rw [gridPiece_def, haarPiece_def, ite_eq_right hxL, ite_eq_left (h hx)]
  · exact ⟨0, fun x hx ↦ gridPiece_of_notMem (fun hy ↦ disjoint_left.mp h hx hy) f⟩

/-- On a compatible grid the Haar pieces are idempotent and pairwise annihilating. -/
@[simp]
theorem IsDyadicOffset.gridPiece_gridPiece {b : ℤ → ℝ}
    (hb : IsDyadicOffset b) (i j : ℤ × ℤ) (f : ℝ → E) :
    gridPiece b i (gridPiece b j f) = if i = j then gridPiece b i f else 0 := by
  rcases i with ⟨k, i⟩
  rcases j with ⟨l, j⟩
  by_cases hij : (k, i) = (l, j)
  · cases hij
    simp only [ite_true, gridPiece_def]
    exact haarPiece_haarPiece _ _ f
  rw [ite_eq_right hij]
  rcases lt_trichotomy k l with hkl | rfl | hlk
  · obtain ⟨c, hL, hR⟩ := hb.dyadicGridCell_halves k i
    have hL' := hb.setIntegral_gridPiece_eq_zero (by omega : k + 1 ≤ l) c j f
    have hR' := hb.setIntegral_gridPiece_eq_zero (by omega : k + 1 ≤ l) (c + 1) j f
    rw [hL] at hL'
    rw [hR] at hR'
    ext x
    rw [gridPiece_def, haarPiece_def, hL', hR']
    simp
  · have hd := pairwise_disjoint_dyadicGridCell b k (by simpa using hij : i ≠ j)
    rw [gridPiece_def]
    apply haarPiece_eq_zero_of_eqOn_const (v := 0)
    intro x hx
    exact gridPiece_of_notMem
      (fun hy ↦ disjoint_left.mp hd (by simpa only [dyadicGridCell_eq_Ico] using hx) hy) f
  · obtain ⟨v, hv⟩ := hb.exists_eqOn_gridPiece_const hlk j i f
    rw [gridPiece_def]
    exact haarPiece_eq_zero_of_eqOn_const
      (by simpa only [dyadicGridCell_eq_Ico] using hv)

/-- Averaging a Haar piece retains it exactly after its splitting generation and
annihilates it at every earlier generation. The equality holds pointwise. -/
@[simp]
theorem IsDyadicOffset.dyadicGridAvg_gridPiece {b : ℤ → ℝ} (hb : IsDyadicOffset b)
    (k l j : ℤ) (f : ℝ → E) (x : ℝ) :
    dyadicGridAvg b k (gridPiece b (l, j) f) x =
      if l < k then gridPiece b (l, j) f x else 0 := by
  by_cases hE : CompleteSpace E
  · let := hE
    rw [dyadicGridAvg_def]
    split_ifs with hlk
    · obtain ⟨v, hv⟩ := hb.exists_eqOn_gridPiece_const hlk j (dyadicGridIndex b k x) f
      rw [setAverage_congr_fun (measurableSet_dyadicGridCell b k _)
        (.of_forall fun y hy ↦ hv hy),
        setAverage_const (by
          rw [volume_dyadicGridCell]
          exact (ENNReal.ofReal_pos.mpr (zpow_pos two_pos _)).ne') (by simp)]
      exact (hv (mem_dyadicGridCell_dyadicGridIndex b k x)).symm
    · rw [setAverage_dyadicGridCell, hb.setIntegral_gridPiece_eq_zero (le_of_not_gt hlk),
        smul_zero]
  · have hz : gridPiece b (l, j) f = 0 := by
      rw [gridPiece_def, haarPiece_eq_zero_of_not_completeSpace hE]
    simp [hz, dyadicGridAvg_def]

/-- Averaging a finite Haar polynomial retains exactly the pieces whose splitting
generations precede the averaging generation. The identity holds pointwise. -/
theorem IsDyadicOffset.dyadicGridAvg_sum_gridPiece {b : ℤ → ℝ} (hb : IsDyadicOffset b)
    (f : ℝ → E) (s : Finset (ℤ × ℤ)) (k : ℤ) (x : ℝ) :
    dyadicGridAvg b k (fun y ↦ ∑ i ∈ s, gridPiece b i f y) x =
      ∑ i ∈ s, if i.1 < k then gridPiece b i f x else 0 := by
  rw [dyadicGridAvg_def, setAverage_fun_finsetSum
    (fun i _ ↦ by simpa only [gridPiece_def] using
      (integrable_haarPiece _ _ f).integrableOn)]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simpa only [dyadicGridAvg_def] using hb.dyadicGridAvg_gridPiece k i.1 i.2 f x

/-- Successive dyadic averages of a finite Haar polynomial differ by its pieces
at the splitting generation, pointwise. -/
theorem IsDyadicOffset.dyadicGridAvg_sum_gridPiece_succ_sub {b : ℤ → ℝ}
    (hb : IsDyadicOffset b) (f : ℝ → E) (s : Finset (ℤ × ℤ))
    (K : ℤ) (j : ℕ) (x : ℝ) :
    dyadicGridAvg b (K + (j + 1)) (fun y ↦ ∑ i ∈ s, gridPiece b i f y) x -
      dyadicGridAvg b (K + j) (fun y ↦ ∑ i ∈ s, gridPiece b i f y) x =
        ∑ i ∈ s with i.1 = K + j, gridPiece b i f x := by
  rw [hb.dyadicGridAvg_sum_gridPiece, hb.dyadicGridAvg_sum_gridPiece,
    ← Finset.sum_sub_distrib, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> first | omega | simp

end TauCeti
