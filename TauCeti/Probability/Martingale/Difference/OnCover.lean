/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Difference.Finite
public import TauCeti.Probability.Martingale.OnCover

/-!
# Finite Lᵖ differences as martingales on a cover

Local centering on finite-measure past events gives relative conditional mean zero.
Taking strongly measurable versions of the differences and then partial sums realizes
every finite Lᵖ difference sequence, for `p ≥ 1`, as the increments of a zero-start
martingale on a cover. The realization is constant after the last difference and belongs
to Lᵖ at every time. This permits estimates for martingales on general filtrations to be
applied directly to the finite difference tests.
-/

public section

noncomputable section

open MeasureTheory Set Finset
open scoped ENNReal

namespace TauCeti

variable {Ω E : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {F : Filtration ℕ m} {p : ℝ≥0∞} {n : ℕ} {d : Fin n → Ω → E}

/-- Local centering of a finite Lᵖ difference implies relative conditional mean zero,
including when the difference is not globally integrable. -/
theorem LpDifferences.isRelativeCondExp (hd : LpDifferences μ F p d) (i : Fin n) :
    IsRelativeCondExp (F.le i) μ (d i) 0 := by
  let : SigmaFiniteFiltration μ F := hd.sigmaFiniteFiltration
  have hd' := lpDifferences_iff.mp hd
  have hmass (k : ℕ) : μ (spanningSets (μ.trim (F.le i)) k) < ∞ := by
    rw [← trim_measurableSet_eq (F.le i) (measurableSet_spanningSets _ k)]
    exact measure_spanningSets_lt_top _ k
  refine (isRelativeCondExp_iff_forall_subset_setIntegral_eq
    ⟨0, stronglyMeasurable_zero.finStronglyMeasurable _, .rfl⟩
    (measurableSet_spanningSets _) (iUnion_spanningSets _)
    (fun k ↦ ((hd' i).2.2 _ (measurableSet_spanningSets _ k) (hmass k)).1)
    (fun _ ↦ integrable_zero _ _ _)).2 fun k A hA hAk ↦ ?_
  simpa only [Pi.zero_apply, integral_zero] using
    ((hd' i).2.2 A hA ((measure_mono hAk).trans_lt (hmass k))).2.symm

/-- Every finite Lᵖ difference sequence, `p ≥ 1`, is almost everywhere the increment
sequence of a zero-start martingale on a cover with Lᵖ levels, stopped at its horizon. -/
theorem LpDifferences.exists_martingaleOnCover (hd : LpDifferences μ F p d) (hp : 1 ≤ p) :
    ∃ f : ℕ → Ω → E, MartingaleOnCover f F μ ∧ f 0 = 0 ∧
      (∀ j, MemLp (f j) p μ) ∧ (∀ j, n ≤ j → f j = f n) ∧
      ∀ i : Fin n, f (i + 1) - f i =ᵐ[μ] d i := by
  let : SigmaFiniteFiltration μ F := hd.sigmaFiniteFiltration
  have hd' := lpDifferences_iff.mp hd
  let e : ℕ → Ω → E := fun j ↦
    if h : j < n then ((hd' ⟨j, h⟩).1).mk (d ⟨j, h⟩) else 0
  have hem (j : ℕ) : StronglyMeasurable[F (j + 1)] (e j) := by
    dsimp only [e]
    split_ifs with hj
    · exact (hd' ⟨j, hj⟩).1.stronglyMeasurable_mk
    · exact stronglyMeasurable_zero
  have heq (i : Fin n) : e i =ᵐ[μ] d i := by
    simpa only [e, dite_eq_left i.isLt] using (hd' i).1.ae_eq_mk.symm
  have heL (j : ℕ) : MemLp (e j) p μ := by
    by_cases hj : j < n
    · exact ((hd' ⟨j, hj⟩).2.1).ae_eq (heq ⟨j, hj⟩).symm
    · simp [e, hj]
  have hec (j : ℕ) : IsRelativeCondExp (F.le j) μ (e j) 0 := by
    by_cases hj : j < n
    · exact (hd.isRelativeCondExp ⟨j, hj⟩).congr_left (heq ⟨j, hj⟩).symm
    · simp only [e, dite_eq_right hj]; exact isRelativeCondExp_zero
  let f : ℕ → Ω → E := fun j ω ↦ ∑ k ∈ range j, e k ω
  have hf : MartingaleOnCover f F μ := by
    simpa only [Pi.zero_apply, zero_add] using martingaleOnCover_sum_range stronglyMeasurable_zero
      (integrable_zero Ω E μ).sigmaIntegrable hem
      (fun j ↦ (heL j).sigmaIntegrable (F.le 0) hp) hec
  refine ⟨f, hf, by ext; simp [f], ?_, ?_, fun i ↦ ?_⟩
  · intro j
    induction j with
    | zero => simp [f]
    | succ j ih =>
      simpa only [f, sum_range_succ, ← Pi.add_def] using ih.add (heL j)
  · intro j hj
    ext ω
    dsimp only [f]
    symm
    apply Finset.sum_subset (range_mono hj)
    intro k _ hkn
    simp only [Finset.mem_range, not_lt] at hkn
    simp [e, not_lt.mpr hkn]
  · have hstep : f (i + 1) - f i = e i := by
      ext ω
      simp [f, sum_range_succ]
    rw [hstep]
    exact heq i

end TauCeti
