/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Difference.Basic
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

Adding a constant path allows an arbitrary initially measurable value, as in
`TauCeti.UMD.CubeBound.eLpNorm_smul_add_sum_smul_le_of_lpDifferences`.

On a σ-finite filtration, stopping a martingale on a cover at an integrable level gives
an ordinary martingale with the same terminal value and the same jumps through that time.
This lets us apply ordinary martingale estimates to those jumps.
-/

public section

noncomputable section

open MeasureTheory Set Finset
open scoped ENNReal

namespace TauCeti

variable {Ω E : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {F : Filtration ℕ m} {p : ℝ≥0∞} {n : ℕ} {d : Fin n → Ω → E}

private theorem LpDifferences.integrableOn_spanningSets [SigmaFiniteFiltration μ F]
    (hd : LpDifferences μ F p d) (i : Fin n) (k : ℕ) :
    IntegrableOn (d i) (spanningSets (μ.trim (F.le i.val)) k) μ :=
  ((lpDifferences_iff.mp hd i).2.2 _ (measurableSet_spanningSets _ k)
    (measure_spanningSets_trim_lt_top (F.le i.val) μ k)).1

/-- Each finite Lᵖ martingale difference is sigma-integrable at the preceding level,
including when it is not globally integrable. -/
theorem LpDifferences.sigmaIntegrable (hd : LpDifferences μ F p d) (i : Fin n) :
    SigmaIntegrable (F i.val) (d i) μ := by
  let : SigmaFiniteFiltration μ F := hd.sigmaFiniteFiltration
  exact sigmaIntegrable_def.mpr ⟨spanningSets (μ.trim (F.le i.val)),
    measurableSet_spanningSets _, iUnion_spanningSets _,
    hd.integrableOn_spanningSets i⟩

/-- Local centering of a finite Lᵖ difference implies relative conditional mean zero,
including when the difference is not globally integrable. -/
theorem LpDifferences.isRelativeCondExp (hd : LpDifferences μ F p d) (i : Fin n) :
    IsRelativeCondExp (F.le i) μ (d i) 0 := by
  let : SigmaFiniteFiltration μ F := hd.sigmaFiniteFiltration
  have hd' := lpDifferences_iff.mp hd
  refine (isRelativeCondExp_iff_forall_subset_setIntegral_eq
    ⟨0, stronglyMeasurable_zero.finStronglyMeasurable _, .rfl⟩
    (measurableSet_spanningSets (μ.trim (F.le i))) (iUnion_spanningSets _)
    (hd.integrableOn_spanningSets i)
    (fun _ ↦ integrable_zero _ _ _)).2 fun k s hs hsB ↦ ?_
  simpa only [Pi.zero_apply, integral_zero] using
    ((hd' i).2.2 s hs ((measure_mono hsB).trans_lt
      (measure_spanningSets_trim_lt_top (F.le i) μ k))).2.symm

/-- Every finite Lᵖ difference sequence, `p ≥ 1`, is almost everywhere the increment
sequence of a zero-start martingale on a cover with Lᵖ levels, stopped at its horizon.
Its terminal value is almost everywhere the sum of the differences. -/
theorem LpDifferences.exists_martingaleOnCover (hd : LpDifferences μ F p d) (hp : 1 ≤ p) :
    ∃ f : ℕ → Ω → E, MartingaleOnCover f F μ ∧ f 0 = 0 ∧
      (∀ j, MemLp (f j) p μ) ∧ (∀ j, n ≤ j → f j = f n) ∧
      (∀ i : Fin n, f (i + 1) - f i =ᵐ[μ] d i) ∧
      f n =ᵐ[μ] fun ω ↦ ∑ i, d i ω := by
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
  refine ⟨f, hf, by ext; simp [f], ?_, ?_, (fun i ↦ ?_), ?_⟩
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
  · have hsum := eventuallyEq_sum (s := univ) fun i _ ↦ heq i
    rw [Fin.sum_univ_eq_sum_range e] at hsum
    simpa only [f, Finset.sum_fn] using hsum

/-- Finite Lᵖ differences with an initially measurable value are realized by a martingale
on a cover. The initial value, increments and terminal sum agree almost everywhere,
even when the initial value does not belong to Lᵖ. -/
theorem LpDifferences.exists_martingaleOnCover_with_initial_value (hd : LpDifferences μ F p d)
    (hp : 1 ≤ p) {x : Ω → E} (hx : AEStronglyMeasurable[F 0] x μ) :
    ∃ f : ℕ → Ω → E, MartingaleOnCover f F μ ∧ f 0 =ᵐ[μ] x ∧
      (∀ i : Fin n, f (i + 1) - f i =ᵐ[μ] d i) ∧
      f n =ᵐ[μ] fun ω ↦ x ω + ∑ i, d i ω := by
  let := hd.sigmaFiniteFiltration
  obtain ⟨f, hf, hf₀, -, -, hdf, hsum⟩ := hd.exists_martingaleOnCover hp
  obtain ⟨g, hg, hxg⟩ := hx
  have hgm (j : ℕ) := hg.mono (F.mono j.zero_le)
  have hg' : MartingaleOnCover (fun _ ↦ g) F μ :=
    martingaleOnCover_const_fun hgm (fun j ↦
      (hgm j).aestronglyMeasurable.sigmaIntegrable (F.le j))
  refine ⟨_, hg'.add hf, ?_, fun i ↦ ?_, hxg.symm.add hsum⟩
  · simpa only [Pi.add_apply, hf₀, add_zero] using hxg.symm
  · simpa only [Pi.add_apply, add_sub_add_left_eq_sub] using hdf i

/-- If the level at time `n` is integrable, stopping there gives an ordinary martingale
with the same terminal value and the same jumps through `n`, including time zero. -/
theorem MartingaleOnCover.exists_martingale_eq_jumpDiff [SigmaFiniteFiltration μ F]
    {f : ℕ → Ω → E}
    (hf : MartingaleOnCover f F μ) (hfn : Integrable (f n) μ) :
    ∃ u, Martingale u F μ ∧ u n = f n ∧ ∀ i : Fin (n + 1), jumpDiff u i = jumpDiff f i := by
  refine ⟨fun j ↦ f (min j n), (hf.min_const n).martingale_of_forall_exists_le_integrable
    (fun j ↦ ⟨max j n, le_max_left .., by
      simpa only [min_eq_right (le_max_right j n)] using hfn⟩),
    by simp only [min_self], fun i ↦ ?_⟩
  ext ω
  simp only [jumpDiff_def, min_eq_left (show i.val ≤ n by omega),
    min_eq_left (show i.val - 1 ≤ n by omega)]

end TauCeti
