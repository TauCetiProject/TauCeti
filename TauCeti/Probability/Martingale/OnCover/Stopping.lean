/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.OnCover
public import TauCeti.Probability.Process.StoppedValue
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.Probability.Process.Stopping

/-!
# Stopped and started martingales on a cover

Let `f` be a martingale on a cover (`TauCeti.MartingaleOnCover`), indexed by a countable linear
order, and let `τ` be a stopping time with values in `WithTop ι`.

On a discrete time order (`SuccOrder` and `IsSuccArchimedean`, as for `ℕ` and `ℤ`), the stopped
process `f^τ` is again a martingale on a cover (`TauCeti.MartingaleOnCover.stoppedProcess`). Its
increment from `i` to `Order.succ i` is the increment of `f` on the event `{i < τ}`
(`MeasureTheory.stoppedProcess_succ_sub_stoppedProcess`), and this event belongs to the level `i`,
so the increment keeps relative conditional mean zero. The started process `f - f^τ` and the
stopped process `f^τ` started at `σ`, namely `f^τ - (f^τ)^σ = f^τ - f^(τ ∧ σ)`, are then
martingales on a cover by `TauCeti.MartingaleOnCover.sub`; the increments of the started process
are those of `f` on `{τ ≤ i}` (`MeasureTheory.sub_stoppedProcess_succ_sub_sub_stoppedProcess`).

On a σ-finite filtration, sampling at a stopping time bounded by `j` contracts every `Lᵖ`
seminorm, `1 ≤ p ≤ ∞`, onto that of `f j` (`TauCeti.MartingaleOnCover.eLpNorm_stoppedValue_le`).
Consequently stopping before time `j` costs no constant, while starting, or starting a stopped
martingale, costs at most a factor two. The levels need not be integrable, the measure may be
infinite, the stopping time need not be bounded below, and its σ-algebra need not be σ-finite.
For Mathlib's martingales on σ-finite filtrations these bounds apply through
`MeasureTheory.Martingale.martingaleOnCover`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*, §3.1,
  3.1.11–3.1.14.
-/

public section

open Filter Function MeasureTheory Order Set
open scoped ENNReal

namespace TauCeti

variable {Ω E ι : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder ι] [Countable ι] [Nonempty ι]
  {ℱ : Filtration ι m} {f : ι → Ω → E} {τ σ ρ : Ω → WithTop ι} {i j : ι}

namespace MartingaleOnCover

/-- Sampling a martingale on a cover at a stopping time bounded by `i` gives a function that is
σ-integrable with respect to the level `i`. -/
theorem sigmaIntegrable_stoppedValue (hf : MartingaleOnCover f ℱ μ) (hρ : IsStoppingTime ℱ ρ)
    (hρi : ∀ ω, ρ ω ≤ i) : SigmaIntegrable (ℱ i) (stoppedValue f ρ) μ := by
  refine sigmaIntegrable_of_iUnion_eq_univ (ℱ.le i) (s := fun k : ι ↦ {ω | ρ ω = k}) (g := f)
    (fun k ↦ hρ.measurableSpace_le_of_le_const hρi _
      (hρ.measurableSet_stopping_eq_of_countable_range (to_countable _) k))
    (iUnion_setOf_eq_coe_eq_univ fun ω ↦ ((hρi ω).trans_lt (WithTop.coe_lt_top i)).ne)
    (fun k ↦ ?_) fun k ω hω ↦ stoppedValue_of_eq hω
  rcases le_total k i with hki | hik
  · exact (hf.sigmaIntegrable le_rfl).mono_measurableSpace (ℱ.mono hki)
  · exact hf.sigmaIntegrable hik

/-- On a discrete countable time order, a martingale on a cover stopped at a stopping time is a
martingale on a cover. The stopping time may take the value `⊤` and need not be bounded below. -/
theorem stoppedProcess [CompleteSpace E] [SuccOrder ι] [IsSuccArchimedean ι]
    (hf : MartingaleOnCover f ℱ μ) (hτ : IsStoppingTime ℱ τ) :
    MartingaleOnCover (stoppedProcess f τ) ℱ μ := by
  refine of_succ_sub (hf.stronglyAdapted.stoppedProcess_of_countable_range hτ (to_countable _))
    (fun i j hij ↦ ?_) fun i ↦ ?_
  · -- Add the increments `1_{k < τ} (f (k + 1) - f k)` one at a time, starting at level `i`.
    induction hij using Succ.rec with
    | rfl =>
      rw [MeasureTheory.stoppedProcess_eq_stoppedValue]
      exact hf.sigmaIntegrable_stoppedValue ((isStoppingTime_const ℱ i).min hτ)
        fun ω ↦ min_le_left _ _
    | succ k hik ih =>
      rw [← sub_add_cancel (MeasureTheory.stoppedProcess f τ (succ k))
        (MeasureTheory.stoppedProcess f τ k), stoppedProcess_succ_sub_stoppedProcess]
      exact (((hf.sigmaIntegrable (hik.trans (le_succ k))).sub
        (hf.sigmaIntegrable hik)).indicator (ℱ.le k _ (hτ.measurableSet_gt k))).add ih
  · rw [stoppedProcess_succ_sub_stoppedProcess]
    simpa using (hf.isRelativeCondExp_sub (le_succ i)).indicator (hτ.measurableSet_gt i)

section SigmaFinite

variable [CompleteSpace E] [SigmaFiniteFiltration μ ℱ] {p : ℝ≥0∞}

/-- On a σ-finite filtration, sampling a martingale on a cover at a stopping time bounded by `j`
has `Lᵖ` seminorm at most that of `f j`, for `1 ≤ p ≤ ∞`. The stopping time need not be bounded
below, and its σ-algebra need not be σ-finite. -/
theorem eLpNorm_stoppedValue_le (hf : MartingaleOnCover f ℱ μ) (hρ : IsStoppingTime ℱ ρ)
    (hρj : ∀ ω, ρ ω ≤ j) (hp : 1 ≤ p) :
    eLpNorm (stoppedValue f ρ) p μ ≤ eLpNorm (f j) p μ := by
  have hA (k : ι) : MeasurableSet[ℱ k] {ω | ρ ω = k} := hρ.measurableSet_eq_of_countable k
  -- The level sets `{ρ = k}` partition the space.
  have hd : Pairwise (Disjoint on fun k : ι ↦ {ω | ρ ω = k}) := fun k l hkl ↦
    disjoint_left.2 fun ω (hk : ρ ω = k) (hl : ρ ω = l) ↦
      hkl (WithTop.coe_injective (hk.symm.trans hl))
  have hsum : Measure.sum (fun k : ι ↦ μ.restrict {ω | ρ ω = k}) = μ := by
    rw [← Measure.restrict_iUnion hd fun k ↦ ℱ.le k _ (hA k),
      iUnion_setOf_eq_coe_eq_univ fun ω ↦ ((hρj ω).trans_lt (WithTop.coe_lt_top j)).ne,
      Measure.restrict_univ]
  -- On `{ρ = k}` the sampled value is `f k`, the relative conditional expectation of `f j`.
  have hpiece (k : ι) : eLpNorm (stoppedValue f ρ) p (μ.restrict {ω | ρ ω = k}) ≤
      1 * eLpNorm (f j) p (μ.restrict {ω | ρ ω = k}) := by
    rw [one_mul, eLpNorm_congr_ae (ae_restrict_of_forall_mem (ℱ.le k _ (hA k))
      fun ω hω ↦ stoppedValue_of_eq hω)]
    rcases le_or_gt k j with hkj | hjk
    · have : SigmaFinite ((μ.restrict {ω | ρ ω = k}).trim (ℱ.le k)) := by
        rw [← restrict_trim (ℱ.le k) μ (hA k)]
        infer_instance
      exact ((hf.isRelativeCondExp hkj).restrict (hA k)).eLpNorm_le hp
    · have hempty : {ω | ρ ω = (k : WithTop ι)} = ∅ :=
        eq_empty_of_forall_notMem fun ω (hω : ρ ω = k) ↦
          hjk.not_ge (WithTop.coe_le_coe.1 (hω ▸ hρj ω))
      simp [hempty]
  simpa only [hsum, one_mul] using eLpNorm_sum_measure_le_mul_of_forall_le _ hpiece

/-- On a σ-finite filtration, an `Lᵖ` level `f j` gives `Lᵖ` membership of the martingale on a
cover sampled at any stopping time bounded by `j`, for `1 ≤ p ≤ ∞`. -/
theorem memLp_stoppedValue (hf : MartingaleOnCover f ℱ μ) (hρ : IsStoppingTime ℱ ρ)
    (hρj : ∀ ω, ρ ω ≤ j) (hp : 1 ≤ p) (hfj : MemLp (f j) p μ) :
    MemLp (stoppedValue f ρ) p μ :=
  memLp_iff.2 ((hf.eLpNorm_stoppedValue_le hρ hρj hp).trans_lt hfj.eLpNorm_lt_top)

/-- On a σ-finite filtration, a martingale on a cover stopped at a stopping time has `Lᵖ`
seminorm at time `i` at most that of `f j` for `i ≤ j`, for `1 ≤ p ≤ ∞`. -/
theorem eLpNorm_stoppedProcess_le (hf : MartingaleOnCover f ℱ μ) (hτ : IsStoppingTime ℱ τ)
    (hij : i ≤ j) (hp : 1 ≤ p) :
    eLpNorm (MeasureTheory.stoppedProcess f τ i) p μ ≤ eLpNorm (f j) p μ := by
  rw [MeasureTheory.stoppedProcess_eq_stoppedValue]
  exact hf.eLpNorm_stoppedValue_le ((isStoppingTime_const ℱ i).min hτ)
    (fun ω ↦ (min_le_left _ _).trans (WithTop.coe_le_coe.2 hij)) hp

/-- On a σ-finite filtration, an `Lᵖ` level `f j` gives `Lᵖ` membership of the stopped martingale
on a cover at every time `i ≤ j`, for `1 ≤ p ≤ ∞`. -/
theorem memLp_stoppedProcess (hf : MartingaleOnCover f ℱ μ) (hτ : IsStoppingTime ℱ τ)
    (hij : i ≤ j) (hp : 1 ≤ p) (hfj : MemLp (f j) p μ) :
    MemLp (MeasureTheory.stoppedProcess f τ i) p μ :=
  memLp_iff.2 ((hf.eLpNorm_stoppedProcess_le hτ hij hp).trans_lt hfj.eLpNorm_lt_top)

/-- On a σ-finite filtration, the difference of two stopped processes of a martingale on a cover
has `Lᵖ` seminorm at time `i` at most twice that of `f j` for `i ≤ j`, for `1 ≤ p ≤ ∞`. The two
stopping times need not be ordered. -/
theorem eLpNorm_stoppedProcess_sub_stoppedProcess_le (hf : MartingaleOnCover f ℱ μ)
    (hτ : IsStoppingTime ℱ τ) (hσ : IsStoppingTime ℱ σ) (hij : i ≤ j) (hp : 1 ≤ p) :
    eLpNorm (MeasureTheory.stoppedProcess f τ i - MeasureTheory.stoppedProcess f σ i) p μ ≤
      2 * eLpNorm (f j) p μ :=
  calc
    _ ≤ eLpNorm (MeasureTheory.stoppedProcess f τ i) p μ +
          eLpNorm (MeasureTheory.stoppedProcess f σ i) p μ :=
      eLpNorm_sub_le hp
    _ ≤ eLpNorm (f j) p μ + eLpNorm (f j) p μ :=
      add_le_add (hf.eLpNorm_stoppedProcess_le hτ hij hp) (hf.eLpNorm_stoppedProcess_le hσ hij hp)
    _ = 2 * eLpNorm (f j) p μ := (two_mul _).symm

/-- On a σ-finite filtration, starting a martingale on a cover at a stopping time costs at most
twice the `Lᵖ` seminorm of a later level, for `1 ≤ p ≤ ∞`. -/
theorem eLpNorm_sub_stoppedProcess_le (hf : MartingaleOnCover f ℱ μ) (hσ : IsStoppingTime ℱ σ)
    (hij : i ≤ j) (hp : 1 ≤ p) :
    eLpNorm (f i - MeasureTheory.stoppedProcess f σ i) p μ ≤ 2 * eLpNorm (f j) p μ := by
  -- Stopping at the constant time `i` leaves the value at time `i` unchanged.
  have hi : MeasureTheory.stoppedProcess f (fun _ ↦ (i : WithTop ι)) i = f i :=
    funext fun _ ↦ stoppedProcess_eq_of_le le_rfl
  simpa only [hi] using
    hf.eLpNorm_stoppedProcess_sub_stoppedProcess_le (isStoppingTime_const ℱ i) hσ hij hp

/-- On a σ-finite filtration, starting a stopped martingale on a cover costs at most twice the
`Lᵖ` seminorm of a later level of the original martingale, for `1 ≤ p ≤ ∞`. The stopping and
starting times need not be ordered. -/
theorem eLpNorm_stoppedProcess_sub_stoppedProcess_stoppedProcess_le
    (hf : MartingaleOnCover f ℱ μ) (hτ : IsStoppingTime ℱ τ) (hσ : IsStoppingTime ℱ σ)
    (hij : i ≤ j) (hp : 1 ≤ p) :
    eLpNorm (MeasureTheory.stoppedProcess f τ i -
        MeasureTheory.stoppedProcess (MeasureTheory.stoppedProcess f τ) σ i) p μ ≤
      2 * eLpNorm (f j) p μ := by
  rw [stoppedProcess_stoppedProcess]
  exact hf.eLpNorm_stoppedProcess_sub_stoppedProcess_le hτ (hσ.min hτ) hij hp

end SigmaFinite

end MartingaleOnCover

end TauCeti
