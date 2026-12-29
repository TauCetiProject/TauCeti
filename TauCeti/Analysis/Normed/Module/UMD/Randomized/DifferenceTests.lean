/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Randomized.Symmetrization
public import TauCeti.MeasureTheory.Measure.Typeclasses.NoAtoms
import TauCeti.MeasureTheory.Function.LpSeminorm.ConditionalProbability
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Measure.Map.Atomless
import TauCeti.Probability.Martingale.Difference.Localization
import TauCeti.Probability.Martingale.Difference.Lp.Basic

/-!
# One-sided randomized tests with an initial value

Each randomized bound on finite probability filtrations transfers to martingales on
a cover, including the initial value among the randomized differences. The initial
σ-algebra need only be σ-finite. Computing the sign norm first makes both sides
ordinary Lᵖ seminorms, so the probability-space symmetrization argument applies
on finite initial events without changing the constant.

Conversely, testing on one nonzero atomless σ-finite measure space detects each
bound. As in `MeasureTheory.Measure.cubeBound_iff_lpDifferences`, we realize finite
laws on a set of finite positive mass and extend differences by zero. Here the laws
have arbitrary atom weights, so the tests recover the full one-sided constants.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.2, pp. 281–286.
-/

public section

open MeasureTheory ProbabilityTheory Set TauCeti TauCeti.UMD
open scoped ENNReal NNReal

variable {Ω E : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {F : Filtration ℕ m} {f : ℕ → Ω → E} {n : ℕ} {p : ℝ≥0∞} {C : ℝ≥0} {upper : Bool}

namespace TauCeti.UMD

-- Stop at the testing horizon before passing to an ordinary martingale. Later levels
-- need not be integrable, even on an initial event of finite measure.
private theorem RandomBound.with_initial_value_of_probability [IsProbabilityMeasure μ]
    (h : RandomBound E upper p C) (hf : MartingaleOnCover f F μ)
    (hp : 1 ≤ p) (hptop : p ≠ ∞) (hfn : MemLp (f n) p μ) :
    let R := rademacherELpNorm (fun i : Fin (n + 1) ↦ jumpDiff f i) p μ
    let D := eLpNorm (f n) p μ
    (if upper then R else D) ≤ C * (if upper then D else R) := by
  have hg := (hf.min_const n).martingale_of_forall_exists_le_integrable fun i ↦
    ⟨max i n, le_max_left _ _, by rw [min_eq_right (le_max_right _ _)]; exact hfn.integrable hp⟩
  have he (i : Fin (n + 1)) :
      jumpDiff (fun k ↦ f (min k n)) i = jumpDiff f i := by
    funext ω
    rw [jumpDiff_def, jumpDiff_def, min_eq_left (by omega : i.val ≤ n),
      min_eq_left (by omega : i.val - 1 ≤ n)]
  simpa only [he, min_self] using
    h.with_initial_value hg hp hptop (n := n) (by simpa only [min_self] using hfn)

private theorem RandomBound.with_initial_value_of_memLp [SigmaFinite (μ.trim (F.le 0))]
    (h : RandomBound E upper p C) (hf : MartingaleOnCover f F μ)
    (hp : 1 ≤ p) (hptop : p ≠ ∞) (hfn : MemLp (f n) p μ) :
    let R := rademacherELpNorm (fun i : Fin (n + 1) ↦ jumpDiff f i) p μ
    let D := eLpNorm (f n) p μ
    (if upper then R else D) ≤ C * (if upper then D else R) := by
  have hL (j : ℕ) (hj : j ≤ n) : MemLp (f j) p μ := by
    have := sigmaFiniteTrim_mono (μ := μ) (F.le j) (F.mono j.zero_le)
    exact hf.memLp_of_le hj hp hfn
  have hd (i : Fin (n + 1)) := (memLp_jumpDiff hL (by omega : i.val ≤ n)).aestronglyMeasurable
  dsimp only
  rw [rademacherELpNorm_eq_eLpNorm_eLpNorm _ _ _ hd]
  cases upper <;> refine eLpNorm_le_mul_of_forall_cond (F.le 0) ?_
  all_goals
    intro s hs h₀ hfin
    have := cond_isProbabilityMeasure_of_finite h₀ hfin
    have hfs : MartingaleOnCover f F μ[|s] := by
      rw [ProbabilityTheory.cond]
      exact (hf.restrict (fun j ↦ F.mono j.zero_le _ hs)).smul_measure
        (ENNReal.inv_ne_top.mpr h₀)
    have ht := h.with_initial_value_of_probability hfs hp hptop
      (n := n) (by
        rw [ProbabilityTheory.cond]
        exact (hfn.restrict s).smul_measure (ENNReal.inv_ne_top.mpr h₀))
    dsimp only at ht
    rw [rademacherELpNorm_eq_eLpNorm_eLpNorm _ _ _ (fun i ↦
      (hd i).mono_ac cond_absolutelyContinuous)] at ht
    exact ht

/-- Each one-sided randomized bound holds for all the jumps of a martingale on a cover,
including its initial value. The terminal norm may be infinite. Only the initial level
of the filtration is required to be σ-finite. -/
theorem RandomBound.with_initial_value_of_martingaleOnCover [SigmaFinite (μ.trim (F.le 0))]
    (h : RandomBound E upper p C) (hf : MartingaleOnCover f F μ)
    (hp : 1 ≤ p) (hptop : p ≠ ∞) (n : ℕ) :
    let R := rademacherELpNorm (fun i : Fin (n + 1) ↦ jumpDiff f i) p μ
    let D := eLpNorm (f n) p μ
    (if upper then R else D) ≤ C * (if upper then D else R) := by
  have hp₀ := (zero_lt_one.trans_le hp).ne'
  by_cases ht : eLpNorm (f n) p μ = ∞
  swap
  · exact h.with_initial_value_of_memLp hf hp hptop
      ((memLp_iff_eLpNorm_of_ne_zero hp₀).mpr (lt_top_iff_ne_top.mpr ht))
  have : Nontrivial E := by
    by_contra! hE
    simp [Subsingleton.elim (f n) 0] at ht
  have hC := (zero_lt_one.trans_le (h.one_le hp₀)).ne'
  have hr : rademacherELpNorm (fun i : Fin (n + 1) ↦ jumpDiff f i) p μ = ∞ := by
    -- The all-positive sign vector has positive mass and recovers the terminal value.
    rw [rademacherELpNorm_def]
    by_contra hR
    have hf' := ae_iff_of_countable.mp (ae_lt_top_of_eLpNorm_ne_top hp₀ hR) 1
      (Probability.uniformOn_univ_singleton_ne_zero _)
    simp only [Pi.one_apply, one_smul, sum_jumpDiff, ht, lt_self_iff_false] at hf'
  simp only [hr, ht, ite_self, ENNReal.mul_top hC, le_refl]

/-- Randomizing a finite Lᵖ difference sequence together with an initially measurable
value gives the same one-sided bound against the full terminal sum. -/
theorem RandomBound.le_of_lpDifferences_with_initial_value {d : Fin n → Ω → E}
    (h : RandomBound E upper p C) (hd : LpDifferences μ F p d)
    (hp : 1 ≤ p) (hptop : p ≠ ∞) {x : Ω → E} (hx : AEStronglyMeasurable[F 0] x μ) :
    let R := rademacherELpNorm (Fin.cons x d) p μ
    let D := eLpNorm (fun ω ↦ x ω + ∑ i, d i ω) p μ
    (if upper then R else D) ≤ C * (if upper then D else R) := by
  let := hd.sigmaFiniteFiltration
  obtain ⟨f, hf, hf₀, -, -, hdf, hsum⟩ := hd.exists_martingaleOnCover hp
  obtain ⟨g, hg, hxg⟩ := hx
  have hgm (j : ℕ) := hg.mono (F.mono j.zero_le)
  have hg' : MartingaleOnCover (fun _ ↦ g) F μ :=
    martingaleOnCover_const_fun hgm (fun j ↦
      (hgm j).aestronglyMeasurable.sigmaIntegrable (F.le j))
  have hj (i : Fin (n + 1)) :
      jumpDiff ((fun _ ↦ g) + f) i =ᵐ[μ] (Fin.cons x d : Fin (n + 1) → Ω → E) i := by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · filter_upwards [hxg] with ω hω
      simp [hf₀, hω]
    · filter_upwards [hdf j] with ω hω
      simpa only [Fin.val_succ, jumpDiff_succ, Pi.add_apply, add_sub_add_left_eq_sub,
        Fin.cons_succ, Pi.sub_apply] using hω
  have ht := h.with_initial_value_of_martingaleOnCover (hg'.add hf) hp hptop n
  dsimp only at ht
  rw [rademacherELpNorm_congr_ae _ _ _ hj, Pi.add_apply, eLpNorm_congr_ae
    (hxg.symm.add hsum)] at ht
  exact ht

end TauCeti.UMD

namespace MeasureTheory.Measure

/-- On one nonzero atomless σ-finite space, testing all finite Lᵖ difference sequences
detects each of the two randomized bounds separately, with the original constant. -/
theorem randomBound_iff_lpDifferences (μ : Measure Ω) [SigmaFinite μ] [NeZero μ] [NoAtoms μ]
    (hp : 1 ≤ p) (hptop : p ≠ ∞) :
    RandomBound E upper p C ↔ ∀ (F : Filtration ℕ m) (n : ℕ) (d : Fin n → Ω → E),
      LpDifferences μ F p d →
        let R := rademacherELpNorm d p μ
        let D := eLpNorm (fun ω ↦ ∑ i, d i ω) p μ
        (if upper then R else D) ≤ C * (if upper then D else R) := by
  refine ⟨fun h _ _ _ hd ↦ h.le_of_lpDifferences hd hp hptop, fun h ↦ ?_⟩
  obtain ⟨s, hs, -, hpos, hfin⟩ :=
    μ.exists_subset_measure_lt_top MeasurableSet.univ (measure_univ_pos.mpr (NeZero.ne μ))
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.mpr hfin.ne
  have : NoAtoms (μ.restrict s) := NoAtoms.restrict hs.nullMeasurableSet
  apply (randomBound_iff upper p C).mpr
  intro N ν hν G n d hd
  have : Nonempty (Fin N) := nonempty_of_isProbabilityMeasure ν
  obtain ⟨r, hr⟩ := NoAtoms.exists_measurePreserving_of_finite (μ := μ.restrict s)
    (ν := μ s • ν) (by simp)
  have ht := h _ n _
    (((hd.smul_measure hfin.ne).comap_of_measurePreserving hr).indicator_of_restrict hs)
  let k := μ s ^ (1 / p).toReal
  have hnorm (a : Fin n → ℤˣ) :
      eLpNorm (fun ω ↦ ∑ i, a i • s.indicator (d i ∘ r) ω) p μ =
        k * eLpNorm (fun z ↦ ∑ i, a i • d i z) p ν := by
    have he : (fun ω ↦ ∑ i, a i • s.indicator (d i ∘ r) ω) =
        s.indicator ((fun z ↦ ∑ i, a i • d i z) ∘ r) := by
      funext ω
      by_cases hw : ω ∈ s <;> simp [hw]
    rw [he, eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet,
      eLpNorm_comp_measurePreserving .of_discrete hr, eLpNorm_smul_measure_of_ne_zero hpos.ne',
      smul_eq_mul]
  have hplain := hnorm 1
  simp only [Pi.one_apply, one_smul] at hplain
  have hrandom : rademacherELpNorm (fun i ↦ s.indicator (d i ∘ r)) p μ =
      k * rademacherELpNorm d p ν := by
    simp_rw [rademacherELpNorm_def, hnorm]
    exact eLpNorm_const_mul_ennreal .of_discrete
  dsimp only at ht
  rw [hrandom, hplain] at ht
  have hk₀ : k ≠ 0 := (ENNReal.rpow_pos hpos hfin.ne).ne'
  have hk : k ≠ ∞ := ENNReal.rpow_ne_top_of_ne_zero hpos.ne' hfin.ne
  cases upper <;> simp only [Bool.false_eq_true, ↓reduceIte] at ht ⊢ <;>
    exact (ENNReal.mul_le_mul_iff_right hk₀ hk).mp (by
      simpa only [mul_left_comm (C : ℝ≥0∞) k] using ht)

/-- The same fixed-space characterization holds when the initial value is included
in the independent randomization and in the terminal sum. -/
theorem randomBound_iff_lpDifferences_with_initial_value (μ : Measure Ω)
    [SigmaFinite μ] [NeZero μ] [NoAtoms μ] (hp : 1 ≤ p) (hptop : p ≠ ∞) :
    RandomBound E upper p C ↔ ∀ (F : Filtration ℕ m) (n : ℕ) (d : Fin n → Ω → E),
      LpDifferences μ F p d → ∀ x : Ω → E, AEStronglyMeasurable[F 0] x μ →
        let R := rademacherELpNorm (Fin.cons x d) p μ
        let D := eLpNorm (fun ω ↦ x ω + ∑ i, d i ω) p μ
        (if upper then R else D) ≤ C * (if upper then D else R) := by
  refine ⟨fun h _ _ _ hd _ hx ↦ h.le_of_lpDifferences_with_initial_value hd hp hptop hx,
    fun h ↦ (μ.randomBound_iff_lpDifferences hp hptop).mpr fun F n d hd ↦ ?_⟩
  simpa only [rademacherELpNorm_fin_cons_zero, Pi.zero_apply, zero_add] using
    h F n d hd 0 stronglyMeasurable_zero.aestronglyMeasurable

end MeasureTheory.Measure
