/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.InfinitelyDivisible.Exponent
public import TauCeti.Probability.LevyProcesses.Basic
public import TauCeti.Probability.Process.Occupation.DiffuseTime
import TauCeti.MeasureTheory.Measure.Prod.AESection
import TauCeti.Probability.InfinitelyDivisible.Atoms
import TauCeti.Probability.LevyProcesses.CadlagLaw
import TauCeti.Probability.LevyProcesses.Jump.Summable
import TauCeti.Probability.LevyProcesses.Triplet

/-!
# Lévy processes which spend no time at zero

A real process `X` spends no time at zero, `TauCeti.DiffuseTime X P`, if `P (X t = 0) = 0` for
Lebesgue-almost every time `t`. Under this hypothesis, for Lebesgue-almost every horizon `t`, a Lévy
process with càdlàg paths almost surely reaches its supremum over `[0, t]`, as a value or as a left
limit, at a single time. The hypothesis holds for a nonzero deterministic drift
(`TauCeti.diffuseTime_drift`), and for every Lévy process with a Gaussian part or an infinite Lévy
measure (`TauCeti.IsLevyProcessInLaw.diffuseTime_of_triplet`). It fails for the zero process and for
the compound Poisson processes, which stay at `0` until their first jump.

If a Lévy process has a Gaussian part or an infinite Lévy measure, then moreover the law of `X t`
has no atoms at any time `t > 0` (`TauCeti.IsLevyProcessInLaw.nullSingletonClass_map_of_triplet`).
This applies to a Lévy process which is regular on both sides of zero, in the sense that almost
every path takes both positive and negative values on some fixed interval `[0, t]`
(`TauCeti.IsLevyProcess.nullSingletonClass_map_of_ae_exists_neg_and_pos`). Indeed, without a
Gaussian part and with a finite Lévy measure, a Lévy process follows a line through the origin until
its first jump, with positive probability on `[0, t]`, and a line through the origin does not change
sign (`TauCeti.IsLevyProcess.gaussVar_pos_or_levyMeasure_univ_eq_top_of_ae_exists_neg_and_pos`).
Such a process spends no time at zero
(`TauCeti.IsLevyProcess.diffuseTime_of_ae_exists_neg_and_pos`). The hypothesis is unchanged when
`X` is replaced by `-X`, so this also applies to `-X` once `-X` is known to be a Lévy process.

For a Lévy process the level `0` can be replaced by any other: if `X` spends no time at zero, then
for every `a`, `P (X t = a) = 0` for almost every `t`
(`TauCeti.IsLevyProcessInLaw.ae_ae_ne_of_diffuseTime`). The exceptional set of times depends on `a`:
the sum of the drift `t` and of a compound Poisson process has an atom at `t` at every time `t`. The
proof looks at pairs of times. For `r ≤ s` the increment `X s - X r` has the law of `X (s - r)`, so
for almost every pair `(r, s)` with `r ≤ s`, and by symmetry for almost every pair, the values `X r`
and `X s` are almost surely different, and they are not both `a`. Now replace `X` by a càdlàg
modification, which is jointly measurable. For almost every path of this modification, the set of
times at which the path is at `a` has a Lebesgue-null square, and is itself null.

## References

* J. Bertoin, *Lévy Processes*, Cambridge University Press, 1996, Chapter VI.
* K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge Studies in
  Advanced Mathematics 68, Cambridge University Press, 1999, Theorem 27.4.
-/

public section

open Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace TauCeti

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}

namespace IsLevyProcessInLaw

/-- **Doeblin's criterion along a Lévy process.** If the law of `X 1` has a Gaussian part or an
infinite Lévy measure, then the law of `X t` has no atoms at any time `t > 0`. -/
theorem nullSingletonClass_map_of_triplet (hX : IsLevyProcessInLaw X P) {T : LevyTriplet}
    (hT : HasLevyTriplet (P.map (X 1)) T) (h : 0 < T.gaussVar ∨ T.levyMeasure univ = ∞)
    {t : ℝ≥0} (ht : t ≠ 0) : NullSingletonClass (P.map (X t)) :=
  ⟨(hX.hasLevyTriplet_map hT t).forall_measure_singleton_eq_zero_iff.2 (h.imp
    (fun h ↦ by simpa using mul_pos (pos_of_ne_zero ht) h)
    fun h ↦ by
      simp only [LevyTriplet.smul_levyMeasure, _root_.smul_apply, h, ENNReal.smul_top t,
        ite_eq_right ht])⟩

/-- A Lévy process with a Gaussian part or an infinite Lévy measure spends no time at zero: its laws
at positive times have no atoms. -/
theorem diffuseTime_of_triplet (hX : IsLevyProcessInLaw X P) {T : LevyTriplet}
    (hT : HasLevyTriplet (P.map (X 1)) T) (h : 0 < T.gaussVar ∨ T.levyMeasure univ = ∞) :
    DiffuseTime X P := by
  refine diffuseTime_iff_measure_eq_zero.2 ?_
  filter_upwards [Measure.ae_ne nnvolume 0] with t ht
  have := hX.nullSingletonClass_map_of_triplet hT h ht
  have h0 := measure_singleton (μ := P.map (X t)) 0
  rwa [Measure.map_apply (hX.measurable t) (measurableSet_singleton 0)] at h0

/-- **A Lévy process which spends no time at zero spends no time at any level**: for every `a`, at
almost every time its value is almost surely different from `a`. -/
theorem ae_ae_ne_of_diffuseTime (hX : IsLevyProcessInLaw X P) (hd : DiffuseTime X P) (a : ℝ) :
    ∀ᵐ t ∂nnvolume, ∀ᵐ ω ∂P, X t ω ≠ a := by
  have := hX.isProbabilityMeasure
  -- A càdlàg modification is jointly measurable.
  obtain ⟨Y, hYm, hY, hYX⟩ := hX.exists_isLevyProcess_modification
  suffices h : ∀ᵐ t ∂nnvolume, ∀ᵐ ω ∂P, Y ω t ≠ a from h.mono fun t ht ↦ by
    filter_upwards [ht, hYX t] with ω h1 h2 using h2 ▸ h1
  have hY₂ : Measurable fun p : ℝ≥0 × Ω ↦ Y p.2 p.1 :=
    Cadlag.measurable_eval₂.comp ((hYm.comp measurable_snd).prodMk measurable_fst)
  have hE : MeasurableSet {p : (ℝ≥0 × ℝ≥0) × Ω | ¬(Y p.2 p.1.1 = a ∧ Y p.2 p.1.2 = a)} :=
    (((hY₂.comp (measurable_fst.fst.prodMk measurable_snd)) (measurableSet_singleton a)).inter
      ((hY₂.comp (measurable_fst.snd.prodMk measurable_snd)) (measurableSet_singleton a))).compl
  have hq : MeasurableSet {p : ℝ≥0 × ℝ≥0 | ∀ᵐ ω ∂P, ¬(Y ω p.1 = a ∧ Y ω p.2 = a)} :=
    measurableSet_setOfPred_ae (P := fun (p : ℝ≥0 × ℝ≥0) ω ↦ ¬(Y ω p.1 = a ∧ Y ω p.2 = a)) hE
  -- For `r ≤ s` the increment `Y s - Y r` has the law of `X (s - r)`.
  have hle (r : ℝ≥0) :
      ∀ᵐ s ∂nnvolume, r ≤ s → ∀ᵐ ω ∂P, ¬(Y ω r = a ∧ Y ω s = a) := by
    refine (ae_nnvolume_const_add_iff r).1 ?_
    filter_upwards [diffuseTime_iff_ae_ne.1 hd] with t ht
    have h0 : ∀ᵐ ω ∂P, Y ω t ≠ 0 := by
      filter_upwards [ht, hYX t] with ω h1 h2 using h2 ▸ h1
    filter_upwards [(hY.identDistrib_eval_add_sub r t).symm.ae_snd (p := (· ≠ 0))
      (measurableSet_singleton 0).compl h0] with ω hω h
    exact hω (sub_eq_zero.2 (h.2.trans h.1.symm))
  -- By symmetry the order of the two times does not matter.
  have hge : ∀ᵐ s ∂nnvolume, ∀ᵐ r ∂nnvolume, r ≤ s → ∀ᵐ ω ∂P, ¬(Y ω r = a ∧ Y ω s = a) :=
    (Measure.ae_ae_comm <| (measurableSet_le measurable_fst measurable_snd).imp hq).1
      (ae_of_all _ hle)
  have hall : ∀ᵐ r ∂nnvolume, ∀ᵐ s ∂nnvolume, ∀ᵐ ω ∂P, ¬(Y ω r = a ∧ Y ω s = a) := by
    filter_upwards [hge] with r hr
    filter_upwards [hle r, hr] with s h1 h2
    rcases le_total r s with h | h
    · exact h1 h
    · exact (h2 h).mono fun ω hω ↦ fun h' ↦ hω h'.symm
  refine (Measure.ae_ae_comm (hY₂ (measurableSet_singleton a).compl)).2 ?_
  -- Exchange the quantifiers: almost every path is at `a` at almost no pair of times.
  have hpath : ∀ᵐ ω ∂P, ∀ᵐ r ∂nnvolume, ∀ᵐ s ∂nnvolume, ¬(Y ω r = a ∧ Y ω s = a) := by
    refine (Measure.ae_ae_comm ?_).1 (hall.mono fun r hr ↦ (Measure.ae_ae_comm ?_).1 hr)
    · exact measurableSet_setOfPred_ae
        (P := fun (p : ℝ≥0 × Ω) s ↦ ¬(Y p.2 p.1 = a ∧ Y p.2 s = a))
        (hE.preimage ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd))
    · exact hE.preimage ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  filter_upwards [hpath] with ω hω
  simp only [not_and, Filter.eventually_imp_distrib_left] at hω
  rwa [Filter.eventually_imp_distrib_right, Filter.Frequently, not_imp_self] at hω

end IsLevyProcessInLaw

namespace IsLevyProcess

/-- **A Lévy process changing sign near zero has a Gaussian part or infinitely many jumps.** If
almost every path of the Lévy process `X` takes both a negative and a positive value on `[0, t]`,
then the law of `X 1` has a Gaussian part or an infinite Lévy measure. -/
theorem gaussVar_pos_or_levyMeasure_univ_eq_top_of_ae_exists_neg_and_pos (hX : IsLevyProcess X P)
    {T : LevyTriplet} (hT : HasLevyTriplet (P.map (X 1)) T) {t : ℝ≥0}
    (h : ∀ᵐ ω ∂P, (∃ s ≤ t, X s ω < 0) ∧ ∃ s ≤ t, 0 < X s ω) :
    0 < T.gaussVar ∨ T.levyMeasure univ = ∞ := by
  by_contra! hT'
  set d := T.drift - ∫ x, Real.truncate 1 x ∂T.levyMeasure
  have hline := hX.measure_forall_eq_drift_mul_eq_expNeg hT (nonpos_iff_eq_zero.1 hT'.1) t
  -- Almost surely the path is not on the line `s ↦ d s` throughout `[0, t]`.
  have hnull : P {ω | ∀ s ≤ t, X s ω = d * s} = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [h] with ω ⟨⟨s, hs, hneg⟩, s', hs', hpos⟩ hω
    rw [hω s hs] at hneg
    rw [hω s' hs'] at hpos
    rcases le_total 0 d with hd | hd
    · exact (mul_nonneg hd s.val_nonneg).not_gt hneg
    · exact (mul_nonpos_of_nonpos_of_nonneg hd s'.val_nonneg).not_gt hpos
  -- But the path follows this line with probability `exp (-t ν(ℝ)) > 0`.
  rw [hnull, eq_comm, ENNReal.coe_eq_zero, ENNReal.expNeg_eq_zero_iff, ENNReal.mul_eq_top] at hline
  simp [hT'.2] at hline

/-- **A Lévy process changing sign near zero has diffuse laws.** If almost every path of the Lévy
process `X` takes both a negative and a positive value on `[0, t]`, then the law of `X u` has no
atoms at any time `u > 0`. -/
theorem nullSingletonClass_map_of_ae_exists_neg_and_pos (hX : IsLevyProcess X P) {t : ℝ≥0}
    (h : ∀ᵐ ω ∂P, (∃ s ≤ t, X s ω < 0) ∧ ∃ s ≤ t, 0 < X s ω) {u : ℝ≥0} (hu : u ≠ 0) :
    NullSingletonClass (P.map (X u)) :=
  have ⟨_, hT⟩ := hX.exists_hasLevyTriplet
  hX.nullSingletonClass_map_of_triplet hT
    (hX.gaussVar_pos_or_levyMeasure_univ_eq_top_of_ae_exists_neg_and_pos hT h) hu

/-- **A Lévy process changing sign near zero spends no time at zero.** If almost every path of the
Lévy process `X` takes both a negative and a positive value on `[0, t]`, then `X` spends no time at
zero. The hypothesis is symmetric in the sign of `X`, so this also applies to `-X` once `-X` is
known to be a Lévy process. -/
theorem diffuseTime_of_ae_exists_neg_and_pos (hX : IsLevyProcess X P) {t : ℝ≥0}
    (h : ∀ᵐ ω ∂P, (∃ s ≤ t, X s ω < 0) ∧ ∃ s ≤ t, 0 < X s ω) : DiffuseTime X P :=
  have ⟨_, hT⟩ := hX.exists_hasLevyTriplet
  hX.diffuseTime_of_triplet hT
    (hX.gaussVar_pos_or_levyMeasure_univ_eq_top_of_ae_exists_neg_and_pos hT h)

end IsLevyProcess

end TauCeti
