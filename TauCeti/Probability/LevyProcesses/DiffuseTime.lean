/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.NNReal
public import TauCeti.Probability.InfinitelyDivisible.Exponent
public import TauCeti.Probability.LevyProcesses.Basic
import TauCeti.MeasureTheory.Measure.Prod.AESection
import TauCeti.Probability.InfinitelyDivisible.Atoms
import TauCeti.Probability.LevyProcesses.CadlagLaw
import TauCeti.Probability.LevyProcesses.Triplet

/-!
# Lévy processes which spend no time at zero

A real process `X` *spends no time at zero*, `TauCeti.DiffuseTime X P`, if `P (X t = 0) = 0` for
Lebesgue-almost every time `t`. For a jointly measurable process this says that almost every path
has a Lebesgue-null zero set (`TauCeti.diffuseTime_iff_ae_ae_ne`).

This is the hypothesis under which a Lévy process reaches its supremum at a single time. It holds
for a nonzero deterministic drift (`TauCeti.diffuseTime_drift`), and for every Lévy process with a
Gaussian part or an infinite Lévy measure (`TauCeti.IsLevyProcessInLaw.diffuseTime_of_triplet`). It
fails for the zero process and for the compound Poisson processes, which stay at `0` until their
first jump.

For a Lévy process the level `0` can be replaced by any other: if `X` spends no time at zero, then
for every `a`, `P (X t = a) = 0` for almost every `t`
(`TauCeti.IsLevyProcessInLaw.ae_ae_ne_of_diffuseTime`). The exceptional set of times depends on `a`:
the sum of the drift `t` and of a compound Poisson process has an atom at `t` at every time `t`.
The proof looks at pairs of times. Since `X s - X r` has the law of `X (s - r)`, for almost every
pair `(r, s)` the values `X r` and `X s` are almost surely different, so they are not both `a`. So
the set of times at which a path is at `a` has a Lebesgue-null square, and is itself null.

## References

* J. Bertoin, *Lévy Processes*, Cambridge University Press, 1996, Chapter VI.
-/

public section

open Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace TauCeti

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}

/-- A real process **spends no time at zero** if, for Lebesgue-almost every time `t`, its value at
time `t` is almost surely nonzero. -/
def DiffuseTime (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Prop :=
  ∀ᵐ t ∂nnvolume, P {ω | X t ω = 0} = 0

/-- The defining property of a process which spends no time at zero. -/
theorem diffuseTime_iff_measure_eq_zero :
    DiffuseTime X P ↔ ∀ᵐ t ∂nnvolume, P {ω | X t ω = 0} = 0 := .rfl

/-- A process spends no time at zero exactly when at almost every time its value is almost surely
nonzero. -/
theorem diffuseTime_iff_ae_ne : DiffuseTime X P ↔ ∀ᵐ t ∂nnvolume, ∀ᵐ ω ∂P, X t ω ≠ 0 := by
  simp only [diffuseTime_iff_measure_eq_zero, ae_iff, ne_eq, not_not]

/-- A jointly measurable process spends no time at zero exactly when almost every path is nonzero
at Lebesgue-almost every time. -/
theorem diffuseTime_iff_ae_ae_ne [SFinite P] (hX : Measurable (uncurry X)) :
    DiffuseTime X P ↔ ∀ᵐ ω ∂P, ∀ᵐ t ∂nnvolume, X t ω ≠ 0 :=
  diffuseTime_iff_ae_ne.trans <|
    Measure.ae_ae_comm (p := fun t ω ↦ X t ω ≠ 0) (hX (measurableSet_singleton 0).compl)

/-- A process spends no time at zero exactly when the negated process does not. -/
@[simp] theorem diffuseTime_neg_iff :
    DiffuseTime (fun t ω ↦ -X t ω) P ↔ DiffuseTime X P := by
  simp only [diffuseTime_iff_ae_ne, ne_eq, neg_eq_zero]

/-- A nonzero deterministic drift spends no time at zero. -/
theorem diffuseTime_drift {b : ℝ} (hb : b ≠ 0) : DiffuseTime (fun t (_ : Ω) ↦ b * t) P := by
  refine diffuseTime_iff_ae_ne.2 ?_
  filter_upwards [Measure.ae_ne nnvolume 0] with t ht
  exact ae_of_all _ fun _ ↦ mul_ne_zero hb (NNReal.coe_ne_zero.2 ht)

namespace IsLevyProcessInLaw

/-- A Lévy process with a Gaussian part or an infinite Lévy measure spends no time at zero: its laws
at positive times have no atoms. -/
theorem diffuseTime_of_triplet (hX : IsLevyProcessInLaw X P) {T : LevyTriplet}
    (hT : HasLevyTriplet (P.map (X 1)) T) (h : 0 < T.gaussVar ∨ T.levyMeasure univ = ∞) :
    DiffuseTime X P := by
  refine diffuseTime_iff_measure_eq_zero.2 ?_
  filter_upwards [Measure.ae_ne nnvolume 0] with t ht
  have h0 := (hX.hasLevyTriplet_map hT t).forall_measure_singleton_eq_zero_iff.2 (h.imp
    (fun h ↦ by simpa using mul_pos (pos_of_ne_zero ht) h)
    fun h ↦ by
      rw [LevyTriplet.smul_levyMeasure, _root_.smul_apply, h, ENNReal.smul_def, smul_eq_mul,
        ENNReal.mul_top (ENNReal.coe_ne_zero.2 ht)]) 0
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
  by_contra hne
  obtain ⟨r, hra, hr⟩ := ((Filter.not_eventually.1 hne).and_eventually hω).exists
  exact hne (hr.mono fun s hs hsa ↦ hs ⟨not_not.1 hra, hsa⟩)

end IsLevyProcessInLaw

end TauCeti
