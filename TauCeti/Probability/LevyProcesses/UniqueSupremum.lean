/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LevyProcesses.DiffuseTime
public import TauCeti.Probability.Process.SkorokhodSpace.SupremumTime
import TauCeti.MeasureTheory.Measure.Prod.AESection
import TauCeti.Probability.Independence.Fubini
import TauCeti.Probability.LevyProcesses.CadlagLaw
import TauCeti.Probability.Process.SkorokhodSpace.Extrema
import TauCeti.Probability.Process.SkorokhodSpace.ReversedSupremum

/-!
# A Lévy process reaches its supremum at a single time

Let `X` be a random càdlàg path which is a Lévy process in law and spends no time at zero
(`TauCeti.DiffuseTime`), and let `S t` be its supremum over `[0, t]`. For Lebesgue-almost every
horizon `t`, almost surely, there is exactly one time `s ≤ t` at which the path reaches `S t`, as a
value `X s` or as a left limit `X (s-)`: the supremum time `TauCeti.Cadlag.supTime` of the path
(`TauCeti.IsLevyProcessInLaw.ae_ae_apply_eq_runningSup_iff`). This time is then also the last point
up to `t` of the closure of the record times `{u | S u = X u}`
(`TauCeti.IsLevyProcessInLaw.ae_ae_isGreatest_supTime`).

Some condition is needed: a compound Poisson process has not jumped by time `t` with positive
probability, and then every time of `[0, t]` is a maximizing time. The horizon also has to be fixed
before the path: for the drift `t` minus a Poisson process, a path which jumps at a time `u < 1` and
has no other jump up to time `u + 1` reaches its supremum over `[0, u + 1]` at both `u` and `u + 1`.

## The proof

Suppose that a path reaches its supremum over `[0, t]` at two times `s₁ < s₂`, and let
`s₁ < a < b < s₂`. Then the suprema over `[0, a]` and over `[b, t]` agree. Relative to `X a`, this
says that

`sup_{[0,a]} X - X a = (X b - X a) + (sup_{[b,t]} X - X b)`,

where the three terms are independent. For fixed `a` and fixed `t - b`, the laws of the first and
of the last term do not depend on `b`, and the middle one avoids every given value at almost every
`b`. By Fubini's theorem, for every `a`, for almost every `t`, almost surely the equality holds for
almost no `b`. This is used for `a` in a countable dense set: two maximizing times `s₁ < s₂` would
give the equality for every `b` of an interval.

## References

* J. Bertoin, *Lévy Processes*, Cambridge University Press, 1996, Chapter VI, compare Proposition 4.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace TauCeti

namespace Cadlag

/-- The supremum of the path `x` over `[b, b + u]`, written as `x b` plus the running supremum of
the path restarted at `b`. -/
private noncomputable def supFrom (u b : ℝ≥0) (x : Cadlag ℝ) : ℝ :=
  x b + (restart b x).runningSup u

private theorem measurable_supFrom₂ :
    Measurable fun p : (ℝ≥0 × ℝ≥0) × Cadlag ℝ ↦ supFrom p.1.1 p.1.2 p.2 :=
  (measurable_eval₂.comp (measurable_snd.prodMk measurable_fst.snd)).add
    (measurable_runningSup₂.comp ((measurable_restart₂.comp
      (measurable_fst.snd.prodMk measurable_snd)).prodMk measurable_fst.fst))

private theorem supFrom_restart (u a r : ℝ≥0) (x : Cadlag ℝ) :
    supFrom u r (restart a x) = supFrom u (a + r) x - x a := by
  simp only [supFrom, restart_apply, restart_restart]
  ring

/-- If a path reaches its supremum over `[0, t]` at a time `s` after its supremum time, then the
suprema over `[0, a]` and `[b, t]` agree, for all `a < b` between the two times. -/
private theorem supFrom_eq_runningSup {x : Cadlag ℝ} {a b s t : ℝ≥0} (ha : x.supTime t ≤ a)
    (hab : a ≤ b) (hbs : b < s) (hst : s ≤ t) (hs : max (leftLim x s) (x s) = x.runningSup t) :
    x.runningSup a = supFrom (t - b) b x := by
  have hbt : b ≤ t := hbs.le.trans hst
  have hle {v : ℝ≥0} (hbv : b ≤ v) (hvt : v ≤ t) : x v ≤ supFrom (t - b) b x := by
    have h := (restart b x).le_runningSup (tsub_le_tsub_right hvt b)
    rwa [restart_apply, add_tsub_cancel_of_le hbv, sub_le_iff_le_add'] at h
  refine (le_antisymm (x.monotone_runningSup (hab.trans hbt)) (x.supTime_le_iff.1 ha)).trans
    (le_antisymm ?_ ?_)
  · rw [← hs]
    refine max_le (isClosed_Iic.mem_of_mapClusterPt (mapClusterPt_leftLim x s) ?_) (hle hbs.le hst)
    exact mem_of_superset (Ioc_mem_nhdsLE hbs) fun v hv ↦ hle hv.1.le (hv.2.trans hst)
  · rw [supFrom, ← le_sub_iff_add_le', runningSup_le_iff]
    intro v hv
    rw [restart_apply]
    exact sub_le_sub_right (x.le_runningSup ((add_le_add_right hv b).trans_eq
      (add_tsub_cancel_of_le hbt))) _

end Cadlag

open Cadlag

namespace IsLevyProcessInLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → Cadlag ℝ}

/-- For every `u` and `z`, the supremum over `[r, r + u]` is almost surely different from `z` at
almost every `r`. -/
private theorem ae_ae_supFrom_ne (hX : IsLevyProcessInLaw (fun t ω ↦ X ω t) P)
    (hd : DiffuseTime (fun t ω ↦ X ω t) P) (u : ℝ≥0) (z : ℝ) :
    ∀ᵐ r ∂nnvolume, ∀ᵐ ω ∂P, z ≠ supFrom u r (X ω) := by
  have := hX.isProbabilityMeasure
  have hXm : Measurable X := measurable_iff_eval.2 hX.measurable
  have hg : Measurable fun x : Cadlag ℝ ↦ x.runningSup u :=
    (measurable_eval u).comp continuous_runningSup.measurable
  refine (ae_ae_of_forall_indepFun (X := fun r ω ↦ (restart r (X ω)).runningSup u)
    (Y := fun r ω ↦ X ω r) (p := fun x y ↦ z ≠ y + x) (ρ := P.map fun ω ↦ (X ω).runningSup u)
    (fun r ↦ ?_) (fun r ↦ ?_) ?_ ?_ (.of_forall fun w ↦ ?_)).mono fun r hr ↦ hr
  · have h := ((hX.indepFun_stop_restart r).comp (measurable_eval r) hg).symm
    simpa only [comp_def, stop_apply, min_self] using h
  · have h := (hX.identDistrib_restart r).comp hg
    exact ⟨h.aemeasurable_fst, h.map_eq⟩
  · exact measurable_eval₂.comp ((hXm.comp measurable_snd).prodMk measurable_fst)
  · exact (measurableSet_eq_fun measurable_const (measurable_snd.add measurable_fst)).compl
  · filter_upwards [hX.ae_ae_ne_of_diffuseTime hd (z - w)] with r hr
    filter_upwards [hr] with ω hω h
    exact hω (eq_sub_of_add_eq h.symm)

/-- For every `a` and `u`, the suprema over `[0, a]` and over `[b, b + u]` are almost surely
different at almost every `b ≥ a`. -/
private theorem ae_ae_runningSup_ne_supFrom (hX : IsLevyProcessInLaw (fun t ω ↦ X ω t) P)
    (hd : DiffuseTime (fun t ω ↦ X ω t) P) (a u : ℝ≥0) :
    ∀ᵐ b ∂nnvolume, a ≤ b → ∀ᵐ ω ∂P, (X ω).runningSup a ≠ supFrom u b (X ω) := by
  have := hX.isProbabilityMeasure
  have hXm : Measurable X := measurable_iff_eval.2 hX.measurable
  have hF : Measurable fun x : Cadlag ℝ ↦ x.runningSup a - x a :=
    ((measurable_eval a).comp continuous_runningSup.measurable).sub (measurable_eval a)
  have hG (r : ℝ≥0) : Measurable (supFrom u r) :=
    measurable_supFrom₂.comp (f := fun x ↦ ((u, r), x)) (by fun_prop)
  refine (ae_nnvolume_const_add_iff a).1 ?_
  -- Read everything relative to the value at `a`.
  refine (ae_ae_of_forall_indepFun (P := P) (X := fun _ ω ↦ (X ω).runningSup a - X ω a)
    (Y := fun r ω ↦ supFrom u r (restart a (X ω))) (p := (· ≠ ·)) (fun r ↦ ?_)
    (fun _ ↦ hasLaw_map (hF.comp hXm).aemeasurable) ?_ ?_ (.of_forall fun z ↦ ?_)).mono
    fun r hr ↦ ?_
  · have h := (hX.indepFun_stop_restart a).comp hF (hG r)
    simpa only [comp_def, runningSup_stop, stop_apply, min_self] using h
  · exact measurable_supFrom₂.comp ((measurable_const.prodMk measurable_fst).prodMk
      (measurable_restart₂.comp (measurable_const.prodMk (hXm.comp measurable_snd))))
  · exact (measurableSet_eq_fun measurable_fst measurable_snd).compl
  · filter_upwards [hX.ae_ae_supFrom_ne hd u z] with r hr
    exact ((hX.identDistrib_restart a).symm.comp (hG r)).ae_snd (p := (z ≠ ·))
      (measurableSet_eq_fun measurable_const measurable_id).compl hr
  · filter_upwards [hr] with ω hω h
    exact hω (by rw [supFrom_restart, h])

/-- For every `a`, at almost every horizon `t`, almost surely, the suprema over `[0, a]` and over
`[b, t]` are different for almost every `b` between `a` and `t`. -/
private theorem ae_ae_ae_runningSup_ne_supFrom (hX : IsLevyProcessInLaw (fun t ω ↦ X ω t) P)
    (hd : DiffuseTime (fun t ω ↦ X ω t) P) (a : ℝ≥0) :
    ∀ᵐ t ∂nnvolume, ∀ᵐ ω ∂P, ∀ᵐ b ∂nnvolume,
      a ≤ b → b ≤ t → (X ω).runningSup a ≠ supFrom (t - b) b (X ω) := by
  have := hX.isProbabilityMeasure
  have hXm : Measurable X := measurable_iff_eval.2 hX.measurable
  have hE : MeasurableSet {p : (ℝ≥0 × ℝ≥0) × Ω |
      (X p.2).runningSup a ≠ supFrom p.1.1 p.1.2 (X p.2)} :=
    (measurableSet_eq_fun (((measurable_eval a).comp continuous_runningSup.measurable).comp
      (hXm.comp measurable_snd)) (measurable_supFrom₂.comp
        (measurable_fst.prodMk (hXm.comp measurable_snd)))).compl
  have hab : MeasurableSet {p : ℝ≥0 × ℝ≥0 | a ≤ p.2} := measurable_snd measurableSet_Ici
  -- Exchange `b` and the length `u` of the second interval, then replace `u` by `t = b + u`.
  have h1 : ∀ᵐ b ∂nnvolume, ∀ᵐ u ∂nnvolume, a ≤ b → ∀ᵐ ω ∂P,
      (X ω).runningSup a ≠ supFrom u b (X ω) :=
    (Measure.ae_ae_comm (hab.imp (measurableSet_setOfPred_ae
      (P := fun (p : ℝ≥0 × ℝ≥0) ω ↦ (X ω).runningSup a ≠ supFrom p.1 p.2 (X ω)) hE))).1
      (ae_of_all _ fun u ↦ hX.ae_ae_runningSup_ne_supFrom hd a u)
  have h2 : ∀ᵐ b ∂nnvolume, ∀ᵐ t ∂nnvolume, ∀ᵐ ω ∂P, a ≤ b → b ≤ t →
      (X ω).runningSup a ≠ supFrom (t - b) b (X ω) := by
    filter_upwards [h1] with b hb
    refine ((ae_nnvolume_const_add_iff b (p := fun t ↦ a ≤ b → ∀ᵐ ω ∂P,
      (X ω).runningSup a ≠ supFrom (t - b) b (X ω))).1
        (by simpa only [add_tsub_cancel_left] using hb)).mono fun t ht ↦ ?_
    by_cases h : a ≤ b ∧ b ≤ t
    · exact (ht h.2 h.1).mono fun ω hω _ _ ↦ hω
    · exact ae_of_all _ fun ω ha hb ↦ (h ⟨ha, hb⟩).elim
  have hE' : MeasurableSet {p : (ℝ≥0 × ℝ≥0) × Ω | a ≤ p.1.1 → p.1.1 ≤ p.1.2 →
      (X p.2).runningSup a ≠ supFrom (p.1.2 - p.1.1) p.1.1 (X p.2)} :=
    (measurable_fst.fst measurableSet_Ici).imp <|
      (measurableSet_le measurable_fst.fst measurable_fst.snd).imp <|
        hE.preimage (((measurable_fst.snd.sub measurable_fst.fst).prodMk measurable_fst.fst).prodMk
          measurable_snd)
  refine ((Measure.ae_ae_comm (measurableSet_setOfPred_ae (P := fun (p : ℝ≥0 × ℝ≥0) ω ↦ a ≤ p.1 →
    p.1 ≤ p.2 → (X ω).runningSup a ≠ supFrom (p.2 - p.1) p.1 (X ω)) hE')).1 h2).mono fun t ht ↦ ?_
  exact (Measure.ae_ae_comm (hE'.preimage
    ((measurable_fst.prodMk measurable_const).prodMk measurable_snd))).1 ht

/-- **A Lévy process reaches its supremum at a single time.** Let the random càdlàg path `X` be a
Lévy process in law which spends no time at zero. For almost every horizon `t`, almost surely, the
supremum time is the only time `s ≤ t` at which the value or the left limit of the path is its
supremum over `[0, t]`. At `s = 0` the left limit is the value `X 0`. -/
theorem ae_ae_apply_eq_runningSup_iff (hX : IsLevyProcessInLaw (fun t ω ↦ X ω t) P)
    (hd : DiffuseTime (fun t ω ↦ X ω t) P) :
    ∀ᵐ t ∂nnvolume, ∀ᵐ ω ∂P, ∀ s ≤ t,
      (X ω s = (X ω).runningSup t ∨ leftLim (X ω) s = (X ω).runningSup t) ↔
        s = (X ω).supTime t := by
  have h (n : ℕ) := hX.ae_ae_ae_runningSup_ne_supFrom hd (TopologicalSpace.denseSeq ℝ≥0 n)
  filter_upwards [ae_all_iff.2 h] with t ht
  filter_upwards [ae_all_iff.2 ht] with ω hω s hst
  rw [or_comm, ← max_leftLim_eq_runningSup_iff hst]
  refine ⟨fun hs ↦ ((supTime_le_of_max_leftLim_eq hs).lt_or_eq.resolve_left fun hlt ↦ ?_).symm,
    fun hs ↦ hs ▸ (X ω).max_leftLim_supTime t⟩
  obtain ⟨n, ha, has⟩ :=
    (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo (nonempty_Ioo.2 hlt)
  -- The interval between this `a` and `s` has positive length, so it contains a good `b`.
  have hpos : nnvolume (Ioo (TopologicalSpace.denseSeq ℝ≥0 n) s) ≠ 0 := by
    rw [nnvolume_Ioo, ENNReal.coe_ne_zero]
    exact (tsub_pos_of_lt has).ne'
  obtain ⟨b, hb, hgood⟩ :=
    ((frequently_ae_mem_iff.2 hpos).and_eventually (hω n)).exists
  exact hgood hb.1.le (hb.2.le.trans hst) (supFrom_eq_runningSup ha.le hb.1.le hb.2 hst hs)

/-- **The supremum time of a Lévy process is its last record.** Let the random càdlàg path `X` be a
Lévy process in law which spends no time at zero. For almost every horizon `t`, almost surely, the
supremum time is the last point up to `t` of the closure of the set of times at which the path
equals its running supremum. -/
theorem ae_ae_isGreatest_supTime (hX : IsLevyProcessInLaw (fun t ω ↦ X ω t) P)
    (hd : DiffuseTime (fun t ω ↦ X ω t) P) :
    ∀ᵐ t ∂nnvolume, ∀ᵐ ω ∂P,
      IsGreatest (closure {u | (X ω).runningSup u = X ω u} ∩ Iic t) ((X ω).supTime t) := by
  filter_upwards [hX.ae_ae_apply_eq_runningSup_iff hd] with t ht
  filter_upwards [ht] with ω hω
  exact isGreatest_supTime fun s hst hs ↦
    (hω s hst).1 ((max_leftLim_eq_runningSup_iff hst).1 hs).symm

end IsLevyProcessInLaw

end TauCeti
