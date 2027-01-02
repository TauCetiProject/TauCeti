/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SkorokhodSpace.Unit.StepPath
public import TauCeti.Topology.ContinuousMap.Vervaat

import TauCeti.Data.List.Rotate.Basic
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.Process.SkorokhodSpace.Unit.Evaluation
import TauCeti.Probability.Process.SkorokhodSpace.Unit.Extrema
import TauCeti.Probability.Process.SkorokhodSpace.Unit.Measurable
import TauCeti.Topology.Order.LeftRightLim
import TauCeti.Topology.UnitInterval.NNReal

/-!
# The Vervaat transform of càdlàg paths on the unit interval

A real càdlàg path `f` on the unit interval reaches its infimum `m` at some time `t`, as the value
`f t` or as the left limit of `f` at `t`: `min (leftLim f t) (f t) = m`. The first such time is
`TauCeti.CadlagUnit.vervaatTime f`, denoted `g` below. The Vervaat transform
`TauCeti.CadlagUnit.vervaat f` exchanges the parts of `f` before and after `g`: its value at `t` is
`f (g + t) - m` if `g + t ≤ 1`, and `f (g + t - 1) + (f 1 - f 0) - m` if `1 ≤ g + t`. It is a
càdlàg path for every `f`. It starts at `0` exactly when `f g = m`
(`TauCeti.CadlagUnit.vervaat_apply_zero_eq_zero_iff`); otherwise `f` jumps at `g`, reaches `m` there
only as a left limit, and the transform starts at `f g - m > 0`.

The transform is Borel measurable for the J1 topology (`TauCeti.CadlagUnit.measurable_vervaat`). It
is continuous at every path `f` that reaches its infimum at a single time `g`, is continuous at `g`
and, if `g = 0`, is also continuous at `1` (`TauCeti.CadlagUnit.continuousAt_vervaat`). For the
proof, the transform is written as the shift by `g` of a path of the half-line, equal to `f - m` on
`[0, 1)` and to the continuation of `f - m` by the increments of `f` on `[1, 2]`. This path is a
continuous function of `f` even if `f` jumps at `1`, and the shift is jointly continuous in the time
and the path (`TauCeti.Cadlag.continuousAt_shift₂`).

On the step path of a finite sequence, the transform acts by rotating the increments of the sequence
at its first minimum (`TauCeti.CadlagUnit.vervaat_unitStepPath`,
`TauCeti.CadlagUnit.vervaat_unitStepPath_sum_take`). On a continuous path `h`, it is the transform
`ContinuousMap.vervaat h` of `TauCeti.Topology.ContinuousMap.Vervaat` exactly when `h 0 = h 1`
(`TauCeti.CadlagUnit.vervaat_ofContinuous_eq_iff`). For every continuous path `h`,
`ContinuousMap.vervaat h` is the transform of the drift-corrected path
`t ↦ h t - t (h 1 - h 0)`
(`TauCeti.CadlagUnit.vervaat_ofContinuous_driftCorrected`). A continuous path is a continuity point
if it attains its minimum at a single time (`TauCeti.CadlagUnit.continuousAt_vervaat_ofContinuous`).

Let random càdlàg paths converge in law to `Z`. Their first minimum times converge in law to that of
`Z` if almost every path of `Z` reaches its infimum at a single time, and their Vervaat transforms
converge in law to that of `Z` if the transform is continuous at almost every path of `Z`. In the
second case, if the paths are step paths of random walks, then the step paths of the walks with
increments rotated at the first minimum converge in law to the Vervaat transform of `Z`.

## Main declarations

* `TauCeti.CadlagUnit.isClosed_setOf_min_leftLim_eq_iInf`: the set of pairs `(f, t)` such that `f`
  reaches its infimum at `t` is closed.
* `TauCeti.CadlagUnit.vervaatTime`: the first time at which a path reaches its infimum.
* `TauCeti.CadlagUnit.lowerSemicontinuous_vervaatTime`,
  `TauCeti.CadlagUnit.measurable_vervaatTime`, `TauCeti.CadlagUnit.continuousAt_vervaatTime`: its
  regularity as a function of the path.
* `TauCeti.CadlagUnit.vervaat`: the Vervaat transform, with values given by
  `TauCeti.CadlagUnit.vervaat_apply_of_add_le_one` and
  `TauCeti.CadlagUnit.vervaat_apply_of_one_le_add`.
* `TauCeti.CadlagUnit.measurable_vervaat`, `TauCeti.CadlagUnit.continuousAt_vervaat`: its
  measurability and its continuity points.
* `TauCeti.CadlagUnit.vervaat_ofContinuous`, `TauCeti.CadlagUnit.vervaat_ofContinuous_eq_iff`,
  `TauCeti.CadlagUnit.vervaat_ofContinuous_driftCorrected`: comparison with the transform of
  continuous paths.
* `TauCeti.CadlagUnit.continuousAt_vervaat_ofContinuous`: continuity of the transform at the
  continuous paths with a single minimum time.
* `TauCeti.CadlagUnit.natCast_mul_vervaatTime_unitStepPath`,
  `TauCeti.CadlagUnit.vervaat_unitStepPath`, `TauCeti.CadlagUnit.vervaat_unitStepPath_sum_take`: the
  first minimum time and the transform of a step path.
* `MeasureTheory.TendstoInDistribution.cadlagUnit_vervaatTime`,
  `MeasureTheory.TendstoInDistribution.cadlagUnit_vervaat`: convergence in law of first minimum
  times and of Vervaat transforms.
* `MeasureTheory.TendstoInDistribution.unitStepPath_sum_take_rotate`: convergence in law of the step
  paths of rotated random walks.

## References

* W. Vervaat, *A relation between Brownian bridge and Brownian excursion*, Ann. Probab. 7 (1979),
  143-149.
* I. Kortchemski, *Invariance principles for Galton–Watson trees conditioned on the number of
  leaves*, arXiv:1110.2163v4, Definition 6.6 and Corollary 6.7, p. 36, and Proposition 6.9, p. 37.
* I. Kortchemski, *random-trees-lean* v1.0.1, github.com/igor-kortchemski/random-trees-lean,
  commit `3fe0ebb65a83f140bcdc288df6a00d659476cba3`: an earlier formalization on `[0,T]`, with
  `BGW.Skorokhod.vervaatTime`, `BGW.Skorokhod.vervaatD`, `BGW.Skorokhod.continuousAt_vervaatD`,
  `BGW.Skorokhod.measurable_vervaatD`, `BGW.Skorokhod.vervaatD_stepPath`,
  `BGW.Skorokhod.vervaatTime_ofContinuous` and, for loops, `BGW.Skorokhod.vervaatD_ofContinuous`
  (statement reference only).
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped NNReal unitInterval

namespace TauCeti.CadlagUnit

/-! ### The first minimum time -/

section VervaatTime

variable {f : CadlagUnit ℝ} {t : I}

/-- The infimum of a path is at most its value and its left limit at every time. -/
theorem iInf_le_min_leftLim (f : CadlagUnit ℝ) (t : I) : ⨅ s, f s ≤ min (leftLim f t) (f t) :=
  le_min (le_leftLim_of_eventually_le (.of_forall (iInf_le_apply f))) (iInf_le_apply f t)

/-- The set of pairs `(f, t)` such that `f` reaches its infimum at time `t`, as a value or as a left
limit, is closed. -/
theorem isClosed_setOf_min_leftLim_eq_iInf :
    IsClosed {p : CadlagUnit ℝ × I | min (leftLim p.1 p.2) (p.1 p.2) = ⨅ s, p.1 s} := by
  convert (lowerSemicontinuous_min_leftLim.add
    (continuous_iInf.comp continuous_fst).neg.lowerSemicontinuous).isClosed_preimage 0 using 1
  ext p
  simp [(iInf_le_min_leftLim p.1 p.2).ge_iff_eq, eq_comm, ← sub_eq_add_neg]

/-- Every path reaches its infimum, as a value or as a left limit. -/
theorem exists_min_leftLim_eq_iInf (f : CadlagUnit ℝ) :
    ∃ t, min (leftLim f t) (f t) = ⨅ s, f s := by
  obtain ⟨t, -, ht⟩ := (lowerSemicontinuous_min_leftLim.comp
    (Continuous.prodMk_right f)).lowerSemicontinuousOn univ |>.exists_isMinOn univ_nonempty
      isCompact_univ
  exact ⟨t, le_antisymm (le_ciInf fun s ↦ (ht (mem_univ s)).trans (min_le_right _ _))
    (iInf_le_min_leftLim f t)⟩

/-- The first time at which a path reaches its infimum, as a value or as a left limit. -/
noncomputable def vervaatTime (f : CadlagUnit ℝ) : I :=
  sInf {t | min (leftLim f t) (f t) = ⨅ s, f s}

/-- The defining formula of the first minimum time. -/
theorem vervaatTime_def (f : CadlagUnit ℝ) :
    vervaatTime f = sInf {t | min (leftLim f t) (f t) = ⨅ s, f s} := (rfl)

/-- A path reaches its infimum at its first minimum time, as a value or as a left limit. -/
theorem min_leftLim_vervaatTime (f : CadlagUnit ℝ) :
    min (leftLim f (vervaatTime f)) (f (vervaatTime f)) = ⨅ s, f s :=
  (isClosed_setOf_min_leftLim_eq_iInf.preimage (Continuous.prodMk_right f)).csInf_mem
    (exists_min_leftLim_eq_iInf f) (OrderBot.bddBelow _)

/-- The first minimum time is at most every time at which the path reaches its infimum. -/
theorem vervaatTime_le (h : min (leftLim f t) (f t) = ⨅ s, f s) : vervaatTime f ≤ t :=
  csInf_le (OrderBot.bddBelow _) h

/-- The first minimum time is at most `t` exactly when the path reaches its infimum on `[0, t]`. -/
theorem vervaatTime_le_iff :
    vervaatTime f ≤ t ↔ ∃ s ≤ t, min (leftLim f s) (f s) = ⨅ r, f r :=
  ⟨fun h ↦ ⟨_, h, min_leftLim_vervaatTime f⟩, fun ⟨_, hs, h⟩ ↦ (vervaatTime_le h).trans hs⟩

/-- A constant path reaches its infimum at time `0`. -/
@[simp] theorem vervaatTime_const (a : ℝ) : vervaatTime (const a) = 0 :=
  le_antisymm (vervaatTime_le (by
    rw [leftLim_eq_of_isBot fun _ ↦ unitInterval.nonneg']; simp)) unitInterval.nonneg'

/-- The paths that reach their infimum at some time of a closed set form a closed set. -/
private theorem isClosed_setOf_exists_mem {K : Set I} (hK : IsClosed K) :
    IsClosed {f : CadlagUnit ℝ | ∃ t ∈ K, min (leftLim f t) (f t) = ⨅ s, f s} := by
  convert isClosedMap_fst_of_compactSpace _
    (isClosed_setOf_min_leftLim_eq_iInf.inter (hK.preimage continuous_snd)) using 1
  ext f
  simp [and_comm]

/-- The first minimum time is a lower semicontinuous function of the path. -/
theorem lowerSemicontinuous_vervaatTime : LowerSemicontinuous vervaatTime := by
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun t ↦ ?_
  convert isClosed_setOf_exists_mem (isClosed_Iic (a := t)) using 1
  ext f
  exact vervaatTime_le_iff

/-- The first minimum time is a Borel function of the path. -/
theorem measurable_vervaatTime : Measurable vervaatTime :=
  lowerSemicontinuous_vervaatTime.measurable

/-- The first minimum time is continuous at every path that reaches its infimum at a single time. -/
theorem continuousAt_vervaatTime {g : I} (h : ∀ t, min (leftLim f t) (f t) = ⨅ s, f s → t = g) :
    ContinuousAt vervaatTime f := by
  rw [ContinuousAt, h _ (min_leftLim_vervaatTime f)]
  refine tendsto_nhds.2 fun U hU hgU ↦ ?_
  filter_upwards [(isClosed_setOf_exists_mem hU.isClosed_compl).isOpen_compl.mem_nhds
    fun ⟨t, ht, hft⟩ ↦ ht (h t hft ▸ hgU)] with f' hf'
  by_contra hmem
  exact hf' ⟨_, hmem, min_leftLim_vervaatTime f'⟩

end VervaatTime

/-! ### The Vervaat transform -/

section Vervaat

variable {f : CadlagUnit ℝ} {t : I}

/-- The path `f` of the unit interval minus its infimum, continued on `[1, 2]` by its own increments
and frozen after time `2`: at time `t` in `[0, 1)` it is `f t - ⨅ s, f s`, and at time `1 + t` with
`t` in `[0, 1]` it is `f t + (f 1 - f 0) - ⨅ s, f s`. The Vervaat transform reads it on
`[g, g + 1]`, where `g` is the first minimum time of `f`. -/
private noncomputable def unroll (f : CadlagUnit ℝ) : Cadlag ℝ :=
  Cadlag.concat 1 (Cadlag.extendUnit (f.addConst (-⨅ s, f s)))
    (Cadlag.extendUnit (f.addConst (f 1 - f 0 - ⨅ s, f s)))

private theorem unroll_apply_of_lt (ht : t < 1) :
    unroll f (unitInterval.toNNReal t) = f t - ⨅ s, f s := by
  simp [unroll, ht, sub_eq_add_neg]

private theorem unroll_apply_add (f : CadlagUnit ℝ) (t : I) :
    unroll f (1 + unitInterval.toNNReal t) = f t + (f 1 - f 0 - ⨅ s, f s) := by
  simp [unroll]

private theorem continuous_unroll : Continuous unroll :=
  Cadlag.continuous_concat_extendUnit.comp <|
    (continuous_addConst.comp (continuous_id.prodMk continuous_iInf.neg)).prodMk <|
      Cadlag.continuous_extendUnit.comp <| continuous_addConst.comp <| continuous_id.prodMk <|
        (continuous_eval_one.sub continuous_eval_zero).sub continuous_iInf

/-- If `f` is continuous at `1`, then `unroll f` is continuous at `1`. -/
private theorem continuousAt_unroll_one (hf : ContinuousAt f 1) : ContinuousAt (unroll f) 1 := by
  have hc : ContinuousAt (Cadlag.extendUnit (f.addConst (-⨅ s, f s))) 1 := by
    rw [← unitInterval.toNNReal_one, Cadlag.continuousAt_coe_extendUnit_iff, coe_addConst]
    exact hf.add_const _
  -- The second path starts from the final value of the first one.
  have h0 : Cadlag.extendUnit (f.addConst (f 1 - f 0 - ⨅ s, f s)) 0 =
      Cadlag.extendUnit (f.addConst (-⨅ s, f s)) 1 := by
    simp
    ring
  rw [unroll, Cadlag.continuousAt_coe_concat_iff, h0]
  exact hc.tendsto.mono_left nhdsWithin_le_nhds

/-- **The Vervaat transform** of a real càdlàg path `f` on the unit interval: the path that starts
from the first time `g` at which `f` reaches its infimum `m`, follows `f - m` until time `1`, and
then the increments of `f` from time `0` to `g`. -/
noncomputable def vervaat (f : CadlagUnit ℝ) : CadlagUnit ℝ :=
  Cadlag.restrictUnit 1 (Cadlag.shift (unitInterval.toNNReal (vervaatTime f)) (unroll f))

private theorem vervaat_apply (f : CadlagUnit ℝ) (t : I) :
    vervaat f t = unroll f (unitInterval.toNNReal (vervaatTime f) + unitInterval.toNNReal t) := by
  simp [vervaat]

/-- From the time `1 - vervaatTime f` on, the Vervaat transform follows the path from its start. -/
theorem vervaat_apply_of_one_le_add (h : 1 ≤ (vervaatTime f : ℝ) + t) :
    vervaat f t = f ⟨vervaatTime f + t - 1, sub_nonneg.2 h, by
      linarith [unitInterval.le_one (vervaatTime f), unitInterval.le_one t]⟩ +
        (f 1 - f 0) - ⨅ s, f s := by
  rw [vervaat_apply, ← add_sub_assoc', ← unroll_apply_add]
  congr 1
  ext
  simp

/-- Up to the time `1 - vervaatTime f`, the Vervaat transform follows the path from its first
minimum time. -/
theorem vervaat_apply_of_add_le_one (h : (vervaatTime f : ℝ) + t ≤ 1) :
    vervaat f t = f ⟨vervaatTime f + t, add_nonneg (unitInterval.nonneg _) (unitInterval.nonneg _),
      h⟩ - ⨅ s, f s := by
  rcases h.lt_or_eq with h1 | h1
  · have hadd : unitInterval.toNNReal (vervaatTime f) + unitInterval.toNNReal t =
        unitInterval.toNNReal ⟨vervaatTime f + t,
          add_nonneg (unitInterval.nonneg _) (unitInterval.nonneg _), h⟩ := by
      ext
      simp
    rw [vervaat_apply, hadd, unroll_apply_of_lt (unitInterval.coe_lt_one.1 h1)]
  · rw [vervaat_apply_of_one_le_add h1.ge]
    have h0 : (⟨vervaatTime f + t - 1, by simp [h1]⟩ : I) = 0 := Subtype.ext (by simp [h1])
    have h1' : (⟨vervaatTime f + t, by simp [h1]⟩ : I) = 1 := Subtype.ext (by simp [h1])
    rw [h0, h1']
    ring

/-- The initial value of the Vervaat transform. -/
@[simp] theorem vervaat_apply_zero (f : CadlagUnit ℝ) :
    vervaat f 0 = f (vervaatTime f) - ⨅ s, f s := by
  simp [vervaat_apply_of_add_le_one (t := 0) (by simp [unitInterval.le_one])]

/-- The final value of the Vervaat transform. -/
@[simp] theorem vervaat_apply_one (f : CadlagUnit ℝ) :
    vervaat f 1 = f (vervaatTime f) + (f 1 - f 0) - ⨅ s, f s := by
  simp [vervaat_apply_of_one_le_add (t := 1) (by simp [unitInterval.nonneg])]

/-- The Vervaat transform starts at `0` exactly when the infimum is attained as a value at the first
minimum time. -/
theorem vervaat_apply_zero_eq_zero_iff : vervaat f 0 = 0 ↔ f (vervaatTime f) = ⨅ s, f s := by
  rw [vervaat_apply_zero, sub_eq_zero]

/-- The Vervaat transform of a constant path is `0`. -/
@[simp] theorem vervaat_const (a : ℝ) : vervaat (const a) = const 0 := by
  ext t
  simp [vervaat_apply_of_add_le_one (f := const a) (t := t) (by simp [unitInterval.le_one])]

/-- **The Vervaat transform is Borel measurable.** -/
theorem measurable_vervaat : Measurable vervaat :=
  measurable_iff_eval.2 fun t ↦ by
    simp only [vervaat_apply]
    exact Cadlag.measurable_eval₂.comp (continuous_unroll.measurable.prodMk
      ((unitInterval.toNNReal_continuous.measurable.comp measurable_vervaatTime).add_const _))

/-- **Continuity of the Vervaat transform.** The Vervaat transform is J1 continuous at every path
`f` that reaches its infimum, as a value or as a left limit, at a single time `g`, and is continuous
at `g`. If `g = 0`, continuity at `1` is also needed: for `f t = t` on `[0, 1)` and `f 1 = 2`, the
paths equal to `|t - 1 / n|` on `[0, 1)` and to `2 - 1 / n` at `1` converge to `f`, but the left
limits at `1` of their transforms tend to `2`, whereas `f`, its own transform, has left limit `1`
there. -/
theorem continuousAt_vervaat {g : I} (h : ∀ t, min (leftLim f t) (f t) = ⨅ s, f s → t = g)
    (hg : ContinuousAt f g) (h1 : g = 0 → ContinuousAt f 1) : ContinuousAt vervaat f := by
  obtain rfl : vervaatTime f = g := h _ (min_leftLim_vervaatTime f)
  set g := vervaatTime f
  have hP : ContinuousAt (unroll f) (unitInterval.toNNReal g) := by
    rcases eq_or_ne g 1 with hg1 | hg1
    · rw [hg1] at hg ⊢
      simpa using continuousAt_unroll_one hg
    · have hlt : unitInterval.toNNReal g < 1 := by simpa using unitInterval.lt_one_iff_ne_one.2 hg1
      rw [unroll, Cadlag.continuousAt_coe_concat_iff_of_lt hlt,
        Cadlag.continuousAt_coe_extendUnit_iff, coe_addConst]
      exact hg.add_const _
  have hP1 : ContinuousAt (unroll f) (unitInterval.toNNReal g + 1) := by
    rcases eq_or_ne g 0 with hg0 | hg0
    · simpa [hg0] using continuousAt_unroll_one (h1 hg0)
    · have hlt : 1 < unitInterval.toNNReal g + 1 := by
        rw [lt_add_iff_pos_left, ← unitInterval.toNNReal_zero, unitInterval.toNNReal_lt_toNNReal]
        exact unitInterval.pos_iff_ne_zero.2 hg0
      rw [unroll, Cadlag.continuousAt_coe_concat_iff_of_gt hlt, add_tsub_cancel_right,
        Cadlag.continuousAt_coe_extendUnit_iff, coe_addConst]
      exact hg.add_const _
  have hpair : ContinuousAt (fun f ↦ (unitInterval.toNNReal (vervaatTime f), unroll f)) f :=
    (unitInterval.toNNReal_continuous.continuousAt.comp (continuousAt_vervaatTime h)).prodMk
      continuous_unroll.continuousAt
  exact (Cadlag.continuousAt_restrictUnit (Cadlag.continuousAt_coe_shift hP1)).comp
    (f := fun f ↦ Cadlag.shift (unitInterval.toNNReal (vervaatTime f)) (unroll f))
    ((Cadlag.continuousAt_shift₂ hP).comp
      (f := fun f ↦ (unitInterval.toNNReal (vervaatTime f), unroll f)) hpair)

end Vervaat

/-! ### Continuous paths -/

section Continuous

variable {g : C(I, ℝ)}

/-- A continuous path reaches its infimum, in the sense of `vervaatTime`, exactly at the times at
which it attains its minimum. -/
theorem min_leftLim_ofContinuous_eq_iInf_iff {t : I} :
    min (leftLim (ofContinuous g) t) (ofContinuous g t) = ⨅ s, ofContinuous g s ↔
      ∀ s, g t ≤ g s := by
  rw [← (iInf_le_min_leftLim _ t).ge_iff_eq', coe_ofContinuous,
    g.continuous.continuousWithinAt.leftLim_eq, min_self, ← g.apply_firstArgmin_eq_iInf]
  exact ⟨fun h s ↦ h.trans (g.apply_firstArgmin_le s), fun h ↦ h _⟩

/-- For a continuous path, the first minimum time is `ContinuousMap.firstArgmin`. -/
@[simp] theorem vervaatTime_ofContinuous : vervaatTime (ofContinuous g) = g.firstArgmin :=
  le_antisymm (vervaatTime_le (min_leftLim_ofContinuous_eq_iInf_iff.2 g.apply_firstArgmin_le))
    (firstArgmin_le (min_leftLim_ofContinuous_eq_iInf_iff.1 (min_leftLim_vervaatTime _)))

/-- For a continuous path `g` with `g 0 = g 1`, the transform is `ContinuousMap.vervaat g`. In
general `ContinuousMap.vervaat g` first removes the linear drift of `g`, which `vervaat` does
not: see `vervaat_ofContinuous_driftCorrected` and `vervaat_ofContinuous_eq_iff`. -/
theorem vervaat_ofContinuous (hg : g 0 = g 1) :
    vervaat (ofContinuous g) = ofContinuous g.vervaat := by
  have hinf : ⨅ s, ofContinuous g s = g g.firstArgmin := by
    rw [g.apply_firstArgmin_eq_iInf, coe_ofContinuous]
  ext t
  rw [coe_ofContinuous, ContinuousMap.vervaat_def,
    driftCorrected_eq_self_of_apply_zero_eq_apply_one hg]
  rcases le_total ((g.firstArgmin : ℝ) + t) 1 with h | h
  · rw [vervaat_apply_of_add_le_one (by simpa using h),
      ContinuousMap.cyclicShift_apply_of_add_le_one _ h, hinf]
    simp [hg]
  · rw [vervaat_apply_of_one_le_add (by simpa using h),
      ContinuousMap.cyclicShift_apply_of_one_le_add _ h, hinf]
    simp [hg]

/-- **The Vervaat transforms on `C([0,1])` and on `D([0,1]; ℝ)` agree**, once the linear drift is
removed: for every continuous path `g`, the transform `ContinuousMap.vervaat g` is the transform of
the drift-corrected path of `g` as a càdlàg path. -/
@[simp] theorem vervaat_ofContinuous_driftCorrected :
    vervaat (ofContinuous g.driftCorrected) = ofContinuous g.vervaat := by
  rw [vervaat_ofContinuous (g.driftCorrected_apply_one_eq_apply_zero).symm,
    ContinuousMap.vervaat_driftCorrected]

/-- For a continuous path `g`, the transform is `ContinuousMap.vervaat g` if and only if
`g 0 = g 1`: at time `1` the two paths take the values `g 1 - g 0` and `0`. -/
@[simp] theorem vervaat_ofContinuous_eq_iff :
    vervaat (ofContinuous g) = ofContinuous g.vervaat ↔ g 0 = g 1 := by
  refine ⟨fun h ↦ ?_, vervaat_ofContinuous⟩
  have h1 := DFunLike.congr_fun h 1
  simp only [vervaat_apply_one, vervaatTime_ofContinuous, coe_ofContinuous,
    g.apply_firstArgmin_eq_iInf, ContinuousMap.vervaat_apply_one] at h1
  linarith

/-- The Vervaat transform is J1 continuous at every continuous path that attains its minimum at a
single time of `[0, 1]`. -/
theorem continuousAt_vervaat_ofContinuous (hg : {s : I | ∀ t, g s ≤ g t}.Subsingleton) :
    ContinuousAt vervaat (ofContinuous g) := by
  have hc : Continuous (ofContinuous g) := by simpa using g.continuous
  exact continuousAt_vervaat (fun _ ht ↦ hg (min_leftLim_ofContinuous_eq_iInf_iff.1 ht)
    g.apply_firstArgmin_le) hc.continuousAt fun _ ↦ hc.continuousAt

end Continuous

/-! ### Step paths -/

section StepPath

variable {k i : ℕ} {w : ℕ → ℝ}

/-- If `w i` is the first minimum of `w 0, …, w k`, the step path `t ↦ w ⌊k t⌋` first reaches its
infimum at the time `i / k`, stated as `k * vervaatTime _ = i` (for `k = 0`, both sides are `0`). -/
theorem natCast_mul_vervaatTime_unitStepPath (hik : i ≤ k) (hlt : ∀ j < i, w i < w j)
    (hle : ∀ j, i ≤ j → j ≤ k → w i ≤ w j) :
    (k : ℝ) * vervaatTime (unitStepPath k w) = i := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [Nat.le_zero.1 hik]
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hinf := iInf_unitStepPath (c := k) (s := w) (by exact_mod_cast hik) fun j hj ↦
    (lt_or_ge j i).elim (fun h ↦ (hlt j h).le) fun h ↦ hle j h (by exact_mod_cast hj)
  let u : I := ⟨i / k, by positivity, (div_le_one hk').2 (by exact_mod_cast hik)⟩
  have hu : (k : ℝ) * u = i := mul_div_cancel₀ _ hk'.ne'
  have hfu : unitStepPath k w u = w i := by
    rw [unitStepPath_apply_eq_natFloor_coe, NNReal.coe_natCast, hu, Nat.floor_natCast]
  have hle_u : vervaatTime (unitStepPath k w) ≤ u := vervaatTime_le <| le_antisymm
    ((min_le_right _ _).trans_eq (hfu.trans hinf.symm)) (iInf_le_min_leftLim _ u)
  rcases hle_u.eq_or_lt with h | h
  · rw [h, hu]
  -- Before the time `i / k`, the values and the left limits of the path are terms `w j`, `j < i`.
  set τ := vervaatTime (unitStepPath k w)
  have hτ : (k : ℝ≥0) * unitInterval.toNNReal τ < i := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_mul, unitInterval.coe_toNNReal, NNReal.coe_natCast,
      NNReal.coe_natCast, ← hu]
    exact mul_lt_mul_of_pos_left (Subtype.coe_lt_coe.2 h) hk'
  have hi : 0 < i := by exact_mod_cast zero_le.trans_lt hτ
  have hmin : w i < min (leftLim (unitStepPath k w) τ) (unitStepPath k w τ) := by
    rw [leftLim_unitStepPath, unitStepPath_apply]
    exact lt_min (hlt _ ((Nat.sub_le_sub_right (Nat.ceil_le.2 hτ.le) 1).trans_lt
      (Nat.sub_lt hi one_pos))) (hlt _ ((Nat.floor_lt zero_le).2 hτ))
  exact absurd (min_leftLim_vervaatTime _) (hinf ▸ hmin.ne')

/-- **The Vervaat transform of a step path.** If `w i` is the first minimum of `w 0, …, w k`, the
Vervaat transform of the step path `t ↦ w ⌊k t⌋` is the step path of the sequence that starts at `0`
and has the increments `w (i + 1) - w i, …, w k - w (k - 1), w 1 - w 0, …, w i - w (i - 1)`. -/
theorem vervaat_unitStepPath (hik : i ≤ k) (hlt : ∀ j < i, w i < w j)
    (hle : ∀ j, i ≤ j → j ≤ k → w i ≤ w j) :
    vervaat (unitStepPath k w) = unitStepPath k fun j ↦
      (if i + j ≤ k then w (i + j) else w (i + j - k) + (w k - w 0)) - w i := by
  have hinf := iInf_unitStepPath (c := k) (s := w) (by exact_mod_cast hik) fun j hj ↦
    (lt_or_ge j i).elim (fun h ↦ (hlt j h).le) fun h ↦ hle j h (by exact_mod_cast hj)
  have hτ := natCast_mul_vervaatTime_unitStepPath hik hlt hle
  ext t
  have ht0 : 0 ≤ (k : ℝ) * t := mul_nonneg k.cast_nonneg (unitInterval.nonneg t)
  have h0 : unitStepPath k w 0 = w 0 := by simp
  have h1 : unitStepPath k w 1 = w k := by simp
  rw [unitStepPath_apply_eq_natFloor_coe k, NNReal.coe_natCast]
  rcases le_total ((vervaatTime (unitStepPath k w) : ℝ) + t) 1 with h | h
  · have hfl : ⌊(k : ℝ) * (vervaatTime (unitStepPath k w) + t)⌋₊ = i + ⌊(k : ℝ) * t⌋₊ := by
      rw [mul_add, hτ, add_comm, Nat.floor_add_natCast ht0, add_comm]
    have hk : i + ⌊(k : ℝ) * t⌋₊ ≤ k :=
      hfl ▸ Nat.floor_le_of_le (mul_le_of_le_one_right k.cast_nonneg h)
    rw [vervaat_apply_of_add_le_one h, hinf, unitStepPath_apply_eq_natFloor_coe,
      NNReal.coe_natCast, hfl, ite_eq_left hk]
  · have hle' : (k : ℝ) ≤ k * t + i := by nlinarith [k.cast_nonneg (α := ℝ)]
    have hk : k ≤ i + ⌊(k : ℝ) * t⌋₊ := by
      rw [add_comm, ← Nat.floor_add_natCast ht0]
      exact Nat.le_floor hle'
    have hfl : ⌊(k : ℝ) * (vervaatTime (unitStepPath k w) + t - 1)⌋₊ = i + ⌊(k : ℝ) * t⌋₊ - k := by
      rw [mul_sub, mul_add, hτ, mul_one, Nat.floor_sub_natCast, add_comm (i : ℝ),
        Nat.floor_add_natCast ht0, add_comm]
    rw [vervaat_apply_of_one_le_add h, hinf, h0, h1, unitStepPath_apply_eq_natFloor_coe,
      NNReal.coe_natCast, hfl]
    rcases hk.eq_or_lt with hk | hk
    · simp [← hk]
    · rw [ite_eq_right hk.not_ge]

/-- **The Vervaat transform rotates the increments.** Let `S j` be the sum of the first `j` terms of
the list `x` of length `k`. If `S i` is the first minimum of `S 0, …, S k` and `B ≥ 0`, the Vervaat
transform of the step path `t ↦ S ⌊k t⌋ / B` is the same step path for the list `x` rotated by `i`
(for `B = 0`, both are `0`). For `B < 0` the first minimum of `S j / B` can be at another index. -/
theorem vervaat_unitStepPath_sum_take {x : List ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hlt : ∀ j < i, (x.take i).sum < (x.take j).sum)
    (hle : ∀ j, i ≤ j → j ≤ x.length → (x.take i).sum ≤ (x.take j).sum) :
    vervaat (unitStepPath x.length fun j ↦ (x.take j).sum / B) =
      unitStepPath x.length fun j ↦ ((x.rotate i).take j).sum / B := by
  rcases hB.eq_or_lt with rfl | hB
  · simp
  have hi : i ≤ x.length := not_lt.1 fun h ↦ (hlt _ h).ne (by simp [List.take_of_length_le h.le])
  rw [vervaat_unitStepPath hi (fun j hj ↦ div_lt_div_of_pos_right (hlt j hj) hB)
    fun j hj hjk ↦ div_le_div_of_nonneg_right (hle j hj hjk) hB.le]
  refine unitStepPath_congr fun j hj ↦ ?_
  have h := List.sum_take_add_sum_take_rotate hi (by exact_mod_cast hj : j ≤ x.length)
  rw [← eq_sub_iff_add_eq'] at h
  rw [h]
  split_ifs with hij
  · simp [Nat.sub_eq_zero_of_le hij, sub_div]
  · rw [List.take_of_length_le (le_of_not_ge hij), List.take_length]
    simp only [List.take_zero, List.sum_nil]
    ring

end StepPath

end TauCeti.CadlagUnit

/-! ### Convergence in distribution -/

namespace MeasureTheory.TendstoInDistribution

open TauCeti TauCeti.CadlagUnit

variable {ι Ω' : Type*} {Ω : ι → Type*} {_ : ∀ i, MeasurableSpace (Ω i)}
  {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)] {_ : MeasurableSpace Ω'}
  {μ' : Measure Ω'} [IsProbabilityMeasure μ'] {l : Filter ι} {Z : Ω' → CadlagUnit ℝ}

/-- **Convergence in law of the first minimum times.** If random càdlàg paths converge in law to
`Z` for the J1 topology, and almost every path of `Z` reaches its infimum, as a value or as a left
limit, at a single time, then the first times at which the paths reach their infimum converge in law
to that of `Z`. -/
theorem cadlagUnit_vervaatTime {X : ∀ i, Ω i → CadlagUnit ℝ}
    (h : TendstoInDistribution X l Z μ μ')
    (hZ : ∀ᵐ ω ∂μ', {t | min (leftLim (Z ω) t) (Z ω t) = ⨅ s, Z ω s}.Subsingleton) :
    TendstoInDistribution (fun i ω ↦ vervaatTime (X i ω)) l (fun ω ↦ vervaatTime (Z ω)) μ μ' := by
  refine h.comp_of_ae_continuousAt (fun _ ↦ measurable_vervaatTime.aemeasurable) ?_
  rw [ae_map_iff h.aemeasurable_limit (measurableSet_of_continuousAt _)]
  exact hZ.mono fun ω hω ↦
    continuousAt_vervaatTime fun _ ht ↦ hω ht (min_leftLim_vervaatTime (Z ω))

/-- **Convergence in law of Vervaat transforms.** If random càdlàg paths converge in law to `Z` for
the J1 topology, and the Vervaat transform is continuous at almost every path of `Z`, then the
Vervaat transforms of the paths converge in law to that of `Z`. Sufficient conditions on the paths
of `Z` are given by `TauCeti.CadlagUnit.continuousAt_vervaat`. -/
theorem cadlagUnit_vervaat {X : ∀ i, Ω i → CadlagUnit ℝ} (h : TendstoInDistribution X l Z μ μ')
    (hZ : ∀ᵐ ω ∂μ', ContinuousAt vervaat (Z ω)) :
    TendstoInDistribution (fun i ω ↦ vervaat (X i ω)) l (fun ω ↦ vervaat (Z ω)) μ μ' :=
  h.comp_of_ae_continuousAt (fun _ ↦ measurable_vervaat.aemeasurable)
    ((ae_map_iff h.aemeasurable_limit (measurableSet_of_continuousAt _)).2 hZ)

/-- **Rotating a random walk at its first minimum, in the limit.** Let `x i` be random lists of
increments with partial sums `S 0, S 1, …`, and let `S (k i)` be almost surely the first minimum of
these sums. Let `B i ≥ 0` be scales. If the step paths `t ↦ S ⌊n t⌋ / B i`, with `n` the length of
`x i`, converge in law to `Z`, and the Vervaat transform is continuous at almost every path of `Z`,
then the step paths of the lists `x i` rotated by `k i`, with the same scales, converge in law to
the Vervaat transform of `Z`. The lengths may be random and need not tend to infinity, and `x i` and
`k i` need not be measurable. -/
theorem unitStepPath_sum_take_rotate {x : ∀ i, Ω i → List ℝ} {k : ∀ i, Ω i → ℕ} {B : ι → ℝ}
    (h : TendstoInDistribution
      (fun i ω ↦ unitStepPath (x i ω).length fun j ↦ ((x i ω).take j).sum / B i) l Z μ μ')
    (hB : ∀ i, 0 ≤ B i)
    (hlt : ∀ i, ∀ᵐ ω ∂μ i, ∀ j < k i ω, ((x i ω).take (k i ω)).sum < ((x i ω).take j).sum)
    (hle : ∀ i, ∀ᵐ ω ∂μ i, ∀ j, k i ω ≤ j → j ≤ (x i ω).length →
      ((x i ω).take (k i ω)).sum ≤ ((x i ω).take j).sum)
    (hZ : ∀ᵐ ω ∂μ', ContinuousAt vervaat (Z ω)) :
    TendstoInDistribution
      (fun i ω ↦ unitStepPath (x i ω).length fun j ↦ (((x i ω).rotate (k i ω)).take j).sum / B i)
      l (fun ω ↦ vervaat (Z ω)) μ μ' := by
  refine (h.cadlagUnit_vervaat hZ).congr (fun i ↦ ?_) .rfl
  filter_upwards [hlt i, hle i] with ω hωlt hωle
  exact vervaat_unitStepPath_sum_take (hB i) hωlt hωle

end MeasureTheory.TendstoInDistribution
