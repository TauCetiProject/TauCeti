/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.GiryMonad
public import TauCeti.Probability.Process.SkorokhodSpace.Topology
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import TauCeti.MeasureTheory.Measure.Count.Enumeration
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.Probability.Process.OscillationExit
import TauCeti.Probability.Process.SkorokhodSpace.Filtration
import TauCeti.Probability.Process.SkorokhodSpace.Measurable
import TauCeti.Topology.Order.Cadlag.Jumps

/-!
# The jump point measure of a càdlàg path

For a càdlàg path `x` on the half-line with values in a normed group `E`, the jump point measure
`TauCeti.Cadlag.jumpPointMeasure x` is the counting measure `∑ δ_{(s, x s - x (s-))}` on
`ℝ≥0 × E` of the points formed by the jump times `s` of `x` and the jumps `x s - x (s-)` there.
It is the random measure through which the jumps of a Lévy process are studied: the jumps of a
Lévy process form a Poisson random measure, and the compensation formula integrates functions of
the jumps against it.

The measure of a measurable set `A` counts the jump times `s` with `(s, x s - x (s-)) ∈ A`
(`TauCeti.Cadlag.jumpPointMeasure_apply`), and the measure vanishes exactly at the continuous
paths (`TauCeti.Cadlag.jumpPointMeasure_eq_zero_iff`).

The main result is that the jump point measure is a Borel function of the path, for the Giry
σ-algebra on measures and the Borel σ-algebra of the Skorokhod J1 topology, when the values lie
in a second-countable normed group (`TauCeti.Cadlag.measurable_jumpPointMeasure`). This makes
the jump measure of a process with measurable coordinates and càdlàg paths a random measure.

## Implementation notes

The jumps are enumerated measurably. A jump of size at least `2ε` occurs at one of the iterated
`ε`-oscillation exit times `TauCeti.oscillationExit x ε n`, which are measurable in the path,
being stopping times. Sorting the jumps into the disjoint bands of sizes
`2 / (m + 1) ≤ ‖r‖ < 2 / m` (and `2 ≤ ‖r‖` for `m = 0`) and reading the band `m` off the exits at
level `1 / (m + 1)` counts each jump exactly once, so the jump point measure is a countable sum of
measurable Dirac masses.

## References

* J. Jacod and A. N. Shiryaev, *Limit Theorems for Stochastic Processes*, second edition,
  Springer, 2003, Chapter II, Proposition 1.16.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti.Cadlag

variable {E : Type*}

section Def

variable [TopologicalSpace E] [Sub E] [MeasurableSpace E]

/-- The jump point measure `∑ δ_{(s, x s - x (s-))}` of a càdlàg path `x`, the sum of the Dirac
masses at the points `(s, x s - x (s-))` over the times `s` at which `x` jumps. -/
noncomputable def jumpPointMeasure (x : Cadlag E) : Measure (ℝ≥0 × E) :=
  Measure.sum fun s : {s : ℝ≥0 // Function.leftLim x s ≠ x s} ↦
    Measure.dirac ((s : ℝ≥0), x s - Function.leftLim x s)

/-- The jump point measure is the sum of the Dirac masses at the points `(s, x s - x (s-))` over
the jump times `s` of `x`. -/
theorem jumpPointMeasure_def (x : Cadlag E) :
    x.jumpPointMeasure = Measure.sum fun s : {s : ℝ≥0 // Function.leftLim x s ≠ x s} ↦
      Measure.dirac ((s : ℝ≥0), x s - Function.leftLim x s) :=
  (rfl)

/-- The jump point measure of a measurable set `A` counts the jump times `s` of `x` with
`(s, x s - x (s-)) ∈ A`. -/
theorem jumpPointMeasure_apply (x : Cadlag E) {A : Set (ℝ≥0 × E)} (hA : MeasurableSet A) :
    x.jumpPointMeasure A =
      {s | Function.leftLim x s ≠ x s ∧ (s, x s - Function.leftLim x s) ∈ A}.encard := by
  rw [jumpPointMeasure, sum_dirac_apply _ hA, ← Subtype.val_injective.encard_image]
  congr 2
  ext s
  simp [and_comm]

/-- A càdlàg path has no jumps, that is, its jump point measure vanishes, exactly when it is
continuous. -/
@[simp] theorem jumpPointMeasure_eq_zero_iff [T2Space E] (x : Cadlag E) :
    x.jumpPointMeasure = 0 ↔ Continuous x := by
  rw [continuous_iff_continuousAt, ← Measure.measure_univ_eq_zero,
    jumpPointMeasure_apply x MeasurableSet.univ]
  simp only [mem_univ, and_true, ENat.toENNReal_eq_zero, encard_eq_zero, eq_empty_iff_forall_notMem,
    mem_ofPred_eq, not_not]
  refine forall_congr' fun t ↦ ⟨fun h ↦ ?_, fun h ↦ h.continuousWithinAt.leftLim_eq⟩
  rw [continuousAt_iff_continuous_left'_right']
  refine ⟨?_, x.isCadlag.isRightContinuous t⟩
  rw [ContinuousWithinAt, ← h]
  exact x.isCadlag.tendsto_nhdsLT_leftLim t

/-- The jump point measure of a constant path is zero. -/
@[simp] theorem jumpPointMeasure_const [T2Space E] (e : E) : (const e).jumpPointMeasure = 0 :=
  (jumpPointMeasure_eq_zero_iff _).2 (continuous_const.congr fun t ↦ (const_apply e t).symm)

end Def

section Bands

variable [NormedAddCommGroup E]

/-- The band of jump sizes read off at level `1 / (m + 1)`: the vectors `r` with
`2 / (m + 1) ≤ ‖r‖`, without those of an earlier band. -/
private def jumpBand (m : ℕ) : Set E :=
  disjointed (fun k : ℕ ↦ {r : E | 2 * (1 / (k + 1 : ℝ)) ≤ ‖r‖}) m

private theorem two_mul_le_norm_of_mem_jumpBand {m : ℕ} {r : E} (hr : r ∈ jumpBand m) :
    2 * (1 / (m + 1 : ℝ)) ≤ ‖r‖ :=
  disjointed_subset _ m hr

private theorem ne_zero_of_mem_jumpBand {m : ℕ} {r : E} (hr : r ∈ jumpBand m) : r ≠ 0 := by
  rw [← norm_pos_iff]
  exact lt_of_lt_of_le (by positivity) (two_mul_le_norm_of_mem_jumpBand hr)

private theorem exists_mem_jumpBand {r : E} (hr : r ≠ 0) : ∃ m, r ∈ jumpBand m := by
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos (norm_pos_iff.2 hr))
  have hr' : r ∈ ⋃ k : ℕ, {r : E | 2 * (1 / (k + 1 : ℝ)) ≤ ‖r‖} :=
    mem_iUnion.2 ⟨m, by simp only [mem_ofPred_eq]; linarith⟩
  rw [← iUnion_disjointed] at hr'
  exact mem_iUnion.1 hr'

private theorem measurableSet_jumpBand [MeasurableSpace E] [OpensMeasurableSpace E] (m : ℕ) :
    MeasurableSet (jumpBand (E := E) m) :=
  MeasurableSet.disjointed (fun _ ↦ measurableSet_le measurable_const measurable_norm) m

/-- The `n`-th exit time at level `1 / (m + 1)`, at which the jumps of the band `m` are found. -/
private noncomputable def bandExit (m n : ℕ) (x : Cadlag E) : WithTop ℝ≥0 :=
  TauCeti.oscillationExit (⇑x) (1 / (m + 1 : ℝ)) n

/-- The set of paths whose `n`-th exit at level `1 / (m + 1)` is finite and carries a jump of the
band `m`. -/
private def bandExitSet (m n : ℕ) : Set (Cadlag E) :=
  {x | bandExit m n x ≠ ⊤ ∧
    x (bandExit m n x).untopA - Function.leftLim x (bandExit m n x).untopA ∈ jumpBand m}

/-- The Dirac mass at the jump found at the `n`-th exit at level `1 / (m + 1)`, or zero when
that exit carries no jump of the band `m`. -/
private noncomputable def bandJumpMeasure [MeasurableSpace E] (m n : ℕ) (x : Cadlag E) :
    Measure (ℝ≥0 × E) :=
  (bandExitSet m n).indicator (fun y : Cadlag E ↦ Measure.dirac
    ((bandExit m n y).untopA, y (bandExit m n y).untopA -
      Function.leftLim y (bandExit m n y).untopA)) x

/-- The jump point measure is the sum of the Dirac masses found at the oscillation exits, band
by band: every jump of the band `m` is the jump at exactly one exit at level `1 / (m + 1)`. -/
private theorem jumpPointMeasure_eq_sum_bandJumpMeasure [MeasurableSpace E] (x : Cadlag E) :
    x.jumpPointMeasure = Measure.sum fun p : ℕ × ℕ ↦ bandJumpMeasure p.1 p.2 x := by
  set K : Set (ℕ × ℕ) := {p | x ∈ bandExitSet p.1 p.2}
  have hjump (p : K) :
      Function.leftLim x (bandExit p.val.1 p.val.2 x).untopA ≠
        x (bandExit p.val.1 p.val.2 x).untopA :=
    fun h ↦ ne_zero_of_mem_jumpBand p.property.2 (by rw [h, sub_self])
  let e : K → {s : ℝ≥0 // Function.leftLim x s ≠ x s} :=
    fun p ↦ ⟨(bandExit p.val.1 p.val.2 x).untopA, hjump p⟩
  have he : Bijective e := by
    constructor
    · rintro ⟨⟨m, n⟩, hp⟩ ⟨⟨m', n'⟩, hp'⟩ h
      have hs : (bandExit m n x).untopA = (bandExit m' n' x).untopA := congrArg Subtype.val h
      have hm : m = m' := by
        by_contra hne
        refine (disjoint_disjointed _ hne).ne_of_mem hp.2 ?_ rfl
        rw [hs]
        exact hp'.2
      subst hm
      have htop : bandExit m n x = bandExit m n' x := by
        rw [← WithTop.coe_untop _ hp.1, ← WithTop.coe_untop _ hp'.1]
        simpa only [WithTop.untopA_eq_untop hp.1, WithTop.untopA_eq_untop hp'.1] using
          congrArg WithTop.some hs
      obtain rfl : n = n' :=
        (x.isCadlag.strictMonoOn_oscillationExit (by positivity)).injOn hp.1 hp'.1 htop
      rfl
    · rintro ⟨s, hs⟩
      obtain ⟨m, hm⟩ := exists_mem_jumpBand (sub_ne_zero.2 (Ne.symm hs))
      have hdist : 2 * (1 / (m + 1 : ℝ)) ≤ dist (Function.leftLim x s) (x s) := by
        rw [dist_eq_norm, norm_sub_rev]
        exact two_mul_le_norm_of_mem_jumpBand hm
      obtain ⟨n, hn⟩ :=
        x.isCadlag.exists_oscillationExit_eq_of_two_mul_le_dist_leftLim (by positivity) hdist
      have hex : bandExit m n x = s := hn
      have hs' : (bandExit m n x).untopA = s := by
        rw [hex, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
      refine ⟨⟨(m, n), hex ▸ WithTop.coe_ne_top, ?_⟩, Subtype.ext hs'⟩
      rw [hs']
      exact hm
  rw [jumpPointMeasure, ← Measure.sum_comp_equiv (Equiv.ofBijective e he),
    ← Measure.sum_extend_zero (Subtype.val_injective (p := (· ∈ K)))]
  congr 1
  ext1 p
  by_cases hp : p ∈ K
  · exact (Subtype.val_injective.extend_apply _ _ ⟨p, hp⟩).trans (by
      simp [bandJumpMeasure, e, show x ∈ bandExitSet p.1 p.2 from hp])
  · rw [extend_apply' _ _ _ fun ⟨q, hq⟩ ↦ hp (hq ▸ q.property)]
    simp [bandJumpMeasure, show x ∉ bandExitSet p.1 p.2 from hp]

end Bands

section Measurable

variable [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- The jump point measure of a càdlàg path in a second-countable normed group is a Borel
function of the path, for the Giry σ-algebra on measures. -/
@[fun_prop]
theorem measurable_jumpPointMeasure :
    Measurable (jumpPointMeasure : Cadlag E → Measure (ℝ≥0 × E)) := by
  have hterm (m n : ℕ) : Measurable (bandJumpMeasure (E := E) m n) := by
    have hτ : Measurable (bandExit (E := E) m n) :=
      ((adapted_canonicalFiltration E).isStoppingTime_oscillationExit (fun x ↦ x.isCadlag)
        (by positivity) n).measurable'
    have hj : Measurable fun y : Cadlag E ↦
        y (bandExit m n y).untopA - Function.leftLim y (bandExit m n y).untopA :=
      (measurable_eval₂.sub measurable_leftLim₂).comp (measurable_id.prodMk hτ.untopA)
    exact (Measure.measurable_dirac.comp (hτ.untopA.prodMk hj)).indicator
      ((hτ (measurableSet_singleton ⊤).compl).inter (hj (measurableSet_jumpBand m)))
  rw [show (jumpPointMeasure : Cadlag E → Measure (ℝ≥0 × E)) =
      fun x ↦ Measure.sum fun p : ℕ × ℕ ↦ bandJumpMeasure p.1 p.2 x from
    funext jumpPointMeasure_eq_sum_bandJumpMeasure]
  exact Measure.measurable_sum.comp (measurable_pi_iff.2 fun p ↦ hterm p.1 p.2)

end Measurable

end TauCeti.Cadlag
