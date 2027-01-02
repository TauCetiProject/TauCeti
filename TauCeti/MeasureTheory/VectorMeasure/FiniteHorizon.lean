/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.VectorMeasure.Measurability
public import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic
public import TauCeti.MeasureTheory.Measure.Typeclasses.Finite
public import TauCeti.Topology.Order.ProjIcc
public import TauCeti.Topology.EMetricSpace.BoundedVariation
import TauCeti.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.MeasureTheory.VectorMeasure.BoundedVariation.Gaps

/-!
# Finite-horizon Stieltjes vector measures

A bounded-variation path on a closed interval of a linear order with compact closed intervals and a
second-countable order topology is extended constantly at both ends before forming its Stieltjes
vector measure and restricting it to `(a,b]`. The order may have gaps, so `ℕ` and finite chains are
covered together with `ℝ≥0` and `ℝ`. This gives a finite-horizon Stieltjes measure without making
assumptions on the path outside the interval. The initial time never carries an atom because of the
restriction to `(a,b]`, while a jump at the terminal time is retained.

Right continuity within the horizon yields the usual increment formulas, and identifies the
variation measure on a subinterval `(c,d]` with the variation of the path on `[c,d]`. At a time
`x ∈ (a,b]` where the path is right-continuous within the horizon, the atom is `f x - f y` if `x`
has a predecessor `y`, and `f x - f.leftLim x` otherwise. If `c ∈ (a,b]` and the path is
right-continuous at `d ∈ [c,b]`, then the closed interval `[c,d]` has mass `f d - f y` if `c` has a
predecessor `y`, and `f d - f.leftLim c` otherwise; this is `f d - f c` if the path does not jump
from the left at `c`. For a path right-continuous at the initial time the restriction loses no mass,
so the measure is then the whole-line Stieltjes measure of the constant extension. These are the
endpoint conventions for pathwise finite-variation integration.

The measure of a difference of paths is the difference of their measures, and its total variation is
at most the variation of the path on the horizon.

An increasing-part decomposition identifies this signed measure with the difference of the
parts' restricted Stieltjes measures, even if the parts have infinite mass on the whole line.
For BV paths in a complete normed group with strongly measurable evaluations within the
horizon, evaluation of the finite-horizon vector measure on any fixed set is strongly measurable.

The construction uses `BoundedVariationOn.stieltjesMeasure`, which is Mathlib's
`BoundedVariationOn.vectorMeasure` when the order is dense, and `Set.IccExtend`.

## References

* P. E. Protter, *Stochastic Integration and Differential Equations*, second edition,
  Springer, 2005, Chapter I, finite-variation processes.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

variable {α : Type*} [LinearOrder α] [TopologicalSpace α] [OrderTopology α]
  [SecondCountableTopology α] [MeasurableSpace α] [BorelSpace α]

/-- Two vector measures carried by `(a,b]` agree if their cumulative increments agree. -/
theorem MeasureTheory.VectorMeasure.ext_of_restrict_Ioc
    {E : Type*} [AddCommGroup E] [TopologicalSpace E] [T2Space E]
    {μ ν : VectorMeasure α E} {a b : α}
    (hab : a ≤ b) (hμ : μ.restrict (Ioc a b) = μ) (hν : ν.restrict (Ioc a b) = ν)
    (h : ∀ x ∈ Icc a b, μ (Ioc a x) = ν (Ioc a x)) : μ = ν := by
  borelize α
  have heval (x : α) : μ (Iic x) = ν (Iic x) := by
    rw [← hμ, ← hν, VectorMeasure.restrict_apply _ measurableSet_Ioc measurableSet_Iic,
      VectorMeasure.restrict_apply _ measurableSet_Ioc measurableSet_Iic]
    by_cases hxa : x ≤ a
    · have hempty : Iic x ∩ Ioc a b = ∅ := by
        ext y
        simp only [mem_inter_iff, mem_Iic, mem_Ioc, mem_empty_iff_false]
        grind
      rw [hempty]
      simp
    · by_cases hbx : b ≤ x
      · rw [inter_eq_right.mpr (fun y (hy : y ∈ Ioc a b) ↦ hy.2.trans hbx)]
        exact h b (right_mem_Icc.mpr hab)
      · rw [Iic_inter_Ioc_of_le (le_of_not_ge hbx)]
        exact h x ⟨le_of_not_ge hxa, le_of_not_ge hbx⟩
  refine VectorMeasure.ext_of_Iic heval ?_
  rw [← hμ, ← hν, VectorMeasure.restrict_apply_univ, VectorMeasure.restrict_apply_univ]
  exact h b (right_mem_Icc.mpr hab)

namespace BoundedVariationOn

variable [CompactIccSpace α]
  {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
  {f g : α → E} {a b c d x : α}

/-- The finite-horizon Stieltjes measure of a BV path: the Stieltjes vector measure of its
constant extension, restricted to `(a,b]`. The order may have gaps. Right continuity within the
horizon is needed for its increment formulas, not its definition. -/
def vectorMeasureIcc (hf : BoundedVariationOn f (Icc a b)) (hab : a ≤ b) :
    VectorMeasure α E :=
  ((TauCeti.boundedVariationOn_IccExtend_iff hab).2 hf).stieltjesMeasure.restrict (Ioc a b)

/-- Unfolding formula for the finite-horizon Stieltjes measure. -/
theorem vectorMeasureIcc_def (hf : BoundedVariationOn f (Icc a b)) (hab : a ≤ b) :
    hf.vectorMeasureIcc hab =
      ((TauCeti.boundedVariationOn_IccExtend_iff hab).2 hf).stieltjesMeasure.restrict (Ioc a b) :=
  (rfl)

/-- On subintervals of the horizon a right-continuous BV path has its usual Stieltjes increments. -/
@[simp]
theorem vectorMeasureIcc_Ioc (hf : BoundedVariationOn f (Icc a b)) (hab : a ≤ b)
    (hfc : ContinuousWithinAt f (Icc c b) c) (hfd : ContinuousWithinAt f (Icc d b) d)
    (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) (hcd : c ≤ d) :
    hf.vectorMeasureIcc hab (Ioc c d) = f d - f c := by
  have hF := (TauCeti.boundedVariationOn_IccExtend_iff hab).2 hf
  rw [vectorMeasureIcc_def,
    VectorMeasure.restrict_eq_self _ measurableSet_Ioc measurableSet_Ioc
      (Ioc_subset_Ioc hc.1 hd.2), hF.stieltjesMeasure_Ioc hcd,
    (TauCeti.continuousWithinAt_IccExtend_Ici hab (fun _ ↦ hfd)).rightLim_eq,
    (TauCeti.continuousWithinAt_IccExtend_Ici hab (fun _ ↦ hfc)).rightLim_eq,
    IccExtend_of_mem hab _ hd, IccExtend_of_mem hab _ hc]
  rfl

/-- The variation of the finite-horizon measure is finite. -/
instance isFiniteMeasure_variation_vectorMeasureIcc
    (hf : BoundedVariationOn f (Icc a b)) (hab : a ≤ b) :
    IsFiniteMeasure (hf.vectorMeasureIcc hab).variation := by
  rw [vectorMeasureIcc_def]
  infer_instance

/-- The mass of a closed interval `[c,d]` contained in `(a,b]` is `f d - f y` if `c` has a
predecessor `y`, provided the path is right-continuous within the horizon at `d`. -/
theorem vectorMeasureIcc_Icc_of_covBy (hf : BoundedVariationOn f (Icc a b)) (hab : a ≤ b)
    (hfd : ContinuousWithinAt f (Icc d b) d) (hac : a < c) (hcd : c ≤ d) (hdb : d ≤ b)
    {y : α} (hyc : y ⋖ c) :
    hf.vectorMeasureIcc hab (Icc c d) = f d - f y := by
  -- The path is right-continuous at `y`, which is isolated from the right.
  have hfy : ContinuousWithinAt f (Icc y b) y := by
    refine (continuousWithinAt_Ioi_iff_Ici.1 ?_).mono Icc_subset_Ici_self
    simp [ContinuousWithinAt, hyc.nhdsGT]
  rw [← Ici_inter_Iic, ← hyc.Ioi_eq, Ioi_inter_Iic,
    hf.vectorMeasureIcc_Ioc hab hfy hfd ⟨hyc.le_of_lt hac, hyc.le.trans (hcd.trans hdb)⟩
      ⟨hac.le.trans hcd, hdb⟩ (hyc.le.trans hcd)]

/-- The mass of a closed interval `[c,d]` contained in `(a,b]` is `f d - f.leftLim c` if `c` has no
predecessor, provided the path is right-continuous within the horizon at `d`. The unrestricted left
limit is legitimate because a left neighborhood of `c` lies inside the horizon. -/
theorem vectorMeasureIcc_Icc_of_forall_not_covBy (hf : BoundedVariationOn f (Icc a b))
    (hab : a ≤ b) (hfd : ContinuousWithinAt f (Icc d b) d) (hac : a < c) (hcd : c ≤ d)
    (hdb : d ≤ b) (hc : ∀ y, ¬ y ⋖ c) :
    hf.vectorMeasureIcc hab (Icc c d) = f d - f.leftLim c := by
  have hF := (TauCeti.boundedVariationOn_IccExtend_iff hab).2 hf
  have hbot : ¬ IsBot c := fun h ↦ (h a).not_gt hac
  have heq : Set.IccExtend hab (f ∘ Subtype.val) =ᶠ[𝓝[<] c] f := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Ioi_mem_nhds hac)] with y hy hya
    simp [IccExtend_of_mem hab _ ⟨hya.le, hy.le.trans (hcd.trans hdb)⟩]
  have : (𝓝[<] c).NeBot := neBot_iff.2 fun h ↦
    (nhdsLT_eq_bot_iff.1 h).elim hbot fun ⟨y, hy⟩ ↦ hc y hy
  have hlim : (Set.IccExtend hab (f ∘ Subtype.val)).leftLim c = f.leftLim c :=
    (leftLim_eq_of_tendsto ((hF.tendsto_leftLim c).congr' heq)).symm
  rw [vectorMeasureIcc_def, VectorMeasure.restrict_eq_self _ measurableSet_Ioc measurableSet_Icc
      fun x hx ↦ ⟨hac.trans_le hx.1, hx.2.trans hdb⟩,
    ← Ioc_union_left hcd,
    VectorMeasure.of_union (by simp) measurableSet_Ioc (measurableSet_singleton c),
    hF.stieltjesMeasure_Ioc hcd, hF.stieltjesMeasure_singleton_of_forall_not_covBy hc, hlim,
    (TauCeti.continuousWithinAt_IccExtend_Ici hab (fun _ ↦ hfd)).rightLim_eq,
    IccExtend_of_mem hab _ ⟨hac.le.trans hcd, hdb⟩]
  exact sub_add_sub_cancel _ _ _

/-- The mass of a closed interval `[c,d]` contained in `(a,b]` is `f d - f c`, provided the path is
right-continuous within the horizon at `d` and does not jump from the left at `c`: it is continuous
from the left at `c`, and `f x = f c` if `x ⋖ c`. -/
theorem vectorMeasureIcc_Icc (hf : BoundedVariationOn f (Icc a b)) (hab : a ≤ b)
    (hfd : ContinuousWithinAt f (Icc d b) d) (hfl : ContinuousWithinAt f (Iic c) c)
    (hfcov : ∀ x, x ⋖ c → f x = f c) (hac : a < c) (hcd : c ≤ d) (hdb : d ≤ b) :
    hf.vectorMeasureIcc hab (Icc c d) = f d - f c := by
  by_cases h : ∃ x, x ⋖ c
  · obtain ⟨x, hx⟩ := h
    rw [hf.vectorMeasureIcc_Icc_of_covBy hab hfd hac hcd hdb hx, hfcov x hx]
  · push Not at h
    rw [hf.vectorMeasureIcc_Icc_of_forall_not_covBy hab hfd hac hcd hdb h, hfl.leftLim_eq]

/-- At a time `x` in `(a,b]` with a predecessor `y`, where the path is right-continuous within the
horizon, the atom is the increment `f x - f y`. On `ℕ` every atom has this form. -/
theorem vectorMeasureIcc_singleton_of_covBy (hf : BoundedVariationOn f (Icc a b)) (hab : a ≤ b)
    (hfr : ContinuousWithinAt f (Icc x b) x) (hx : x ∈ Ioc a b) {y : α} (hyx : y ⋖ x) :
    hf.vectorMeasureIcc hab {x} = f x - f y := by
  simpa using hf.vectorMeasureIcc_Icc_of_covBy hab hfr hx.1 le_rfl hx.2 hyx

/-- At a time in `(a,b]` without a predecessor, where the path is right-continuous within the
horizon, the atom is its jump from the left. This continuity is automatic at `b`, and every time
has no predecessor when the order is dense. The unrestricted left limit is legitimate because a
left neighborhood of this time lies inside the horizon. -/
theorem vectorMeasureIcc_singleton_of_forall_not_covBy (hf : BoundedVariationOn f (Icc a b))
    (hab : a ≤ b) (hfr : ContinuousWithinAt f (Icc x b) x) (hx : x ∈ Ioc a b)
    (hx' : ∀ y, ¬ y ⋖ x) :
    hf.vectorMeasureIcc hab {x} = f x - f.leftLim x := by
  simpa using hf.vectorMeasureIcc_Icc_of_forall_not_covBy hab hfr hx.1 le_rfl hx.2 hx'

/-- The finite-horizon measure is carried by the half-open horizon. -/
@[simp]
theorem vectorMeasureIcc_restrict (hf : BoundedVariationOn f (Icc a b)) (hab : a ≤ b) :
    (hf.vectorMeasureIcc hab).restrict (Ioc a b) = hf.vectorMeasureIcc hab := by
  simp [vectorMeasureIcc_def, VectorMeasure.restrict_restrict, measurableSet_Ioc]

/-- There is no initial-time atom, even when the original path has a left jump there. -/
@[simp]
theorem vectorMeasureIcc_singleton_left (hf : BoundedVariationOn f (Icc a b)) (hab : a ≤ b) :
    hf.vectorMeasureIcc hab {a} = 0 := by
  simp [vectorMeasureIcc_def, VectorMeasure.restrict_apply, measurableSet_Ioc,
    Set.singleton_inter_eq_empty.mpr]

/-- For a path right-continuous at the initial time within the horizon, the total mass is
its net change over the horizon. -/
@[simp]
theorem vectorMeasureIcc_univ (hf : BoundedVariationOn f (Icc a b)) (hab : a ≤ b)
    (hfr : ContinuousWithinAt f (Icc a b) a) :
    hf.vectorMeasureIcc hab univ = f b - f a := by
  have h := congrArg (fun μ : VectorMeasure α E ↦ μ univ) (hf.vectorMeasureIcc_restrict hab)
  rw [VectorMeasure.restrict_apply_univ] at h
  rw [← h, hf.vectorMeasureIcc_Ioc hab hfr (by simp) (left_mem_Icc.mpr hab)
    (right_mem_Icc.mpr hab) hab]

/-- For a path right-continuous within the horizon at the initial time and at `x`, the
cumulative mass up to `x` is the change since the initial time. -/
@[simp]
theorem vectorMeasureIcc_Iic (hf : BoundedVariationOn f (Icc a b)) (hab : a ≤ b)
    (hfa : ContinuousWithinAt f (Icc a b) a) (hfx : ContinuousWithinAt f (Icc x b) x)
    (hx : x ∈ Icc a b) :
    hf.vectorMeasureIcc hab (Iic x) = f x - f a := by
  have h := congrArg (fun μ : VectorMeasure α E ↦ μ (Iic x))
    (hf.vectorMeasureIcc_restrict hab)
  rw [VectorMeasure.restrict_apply _ measurableSet_Ioc measurableSet_Iic,
    Iic_inter_Ioc_of_le hx.2] at h
  rw [← h, hf.vectorMeasureIcc_Ioc hab hfa hfx (left_mem_Icc.mpr hab) hx hx.1]

/-- For a path right-continuous within the horizon, its finite-horizon Stieltjes measure is
characterized by its carrier and cumulative increments. No behavior of the path outside `[a,b]`
enters this criterion. -/
theorem eq_vectorMeasureIcc_iff (hf : BoundedVariationOn f (Icc a b)) (hab : a ≤ b)
    (hfr : ∀ x ∈ Icc a b, ContinuousWithinAt f (Icc x b) x) (ν : VectorMeasure α E) :
    ν = hf.vectorMeasureIcc hab ↔ ν.restrict (Ioc a b) = ν ∧
      ∀ x ∈ Icc a b, ν (Ioc a x) = f x - f a := by
  constructor
  · rintro rfl
    exact ⟨hf.vectorMeasureIcc_restrict hab, fun x hx ↦
      hf.vectorMeasureIcc_Ioc hab (hfr a (left_mem_Icc.mpr hab)) (hfr x hx)
        (left_mem_Icc.mpr hab) hx hx.1⟩
  · rintro ⟨hν, hincr⟩
    exact VectorMeasure.ext_of_restrict_Ioc hab hν (hf.vectorMeasureIcc_restrict hab)
      (fun x hx ↦ (hincr x hx).trans
        (hf.vectorMeasureIcc_Ioc hab (hfr a (left_mem_Icc.mpr hab)) (hfr x hx)
          (left_mem_Icc.mpr hab) hx hx.1).symm)

/-- For a path right-continuous within the horizon, restriction to a shorter horizon agrees
with the measure constructed on that horizon. -/
theorem vectorMeasureIcc_restrict_Ioc (hf : BoundedVariationOn f (Icc a b)) (hab : a ≤ b)
    (hfr : ∀ x ∈ Icc a b, ContinuousWithinAt f (Icc x b) x)
    (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) (hcd : c ≤ d) :
    (hf.vectorMeasureIcc hab).restrict (Ioc c d) =
      (hf.mono (Icc_subset_Icc hc.1 hd.2)).vectorMeasureIcc hcd := by
  have hfr' : ∀ x ∈ Icc c d, ContinuousWithinAt f (Icc x d) x := fun x hx ↦
    (hfr x ⟨hc.1.trans hx.1, hx.2.trans hd.2⟩).mono (Icc_subset_Icc_right hd.2)
  apply ((hf.mono (Icc_subset_Icc hc.1 hd.2)).eq_vectorMeasureIcc_iff hcd hfr' _).mpr
  constructor
  · rw [VectorMeasure.restrict_restrict _ measurableSet_Ioc measurableSet_Ioc, inter_self]
  · intro x hx
    rw [VectorMeasure.restrict_eq_self _ measurableSet_Ioc measurableSet_Ioc
      (Ioc_subset_Ioc le_rfl hx.2)]
    exact hf.vectorMeasureIcc_Ioc hab (hfr c hc)
      (hfr x ⟨hc.1.trans hx.1, hx.2.trans hd.2⟩) hc
      ⟨hc.1.trans hx.1, hx.2.trans hd.2⟩ hx.1

/-- On a subinterval `(c,d]` of the horizon, the variation measure of the finite-horizon
Stieltjes measure is the variation of the path on `[c,d]`, provided the path is right-continuous
within the horizon at every point of `[c,d]`. This is the finite-horizon form of
`BoundedVariationOn.variation_stieltjesMeasure_Ioc`. -/
theorem variation_vectorMeasureIcc_Ioc (hf : BoundedVariationOn f (Icc a b)) (hab : a ≤ b)
    (hfr : ∀ x ∈ Icc c d, ContinuousWithinAt f (Icc x b) x) (hac : a ≤ c) (hdb : d ≤ b) :
    (hf.vectorMeasureIcc hab).variation (Ioc c d) = eVariationOn f (Icc c d) := by
  have hF := (TauCeti.boundedVariationOn_IccExtend_iff hab).2 hf
  rw [vectorMeasureIcc_def, VectorMeasure.variation_restrict measurableSet_Ioc,
    Measure.restrict_apply measurableSet_Ioc, inter_eq_left.mpr (Ioc_subset_Ioc hac hdb),
    hF.variation_stieltjesMeasure_Ioc]
  refine eVariationOn.eq_of_eqOn fun x hx ↦ ?_
  rw [(TauCeti.continuousWithinAt_IccExtend_Ici hab fun _ ↦ hfr x hx).rightLim_eq,
    IccExtend_of_mem hab _ ⟨hac.trans hx.1, hx.2.trans hdb⟩]
  rfl

/-- For a path right-continuous within the horizon at the initial time, restricting to `(a,b]`
loses no mass: the finite-horizon measure is the whole-line Stieltjes measure of the constant
extension of the path. -/
theorem vectorMeasureIcc_eq_stieltjesMeasure_IccExtend (hf : BoundedVariationOn f (Icc a b))
    (hab : a ≤ b) (hfa : ContinuousWithinAt f (Icc a b) a) :
    hf.vectorMeasureIcc hab =
      ((TauCeti.boundedVariationOn_IccExtend_iff hab).2 hf).stieltjesMeasure := by
  set F := IccExtend hab (f ∘ Subtype.val) with hFdef
  have hF : BoundedVariationOn F univ := (TauCeti.boundedVariationOn_IccExtend_iff hab).2 hf
  -- Outside the open horizon the constant extension is right-continuous.
  have hrl (y : α) (hy : y ∉ Ioo a b) : F.rightLim y = F y := by
    refine (TauCeti.continuousWithinAt_IccExtend_Ici hab fun hy' ↦ ?_).rightLim_eq
    obtain rfl : y = a := by
      by_contra hne
      exact hy ⟨lt_of_le_of_ne hy'.1 (Ne.symm hne), hy'.2⟩
    exact hfa
  have hFa (y : α) (hy : y ≤ a) : F.rightLim y = f a := by
    rw [hrl y fun h ↦ hy.not_gt h.1]
    simp [hFdef, IccExtend_of_le_left hab _ hy]
  have hFb (y : α) (hy : b ≤ y) : F.rightLim y = f b := by
    rw [hrl y fun h ↦ hy.not_gt h.2]
    simp [hFdef, IccExtend_of_right_le hab _ hy]
  rw [vectorMeasureIcc_def]
  refine hF.eq_stieltjesMeasure_of_apply_Ioc (fun c d hcd ↦ ?_) fun x hx ↦ ?_
  · rw [VectorMeasure.restrict_apply _ measurableSet_Ioc measurableSet_Ioc, Ioc_inter_Ioc]
    rcases le_total b c with hbc | hcb
    · rw [Ioc_eq_empty_of_le ((min_le_right d b).trans (hbc.trans (le_max_left c a))),
        VectorMeasure.empty, hFb c hbc, hFb d (hbc.trans hcd), sub_self]
    rcases le_total d a with hda | had
    · rw [Ioc_eq_empty_of_le ((min_le_left d b).trans (hda.trans (le_max_right c a))),
        VectorMeasure.empty, hFa c (hcd.trans hda), hFa d hda, sub_self]
    have hmax : F.rightLim (max c a) = F.rightLim c := by
      rcases le_total c a with h | h
      · rw [max_eq_right h, hFa a le_rfl, hFa c h]
      · rw [max_eq_left h]
    have hmin : F.rightLim (min d b) = F.rightLim d := by
      rcases le_total d b with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right h, hFb b le_rfl, hFb d h]
    rw [hF.stieltjesMeasure_Ioc (max_le (le_min hcd hcb) (le_min had hab)), hmax, hmin]
  · rw [VectorMeasure.restrict_apply _ measurableSet_Ioc (measurableSet_singleton x),
      singleton_inter_eq_empty.2 fun h : x ∈ Ioc a b ↦ (hx a).not_gt h.1, VectorMeasure.empty,
      hrl x fun h ↦ (hx a).not_gt h.1, sub_self]

/-- On a zero-length horizon the measure is zero. -/
@[simp]
theorem vectorMeasureIcc_self (hf : BoundedVariationOn f (Icc a a)) :
    hf.vectorMeasureIcc le_rfl = 0 := by
  simp [vectorMeasureIcc_def]

/-- Paths agreeing on the horizon give the same finite-horizon measure. -/
theorem vectorMeasureIcc_congr (hf : BoundedVariationOn f (Icc a b))
    (hg : BoundedVariationOn g (Icc a b)) (hab : a ≤ b) (hfg : EqOn f g (Icc a b)) :
    hf.vectorMeasureIcc hab = hg.vectorMeasureIcc hab := by
  have hext : Set.IccExtend hab (f ∘ Subtype.val) = Set.IccExtend hab (g ∘ Subtype.val) :=
    funext fun x ↦ hfg (projIcc a b hab x).property
  simp only [vectorMeasureIcc_def]
  congr 2

/-- The finite-horizon Stieltjes measure of a difference of BV paths is the difference of their
measures. No right continuity is needed. -/
theorem vectorMeasureIcc_sub (hf : BoundedVariationOn f (Icc a b))
    (hg : BoundedVariationOn g (Icc a b)) (hab : a ≤ b) :
    (hf.sub hg).vectorMeasureIcc hab = hf.vectorMeasureIcc hab - hg.vectorMeasureIcc hab := by
  simp only [vectorMeasureIcc_def]
  rw [← VectorMeasure.restrict_sub, ← stieltjesMeasure_sub]
  -- The constant extension of `f - g` is by definition the difference of the extensions.
  rfl

/-- The total variation of the finite-horizon Stieltjes measure is at most the variation of the
path on the horizon. No right continuity is needed. -/
theorem variation_vectorMeasureIcc_univ_le (hf : BoundedVariationOn f (Icc a b)) (hab : a ≤ b) :
    (hf.vectorMeasureIcc hab).variation univ ≤ eVariationOn f (Icc a b) := by
  rw [vectorMeasureIcc_def, VectorMeasure.variation_restrict measurableSet_Ioc,
    Measure.restrict_apply_univ, variation_stieltjesMeasure_Ioc,
    ← TauCeti.eVariationOn_IccExtend f hab]
  exact (eVariationOn.mono _ (subset_univ _)).trans
    (eVariationOn.eVariationOn_rightLim_le isOpen_univ)

/-- A decomposition of the path's increments into two increasing right-continuous parts
identifies its finite-horizon signed measure with the difference of their Stieltjes measures
restricted to `(a, b]`. Neither increasing part needs finite mass outside the horizon. -/
theorem vectorMeasureIcc_eq_toSignedMeasure_sub
    {f : α → ℝ} (hf : BoundedVariationOn f (Icc a b)) (hab : a ≤ b)
    (p q : StieltjesFunction α)
    (hpq : ∀ x ∈ Icc a b, f x - f a = (p x - p a) - (q x - q a)) :
    hf.vectorMeasureIcc hab =
      (p.toMeasure.restrict (Ioc a b)).toSignedMeasure -
        (q.toMeasure.restrict (Ioc a b)).toSignedMeasure := by
  have hfr (x : α) (hx : x ∈ Icc a b) : ContinuousWithinAt f (Icc x b) x := by
    have h := (((p.right_continuous x).sub (q.right_continuous x)).add_const
      (f a - p a + q a)).mono (Icc_subset_Ici_self : Icc x b ⊆ Ici x)
    apply h.congr_of_mem ?_ (left_mem_Icc.mpr hx.2)
    intro y hy
    have := hpq y ⟨hx.1.trans hy.1, hy.2⟩
    dsimp only [Pi.sub_apply]
    linarith
  symm
  refine (hf.eq_vectorMeasureIcc_iff hab hfr _).mpr ⟨?_, fun x hx => ?_⟩
  · simp [VectorMeasure.restrict_toSignedMeasure, Measure.restrict_restrict]
  · rw [Measure.toSignedMeasure_sub_apply measurableSet_Ioc]
    simp [measureReal_def, inter_eq_left.mpr (Ioc_subset_Ioc le_rfl hx.2),
      p.mono hx.1, q.mono hx.1, hpq x hx]

/-- Fixed-set evaluations of finite-horizon Stieltjes vector measures are strongly measurable
when the BV paths have strongly measurable evaluations within the horizon.
No measurability or regularity outside the horizon is required. -/
theorem stronglyMeasurable_vectorMeasureIcc_apply {Ω : Type*} [MeasurableSpace Ω]
    {X : α → Ω → E} (hab : a ≤ b)
    (hX : ∀ t ∈ Icc a b, StronglyMeasurable (X t))
    (hv : ∀ ω, BoundedVariationOn (fun t => X t ω) (Icc a b)) (s : Set α) :
    StronglyMeasurable (fun ω => (hv ω).vectorMeasureIcc hab s) := by
  by_cases hs : MeasurableSet s
  · simp only [vectorMeasureIcc_def,
      VectorMeasure.restrict_apply _ measurableSet_Ioc hs]
    exact stronglyMeasurable_stieltjesMeasure_apply
      (fun t => hX (projIcc a b hab t) (projIcc a b hab t).property)
      (fun ω => (TauCeti.boundedVariationOn_IccExtend_iff hab).2 (hv ω)) (s ∩ Ioc a b)
  · simp only [VectorMeasure.not_measurable _ hs]
    exact stronglyMeasurable_const

/-- Fixed-set evaluations of finite-horizon Stieltjes vector measures are measurable when
BV paths in a second-countable Borel space have measurable evaluations within
the horizon. No measurability or regularity outside the horizon is required. -/
theorem measurable_vectorMeasureIcc_apply {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {X : α → Ω → E} (hab : a ≤ b)
    (hX : ∀ t ∈ Icc a b, Measurable (X t))
    (hv : ∀ ω, BoundedVariationOn (fun t => X t ω) (Icc a b)) (s : Set α) :
    Measurable (fun ω => (hv ω).vectorMeasureIcc hab s) :=
  (stronglyMeasurable_vectorMeasureIcc_apply hab
    (fun t ht => (hX t ht).stronglyMeasurable) hv s).measurable

end BoundedVariationOn
