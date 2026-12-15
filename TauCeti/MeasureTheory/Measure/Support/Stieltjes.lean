/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.MeasureTheory.Measure.Support

/-!
# Topological support of a Stieltjes measure

A point `x` is a point of increase of a monotone function `f` on a linear order if `f a < f b`
whenever `a < x < b`. Over a densely ordered order topology without endpoints (for instance `ℝ`),
the topological support of the Stieltjes measure of a Stieltjes function `f` is the set of points
of increase of `f` (Andrews–Askey–Roy, *Special Functions*, §5.2, p. 244).

## Main results

* `StieltjesFunction.mem_support_measure_iff` — a point lies in the support of `f.measure`
  exactly when it is a point of increase of `f`.
* `StieltjesFunction.support_measure` — the support of `f.measure` is the set of points of
  increase of `f`.
-/

public section

open Set MeasureTheory

namespace StieltjesFunction

variable {R : Type*} [LinearOrder R] [TopologicalSpace R] [OrderTopology R] [CompactIccSpace R]
  [MeasurableSpace R] [BorelSpace R] [SecondCountableTopology R] [DenselyOrdered R]
  [NoMinOrder R] [NoMaxOrder R] (f : StieltjesFunction R)

/-- A point lies in the support of the Stieltjes measure of `f` exactly when it is a point of
increase of `f`: `f a < f b` whenever `a < x < b`. -/
theorem mem_support_measure_iff {x : R} :
    x ∈ f.measure.support ↔ ∀ a b, a < x → x < b → f a < f b := by
  refine ⟨fun hx a b hax hxb ↦ ?_, fun h ↦ (Measure.mem_support_iff_forall x).2 fun U hU ↦ ?_⟩
  · have hpos := (Measure.mem_support_iff_forall x).1 hx _ (Ioo_mem_nhds hax hxb)
    rw [measure_Ioo, ENNReal.ofReal_pos, sub_pos] at hpos
    exact hpos.trans_le (f.mono.leftLim_le le_rfl)
  · obtain ⟨a, b, ⟨hax, hxb⟩, hab⟩ := mem_nhds_iff_exists_Ioo_subset.1 hU
    obtain ⟨c, hac, hcx⟩ := exists_between hax
    obtain ⟨d, hxd, hdb⟩ := exists_between hxb
    calc (0 : ENNReal) < f.measure (Ioc c d) := by
          rw [measure_Ioc, ENNReal.ofReal_pos, sub_pos]
          exact h c d hcx hxd
      _ ≤ f.measure U :=
          measure_mono (((Ioc_subset_Ioo_right hdb).trans (Ioo_subset_Ioo_left hac.le)).trans hab)

/-- The support of the Stieltjes measure of `f` is the set of points of increase of `f`. -/
theorem support_measure :
    f.measure.support = {x | ∀ a b, a < x → x < b → f a < f b} :=
  Set.ext fun _ ↦ f.mem_support_measure_iff

end StieltjesFunction
