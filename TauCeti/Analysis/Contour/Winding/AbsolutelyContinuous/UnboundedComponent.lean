/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.ConstantSpeed
public import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.LocallyConstant
public import TauCeti.Topology.FilledHull.Basic
import TauCeti.Analysis.Contour.Winding.UnboundedComponent
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.MeasureTheory.Function.MetricDerivative.ConstantSpeed

/-!
# Winding numbers of absolutely continuous curves on unbounded components

A closed absolutely continuous curve has winding number zero sufficiently far from its trace
(`AbsolutelyContinuousOnInterval.windingNumber_eventually_zero_cocompact`, in
`TauCeti/Analysis/Contour/Winding/Vanishing.lean`).
Local constancy then gives vanishing on every unbounded connected component of the complement, and
hence outside the filled hull of the trace (both directly for closed AC curves and for the
arclength parametrization of rectifiable closed curves). A ray from a point to infinity that misses
the curve exhibits such a component, and a closed absolutely continuous curve whose filled hull lies
in a set, for instance any closed absolutely continuous curve in a set without holes, is
null-homologous there.

## Main results

* `AbsolutelyContinuousOnInterval.windingNumber_eq_zero_of_unbounded_component` — the winding
  number vanishes on every unbounded component of the complement of the trace.
* `AbsolutelyContinuousOnInterval.windingNumber_eq_zero_of_ray` — it vanishes at a point joined to
  infinity by a ray off the curve.
* `AbsolutelyContinuousOnInterval.isNullHomologous_of_filledHull_subset` — a closed curve whose
  filled hull lies in a set is null-homologous there.
-/

public section

open Bornology Complex MeasureTheory Set

namespace TauCeti.Contour

/-- The winding number of a closed absolutely continuous curve vanishes on every unbounded
component of the complement of its trace. -/
theorem _root_.AbsolutelyContinuousOnInterval.windingNumber_eq_zero_of_unbounded_component
    {γ : ℝ → ℂ} {a b : ℝ} (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hclosed : γ a = γ b) {z : ℂ}
    (hz : ¬IsBounded (connectedComponentIn ((γ '' uIcc a b)ᶜ) z)) :
    windingNumber γ a b z = 0 := by
  exact hγ.continuousOn.windingNumber_eq_zero_of_unbounded_component_of_integer
    hγ.intervalIntegrable_deriv_of_finiteDimensional
    (fun _ hw ↦ hγ.exists_int_windingNumber hclosed hw) hz

/-- **The winding number of a closed absolutely continuous curve vanishes outside its filled
hull.** -/
theorem _root_.AbsolutelyContinuousOnInterval.windingNumber_eq_zero_of_notMem_filledHull
    {γ : ℝ → ℂ} {a b : ℝ} {z : ℂ} (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hclosed : γ a = γ b) (hz : z ∉ filledHull (γ '' uIcc a b)) :
    windingNumber γ a b z = 0 :=
  hγ.windingNumber_eq_zero_of_unbounded_component hclosed (mt mem_filledHull_iff.mpr hz)

/-- **Outside the filled hull of a continuous closed curve, the winding number of its natural
parametrization vanishes.** Here `naturalParameterization γ (Icc a b) a` runs over
`[0, (eVariationOn γ (Icc a b)).toReal]`. If `γ` has bounded variation and `a ≤ b`, this is the
arclength parametrization; otherwise the parameter interval is `[0, 0]` and the winding number is
`0`. -/
theorem _root_.ContinuousOn.windingNumber_naturalParameterization_eq_zero_of_notMem_filledHull
    {γ : ℝ → ℂ} {a b : ℝ} {z : ℂ}
    (hcont : ContinuousOn γ (Icc a b)) (hclosed : γ a = γ b)
    (hz : z ∉ filledHull (γ '' Icc a b)) :
    windingNumber (naturalParameterization γ (Icc a b) a) 0
        (eVariationOn γ (Icc a b)).toReal z = 0 := by
  by_cases hγ : BoundedVariationOn γ (Icc a b)
  swap
  · -- infinite variation: the parameter interval is degenerate
    have htop : eVariationOn γ (Icc a b) = ⊤ := by
      by_contra h
      exact hγ h
    rw [htop, ENNReal.toReal_top, windingNumber_same]
  rcases le_or_gt a b with hab | hab
  swap
  · rw [Icc_eq_empty (not_le.mpr hab), eVariationOn.subsingleton _ subsingleton_empty]
    simp
  have hz' : z ∉ filledHull (naturalParameterization γ (Icc a b) a ''
      uIcc 0 (eVariationOn γ (Icc a b)).toReal) := by
    rwa [uIcc_of_le ENNReal.toReal_nonneg, hγ.image_naturalParameterization_Icc hcont hab]
  exact (hγ.absolutelyContinuousOnInterval_naturalParameterization hcont
      hab).windingNumber_eq_zero_of_notMem_filledHull
    (hγ.naturalParameterization_zero_eq_naturalParameterization_toReal_eVariationOn hab hclosed) hz'

/-- **The winding number vanishes at a point joined to infinity by a ray off the curve.** If the
ray `c ↦ w + c · v` (`0 ≤ c`, `v ≠ 0`) misses the closed absolutely continuous curve, then `w`
lies in an unbounded component of the complement and the winding number about `w` is zero.

This is a form callers can often discharge: exhibiting one escape ray is elementary, whereas
`AbsolutelyContinuousOnInterval.windingNumber_eq_zero_of_unbounded_component` asks for the
component itself. A point outside a disc containing the curve, or on the far side of a line the
curve does not cross, has such a ray. Lying in the unbounded component is weaker: a point of it may
be joined to infinity only by a bent path off the curve. -/
theorem _root_.AbsolutelyContinuousOnInterval.windingNumber_eq_zero_of_ray
    {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b) {w v : ℂ} (hv : v ≠ 0)
    (hray : ∀ c : ℝ, 0 ≤ c → w + (c : ℂ) * v ∉ γ '' uIcc a b) :
    windingNumber γ a b w = 0 := by
  -- The ray lies in the component of `w`, which it leaves if that component is bounded.
  have hsub : (fun c : ℝ => w + (c : ℂ) * v) '' Ici 0 ⊆
      connectedComponentIn ((γ '' uIcc a b)ᶜ) w :=
    (isPreconnected_Ici.image _ (Continuous.continuousOn (by fun_prop))).subset_connectedComponentIn
      ⟨0, self_mem_Ici, by simp⟩ (image_subset_iff.2 fun c hc ↦ hray c hc)
  refine hγ.windingNumber_eq_zero_of_unbounded_component hclosed fun hbdd => ?_
  obtain ⟨c, hc, hcw⟩ := hbdd.exists_pos_add_smul_notMem w (norm_ne_zero_iff.2 hv)
  exact hcw (hsub ⟨c, hc.le, by rw [Complex.real_smul]⟩)

/-- **A closed curve whose filled hull lies in a set is null-homologous there.** If the filled hull
of the trace of a closed absolutely continuous curve lies in `U`, the curve has winding number zero
about every point outside `U`. This holds for every closed absolutely continuous curve in a set `U`
without holes, `filledHull U ⊆ U`, that is, every connected component of `ℂ \ U` is unbounded: by
monotonicity the filled hull of the trace lies in `filledHull U`. For open `U`, that hypothesis is
the plane form of the connectedness of the complement of `U` in the Riemann sphere. -/
theorem _root_.AbsolutelyContinuousOnInterval.isNullHomologous_of_filledHull_subset
    {γ : ℝ → ℂ} {a b : ℝ} {U : Set ℂ} (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hclosed : γ a = γ b) (hU : filledHull (γ '' uIcc a b) ⊆ U) : IsNullHomologous γ a b U :=
  isNullHomologous_iff.mpr fun _ hw ↦
    hγ.windingNumber_eq_zero_of_notMem_filledHull hclosed fun h ↦ hw (hU h)

end TauCeti.Contour
