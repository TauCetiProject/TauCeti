/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Group.Defs
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Topology.MetricSpace.IsometricSMul
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Measure.FrechetMean.CenterOfMass

/-!
# Examples: fixed points of isometry groups of a Euclidean space

* A compact group acting by isometries on a Hilbert space, in particular on `ℝⁿ`, fixes the average
  of each of its orbits. The action need not be linear. This is Cartan's fixed point theorem with
  the fixed point written out.
* Compactness is needed: the translations by the integer multiples of a nonzero vector act by
  isometries and have no fixed point. So the group of integer translations of `ℝⁿ`, for `n ≥ 1`,
  has none either.
-/

public section

open MeasureTheory

namespace TauCeti

/-- A compact group acting by isometries on a Hilbert space fixes the average of every orbit whose
orbit map is continuous, for every nonzero finite left-invariant measure on the group. -/
theorem smul_average_orbit_eq {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {L : Type*} [Group L] [TopologicalSpace L] [CompactSpace L]
    [MeasurableSpace L] [OpensMeasurableSpace L] [MeasurableMul L] [MulAction L F]
    [IsIsometricSMul L F]
    (μ : Measure L) [IsFiniteMeasure μ] [NeZero μ] [μ.IsMulLeftInvariant] {q : F}
    (hq : Continuous fun a : L ↦ a • q) (l : L) :
    l • (⨍ a : L, a • q ∂μ) = ⨍ a : L, a • q ∂μ := by
  have hint : Integrable (fun a : L ↦ dist q (a • q) ^ 2) μ :=
    ((continuous_const.dist hq).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hL2 : MemLp (fun a : L ↦ a • q) 2 μ :=
    (memLp_two_iff_integrable_sq_norm hq.aestronglyMeasurable_of_compactSpace).2
      ((hq.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
  exact (hL2.isMinOn_integral_dist_sq_iff_eq_average.2 rfl).smul_eq_of_integral_dist_smul_sq
    hq.aestronglyMeasurable_of_compactSpace hint l

/-- The translations by the integer multiples of a vector of a normed group are isometries. -/
theorem isometry_zmultiples_vadd {F : Type*} [SeminormedAddCommGroup F] (e : F)
    (a : AddSubgroup.zmultiples e) : Isometry fun x : F ↦ a +ᵥ x :=
  .of_dist_eq fun x y ↦ dist_add_left (a : F) x y

/-- The group of translations by the integer multiples of a nonzero vector `e` has no fixed point.
With `TauCeti.isometry_zmultiples_vadd` this shows that compactness cannot be omitted in Cartan's
fixed point theorem. -/
theorem not_exists_forall_zmultiples_vadd_eq {F : Type*} [AddGroup F] {e : F} (he : e ≠ 0) :
    ¬ ∃ x : F, ∀ a : AddSubgroup.zmultiples e, a +ᵥ x = x := by
  rintro ⟨x, hx⟩
  exact he (add_eq_right.1 (hx ⟨e, AddSubgroup.mem_zmultiples e⟩))

end TauCeti
