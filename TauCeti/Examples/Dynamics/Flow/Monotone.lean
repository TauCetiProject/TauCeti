/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import TauCeti.Dynamics.Flow.Monotone.Basic
import TauCeti.Topology.MapClusterPt

/-!
# Checks: strongly monotone flows and ordered orbits

Two examples delimit the results on ordered orbit closures of strongly monotone semiflows.

* `flow`, the flow `(u, v) ↦ (eᵗ u, eⁱᵗ v)` on `ℂ × ℂ`, is strongly monotone with respect to the
  quadratic cone `cone = {(u, v) | ‖v‖ ≤ ‖u‖}`. The point `(0, 1)` is periodic of period `2π`, so it
  is related to its own image at time `2π`, but its forward orbit is unordered. Hence
  `Flow.IsStronglyMonotoneWrt.sub_mem_of_mem_closure_orbit_of_mem_nonwanderingSet` needs the
  hypothesis that the two related points are distinct, and the unordered alternative of
  `Flow.IsStronglyMonotoneWrt.pairwise_sub_mem_interior_or_pairwise_sub_notMem_of_apply_eq_self`
  occurs.
* `truncatedTranslation`, the semiflow `x ↦ max (x - t) 0` on `[0, ∞)`, is strongly monotone with
  respect to the whole line. Two distinct related points of the forward orbit of `1 / 2` have
  merged one unit of time later, although the ω-limit set is a single point, on which the time maps
  are injective. So a pseudo-ordered pair cannot be replaced by a later one.

## References

* L. A. Sánchez, *Cones of rank 2 and the Poincaré–Bendixson property for a new class of
  monotone systems*, J. Differential Equations 246 (2009), 1978–1990, p. 1989.
-/

public section

open Filter Set Topology
open scoped NNReal omegaLimit

namespace TauCeti.Examples.FlowMonotone

/-! ### An expansion times a rotation -/

/-- The flow `(u, v) ↦ (eᵗ u, eⁱᵗ v)` on `ℂ × ℂ`. -/
noncomputable def flow : Flow ℝ (ℂ × ℂ) where
  toFun t p := (Real.exp t * p.1, Circle.exp t * p.2)
  cont' := by fun_prop
  map_add' s t p := by simp [Real.exp_add, Circle.exp_add, mul_assoc]
  map_zero' p := by simp

@[simp]
theorem flow_apply (t : ℝ) (p : ℂ × ℂ) : flow t p = (Real.exp t * p.1, Circle.exp t * p.2) :=
  (rfl)

/-- The quadratic cone `{(u, v) | ‖v‖ ≤ ‖u‖}` in `ℂ × ℂ`. -/
def cone : Set (ℂ × ℂ) :=
  {p | ‖p.2‖ ≤ ‖p.1‖}

@[simp]
theorem mem_cone {p : ℂ × ℂ} : p ∈ cone ↔ ‖p.2‖ ≤ ‖p.1‖ :=
  Iff.rfl

/-- The quadratic cone is closed. -/
theorem isClosed_cone : IsClosed cone :=
  isClosed_le (by fun_prop) (by fun_prop)

/-- The flow `(eᵗ u, eⁱᵗ v)` is strongly monotone in forward time with respect to the quadratic
cone. -/
theorem isStronglyMonotoneWrt_flow :
    Flow.IsStronglyMonotoneWrt flow.restrictNonneg id cone := by
  have happ (t : AddSubmonoid.nonneg ℝ) (p : ℂ × ℂ) : flow.restrictNonneg t p = flow t p :=
    flow.restrictAddSubmonoid_apply _ t p
  refine (Flow.isStronglyMonotoneWrt_id_iff fun t x y ↦ ?_).2 fun t ht p hp hp₀ ↦ ?_
  · simp [happ, mul_sub]
  have hopen : IsOpen {p : ℂ × ℂ | ‖p.2‖ < ‖p.1‖} := isOpen_lt (by fun_prop) (by fun_prop)
  have hsub : {p : ℂ × ℂ | ‖p.2‖ < ‖p.1‖} ⊆ cone := fun q hq ↦ mem_cone.2 (le_of_lt hq)
  refine interior_maximal hsub hopen ?_
  rw [mem_cone] at hp
  -- A nonzero point `(u, v)` of the cone has `u ≠ 0`, and the flow expands `u` and rotates `v`.
  have hu : 0 < ‖p.1‖ := norm_pos_iff.2 fun h ↦ hp₀ (Prod.ext h (by simpa [h] using hp))
  have ht' : 1 < Real.exp t := Real.one_lt_exp_iff.2 (Subtype.coe_lt_coe.2 ht)
  rw [happ, flow_apply, mem_ofPred_eq, norm_mul, norm_mul, Circle.norm_coe, one_mul,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact hp.trans_lt (lt_mul_of_one_lt_left hu ht')

/-- The point `(0, 1)` has period `2π`. -/
theorem flow_two_pi : flow (2 * Real.pi) (0, 1) = (0, 1) := by
  simp

/-- The forward orbit of the periodic point `(0, 1)` is unordered: no two distinct points of it are
related. -/
theorem pairwise_forwardOrbit_sub_notMem_cone :
    (flow.forwardOrbit (0, 1)).Pairwise fun p q ↦ p - q ∉ cone := by
  rw [Flow.forwardOrbit_eq_range_nonneg]
  rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ hst h
  simp_all [sub_eq_zero]

/-! ### A semiflow whose orbits merge -/

/-- The semiflow `x ↦ max (x - t) 0` on `[0, ∞)`, written with truncated subtraction. -/
def truncatedTranslation : Flow (AddSubmonoid.nonneg ℝ) ℝ≥0 where
  toFun t x := x - Real.toNNReal t
  cont' := by fun_prop
  map_add' s t x := by
    rw [tsub_tsub, add_comm, ← Real.toNNReal_add (AddSubmonoid.mem_nonneg.1 t.property)
      (AddSubmonoid.mem_nonneg.1 s.property), AddSubmonoid.coe_add]
  map_zero' x := by simp

theorem coe_truncatedTranslation_apply (t : AddSubmonoid.nonneg ℝ) (x : ℝ≥0) :
    (truncatedTranslation t x : ℝ) = max (x - t : ℝ) 0 := by
  have h : truncatedTranslation t x = x - Real.toNNReal t := (rfl)
  rw [h, NNReal.coe_sub_def, Real.coe_toNNReal _ (AddSubmonoid.mem_nonneg.1 t.property)]

/-- The ω-limit set of every point is `{0}`. -/
theorem omegaLimit_truncatedTranslation (x : ℝ≥0) : ω atTop truncatedTranslation {x} = {0} := by
  have h : Tendsto (fun t ↦ truncatedTranslation t x) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⟨x, AddSubmonoid.mem_nonneg.2 x.coe_nonneg⟩] with t ht
    refine NNReal.eq ?_
    rw [coe_truncatedTranslation_apply]
    exact (max_eq_right (sub_nonpos.2 (Subtype.coe_le_coe.2 ht))).symm
  ext y
  rw [mem_omegaLimit_singleton_iff_mapClusterPt, h.mapClusterPt_iff_eq, mem_singleton_iff]

/-- The points of the forward orbit of `1 / 2` at times `0` and `1 / 4` are distinct, and related
since `C` is the whole line, but one unit of time later both are `0`. -/
theorem truncatedTranslation_merge :
    let q : AddSubmonoid.nonneg ℝ := ⟨1 / 4, AddSubmonoid.mem_nonneg.2 (by norm_num)⟩
    let one : AddSubmonoid.nonneg ℝ := ⟨1, AddSubmonoid.mem_nonneg.2 zero_le_one⟩
    truncatedTranslation 0 (1 / 2) ≠ truncatedTranslation q (1 / 2) ∧
      truncatedTranslation (one + 0) (1 / 2) = 0 ∧
      truncatedTranslation (one + q) (1 / 2) = 0 := by
  intro q one
  simp only [ne_eq, ← NNReal.coe_inj, coe_truncatedTranslation_apply]
  norm_num [q, one]

end TauCeti.Examples.FlowMonotone
