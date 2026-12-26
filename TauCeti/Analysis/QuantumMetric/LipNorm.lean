/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Quotient
public import TauCeti.Analysis.QuantumMetric.Radius

/-!
# Lip-norms

The predicate `IsLipNorm` uses total boundedness of the quotient unit sublevel as its
definition. This is condition (b) of Rieffel's criterion for the state metric to metrize the
weak-star topology on the state space.

## Main statements

* `isLipNorm_iff_totallyBounded_centeredUnitBall`: for a continuous functional `φ` with
  `φ e = 1`, in particular for any state, `L` is a Lip-norm exactly when its centered unit ball
  at `φ` is totally bounded.
* `IsLipNorm.ediam_ne_top` and `IsLipNorm.stateEDist_ne_top`: the state space of a Lip-norm has
  finite diameter, so any two states are at finite distance.
* `IsLipNorm.tendsto_stateEDist_iff`: for a Lip-norm, convergence of states for the state
  distance is weak-star convergence, along any filter.
* `IsLipNorm.stateEMetricSpace_toTopologicalSpace_eq`: the topology of the state metric of a
  Lip-norm is the weak-star topology.

Together these are the implications (b) ↔ (c) and (b) → (a) of Rieffel's criterion. The converse
(a) → (b) is not proved here.

## References

* M. A. Rieffel, *Metrics on states from actions of compact groups*, Doc. Math. 3 (1998),
  215–229, Theorems 1.8 and 1.9.
* M. A. Rieffel, *Metrics on state spaces*, Doc. Math. 4 (1999), 559–600, §2.
-/

public section

open Filter Metric Set
open scoped ENNReal Pointwise Topology

namespace TauCeti.ExtendedLipschitzSeminorm

/-- The image of the unit sublevel of `L` in `E ⧸ (ℝ ∙ e)` is totally bounded for the
quotient seminorm. This is condition (b) of Rieffel’s Theorem 1.8 in
*Metrics on states from actions of compact groups* (1998), where it is equivalent to the
state metric being finite and inducing the weak-star topology on the state space; see
`IsLipNorm.tendsto_stateEDist_iff` for the implication from this condition. -/
def IsLipNorm {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E] {e : E}
    (L : ExtendedLipschitzSeminorm e) : Prop :=
  TotallyBounded (Submodule.Quotient.mk (p := ℝ ∙ e) '' {a | L a ≤ 1})

-- Use this equivalence explicitly so that `simp` leaves the Lip-norm predicate intact.
/-- The Lip-norm condition is total boundedness of the quotient unit sublevel. -/
theorem isLipNorm_iff_totallyBounded {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E] {e : E}
    (L : ExtendedLipschitzSeminorm e) :
    L.IsLipNorm ↔ TotallyBounded (Submodule.Quotient.mk (p := ℝ ∙ e) '' {a | L a ≤ 1}) := Iff.rfl

section Centered

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {e : E}
  (L : ExtendedLipschitzSeminorm e) {φ : WeakDual ℝ E}

/-- **Rieffel's criterion, (b) ↔ (c).** For a continuous functional `φ` with `φ e = 1`, for
instance a state, `L` is a Lip-norm exactly when its centered unit ball at `φ` is norm totally
bounded. -/
theorem isLipNorm_iff_totallyBounded_centeredUnitBall (hφ : φ e = 1) :
    L.IsLipNorm ↔ TotallyBounded (L.centeredUnitBall φ) := by
  rw [isLipNorm_iff_totallyBounded, ← L.image_mk_centeredUnitBall hφ]
  refine ⟨fun h => ?_, fun h => h.image (ℝ ∙ e).mkQL.uniformContinuous⟩
  -- The centered section `q a ↦ a - φ a • e` of the quotient map is continuous and linear.
  let f : E →L[ℝ] E := .id ℝ E - (WeakDual.toStrongDual φ).smulRight e
  have hf : ℝ ∙ e ≤ f.ker := by
    rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
    simp [f, hφ]
  refine (h.image ((ℝ ∙ e).liftQL f hf).uniformContinuous).subset fun a ha => ?_
  refine ⟨Submodule.Quotient.mk a, mem_image_of_mem _ ha, ?_⟩
  simp [f, (L.mem_centeredUnitBall.1 ha).2]

end Centered

section Criterion

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [PartialOrder E]
  {e : E} {L : ExtendedLipschitzSeminorm e}

/-- **Finite diameter.** Under `IsOrderUnitNorm e`, the state space of a Lip-norm has finite
diameter for the state distance. -/
theorem IsLipNorm.ediam_ne_top (he : IsOrderUnitNorm e) (hL : L.IsLipNorm) :
    letI := L.stateEMetricSpace
    ediam (univ : Set (OrderUnit.stateSpace e)) ≠ ∞ := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hL.isBounded
  rw [ediam_eq_iSup_stateEDist]
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := 2 * (R + 1)))
    (iSup₂_le fun φ ψ => stateEDist_le_iff.2 fun a ha => ?_)
  -- Replace `a` by a representative `m = a - t • e` of its class of norm below `R + 1`.
  obtain ⟨m, hm, hmR⟩ :=
    Submodule.Quotient.norm_mk_lt (Submodule.Quotient.mk a : E ⧸ (ℝ ∙ e)) one_pos
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 ((Submodule.Quotient.eq _).1 hm.symm)
  have hma : φ.val a - ψ.val a = φ.val m - ψ.val m := by
    rw [show a = m + t • e by rw [ht]; abel, map_add, map_add, map_smul, map_smul,
      OrderUnit.apply_eq_one_of_mem_stateSpace φ.property,
      OrderUnit.apply_eq_one_of_mem_stateSpace ψ.property]
    ring
  rw [edist_dist, Real.dist_eq, hma]
  refine ENNReal.ofReal_le_ofReal ?_
  linarith [abs_sub (φ.val m) (ψ.val m), he.abs_apply_le_of_mem_stateSpace φ.property m,
    he.abs_apply_le_of_mem_stateSpace ψ.property m, hR _ (mem_image_of_mem _ ha)]

/-- Under `IsOrderUnitNorm e`, two states are at finite distance for the state distance of a
Lip-norm. -/
theorem IsLipNorm.stateEDist_ne_top (he : IsOrderUnitNorm e) (hL : L.IsLipNorm)
    {φ ψ : WeakDual ℝ E} (hφ : φ ∈ OrderUnit.stateSpace e) (hψ : ψ ∈ OrderUnit.stateSpace e) :
    L.stateEDist φ ψ ≠ ∞ :=
  ne_top_of_le_ne_top (hL.ediam_ne_top he) (L.stateEDist_le_ediam ⟨φ, hφ⟩ ⟨ψ, hψ⟩)

/-- The finite-net estimate behind Rieffel's criterion: if the centered unit ball of `L` at a
state `ψ` lies within distance `δ` of a set `t`, and a state `φ` is within `δ` of `ψ` on every
element of `t`, then `φ` and `ψ` are within `3 * δ` for the state distance. -/
private theorem stateEDist_le_of_centeredUnitBall_subset (he : IsOrderUnitNorm e)
    {φ ψ : WeakDual ℝ E} (hφ : φ ∈ OrderUnit.stateSpace e) (hψ : ψ ∈ OrderUnit.stateSpace e)
    {t : Set E} {δ : ℝ} (ht : L.centeredUnitBall ψ ⊆ ⋃ b ∈ t, ball b δ)
    (hφt : ∀ b ∈ t, dist (φ b) (ψ b) < δ) :
    L.stateEDist φ ψ ≤ ENNReal.ofReal (3 * δ) := by
  have hφe := OrderUnit.apply_eq_one_of_mem_stateSpace hφ
  have hψe := OrderUnit.apply_eq_one_of_mem_stateSpace hψ
  refine stateEDist_le_iff.2 fun a ha => ?_
  -- Center `a` at `ψ`: this changes neither `L a` nor `φ a - ψ a`.
  set c := a - ψ a • e
  have hcB : c ∈ L.centeredUnitBall ψ :=
    L.mem_centeredUnitBall.2 ⟨(L.map_sub_smul_self a (ψ a)).trans_le ha, by simp [c, hψe]⟩
  have hca : φ a - ψ a = φ c := by simp [c, hφe]
  obtain ⟨b, hb, hcb⟩ := mem_iUnion₂.1 (ht hcB)
  rw [mem_ball, dist_eq_norm] at hcb
  have hφc : |φ (c - b)| ≤ ‖c - b‖ := he.abs_apply_le_of_mem_stateSpace hφ _
  have hψc : |ψ (c - b)| ≤ ‖c - b‖ := he.abs_apply_le_of_mem_stateSpace hψ _
  have hb' := hφt b hb
  rw [Real.dist_eq] at hb'
  have hψc0 : ψ c = 0 := (L.mem_centeredUnitBall.1 hcB).2
  rw [edist_dist, Real.dist_eq, hca]
  refine ENNReal.ofReal_le_ofReal ?_
  have : φ c = φ (c - b) + (φ b - ψ b) - ψ (c - b) := by
    simp only [map_sub, hψc0]; ring
  rw [this]
  calc |φ (c - b) + (φ b - ψ b) - ψ (c - b)|
      ≤ |φ (c - b)| + |φ b - ψ b| + |ψ (c - b)| :=
        (abs_sub _ _).trans (by gcongr; exact abs_add_le _ _)
    _ ≤ 3 * δ := by linarith

/-- **Rieffel's criterion, (b) → (a).** Under `IsOrderUnitNorm e`, convergence of states for the
state distance of a Lip-norm is weak-star convergence, along any filter. -/
theorem IsLipNorm.tendsto_stateEDist_iff (he : IsOrderUnitNorm e) (hL : L.IsLipNorm) {ι : Type*}
    {l : Filter ι} {φ : ι → OrderUnit.stateSpace e} {ψ : OrderUnit.stateSpace e} :
    Tendsto (fun i => L.stateEDist (φ i) ψ) l (𝓝 0) ↔ Tendsto φ l (𝓝 ψ) := by
  refine ⟨L.tendsto_of_stateEDist_tendsto_zero he, fun h => ?_⟩
  have hB : TotallyBounded (L.centeredUnitBall ψ) :=
    (L.isLipNorm_iff_totallyBounded_centeredUnitBall
      (OrderUnit.apply_eq_one_of_mem_stateSpace ψ.property)).1 hL
  have hφ := WeakDual.tendsto_iff_forall_eval_tendsto.1 (tendsto_subtype_rng.1 h)
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨r, -, hr0, hrε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  have hr : 0 < r / 3 := by have := ENNReal.ofReal_pos.1 hr0; positivity
  -- A finite `r / 3`-net of the centered unit ball, on which `φ i` is eventually `r / 3`-close
  -- to `ψ`.
  obtain ⟨t, ht, htB⟩ := Metric.totallyBounded_iff.1 hB (r / 3) hr
  filter_upwards [ht.eventually_all.2 fun b _ => Metric.tendsto_nhds.1 (hφ b) (r / 3) hr]
    with i hi
  calc L.stateEDist (φ i) ψ ≤ ENNReal.ofReal (3 * (r / 3)) :=
        stateEDist_le_of_centeredUnitBall_subset he (φ i).property ψ.property htB hi
    _ ≤ ε := by rw [mul_div_cancel₀ r three_ne_zero]; exact hrε.le

/-- **Rieffel's criterion, (b) → (a), topologically.** Under `IsOrderUnitNorm e`, the topology of
the state metric of a Lip-norm is the inherited weak-star topology of the state space. -/
theorem IsLipNorm.stateEMetricSpace_toTopologicalSpace_eq (he : IsOrderUnitNorm e)
    (hL : L.IsLipNorm) :
    L.stateEMetricSpace.toUniformSpace.toTopologicalSpace =
      inferInstanceAs (TopologicalSpace (OrderUnit.stateSpace e)) := by
  refine (L.stateEMetricSpace_toTopologicalSpace_le he).antisymm
    (le_of_nhds_le_nhds fun ψ => tendsto_id'.1 ?_)
  have h : Tendsto (fun φ : OrderUnit.stateSpace e => L.stateEDist φ ψ) (𝓝 ψ) (𝓝 0) :=
    (hL.tendsto_stateEDist_iff he).2 tendsto_id
  let := L.stateEMetricSpace
  refine tendsto_iff_edist_tendsto_0.2 ?_
  simp only [id, L.edist_stateEMetricSpace]
  -- The source filter is the weak-star neighbourhood filter, written through `inferInstanceAs`.
  exact h

end Criterion

end TauCeti.ExtendedLipschitzSeminorm
