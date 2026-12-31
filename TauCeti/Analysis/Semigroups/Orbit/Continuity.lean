/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Semigroups.Basic
public import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Real.Cardinality
import TauCeti.Topology.Order.CountableDiscontinuity

/-! # Continuity of orbits, closed invariant sets and determination by dense orbits

This file develops the continuity consequences of the semigroup action: orbits are continuous in the
nonnegative time, agreement on dense initial vectors determines a semigroup, common fixed sets are
closed, and invariant sets have invariant closed convex hulls. The hull result needs invariance only
at the time applied.

The continuity of the orbits (`StronglyContinuousSemigroup.continuous_orbit`) needs neither
completeness nor a growth bound. An orbit is continuous from the right, so it is continuous outside
a countable set of times. Every `t > 0` has a time `s < t` of continuity before it, and the
operator `S (t - s)` carries the continuity from `s` to `t`.
-/

public section

noncomputable section

open Set Filter
open scoped NNReal Topology

namespace TauCeti.Semigroups.StronglyContinuousSemigroup

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The orbit is continuous from the right at every time. -/
private theorem tendsto_orbit_nhdsGT (S : StronglyContinuousSemigroup X) (x : X) (t : ℝ≥0) :
    Tendsto (fun s : ℝ≥0 ↦ S s x) (𝓝[>] t) (𝓝 (S t x)) := by
  have h : Tendsto (fun s : ℝ≥0 ↦ S (s - t) (S t x)) (𝓝[>] t) (𝓝 (S t x)) := by
    have h0 := S.continuousAt_zero_tendsto (S t x)
    have hs : Tendsto (fun s : ℝ≥0 ↦ s - t) (𝓝[>] t) (𝓝 0) := by
      simpa using ((continuous_sub_right t).tendsto t).mono_left nhdsWithin_le_nhds
    simpa [Function.comp_def] using h0.comp hs
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact S.map_tsub_apply_apply (le_of_lt hs) x

/-- The orbit is continuous outside a countable set of times. -/
private theorem countable_not_continuousAt_orbit (S : StronglyContinuousSemigroup X) (x : X) :
    {t : ℝ≥0 | ¬ContinuousAt (fun s : ℝ≥0 ↦ S s x) t}.Countable := by
  have h (n : ℕ) := countable_not_eventually_nhds_of_eventually_nhdsGT_prod
    (r := fun s t : ℝ≥0 ↦ dist (S s x) (S t x) < 1 / ((n : ℝ) + 1)) fun p ↦ by
      have hp := ((S.tendsto_orbit_nhdsGT x p).comp tendsto_fst).dist
        ((S.tendsto_orbit_nhdsGT x p).comp tendsto_snd)
      rw [dist_self] at hp
      exact hp.eventually_lt_const Nat.one_div_pos_of_nat
  refine (countable_iUnion h).mono fun t ht ↦ ?_
  by_contra hne
  simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_not] at hne
  refine ht (Metric.tendsto_nhds.2 fun ε hε ↦ ?_)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  exact (hne n).mono fun s hs ↦ hs.trans hn

/-- The orbit `t ↦ S t x` is continuous in the nonnegative time `t`, on every normed space. On a
Banach space the form for real times is
`StronglyContinuousSemigroup.continuous_realOperator_apply`. -/
theorem continuous_orbit (S : StronglyContinuousSemigroup X) (x : X) :
    Continuous fun t : ℝ≥0 ↦ S t x := by
  refine continuous_iff_continuousAt.2 fun t ↦ ?_
  rcases eq_zero_or_pos t with rfl | ht
  · exact S.continuousAt_zero x
  -- Some `s < t` is a time of continuity, and `S r x = S (t - s) (S (r - (t - s)) x)` near `t`.
  obtain ⟨s, hs, hst⟩ : ∃ s : ℝ≥0, ContinuousAt (fun r : ℝ≥0 ↦ S r x) s ∧ s ∈ Ioo 0 t := by
    by_contra! hne
    refine (mt Cardinal.Real.Ioo_countable_iff.1 (not_le.2 (NNReal.coe_pos.2 ht))) ?_
    refine ((S.countable_not_continuousAt_orbit x).image ((↑) : ℝ≥0 → ℝ)).mono fun r hr ↦ ?_
    lift r to ℝ≥0 using hr.1.le
    exact mem_image_of_mem _ fun hc ↦ hne r hc ⟨by exact_mod_cast hr.1, by exact_mod_cast hr.2⟩
  have hsub : t - (t - s) = s := tsub_tsub_cancel_of_le hst.2.le
  have hc : ContinuousAt (fun r : ℝ≥0 ↦ S (t - s) (S (r - (t - s)) x)) t :=
    (S (t - s)).continuous.continuousAt.comp
      (hs.comp_of_eq (continuous_sub_right (t - s)).continuousAt hsub)
  refine hc.congr ?_
  filter_upwards [eventually_gt_nhds (tsub_lt_self ht hst.1)] with r hr
  rw [← S.map_add_apply, add_tsub_cancel_of_le hr.le]

/-- Two semigroups agreeing on a dense set of initial vectors are equal. -/
theorem eq_of_orbits_eq_on_dense (S T :
    StronglyContinuousSemigroup X) {D : Set X} (hD : Dense D) (h : ∀ t : ℝ≥0, ∀ x ∈ D, S t x = T
    t x) :
    S = T := by
  ext t x
  exact congrFun (Continuous.ext_on hD (S t).continuous (T t).continuous (h t)) x

/-- The set of vectors fixed at every time is closed. -/
theorem isClosed_common_fixed_set (S :
    StronglyContinuousSemigroup X) :
    IsClosed {x : X | ∀ t : ℝ≥0, S t x = x} := by
  have h : {x : X | ∀ t : ℝ≥0, S t x = x} = ⋂ t : ℝ≥0, {x : X | S t x = x} := by
    ext x; simp
  rw [h]
  exact isClosed_iInter fun t => isClosed_eq (S t).cont continuous_id

/-- The time operator preserves the closed convex hull of any set it preserves. -/
theorem preserves_closed_convexHull (S : StronglyContinuousSemigroup X) {K : Set X}
    (t : ℝ≥0) (hK : ∀ x ∈ K, S t x ∈ K) {x : X}
    (hx : x ∈ closure (convexHull ℝ K)) :
    S t x ∈ closure (convexHull ℝ K) := by
  have hconv : MapsTo (S t) (convexHull ℝ K) (convexHull ℝ K) :=
    convexHull_min (fun y hy ↦ Set.mem_preimage.2 (subset_convexHull ℝ K (hK y hy)))
      ((convex_convexHull ℝ K).linear_preimage (S t).toLinearMap)
  exact hconv.closure (S t).continuous hx

end TauCeti.Semigroups.StronglyContinuousSemigroup
