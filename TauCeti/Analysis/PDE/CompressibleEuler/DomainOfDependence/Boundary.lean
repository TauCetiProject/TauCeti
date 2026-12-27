/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompressibleEuler.DomainOfDependence.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
import TauCeti.Analysis.Calculus.TangentCone.Basic
import TauCeti.Analysis.Normed.Module.Dual.Basic

/-!
# Future sound cones at the boundary of a domain of dependence

Suppose every past-inextendible causal curve in a set meets the initial data. At a missing
point after the initial time where the cone field has a limit of positive radius, no strictly
timelike ray can enter the set and stay there for even a short initial interval. Thus the
positive tangent cone of the complement contains every future sound velocity, including
the limiting null velocities.

This gives a differential inequality for any function with a local minimum on the complement.
In particular it controls the conormal of a regular boundary without requiring a smooth cone
field or a choice of its values outside the domain.
-/

public section

open Set Filter Topology Metric

namespace TauCeti.CompressibleEuler

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {κ : ℝ × E → ℝ × E} {D S : Set (ℝ × E)} {q : ℝ × E} {c : ℝ} {v w : E}

/-- A ray with velocity in the nearby cones from a missing point has points outside the domain
arbitrarily close to its start, provided all data are at or before the starting time. -/
theorem frequently_notMem_of_futureDomainOfDependence_eq
    (hD : futureDomainOfDependence κ D S = D) (hq : q ∉ D)
    (hS : ∀ p ∈ S, p.1 ≤ q.1)
    (hw : ∀ᶠ p in 𝓝[D] q, ‖w - (κ p).2‖ ≤ (κ p).1) :
    ∃ᶠ r : ℝ in 𝓝[>] 0, q + r • ((1 : ℝ), w) ∉ D := by
  by_contra! h
  let x (t : ℝ) := q.2 + (t - q.1) • w
  have hx : Continuous x := by unfold x; fun_prop
  have hxq : (q.1, x q.1) = q := by simp [x]
  have hsub : Tendsto (fun t ↦ t - q.1) (𝓝[>] q.1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using (tendsto_id.mono_left nhdsWithin_le_nhds :
        Tendsto id (𝓝[>] q.1) (𝓝 q.1)).sub_const q.1
    · filter_upwards [self_mem_nhdsWithin] with t ht using sub_pos.2 ht
  have hmem : ∀ᶠ t in 𝓝[>] q.1, (t, x t) ∈ D := by
    filter_upwards [hsub.eventually h] with t ht
    have heq : q + (t - q.1) • ((1 : ℝ), w) = (t, x t) := by
      ext <;> simp [x, add_comm q.1]
    rwa [heq] at ht
  have hlim : Tendsto (fun t ↦ (t, x t)) (𝓝[>] q.1) (𝓝[D] q) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hmem⟩
    exact hxq ▸ (continuous_id.prodMk hx).continuousWithinAt.tendsto (x := q.1)
  obtain ⟨b, hb, hb'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (hmem.and (hlim.eventually hw))
  -- The left endpoint is missing, so this half-open segment cannot be extended backwards.
  have hcurve : IsPastCausalCurve κ D (b, x b) (Ioc q.1 b) x :=
    ⟨isCausalCurve_add_smul ordConnected_Ioc q.1 q.2 w (fun _ ht ↦ (hb' ht).1)
      (fun _ ht ↦ (hb' ht).2), isGreatest_Ioc hb, rfl⟩
  have hi := hcurve.isPastInextendible_of_notMem hx.continuousWithinAt (by rwa [hxq])
  have hp : (b, x b) ∈ futureDomainOfDependence κ D S := hD.symm ▸ hcurve.mem b ⟨hb, le_rfl⟩
  obtain ⟨t, ht, htS⟩ := (mem_futureDomainOfDependence.1 hp).2 _ _ hcurve hi
  exact ht.1.not_ge (hS _ htS)

/-- All future sound velocities at a missing point belong to the positive tangent cone of
the complement when the sound cone has a positive-radius limit from inside the domain. -/
theorem mem_posTangentConeAt_compl_of_futureDomainOfDependence_eq
    (hD : futureDomainOfDependence κ D S = D) (hq : q ∉ D)
    (hS : ∀ p ∈ S, p.1 ≤ q.1) (hc : 0 < c) (hκ : Tendsto κ (𝓝[D] q) (𝓝 (c, v)))
    (hw : ‖w - v‖ ≤ c) : ((1 : ℝ), w) ∈ posTangentConeAt Dᶜ q := by
  have hclosed : IsClosed ((fun u : E ↦ ((1 : ℝ), u)) ⁻¹' posTangentConeAt Dᶜ q) :=
    isClosed_tangentConeAt.preimage (by fun_prop)
  have hball : ball v c ⊆ (fun u : E ↦ ((1 : ℝ), u)) ⁻¹' posTangentConeAt Dᶜ q := by
    intro u hu
    rw [mem_ball, dist_eq_norm] at hu
    apply mem_posTangentConeAt_of_frequently_mem
    apply frequently_notMem_of_futureDomainOfDependence_eq hD hq hS
    have hlim := ((tendsto_const_nhds (x := u)).sub hκ.snd_nhds).norm
    exact (hlim.eventually_lt hκ.fst_nhds hu).mono fun _ h ↦ h.le
  have h := closure_minimal hball hclosed
  rw [closure_ball v hc.ne'] at h
  exact h (show w ∈ closedBall v c by rwa [mem_closedBall, dist_eq_norm])

/-- The differential of a function attaining a local minimum on the exterior is nonnegative
on the future sound cone. The domain need only be determined by data at or before this time. -/
theorem mul_norm_comp_inr_le_of_futureDomainOfDependence_eq
    (hD : futureDomainOfDependence κ D S = D) (hq : q ∉ D)
    (hS : ∀ p ∈ S, p.1 ≤ q.1) (hc : 0 < c) (hκ : Tendsto κ (𝓝[D] q) (𝓝 (c, v)))
    {φ : ℝ × E → ℝ} {L : (ℝ × E) →L[ℝ] ℝ} (hmin : IsLocalMinOn φ Dᶜ q)
    (hd : HasFDerivWithinAt φ L Dᶜ q) :
    c * ‖L.comp (.inr ℝ ℝ E)‖ ≤ L (1, v) := by
  have h := StrongDual.re_apply_add_mul_norm_le_iff (f := L.comp (.inr ℝ ℝ E))
    (x := 0) (u := L (1, v)) hc.le
  simp only [map_zero, RCLike.re_to_real, zero_add] at h
  apply h.2
  intro y hy
  rw [mem_closedBall, dist_zero_right] at hy
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, ← sub_nonneg,
    ← map_sub, Prod.mk_sub_mk, sub_zero]
  exact hmin.hasFDerivWithinAt_nonneg hd
    (mem_posTangentConeAt_compl_of_futureDomainOfDependence_eq hD hq hS hc hκ
      (by simpa using hy))

end TauCeti.CompressibleEuler
