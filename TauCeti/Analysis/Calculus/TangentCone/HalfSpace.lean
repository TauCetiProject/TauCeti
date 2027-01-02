/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import TauCeti.Analysis.Calculus.TangentCone.Basic

/-!
# Tangent vectors of an intersection of half-spaces over a compact family

Let `φ i`, for `i` in a compact set `S`, be a continuous family of continuous linear functionals
on a real normed space, and let `K = {y | ∀ i ∈ S, 0 ≤ φ i y}` be the closed convex cone they cut
out. Suppose `K` has a point `e` at which every `φ i` is positive. Then a vector `v` is a positive
tangent vector of `K` at `x ∈ K` as soon as `0 ≤ φ i v` for the *active* indices, those with
`φ i x = 0`.

For finitely many functionals this is the description of the tangent cone of a polyhedron. For a
compact family the proof moves `v` slightly towards `e`: for `ε > 0` the functionals are positive
at `v + ε e` on the active indices, hence near them, while `φ i x` is bounded below by a positive
constant on the remaining indices, so that `x + t (v + ε e) ∈ K` for all small `t > 0`. Tangent
cones are closed, and `ε → 0` gives the claim.

This is the tangency test behind invariance of curvature cones given by infinitely many linear
inequalities under an ODE: the vector field has to be checked against the supporting functionals
only.

## Main results

* `TauCeti.mem_posTangentConeAt_setOf_forall_mem_nonneg_apply`: a vector on which the active
  functionals are nonnegative is a positive tangent vector.
-/

public section

namespace TauCeti

open Filter Set Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} [TopologicalSpace ι]
  {S : Set ι} {φ : ι → StrongDual ℝ E}

/-- If every `φ i` with `φ i x = 0` is positive at `w`, then `x + t w` satisfies all the
inequalities `0 ≤ φ i` for small `t > 0`. -/
private theorem eventually_forall_mem_nonneg_apply_add_smul (hS : IsCompact S)
    (hφ : ContinuousOn φ S) {x w : E} (hx : ∀ i ∈ S, 0 ≤ φ i x)
    (hw : ∀ i ∈ S, φ i x = 0 → 0 < φ i w) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i ∈ S, 0 ≤ φ i (x + t • w) := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  have hf : ContinuousOn (fun i ↦ φ i w) S := hφ.clm_apply continuousOn_const
  have hg : ContinuousOn (fun i ↦ φ i x) S := hφ.clm_apply continuousOn_const
  -- On `S`, one of `φ i x` and `φ i w` is at least `δ > 0`, and `φ i w ≥ -M`.
  have hG : ContinuousOn (fun i ↦ φ i x ⊔ φ i w) S := hg.sup hf
  obtain ⟨i₀, hi₀, hmin⟩ := hS.exists_isMinOn hne hG
  set δ := φ i₀ x ⊔ φ i₀ w
  have hδ0 : 0 < δ := by
    rcases (hx i₀ hi₀).eq_or_lt with h | h
    · exact lt_sup_of_lt_right (hw i₀ hi₀ h.symm)
    · exact lt_sup_of_lt_left h
  obtain ⟨m, hm⟩ := hS.bddBelow_image hf
  have hM (i) (hi : i ∈ S) : -|m| ≤ φ i w := (neg_abs_le m).trans (hm ⟨i, hi, rfl⟩)
  have ht₀ : 0 < δ / (|m| + 1) := by positivity
  filter_upwards [Ioc_mem_nhdsGT ht₀] with t ht i hi
  rw [map_add, map_smul, smul_eq_mul]
  have htM : t * |m| ≤ δ := by
    have h := (le_div_iff₀ (by positivity)).mp ht.2
    nlinarith [ht.1, abs_nonneg m]
  rcases le_sup_iff.mp (isMinOn_iff.mp hmin i hi) with h | h
  · nlinarith [hM i hi, ht.1, mul_le_mul_of_nonneg_left (hM i hi) ht.1.le]
  · nlinarith [hx i hi, mul_pos ht.1 (hδ0.trans_le h)]

/-- **Tangent vectors of an intersection of half-spaces over a compact family.** Let `φ` depend
continuously on `i` in the compact set `S`, and let `e` be a point at which every `φ i`, `i ∈ S`,
is positive. If `x` satisfies `0 ≤ φ i x` for all `i ∈ S` and `0 ≤ φ i v` for the active indices,
those with `φ i x = 0`, then `v` is a positive tangent vector of `{y | ∀ i ∈ S, 0 ≤ φ i y}` at
`x`. -/
theorem mem_posTangentConeAt_setOf_forall_mem_nonneg_apply (hS : IsCompact S)
    (hφ : ContinuousOn φ S) {x v e : E} (hx : ∀ i ∈ S, 0 ≤ φ i x) (he : ∀ i ∈ S, 0 < φ i e)
    (hv : ∀ i ∈ S, φ i x = 0 → 0 ≤ φ i v) :
    v ∈ posTangentConeAt {y | ∀ i ∈ S, 0 ≤ φ i y} x := by
  -- Each `v + ε e` with `ε > 0` is a tangent vector, and the tangent cone is closed.
  have hε (ε : ℝ) (hε : 0 < ε) : v + ε • e ∈ posTangentConeAt {y | ∀ i ∈ S, 0 ≤ φ i y} x :=
    mem_posTangentConeAt_of_frequently_mem
      (eventually_forall_mem_nonneg_apply_add_smul hS hφ hx fun i hi h ↦ by
        rw [map_add, map_smul, smul_eq_mul]
        nlinarith [hv i hi h, mul_pos hε (he i hi)]).frequently
  have hlim : Tendsto (fun ε : ℝ ↦ v + ε • e) (𝓝[>] 0) (𝓝 v) := by
    have h : Tendsto (fun ε : ℝ ↦ v + ε • e) (𝓝 0) (𝓝 (v + (0 : ℝ) • e)) :=
      tendsto_const_nhds.add (tendsto_id.smul_const e)
    simpa using h.mono_left nhdsWithin_le_nhds
  exact TauCeti.isClosed_tangentConeAt.mem_of_tendsto hlim
    (eventually_mem_nhdsWithin.mono fun ε hε' ↦ hε ε hε')

end TauCeti
