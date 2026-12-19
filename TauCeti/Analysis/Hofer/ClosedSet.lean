/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Hofer

/-!
# Rescaling within a closed set where a function blows up

`TauCeti.exists_tendsto_hofer` applies Hofer's lemma along a sequence of functions on a complete
metric space. Bubbling at the boundary of a domain needs the same lemma for functions that are
only defined, or only continuous, on a closed subset `S`, such as the norms of the derivatives
within the closed upper half-plane of maps that are only `C¹` up to its boundary. Since a closed
subset of a complete metric space is complete, Hofer's lemma applies on `S` itself, and the
centres it chooses lie in `S`.

This file records the resulting normalization
(`TauCeti.exists_tendsto_mul_rescale_le_of_isClosed`). If the nonnegative functions `ϕ i` are
continuous on `S ∩ closedBall x₀ r` and `ϕ i (x i) → ∞` at points `x i ∈ S` tending to
`x₀ ∈ S`, there are centres `c i ∈ S` tending to `x₀`, scales `ε i → 0` and radii `R i → ∞` with
`ε i * R i → 0`, such that eventually `ε i * ϕ i (c i) = 1` and `ε i * ϕ i ≤ 2` at the points of
`S` within `ε i * R i` of `c i`. For `ϕ i` the norm of a derivative, these say that the maps
rescaled by `ε i` about `c i` have derivative of norm one at the origin and at most two on the
rescaled balls of radii `R i`, as in `TauCeti.exists_tendsto_norm_fderiv_rescale_le` for maps on
the whole space.

## Main results

* `TauCeti.exists_tendsto_mul_rescale_le_of_isClosed`: Hofer's rescaling for functions blowing
  up at a point of a closed set, with centres in the set.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 4.2 (rescaling at a point where the derivatives
  blow up) and Section 4.6 (Hofer's lemma).
-/

public section

open Filter Metric Set Topology

namespace TauCeti

variable {X : Type*} [MetricSpace X] [CompleteSpace X] {ι : Type*} {l : Filter ι}

/-- **Rescaling within a closed set where a function blows up.** Let `S` be a closed subset of a
complete metric space, let the functions `ϕ i` be continuous and nonnegative on
`S ∩ closedBall x₀ r` for some `r > 0`, and let `ϕ i (x i) → ∞` along points `x i ∈ S` tending to
`x₀ ∈ S`. Then there are centres `c i ∈ S` with `c i → x₀`, scales `ε i > 0` with `ε i → 0` and
radii `R i → ∞` with `ε i * R i → 0`, such that eventually `ε i * ϕ i (c i) = 1` and
`ε i * ϕ i y ≤ 2` at every `y ∈ S` within `ε i * R i` of `c i`. -/
theorem exists_tendsto_mul_rescale_le_of_isClosed {S : Set X} (hS : IsClosed S) {ϕ : ι → X → ℝ}
    {x : ι → X} {x₀ : X} {r : ℝ} (hr : 0 < r) (hx₀ : x₀ ∈ S)
    (hϕ : ∀ i, ContinuousOn (ϕ i) (S ∩ closedBall x₀ r))
    (hϕ₀ : ∀ i, ∀ y ∈ S ∩ closedBall x₀ r, 0 ≤ ϕ i y) (hxS : ∀ i, x i ∈ S)
    (hx : Tendsto x l (𝓝 x₀)) (hϕx : Tendsto (fun i ↦ ϕ i (x i)) l atTop) :
    ∃ (c : ι → X) (ε R : ι → ℝ), (∀ i, c i ∈ S) ∧ (∀ i, 0 < ε i) ∧ Tendsto c l (𝓝 x₀) ∧
      Tendsto ε l (𝓝 0) ∧ Tendsto R l atTop ∧ Tendsto (fun i ↦ ε i * R i) l (𝓝 0) ∧
      ∀ᶠ i in l, ε i * ϕ i (c i) = 1 ∧
        ∀ y ∈ S, dist y (c i) ≤ ε i * R i → ε i * ϕ i y ≤ 2 := by
  have : CompleteSpace S := hS.completeSpace_coe
  -- Hofer's lemma on the complete metric space `S`.
  have hball (y : S) (hy : y ∈ closedBall (⟨x₀, hx₀⟩ : S) r) : (y : X) ∈ S ∩ closedBall x₀ r :=
    ⟨y.property, by simpa [mem_closedBall, Subtype.dist_eq] using hy⟩
  obtain ⟨c, ρ, hρ, hc, hρ0, hρN, hev⟩ := exists_tendsto_hofer (X := S) (x := fun i ↦ ⟨x i, hxS i⟩)
    (ϕ := fun i y ↦ ϕ i y) hr
    (fun i ↦ (hϕ i).comp continuous_subtypeVal.continuousOn fun y hy ↦ hball y hy)
    (fun i y hy ↦ hϕ₀ i y (hball y hy)) (tendsto_subtype_rng.2 hx) hϕx
  -- Rescale by the inverse of `N i = max 1 (ϕ i (c i))`, over the radius `R i = ρ i * N i`.
  set N : ι → ℝ := fun i ↦ max 1 (ϕ i (c i))
  have hN (i : ι) : 0 < N i := lt_max_of_lt_left one_pos
  have hNc : Tendsto (fun i ↦ ϕ i (c i)) l atTop :=
    tendsto_atTop_mono' l (hev.mono fun i hi ↦ hi.1) hϕx
  have hNtop : Tendsto N l atTop := tendsto_atTop_mono (fun i ↦ le_max_right _ _) hNc
  refine ⟨fun i ↦ c i, fun i ↦ (N i)⁻¹, fun i ↦ ρ i * N i, fun i ↦ (c i).property,
    fun i ↦ inv_pos.2 (hN i), tendsto_subtype_rng.1 hc, tendsto_inv_atTop_zero.comp hNtop,
    tendsto_atTop_mono (fun i ↦ mul_le_mul_of_nonneg_left (le_max_right _ _) (hρ i).le) hρN,
    hρ0.congr fun i ↦ by field_simp [(hN i).ne'], ?_⟩
  filter_upwards [hev, hNc.eventually_ge_atTop 1] with i hi hNi
  have hNeq : N i = ϕ i (c i) := max_eq_right hNi
  refine ⟨by rw [← hNeq, inv_mul_cancel₀ (hN i).ne'], fun y hy hyc ↦ ?_⟩
  -- The point `y` lies within `ρ i` of `c i`, where `ϕ i ≤ 2 N i`.
  have hdist : dist (c i) (⟨y, hy⟩ : S) ≤ ρ i := by
    rw [Subtype.dist_eq, dist_comm]
    have hρ' : (N i)⁻¹ * (ρ i * N i) = ρ i := by field_simp [(hN i).ne']
    rwa [hρ'] at hyc
  rw [inv_mul_le_iff₀ (hN i), hNeq, mul_comm]
  exact hi.2 _ hdist

end TauCeti
