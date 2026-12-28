/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Real
public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Flow
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Dynamics.Flow.ConnectingOrbit
import TauCeti.Geometry.Manifold.Diffeomorph.Extend.Basic
import TauCeti.Geometry.Manifold.Diffeomorph.Perturbation
import TauCeti.Geometry.Manifold.Flow.Cutoff
import TauCeti.Geometry.Manifold.LocalDiffeomorph.RadialContraction
import TauCeti.Geometry.Manifold.Morse.Stable.MorseChart

/-!
# Gradient trajectories lie in embedded balls

Let `f` be a Morse function on a compact boundaryless manifold `M` of dimension `d`, with an adapted
pseudo-gradient `X`, and let `K` be the closure of a trajectory of `X`: the trajectory together with
the critical points `a` and `b` that it joins. This file shows that every open neighbourhood `U` of
`K` contains an embedded ball around `K`: there is an injective local diffeomorphism `κ : ℝᵈ → M`
into `U` such that `K` lies in the image of the open unit ball
(`TauCeti.IsAdaptedPseudoGradient.exists_isLocalDiffeomorph_closure_orbit_subset`).

The proof shrinks `K` into a small ball around its lower end `b`, by a diffeomorphism of `M` which
is the identity outside `U`, and pulls the small ball back. The diffeomorphism is the composition of
two.

* In a Morse chart at the upper end `a` in which `X` is linear, `K` is a straight ray from `a`. A
  small cut-off translation in the direction of the ray moves `a` along the ray, and so moves `K`
  into itself and off the point `a`
  (`TauCeti.IsAdaptedPseudoGradient.exists_diffeomorph_mapsTo_insert_orbit`).
* What is left of `K` is a compact subset of the trajectory and its lower end `b`, which the flow of
  `X` contracts to `b`. This flow is cut off outside `U`
  (`TauCeti.exists_diffeomorph_eqOn_globalFlow`).

## Main results

* `TauCeti.IsAdaptedPseudoGradient.mem_closure_orbit_iff`: the critical points in the closure of a
  trajectory are its two limits.
* `TauCeti.IsAdaptedPseudoGradient.exists_isLocalDiffeomorph_closure_orbit_subset`: the closure of a
  trajectory has arbitrarily small neighbourhoods which are embedded balls.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, arXiv:math/0101206, Section 2.6, where neighbourhoods of the trajectories
  through the points of a generator are used to modify the gradient of a Morse function.
-/

public section

open Filter Function Metric Module Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### Sliding a ray along itself -/

/-- In every neighbourhood of `0` some compactly supported diffeomorphism slides the ray from `0`
through `v` along itself, and moves its end `0` into the ray: it carries `t • v`, for `0 ≤ t < 1`,
to `t' • v` with `0 < t' < 1`. -/
private theorem exists_diffeomorph_smul_eq_smul {v : E} (hv : v ≠ 0) {U : Set E} (hU : U ∈ 𝓝 0) :
    ∃ (ψ : E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E) (C : Set E), IsCompact C ∧ C ⊆ U ∧ (∀ z ∉ C, ψ z = z) ∧
      ∀ t ∈ Ico (0 : ℝ) 1, ∃ t' ∈ Ioo (0 : ℝ) 1, ψ (t • v) = t' • v := by
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1
    (inter_mem hU (ball_mem_nhds (0 : E) (norm_pos_iff.2 hv)))
  let ρ : ContDiffBump (0 : E) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hCr : closedBall (0 : E) (r / 2) ⊆ ball 0 r := closedBall_subset_ball (by linarith)
  have hρ₀ (z : E) (hz : z ∉ closedBall (0 : E) (r / 2)) : ρ z = 0 :=
    ρ.zero_of_le_dist (not_le.1 hz).le
  -- For small `ε > 0` the map `z ↦ z + ε ρ(z) • v` is a diffeomorphism.
  have hg : ContDiff ℝ ∞ fun z ↦ ρ z • v := ρ.contDiff.smul contDiff_const
  obtain ⟨C, hC⟩ := hg.lipschitzWith_of_hasCompactSupport ρ.hasCompactSupport.smul_right (by simp)
  obtain ⟨ε, hε, hεC⟩ : ∃ ε : ℝ, 0 < ε ∧ ‖ε‖₊ * C < 1 := by
    refine ⟨((C + 1)⁻¹ : NNReal), by positivity, ?_⟩
    rw [NNReal.nnNorm_eq, inv_mul_lt_iff₀ (by positivity), mul_one]
    exact lt_add_one C
  let ψ := ((lipschitzWith_smul ε).comp hC).idAddDiffeomorph hεC (hg.const_smul ε) (by simp)
  have hψ (z : E) : ψ z = z + ε • ρ z • v :=
    congrFun (LipschitzWith.coe_idAddDiffeomorph _ _ _ _) z
  have hψ₀ (z : E) (hz : z ∉ closedBall (0 : E) (r / 2)) : ψ z = z := by
    rw [hψ, hρ₀ z hz, zero_smul, smul_zero, add_zero]
  refine ⟨ψ, _, isCompact_closedBall _ _, hCr.trans (hrU.trans inter_subset_left), hψ₀,
    fun t ht ↦ ?_⟩
  have hψt : ψ (t • v) = (t + ε * ρ (t • v)) • v := by rw [hψ, smul_smul, ← add_smul]
  have hpos : 0 < t + ε * ρ (t • v) := by
    rcases ht.1.eq_or_lt with rfl | ht₀
    · rw [zero_smul, ρ.one_of_mem_closedBall (mem_closedBall_self ρ.rIn_pos.le)]
      linarith
    · exact add_pos_of_pos_of_nonneg ht₀ (mul_nonneg hε.le ρ.nonneg)
  refine ⟨_, ⟨hpos, ?_⟩, hψt⟩
  by_cases hmem : ψ (t • v) ∈ closedBall (0 : E) (r / 2)
  · -- The image lies in a ball which does not contain `v`.
    have := (hrU (hCr hmem)).2
    rw [hψt, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hpos.le] at this
    exact (mul_lt_iff_lt_one_left (norm_pos_iff.2 hv)).1 this
  · -- The image is not in the support, so the point was not moved.
    have : ψ (t • v) = t • v := ψ.injective (hψ₀ _ hmem)
    rw [hψt] at this
    rw [smul_left_injective ℝ hv this]
    exact ht.2

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {a b y : M} {U : Set M}

namespace IsAdaptedPseudoGradient

variable (hX : IsAdaptedPseudoGradient f X)

/-! ### Trajectories near their upper end -/

/-- **A trajectory leaves its upper end along a straight ray.** In some Morse chart at `a`, the
trajectory of a point `y ≠ a` of `W^u(a)` up to some time is the segment from `0`, excluded, to the
coordinates `v` of its last point: the point at time `s` before that time has coordinates
`e^{-s} v`. -/
private theorem exists_toChart_flow_eq_exp_smul (hf : IsMorse 𝓘(ℝ, E) f)
    (hy : y ∈ hX.flow.unstableSet a) :
    ∃ (φ : MorseChart E f a) (T : ℝ), ∀ s, 0 ≤ s → hX.flow (T - s) y ∈ φ.toChart.source ∧
      φ.toChart (hX.flow (T - s) y) = Real.exp (-s) • φ.toChart (hX.flow T y) := by
  obtain ⟨φ, hφ⟩ := hX.exists_morseChart a (hX.mfderiv_eq_zero_of_mem_unstableSet hy)
  obtain ⟨ρ, hρ, hρT⟩ := φ.exists_pos_forall_norm_lt_mem_target
  -- Up to some time `T` the trajectory is above the level below which it might leave the chart.
  obtain ⟨T, hT⟩ := ((hX.mdifferentiable.continuous.continuousAt.tendsto.comp
    (Flow.mem_unstableSet.1 hy)).eventually_const_lt
      (show f a - ρ ^ 2 / 8 < f a by linarith [pow_pos hρ 2])).exists
  obtain ⟨hs, hn, h₀⟩ := hX.coord_eq_zero_of_mem_unstableSet_of_lt hf φ hφ hρ hρT
    ((Flow.apply_mem_unstableSet_iff _ T).2 hy) hT
  refine ⟨φ, T, fun s hs₀ ↦ ?_⟩
  set z := φ.coord (φ.toChart (hX.flow T y))
  have hn' : ‖Real.exp (-s) • z‖ < ρ := by
    rw [norm_smul_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.2 (neg_nonpos.2 hs₀))).trans_lt hn
  have ht := hρT _ hn'
  have hflow : hX.flow (T - s) y = φ.toChart.symm (φ.coord.symm (Real.exp (-s) • z)) := by
    rw [show T - s = -s + T by ring, Flow.map_add]
    refine hX.flow_eq_of_linearFlow_eq φ hφ hρT hs hn (φ.toChart.map_target ht) ?_ ?_ <;>
      rw [φ.toChart.right_inv ht, LinearEquiv.apply_symm_apply]
    · exact hn'
    · funext i
      rcases φ.weight_eq_neg_one_or_eq_one i with hi | hi
      · rw [φ.linearFlow_of_weight_eq_neg_one hi, Pi.smul_apply, smul_eq_mul]
      · have hzi : z i = 0 := h₀ i (by rw [hi]; norm_num)
        rw [φ.linearFlow_of_weight_eq_one hi, Pi.smul_apply, hzi, smul_zero]
        exact mul_eq_zero_of_right _ hzi
  refine ⟨hflow ▸ φ.toChart.map_target ht, ?_⟩
  rw [hflow, φ.toChart.right_inv ht, map_smul, LinearEquiv.symm_apply_apply]

/-- In some Morse chart at `a`, the part of the trajectory of `y ≠ a` above the level of one of its
points `w` is the open segment from `0` to the coordinates of `w`. -/
private theorem exists_morseChart_orbit_eq_segment (hf : IsMorse 𝓘(ℝ, E) f)
    (hy : y ∈ hX.flow.unstableSet a) (hya : y ≠ a) :
    ∃ (φ : MorseChart E f a) (w : M), φ.toChart w ≠ 0 ∧ f w < f a ∧
      (∀ z ∈ insert a (hX.flow.orbit y), f w < f z →
        z ∈ φ.toChart.source ∧ ∃ t ∈ Ico (0 : ℝ) 1, φ.toChart z = t • φ.toChart w) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, φ.toChart.symm (t • φ.toChart w) ∈ hX.flow.orbit y := by
  have ha := hX.mfderiv_eq_zero_of_mem_unstableSet hy
  obtain ⟨φ, T, hφ⟩ := hX.exists_toChart_flow_eq_exp_smul hf hy
  have hws : hX.flow T y ∈ φ.toChart.source := by simpa using (hφ 0 le_rfl).1
  have hwa : hX.flow T y ≠ a := fun h ↦ hya <| by
    rw [← hX.flow_apply_of_mfderiv_eq_zero ha (-T), ← h, ← Flow.map_add, neg_add_cancel,
      Flow.map_zero_apply]
  refine ⟨φ, hX.flow T y, fun h ↦
    hwa (φ.toChart.injOn hws φ.mem_source (h.trans φ.apply_self.symm)),
    hX.isBottAdaptedPseudoGradient.apply_lt_of_mem_unstableSet_of_ne
      (hX.isBottAdaptedPseudoGradient_flow.symm ▸ (Flow.apply_mem_unstableSet_iff _ T).2 hy) hwa,
    fun z hz hfz ↦ ?_, fun t ht ↦ ?_⟩
  · rcases hz with rfl | ⟨s, rfl⟩
    · exact ⟨φ.mem_source, 0, ⟨le_rfl, zero_lt_one⟩, by rw [zero_smul, φ.apply_self]⟩
    · have hs : 0 < T - s := by
        by_contra! h
        exact hfz.not_ge (hX.antitone_flow y (by linarith))
      obtain ⟨h₁, h₂⟩ := hφ _ hs.le
      rw [sub_sub_cancel] at h₁ h₂
      exact ⟨h₁, _, ⟨(Real.exp_pos _).le, Real.exp_lt_one_iff.2 (by linarith)⟩, h₂⟩
  · obtain ⟨h₁, h₂⟩ := hφ (-Real.log t) (neg_nonneg.2 (Real.log_nonpos ht.1.le ht.2.le))
    rw [neg_neg, Real.exp_log ht.1] at h₂
    rw [← h₂, φ.toChart.left_inv h₁]
    exact Flow.mem_orbit _ _ _

/-- **Sliding a trajectory off its upper end.** Let `y ≠ a` be a point of the unstable set of `a`.
In every neighbourhood of `a` some diffeomorphism carries the trajectory of `y` together with `a`
into the trajectory. -/
theorem exists_diffeomorph_mapsTo_insert_orbit (hf : IsMorse 𝓘(ℝ, E) f)
    (hy : y ∈ hX.flow.unstableSet a) (hya : y ≠ a) (hU : U ∈ 𝓝 a) :
    ∃ Φ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M, (∀ z ∉ U, Φ z = z) ∧
      MapsTo Φ (insert a (hX.flow.orbit y)) (hX.flow.orbit y) := by
  obtain ⟨φ, w, hv, hfw, hray, hray'⟩ := hX.exists_morseChart_orbit_eq_segment hf hy hya
  -- Slide the segment along itself, inside `U` and above the level of `w`.
  have hN : φ.toChart.target ∩ φ.toChart.symm ⁻¹' (U ∩ {z | f w < f z}) ∈ 𝓝 (0 : E) := by
    rw [← φ.apply_self]
    refine inter_mem (φ.toChart.open_target.mem_nhds (φ.toChart.map_source φ.mem_source))
      ((φ.toChart.continuousAt_symm (φ.toChart.map_source φ.mem_source)).preimage_mem_nhds ?_)
    rw [φ.toChart.left_inv φ.mem_source]
    exact inter_mem hU
      ((isOpen_lt continuous_const hX.mdifferentiable.continuous).mem_nhds hfw)
  obtain ⟨ψ, C, hC, hCN, hψC, hψ⟩ := exists_diffeomorph_smul_eq_smul hv hN
  let κ := φ.toChart.toPartialDiffeomorphOfMemMaximalAtlas φ.mem_maximalAtlas
  obtain ⟨Φ, hΦs, hΦC⟩ := κ.exists_diffeomorph_eq_symm_apply_apply ψ hC
    (fun z hz ↦ by simpa [κ] using (hCN hz).1) hψC
  have hCU : ∀ z ∈ κ.symm '' C, z ∈ U ∧ f w < f z := by
    rintro _ ⟨z, hz, rfl⟩
    simpa [κ] using (hCN hz).2
  refine ⟨Φ, fun z hz ↦ hΦC z fun h ↦ hz (hCU z h).1, fun z hz ↦ ?_⟩
  by_cases hfz : f w < f z
  · obtain ⟨hzs, t, ht, hzt⟩ := hray z hz hfz
    obtain ⟨t', ht', h⟩ := hψ t ht
    have hΦz : Φ z = φ.toChart.symm (ψ (φ.toChart z)) := by
      simpa [κ] using hΦs z (by simpa [κ] using hzs)
    rw [hΦz, hzt, h]
    exact hray' t' ht'
  · rw [hΦC z fun h ↦ hfz (hCU z h).2]
    exact hz.resolve_left fun h ↦ hfz (h ▸ hfw)

/-! ### The ball around a trajectory -/

/-- A critical point lies in the closure of a trajectory exactly when it is one of the two limits of
the trajectory. -/
theorem mem_closure_orbit_iff {p : M} (hp : p ∈ criticalPoints 𝓘(ℝ, E) f) :
    p ∈ closure (hX.flow.orbit y) ↔ y ∈ hX.flow.unstableSet p ∨ y ∈ hX.flow.stableSet p := by
  obtain ⟨a, -, ha⟩ := hX.exists_mem_unstableSet y
  obtain ⟨b, -, hb⟩ := hX.exists_mem_stableSet y
  rw [Flow.closure_orbit ha hb]
  constructor
  · rintro (rfl | rfl | h)
    · exact .inl ha
    · exact .inr hb
    · -- The trajectory passes through a critical point, so it is constant.
      obtain ⟨t, rfl⟩ := (hX.flow.mem_orbit_iff).1 h
      exact .inl ((Flow.apply_mem_unstableSet_iff _ t).1 (hX.mem_unstableSet_self hp))
  · rintro (h | h)
    · exact .inl (tendsto_nhds_unique (Flow.mem_unstableSet.1 h) (Flow.mem_unstableSet.1 ha))
    · exact .inr (.inl (Flow.eq_of_mem_stableSet_of_mem_stableSet h hb))

/-- A closed set in the union of the trajectory of `y` with its lower limit `b`, which does not
contain the upper limit `a`, is carried into a given neighbourhood of `b` by some time map of the
flow. -/
private theorem exists_mapsTo_flow (ha : y ∈ hX.flow.unstableSet a) (hb : y ∈ hX.flow.stableSet b)
    {C O : Set M} (hC : IsClosed C) (hCy : C ⊆ insert b (hX.flow.orbit y)) (haC : a ∉ C)
    (hO : O ∈ 𝓝 b) : ∃ t, MapsTo (hX.flow t) C O := by
  obtain ⟨S, hS⟩ := eventually_atBot.1
    ((Flow.mem_unstableSet.1 ha).eventually (hC.isOpen_compl.mem_nhds haC))
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((Flow.mem_stableSet.1 hb).eventually hO)
  refine ⟨T - S, fun z hz ↦ ?_⟩
  rcases hCy hz with rfl | ⟨s, rfl⟩
  · rw [Flow.fixed_of_mem_stableSet hb]
    exact mem_of_mem_nhds hO
  · have hSs : S < s := by
      by_contra! h
      exact hS s h hz
    have := hT (T - S + s) (by linarith)
    rwa [Flow.map_add] at this

/-- The closure of a nonconstant trajectory is carried by some diffeomorphism, equal to the identity
outside a given neighbourhood, into the trajectory and its lower limit. -/
private theorem exists_diffeomorph_mapsTo_insert (hf : IsMorse 𝓘(ℝ, E) f)
    (ha : y ∈ hX.flow.unstableSet a) (hb : y ∈ hX.flow.stableSet b) (hya : y ≠ a)
    (hU : U ∈ 𝓝 a) :
    ∃ Φ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M, (∀ z ∉ U, Φ z = z) ∧
      MapsTo Φ (closure (hX.flow.orbit y)) (insert b (hX.flow.orbit y)) := by
  have hab : a ≠ b := fun h ↦ hya (hX.eq_of_mem_unstableSet_inter_stableSet ⟨ha, h ▸ hb⟩)
  obtain ⟨Φ, hΦU, hΦ⟩ := hX.exists_diffeomorph_mapsTo_insert_orbit hf ha hya
    (inter_mem hU (isOpen_compl_singleton.mem_nhds hab))
  refine ⟨Φ, fun z hz ↦ hΦU z fun h ↦ hz h.1, ?_⟩
  rw [Flow.closure_orbit ha hb]
  rintro z (rfl | rfl | hz)
  · exact .inr (hΦ (mem_insert _ _))
  · exact .inl (hΦU z fun h ↦ h.2 rfl)
  · exact .inr (hΦ (mem_insert_of_mem _ hz))

/-- **A trajectory is contracted to its lower end.** Every open neighbourhood `U` of the closure of
the trajectory of a point `y` of `W^s(b)` admits a diffeomorphism, equal to the identity outside
`U`, which carries this closure into a given neighbourhood of `b`. -/
theorem exists_diffeomorph_mapsTo_closure_orbit (hf : IsMorse 𝓘(ℝ, E) f)
    (hb : y ∈ hX.flow.stableSet b) (hU : IsOpen U) (hyU : closure (hX.flow.orbit y) ⊆ U)
    {O : Set M} (hO : O ∈ 𝓝 b) :
    ∃ Φ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M, (∀ z ∉ U, Φ z = z) ∧
      MapsTo Φ (closure (hX.flow.orbit y)) O := by
  obtain ⟨a, hac, ha⟩ := hX.exists_mem_unstableSet y
  have hK := Flow.closure_orbit ha hb
  by_cases hya : y = a
  · -- The trajectory is constant.
    subst hya
    obtain rfl := hX.eq_of_mem_stableSet_of_mfderiv_eq_zero hac hb
    have hy : hX.flow.orbit y = {y} := by
      simp [Flow.orbit_eq_range, hX.flow_apply_of_mfderiv_eq_zero hac]
    refine ⟨.refl _ _ _, fun _ _ ↦ rfl, ?_⟩
    rw [hy, closure_singleton]
    exact mapsTo_singleton.2 (mem_of_mem_nhds hO)
  -- First slide the trajectory off its upper end. The image is compact and avoids `a`.
  obtain ⟨Φ, hΦU, hΦ⟩ := hX.exists_diffeomorph_mapsTo_insert hf ha hb hya
    (hU.mem_nhds (hyU (hK ▸ mem_insert _ _)))
  have haΦ : a ∉ Φ '' closure (hX.flow.orbit y) := by
    rintro ⟨z, hz, rfl⟩
    rcases hΦ hz with h | h
    · exact hya (hX.eq_of_mem_unstableSet_inter_stableSet ⟨ha, h ▸ hb⟩)
    · obtain ⟨t, ht⟩ := (hX.flow.mem_orbit_iff).1 h
      rw [← ht] at hac
      exact hya (hX.eq_of_mem_unstableSet_of_mfderiv_eq_zero
        (by_contra fun h ↦ hX.mfderiv_flow_ne_zero h t hac) ha)
  -- So the flow carries it into `O` after a finite time.
  obtain ⟨t, ht⟩ := hX.exists_mapsTo_flow ha hb
    (isClosed_closure.isCompact.image Φ.continuous).isClosed (image_subset_iff.2 hΦ) haΦ hO
  have hflow : globalFlow X (hX.contMDiff.of_le (by simp)) hX.isCompleteVectorField = hX.flow := by
    ext t z
    rw [globalFlow_apply, hX.flow_apply]
  obtain ⟨Ψ, hΨU, hΨ⟩ := exists_diffeomorph_eqOn_globalFlow (n := ⊤) le_top hX.contMDiff
    hX.isCompleteVectorField isClosed_closure.isCompact
    (fun t ↦ by
      rw [hflow]
      exact (hX.flow.isInvariant_orbit y t).closure (hX.flow.continuous_toFun t)) hU hyU t
  rw [hflow] at hΨ
  refine ⟨Φ.trans Ψ, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [Diffeomorph.coe_trans, comp_apply, hΦU z hz, hΨU z hz]
  · rw [Diffeomorph.coe_trans, comp_apply, hΨ (hK ▸ mem_insert_of_mem _ (hΦ hz))]
    exact ht (mem_image_of_mem _ hz)

/-- **Gradient trajectories lie in embedded balls.** Let `f` be a Morse function on a compact
boundaryless manifold of dimension `d`, with an adapted pseudo-gradient `X`. Every open
neighbourhood `U` of the closure of a trajectory of `X` contains the image of an injective local
diffeomorphism `κ : ℝᵈ → M` for which the closure of the trajectory lies in the image of the open
unit ball. -/
theorem exists_isLocalDiffeomorph_closure_orbit_subset (hf : IsMorse 𝓘(ℝ, E) f) {d : ℕ}
    (hd : finrank ℝ E = d) (hU : IsOpen U) (hyU : closure (hX.flow.orbit y) ⊆ U) :
    ∃ κ : EuclideanSpace ℝ (Fin d) → M, IsLocalDiffeomorph (𝓡 d) 𝓘(ℝ, E) ∞ κ ∧ Injective κ ∧
      closure (hX.flow.orbit y) ⊆ κ '' ball 0 1 ∧ range κ ⊆ U := by
  obtain ⟨b, -, hb⟩ := hX.exists_mem_stableSet y
  have hbU : b ∈ U := hyU (mem_closure_of_tendsto (Flow.mem_stableSet.1 hb)
    (.of_forall fun t ↦ Flow.mem_orbit _ _ t))
  -- A small embedded ball around the lower end of the trajectory.
  obtain ⟨W, hbW, Θ, hWU, hΘ⟩ := exists_diffeomorph_modelSpace (I := 𝓘(ℝ, E)) (n := ∞) le_rfl b
    (hU.mem_nhds hbU)
  let L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] E := .ofFinrankEq (by simp [hd])
  let e : EuclideanSpace ℝ (Fin d) → M := Subtype.val ∘ Θ.symm ∘ L
  have he : IsLocalDiffeomorph (𝓡 d) 𝓘(ℝ, E) ∞ e :=
    fun p ↦ ((L.toDiffeomorph.isLocalDiffeomorph p).comp _ _
      (Θ.symm.isLocalDiffeomorph _)).comp _ _ (isLocalDiffeomorph_subtype_val _)
  have hei : Injective e := Subtype.val_injective.comp (Θ.symm.injective.comp L.injective)
  have he₀ : e 0 = b := by
    simp only [e, comp_apply, map_zero]
    rw [← hΘ, Θ.symm_apply_apply]
  obtain ⟨Φ, hΦU, hΦ⟩ := hX.exists_diffeomorph_mapsTo_closure_orbit hf hb hU hyU
    ((he.isOpenMap _ isOpen_ball).mem_nhds ⟨0, mem_ball_self one_pos, he₀⟩)
  refine ⟨Φ.symm ∘ e, fun p ↦ (he p).comp _ _ (Φ.symm.isLocalDiffeomorph _),
    Φ.symm.injective.comp hei, fun z hz ↦ ?_, ?_⟩
  · obtain ⟨p, hp, hpz⟩ := hΦ hz
    exact ⟨p, hp, by rw [comp_apply, hpz, Φ.symm_apply_apply]⟩
  · rintro _ ⟨p, rfl⟩
    -- `Φ` fixes the points outside `U`, so its inverse preserves `U`.
    by_contra h
    have := hΦU _ h
    rw [comp_apply, Φ.apply_symm_apply] at this
    rw [comp_apply, ← this] at h
    exact h (hWU (Θ.symm (L p)).property)

end IsAdaptedPseudoGradient

end TauCeti
