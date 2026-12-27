/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.BowenProperty
public import TauCeti.Dynamics.Flow.LocalProduct

/-!
# Hölder potentials of hyperbolic flows have the Bowen property

Let `g` be a flow on a compact space with hyperbolic local product structure
(`TauCeti.HasFlowHyperbolicLocalProductStructure`). If two orbit segments, of `x` and `y`, stay
close to each other, some point `z` lies in the local strong stable set of `g v x`, for a small time
shift `v`, while its orbit stays in the local strong unstable sets of the orbit of `y` along the
whole segment. So the orbit of `z` follows that of `g v x` with an error that decays exponentially
in forward time, and that of `y` with an error that decays exponentially in backward time from the
end of the segment. Hence the orbit integrals of a Hölder potential along the two segments differ by
at most a constant independent of their length: every Hölder potential has the Bowen property
(`TauCeti.HasFlowBowenProperty`).

The time shift `v` is only known to be small, not to be bounded by a multiple of the distance of `x`
and `y`. It changes the orbit integral by at most `2 * |v|` times the supremum of the absolute value
of the potential.

## Main results

* `TauCeti.HasFlowHyperbolicLocalProductStructure.exists_forall_apply_mem_localStrongUnstableSet`:
  the point `z`, at every scale.
* `TauCeti.HasFlowHyperbolicLocalProductStructure.exists_exp_tracking`: the exponential estimates
  for `z`.
* `TauCeti.HasFlowHyperbolicLocalProductStructure.exists_dist_apply_le_exp_min`: up to a small time
  shift, close orbit segments are exponentially close away from both ends.
* `TauCeti.HasFlowHyperbolicLocalProductStructure.hasFlowBowenProperty`: Hölder potentials have the
  Bowen property.

## References

* R. Bowen and D. Ruelle, *The ergodic theory of Axiom A flows*, Invent. Math. 29 (1975),
  181–202, Appendix, Lemma A.2, for `C¹` potentials on hyperbolic sets.
* V. Climenhaga and D. J. Thompson, *Unique equilibrium states for flows and homeomorphisms with
  non-uniform structure*, Adv. Math. 303 (2016), arXiv:1505.03803, §2.4.
-/

public section

open Flow Set
open scoped NNReal

namespace TauCeti.HasFlowHyperbolicLocalProductStructure

variable {X : Type*} [PseudoMetricSpace X] [CompactSpace X] {g : Flow ℝ X}

/-- **One local product point for a whole orbit segment.** For every `δ > 0` there is `ε > 0` such
that, if the orbits of `x` and `y` stay `ε`-close on `[0, T]`, then for some time shift `v` with
`|v| ≤ δ` some point `z` of the local strong stable set of `g v x` has `g t z` in the local strong
unstable set of `g t y` for all `t ∈ [0, T]`. -/
theorem exists_forall_apply_mem_localStrongUnstableSet
    (h : HasFlowHyperbolicLocalProductStructure g) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > (0 : ℝ), ∀ ⦃T : ℝ⦄, 0 ≤ T → ∀ ⦃x y : X⦄,
      (∀ t ∈ Icc 0 T, dist (g t x) (g t y) ≤ ε) →
        ∃ v : ℝ, |v| ≤ δ ∧ ∃ z ∈ g.localStrongStableSet (g v x) δ,
          ∀ t ∈ Icc 0 T, g t z ∈ g.localStrongUnstableSet (g t y) δ := by
  obtain ⟨δ₀, hδ₀, hglue⟩ := h.gluing
  obtain ⟨τ, hτ, hdisp⟩ := g.exists_pos_forall_abs_le_dist_apply_le (η := δ / 3) (by positivity)
  -- at the scale `δ'` the time shift moves no point by more than `δ / 3`
  set δ' := min δ₀ (min τ (δ / 3))
  have hδ'τ : δ' ≤ τ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ'δ : δ' ≤ δ / 3 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨e, he, hprod⟩ := hglue δ' ⟨by positivity, min_le_left _ _⟩
  refine ⟨min (e / 2) (δ / 3), by positivity, fun T hT x y hxy ↦ ?_⟩
  have hxy₀ := hxy 0 ⟨le_rfl, hT⟩
  rw [g.map_zero_apply, g.map_zero_apply] at hxy₀
  obtain ⟨v, ⟨hv, z, hzs, hzu⟩, -⟩ :=
    hprod ((hxy₀.trans (min_le_left _ _)).trans_lt (half_lt_self he))
  have hv := abs_le.2 hv
  refine ⟨v, hv.trans (by linarith), z, localStrongStableSet_mono (by linarith) hzs,
    fun t ht ↦ ?_⟩
  rw [mem_localStrongStableSet_iff] at hzs
  rw [mem_localStrongUnstableSet_iff] at hzu
  -- backwards from `g t z`, the orbit is followed on `[0, t]` through that of `x`, then by `hzu`
  rw [← neg_neg t, apply_neg_mem_localStrongUnstableSet_iff]
  refine ⟨fun s hs ↦ ?_, hzu.2⟩
  rcases le_total 0 s with hs₀ | hs₀
  · exact (hzu.1 s hs₀).trans (by linarith)
  · have h₁ := (hxy (-s) ⟨by linarith, by linarith [ht.2]⟩).trans (min_le_right _ _)
    have h₂ := hdisp v (hv.trans hδ'τ) (g (-s) x)
    have h₃ := hzs.1 (-s) (by linarith)
    rw [g.apply_comm] at h₃
    rw [dist_comm] at h₁ h₂
    linarith [dist_triangle4 (g (-s) y) (g (-s) x) (g v (g (-s) x)) (g (-s) z)]

/-- **Exponential tracking.** For a flow on a compact space with hyperbolic local product structure
and every `L > 0` there are `ε > 0`, `B ≥ 0` and `κ > 0` such that, if the orbits of `x` and `y`
stay `ε`-close on `[0, T]`, then for some time shift `v` with `|v| ≤ L` the orbit of some point `z`
follows that of `g v x` within `B * exp (-(κ * t))` and that of `y` within
`B * exp (-(κ * (T - t)))` at all times `t ∈ [0, T]`. -/
theorem exists_exp_tracking (h : HasFlowHyperbolicLocalProductStructure g) {L : ℝ} (hL : 0 < L) :
    ∃ ε > (0 : ℝ), ∃ B ≥ (0 : ℝ), ∃ κ > (0 : ℝ), ∀ ⦃T : ℝ⦄, 0 ≤ T → ∀ ⦃x y : X⦄,
      (∀ t ∈ Icc 0 T, dist (g t x) (g t y) ≤ ε) →
        ∃ (v : ℝ) (z : X), |v| ≤ L ∧
          (∀ t ∈ Icc 0 T, dist (g t (g v x)) (g t z) ≤ B * Real.exp (-(κ * t))) ∧
            ∀ t ∈ Icc 0 T, dist (g t z) (g t y) ≤ B * Real.exp (-(κ * (T - t))) := by
  obtain ⟨δ, hδ, κ, hκ, c, hc, hs, hu⟩ := h.contraction
  obtain ⟨ε, hε, htrack⟩ :=
    h.exists_forall_apply_mem_localStrongUnstableSet (show 0 < min δ L by positivity)
  refine ⟨ε, hε, c * δ, by positivity, κ, hκ, fun T hT x y hxy ↦ ?_⟩
  obtain ⟨v, hv, z, hzs, hzu⟩ := htrack hT hxy
  replace hzs := localStrongStableSet_mono (min_le_left _ _) hzs
  have hzT := localStrongUnstableSet_mono (min_le_left δ L) (hzu T ⟨hT, le_rfl⟩)
  -- the contraction estimates start from a distance at most `δ`
  have hbound {a d : ℝ} (hd : d ≤ δ) :
      c * Real.exp (-(κ * a)) * d ≤ c * δ * Real.exp (-(κ * a)) := by
    rw [mul_right_comm]
    gcongr
  refine ⟨v, z, hv.trans (min_le_right _ _), fun t ht ↦ (hs hzs t ht.1).trans (hbound ?_),
    fun t ht ↦ ?_⟩
  · simpa using (mem_localStrongStableSet_iff.1 hzs).1 0 le_rfl
  · have hback := hu hzT (T - t) (sub_nonneg.2 ht.2)
    rw [← g.map_add, ← g.map_add, show -(T - t) + T = t by ring, dist_comm] at hback
    exact hback.trans (hbound (by simpa using (mem_localStrongUnstableSet_iff.1 hzT).1 0 le_rfl))

/-- For a flow on a compact space with hyperbolic local product structure, orbit segments that stay
close to each other are, up to a small time shift `v`, exponentially close away from both ends:
their distance at the time `t ∈ [0, T]` is at most `B * exp (-(κ * min t (T - t)))`. -/
theorem exists_dist_apply_le_exp_min (h : HasFlowHyperbolicLocalProductStructure g) {L : ℝ}
    (hL : 0 < L) :
    ∃ ε > (0 : ℝ), ∃ B ≥ (0 : ℝ), ∃ κ > (0 : ℝ), ∀ ⦃T : ℝ⦄, 0 ≤ T → ∀ ⦃x y : X⦄,
      (∀ t ∈ Icc 0 T, dist (g t x) (g t y) ≤ ε) →
        ∃ v : ℝ, |v| ≤ L ∧
          ∀ t ∈ Icc 0 T, dist (g t (g v x)) (g t y) ≤ B * Real.exp (-(κ * min t (T - t))) := by
  obtain ⟨ε, hε, B, hB, κ, hκ, htrack⟩ := h.exists_exp_tracking hL
  refine ⟨ε, hε, 2 * B, by positivity, κ, hκ, fun T hT x y hxy ↦ ?_⟩
  obtain ⟨v, z, hv, hx, hy⟩ := htrack hT hxy
  refine ⟨v, hv, fun t ht ↦ ?_⟩
  have hmin {s : ℝ} (hs : min t (T - t) ≤ s) :
      B * Real.exp (-(κ * s)) ≤ B * Real.exp (-(κ * min t (T - t))) := by gcongr
  linarith [dist_triangle (g t (g v x)) (g t z) (g t y), (hx t ht).trans (hmin (min_le_left _ _)),
    (hy t ht).trans (hmin (min_le_right _ _))]

/-- **Hölder potentials have the Bowen property.** For a flow on a compact space with hyperbolic
local product structure and a potential `F` that is Hölder with a positive exponent, the orbit
integrals of `F` along two orbit segments that stay close differ by a bounded amount, independent of
the length of the segments. -/
theorem hasFlowBowenProperty (h : HasFlowHyperbolicLocalProductStructure g) {F : X → ℝ}
    {C θ : ℝ≥0} (hF : HolderWith C θ F) (hθ : 0 < θ) : HasFlowBowenProperty g F := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn (hF.continuous hθ).continuousOn
  obtain ⟨ε, hε, B, -, κ, hκ, htrack⟩ := h.exists_exp_tracking one_pos
  exact hF.hasFlowBowenProperty_of_exp_tracking hθ (fun x ↦ hM x (mem_univ x)) hκ hε htrack

end TauCeti.HasFlowHyperbolicLocalProductStructure
