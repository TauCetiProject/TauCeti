/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Flow
import TauCeti.Data.Set.Function
import TauCeti.Dynamics.Flow.ConnectingOrbit
import TauCeti.Geometry.Manifold.Diffeomorph.EndpointPush
import TauCeti.Geometry.Manifold.Flow.OrbitBall
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Diffeomorph
import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Local.Basic

/-!
# Embedded balls around gradient trajectories

Let `X` be a pseudo-gradient adapted to a function `f` on a closed manifold `M`, and let `y` lie on
a trajectory of `X` from the critical point `p` to the critical point `q`. The closed trajectory,
consisting of the orbit of `y` and of its limits `p` and `q`, lies in an embedded open ball, which
can be chosen inside any given open set containing the closed trajectory
(`TauCeti.IsAdaptedPseudoGradient.exists_isLocalDiffeomorph_insert_insert_orbit_subset_image_ball`).

In a Morse chart at `q` the end of the trajectory is a straight segment, because points of the
stable set of `q` move by the contraction `z ↦ e^{-t} z`. A diffeomorphism supported near `q` pushes
the trajectory back along this segment, off the point `q`
(`PartialDiffeomorph.exists_diffeomorph_mapsTo_diff_singleton`). What is left lies in the union of
`p` and the orbit up to some finite time, which the backward flow contracts to `p`
(`TauCeti.exists_isLocalDiffeomorph_insert_image_Iic_subset_image_ball`).

Such balls are the regions in which a pair of critical points of opposite parity is cancelled when a
gradient is changed to a nowhere vanishing vector field.

## References

* P. Ozsváth, Z. Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
  arXiv:math/0101206, Section 2.6.
* J. W. Milnor, *Lectures on the h-cobordism theorem*, Princeton University Press, 1965, Section 5
  (neighbourhoods of a trajectory joining two critical points).
-/

public section

open Filter Function Metric Module Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

variable (hX : IsAdaptedPseudoGradient f X) {p q y : M}

/-- **Contracting coordinates at a critical point.** Around a critical point `q` there are
coordinates centred at `q` in which the points of the stable set of `q` with small coordinates move
by the contraction `z ↦ e^{-t} z`: the linear coordinates of a Morse chart. -/
private theorem exists_partialDiffeomorph_flow_eq_exp_smul (hq : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f q = 0) :
    ∃ κ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, Fin (finrank ℝ E) → ℝ) M (Fin (finrank ℝ E) → ℝ) ∞,
      q ∈ κ.source ∧ κ q = 0 ∧ ∃ ρ > 0, ∀ x ∈ hX.flow.stableSet q, x ∈ κ.source → ‖κ x‖ < ρ →
        ∀ t, 0 ≤ t → hX.flow t x ∈ κ.source ∧ κ (hX.flow t x) = Real.exp (-t) • κ x := by
  obtain ⟨φ, hφ⟩ := hX.exists_morseChart q hq
  obtain ⟨ρ, hρ, hflow⟩ := hX.exists_forall_coord_flow_eq_exp_smul φ hφ
  let κ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, Fin (finrank ℝ E) → ℝ) M (Fin (finrank ℝ E) → ℝ) ∞ :=
    (φ.toChart.toPartialDiffeomorphOfMemMaximalAtlas φ.mem_maximalAtlas).trans
      φ.coordL.toPartialDiffeomorph
  have hκs : κ.source = φ.toChart.source := by simp [κ]
  have hκ (x : M) : κ x = φ.coord (φ.toChart x) := by simp [κ]
  refine ⟨κ, hκs ▸ φ.mem_source, by rw [hκ, φ.apply_self, map_zero], ρ, hρ,
    fun x hx hxs hxρ t ht ↦ ?_⟩
  rw [hκs, hκ, hκ]
  exact hflow x hx (hκs ▸ hxs) (hκ x ▸ hxρ) t ht

/-- **The end of a trajectory is a segment.** Near its limit `q`, a trajectory from `p ≠ q` to `q`
is, in linear coordinates of a Morse chart centred at `q`, a segment ending at `0`. -/
private theorem exists_partialDiffeomorph_orbit_segment (hpq : p ≠ q)
    (hp : y ∈ hX.flow.unstableSet p) (hq : y ∈ hX.flow.stableSet q) :
    ∃ κ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, Fin (finrank ℝ E) → ℝ) M (Fin (finrank ℝ E) → ℝ) ∞,
      q ∈ κ.source ∧ κ q = 0 ∧ ∃ z ≠ 0, ∃ R > 0,
        (∀ x ∈ insert p (insert q (hX.flow.orbit y)), x ∈ κ.source → ‖κ x‖ ≤ R →
          ∃ c : ℝ, 0 ≤ c ∧ κ x = c • z) ∧
        ∀ c ∈ Ioc (0 : ℝ) 1, c • z ∈ κ.target ∧ κ.symm (c • z) ∈ hX.flow.orbit y := by
  obtain ⟨κ, hqs, hκq, ρ, hρ, hflow⟩ :=
    hX.exists_partialDiffeomorph_flow_eq_exp_smul (hX.mfderiv_eq_zero_of_mem_stableSet hq)
  -- A point `y'` of the trajectory in the chart.
  have hκc : ContinuousAt κ q :=
    κ.contMDiffOn_toFun.continuousOn.continuousAt (κ.open_source.mem_nhds hqs)
  have hnear : ∀ᶠ x in 𝓝 q, x ∈ κ.source ∧ ‖κ x‖ < ρ :=
    (κ.open_source.eventually_mem hqs).and
      (hκc.norm.eventually_lt_const (by simpa [hκq] using hρ))
  obtain ⟨T, hTs, hTρ⟩ := ((Flow.mem_stableSet.1 hq).eventually hnear).exists
  set y' := hX.flow T y
  have hy' : y' ∈ hX.flow.stableSet q := (Flow.apply_mem_stableSet_iff _ T).2 hq
  have hz : κ y' ≠ 0 := fun h ↦ hpq <| by
    have hy'q : y' = q := κ.injOn hTs hqs (h.trans hκq.symm)
    have h₁ : q ∈ hX.flow.unstableSet p := hy'q ▸ (Flow.apply_mem_unstableSet_iff _ T).2 hp
    have h₂ : q ∈ hX.flow.unstableSet q :=
      Flow.self_mem_unstableSet_iff.2 (Flow.fixed_of_mem_stableSet hq)
    exact tendsto_nhds_unique (Flow.mem_unstableSet.1 h₁) (Flow.mem_unstableSet.1 h₂)
  -- A radius below `ρ` which separates `p` from `q`.
  obtain ⟨R, hR, hRρ, hRp⟩ : ∃ R > 0, R < ρ ∧ (p ∈ κ.source → R < ‖κ p‖) := by
    by_cases hps : p ∈ κ.source
    · have : 0 < ‖κ p‖ := norm_pos_iff.2 fun h ↦ hpq (κ.injOn hps hqs (h.trans hκq.symm))
      obtain ⟨R, hR, hR'⟩ := exists_between (lt_min hρ this)
      exact ⟨R, hR, hR'.trans_le (min_le_left _ _), fun _ ↦ hR'.trans_le (min_le_right _ _)⟩
    · exact ⟨ρ / 2, half_pos hρ, half_lt_self hρ, fun h ↦ absurd h hps⟩
  refine ⟨κ, hqs, hκq, κ y', hz, R, hR, fun x hx hxs hxR ↦ ?_, fun c hc ↦ ?_⟩
  · rcases hx with rfl | rfl | ⟨t, rfl⟩
    · exact absurd hxR (hRp hxs).not_ge
    · exact ⟨0, le_rfl, by rw [hκq, zero_smul]⟩
    · refine ⟨Real.exp (T - t), (Real.exp_pos _).le, ?_⟩
      change κ (hX.flow t y) = _
      rcases le_total T t with h | h
      · have := (hflow y' hy' hTs hTρ (t - T) (sub_nonneg.2 h)).2
        rwa [← Flow.map_add, sub_add_cancel, neg_sub] at this
      · have := (hflow (hX.flow t y) ((Flow.apply_mem_stableSet_iff _ t).2 hq) hxs
          (hxR.trans_lt hRρ) (T - t) (sub_nonneg.2 h)).2
        rw [← Flow.map_add, sub_add_cancel] at this
        rw [this, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  · obtain ⟨hs, hc'⟩ := hflow y' hy' hTs hTρ (-Real.log c)
      (neg_nonneg.2 (Real.log_nonpos hc.1.le hc.2))
    rw [neg_neg, Real.exp_log hc.1] at hc'
    rw [← hc']
    refine ⟨κ.map_source hs, ?_⟩
    have : κ.symm (κ (hX.flow (-Real.log c) y')) = hX.flow (-Real.log c) y' :=
      κ.toPartialEquiv.left_inv hs
    rw [this, ← Flow.map_add]
    exact hX.flow.mem_orbit y _

/-- **A closed gradient trajectory lies in an embedded ball.** Let `y` lie on a trajectory from `p`
to `q` of an adapted pseudo-gradient on a closed manifold. Every open set `U` containing the closed
trajectory, the orbit of `y` together with `p` and `q`, contains the image of an injective smooth
local diffeomorphism from any given normed space of the dimension of the manifold, whose unit ball
covers the closed trajectory. -/
theorem exists_isLocalDiffeomorph_insert_insert_orbit_subset_image_ball
    (hF : finrank ℝ F = finrank ℝ E) (hp : y ∈ hX.flow.unstableSet p)
    (hq : y ∈ hX.flow.stableSet q) {U : Set M} (hU : IsOpen U)
    (hyU : insert p (insert q (hX.flow.orbit y)) ⊆ U) :
    ∃ κ : F → M, IsLocalDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ κ ∧ Injective κ ∧ range κ ⊆ U ∧
      insert p (insert q (hX.flow.orbit y)) ⊆ κ '' ball 0 1 := by
  have hpU : p ∈ U := hyU (mem_insert _ _)
  rcases eq_or_ne p q with rfl | hpq
  · -- A trajectory from `p` to `p` is constant.
    obtain ⟨κ, hκ, hκi, hκU, hκ₀⟩ := exists_isLocalDiffeomorph_injective_apply_zero_eq
      (I := 𝓘(ℝ, E)) hF p (hU.mem_nhds hpU)
    refine ⟨κ, hκ, hκi, hκU, ?_⟩
    have hyp := hX.eq_of_mem_unstableSet_inter_stableSet ⟨hp, hq⟩
    rintro x (rfl | rfl | ⟨t, rfl⟩)
    · exact ⟨0, mem_ball_self one_pos, hκ₀⟩
    · exact ⟨0, mem_ball_self one_pos, hκ₀⟩
    · refine ⟨0, mem_ball_self one_pos, hκ₀.trans ?_⟩
      rw [hyp]
      exact (Flow.fixed_of_mem_stableSet hq t).symm
  set K := insert p (insert q (hX.flow.orbit y))
  have hK : IsCompact K := (Flow.isClosed_insert_insert_orbit hp hq).isCompact
  have hqK : q ∈ K := mem_insert_of_mem _ (mem_insert _ _)
  obtain ⟨χ, hqs, hχq, z, hz, R, hR, hseg, hseg'⟩ :=
    hX.exists_partialDiffeomorph_orbit_segment hpq hp hq
  -- Push the closed trajectory off its end `q`.
  obtain ⟨Φ, hΦU, hΦK⟩ := χ.exists_diffeomorph_mapsTo_diff_singleton (n := ⊤) (K := K) hqs hχq
    (hU.mem_nhds (hyU hqK)) hz hR hseg fun c hc ↦ ⟨(hseg' c hc).1,
      mem_insert_of_mem _ (mem_insert_of_mem _ (hseg' c hc).2)⟩
  -- The pushed trajectory stays away from `q`, so it lies in the orbit up to a finite time.
  have hcl : IsClosed (Φ '' K) := (hK.image Φ.continuous).isClosed
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((Flow.mem_stableSet.1 hq).eventually
    (hcl.isOpen_compl.mem_nhds fun ⟨x, hx, hxq⟩ ↦ (hΦK hx).2 hxq))
  have hΦT : Φ '' K ⊆ insert p ((fun t ↦ hX.flow t y) '' Iic T) := by
    rintro _ ⟨x, hx, rfl⟩
    have hx' := hΦK hx
    rcases hx'.1 with h | h | ⟨t, ht⟩
    · exact h ▸ mem_insert _ _
    · exact absurd h hx'.2
    · refine mem_insert_of_mem _ ⟨t, ?_, ht⟩
      by_contra htT
      exact hT t (not_le.1 htT).le ⟨x, hx, ht.symm⟩
  obtain ⟨κ, hκ, hκi, hκU, hκK⟩ :=
    exists_isLocalDiffeomorph_insert_image_Iic_subset_image_ball (n := ⊤) hF le_top hX.contMDiff
      ((hX.isMIntegralCurve_flow y).isMIntegralCurveOn (Iic T)) (Flow.mem_unstableSet.1 hp) hU hpU
      fun t _ ↦ hyU (mem_insert_of_mem _ (mem_insert_of_mem _ (hX.flow.mem_orbit y t)))
  refine ⟨Φ.symm ∘ κ, (Φ.symm.isLocalDiffeomorph_diffeomorph_comp_iff le_rfl).2 hκ,
    Φ.symm.injective.comp hκi, ?_, fun x hx ↦ ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact (Φ.symm.injective.apply_mem_iff_of_eq_self (K := U)
      (fun y hy ↦ Φ.toEquiv.symm_apply_eq.2 (hΦU y hy).symm) Subset.rfl _).2
      (hκU (mem_range_self x))
  · obtain ⟨w, hw, hwx⟩ := hκK (hΦT (mem_image_of_mem Φ hx))
    exact ⟨w, hw, by rw [comp_apply, hwx, Φ.symm_apply_apply]⟩

end IsAdaptedPseudoGradient

end TauCeti
