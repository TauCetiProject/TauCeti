/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import TauCeti.Geometry.Manifold.Diffeomorph.Extend.Basic
import TauCeti.Geometry.Manifold.Diffeomorph.Perturbation
import TauCeti.Geometry.Manifold.Diffeomorph.Regularity

/-!
# Pushing an arc off its endpoint

Let `K` be a subset of a manifold `M` which near a point `q` is a straight segment ending at `q`,
in some coordinates centred at `q`. Then a diffeomorphism of `M`, supported in any given
neighbourhood of `q`, carries `K` into `K \ {q}`
(`PartialDiffeomorph.exists_diffeomorph_mapsTo_diff_singleton`): it pushes the end of the segment
back along the segment.

In a normed space, for a segment ending at `0` with other endpoint `z`, the diffeomorphism is
`x ↦ x + ρ(x) ε • z`, for a bump function `ρ` at `0` and a small `ε > 0`
(`TauCeti.exists_diffeomorph_smul_eq_smul`).

This is the step by which an arc including an endpoint is reduced to an arc without that endpoint,
for instance in order to enclose a trajectory together with its limit points in an embedded ball.

## References

* J. W. Milnor, *Topology from the Differentiable Viewpoint*, University Press of Virginia, 1965,
  §4, Homogeneity Lemma.
-/

public section

open Function Metric Set Topology
open scoped ContDiff Manifold NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Pushing a segment off its endpoint.** Let `z` be a vector of a finite-dimensional real normed
space and `0 < r < ‖z‖`. Some `C^n` diffeomorphism of the space, equal to the identity outside the
closed ball of radius `r` about `0`, carries every point `c • z`, `0 ≤ c ≤ 1`, of the segment from
`0` to `z` to a point `c' • z` of the segment with `c' > 0`. -/
theorem exists_diffeomorph_smul_eq_smul (n : ℕ∞) {z : E} {r : ℝ} (hr : 0 < r) (hrz : r < ‖z‖) :
    ∃ Θ : E ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E, (∀ x ∉ closedBall (0 : E) r, Θ x = x) ∧
      ∀ c ∈ Icc (0 : ℝ) 1, ∃ c' ∈ Ioc (0 : ℝ) 1, Θ (c • z) = c' • z := by
  have hz : 0 < ‖z‖ := hr.trans hrz
  let ρ : ContDiffBump (0 : E) := ⟨r / 2, r, by positivity, by linarith⟩
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport ρ.hasCompactSupport
    (ρ.contDiff (n := 1)) one_ne_zero
  -- The displacement `ε • z` is short compared with `1 / L` and with `‖z‖ - r`.
  obtain ⟨ε, hε, hεL, hεr⟩ : ∃ ε > 0, L * (ε * ‖z‖) < 1 ∧ ε * ‖z‖ < ‖z‖ - r := by
    have h₁ : Filter.Tendsto (fun ε : ℝ ↦ L * (ε * ‖z‖)) (𝓝[>] 0) (𝓝 (L * (0 * ‖z‖))) :=
      (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
    have h₂ : Filter.Tendsto (fun ε : ℝ ↦ ε * ‖z‖) (𝓝[>] 0) (𝓝 (0 * ‖z‖)) :=
      (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
    obtain ⟨ε, hε, h⟩ := (eventually_mem_nhdsWithin.and
      ((h₁.eventually_lt_const (u := 1) (by simp)).and
        (h₂.eventually_lt_const (u := ‖z‖ - r) (by simpa using hrz)))).exists
    exact ⟨ε, hε, h⟩
  have hnorm : ‖ε • z‖ = ε * ‖z‖ := by rw [norm_smul, Real.norm_of_nonneg hε.le]
  have hlip : LipschitzWith (L * ‖ε • z‖₊) fun x ↦ ρ x • (ε • z) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, ← sub_smul, norm_smul, ← dist_eq_norm, NNReal.coe_mul, coe_nnNorm,
      mul_right_comm]
    exact mul_le_mul_of_nonneg_right (hL.dist_le_mul x y) (norm_nonneg _)
  have hlt : L * ‖ε • z‖₊ < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_mul, coe_nnNorm, NNReal.coe_one, hnorm]
    exact hεL
  -- The perturbation is a diffeomorphism of class `C^m` with `m = max n 1`.
  let Θ := (hlip.idAddDiffeomorph (𝕜 := ℝ) (n := ((max n 1 : ℕ∞) : ℕ∞ω)) hlt
    (ρ.contDiff.smul contDiff_const) (by exact_mod_cast le_max_right n 1)).ofLE
      (m := n) (by exact_mod_cast le_max_left n 1)
  have hΘ (x : E) : Θ x = x + ρ x • (ε • z) := by
    rw [Diffeomorph.coe_ofLE, LipschitzWith.coe_idAddDiffeomorph]
  refine ⟨Θ, fun x hx ↦ ?_, fun c hc ↦ ⟨c + ρ (c • z) * ε, ⟨?_, ?_⟩, ?_⟩⟩
  · rw [hΘ, ρ.zero_of_le_dist (not_le.1 (mt mem_closedBall.2 hx)).le, zero_smul, add_zero]
  · rcases hc.1.eq_or_lt with rfl | hc₀
    · rw [zero_smul, ρ.one_of_mem_closedBall (mem_closedBall_self ρ.rIn_pos.le), one_mul, zero_add]
      exact hε
    · exact add_pos_of_pos_of_nonneg hc₀ (mul_nonneg ρ.nonneg hε.le)
  · rcases le_or_gt r ‖c • z‖ with h | h
    · rw [ρ.zero_of_le_dist (by simpa using h), zero_mul, add_zero]
      exact hc.2
    · rw [norm_smul, Real.norm_of_nonneg hc.1] at h
      have : (c + ε) * ‖z‖ ≤ 1 * ‖z‖ := by linarith
      calc c + ρ (c • z) * ε ≤ c + 1 * ε := by gcongr; exact ρ.le_one
        _ ≤ 1 := by rw [one_mul]; exact le_of_mul_le_mul_right this hz
  · rw [hΘ, smul_smul, add_smul]

end TauCeti

namespace PartialDiffeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] {n : ℕ∞} {K U : Set M} {q : M}

/-- **Pushing an arc off its endpoint.** Let `κ` be `C^n` coordinates centred at a point `q` of a
Hausdorff manifold and let `K` be a set which near `q` is a segment ending at `q`: there are a
vector `z ≠ 0` and a radius `R > 0` such that the points of `K` with coordinates of norm at most `R`
have coordinates `c • z` with `0 ≤ c`, and the points with coordinates `c • z`, `0 < c ≤ 1`, exist
and lie in `K`. Then a `C^n` diffeomorphism of the manifold, equal to the identity outside a given
neighbourhood `U` of `q`, carries `K` into `K \ {q}`. -/
theorem exists_diffeomorph_mapsTo_diff_singleton (κ : PartialDiffeomorph I 𝓘(ℝ, F) M F n)
    (hq : q ∈ κ.source) (hq₀ : κ q = 0) (hU : U ∈ 𝓝 q) {z : F} (hz : z ≠ 0) {R : ℝ} (hR : 0 < R)
    (hK : ∀ x ∈ K, x ∈ κ.source → ‖κ x‖ ≤ R → ∃ c : ℝ, 0 ≤ c ∧ κ x = c • z)
    (hzK : ∀ c ∈ Ioc (0 : ℝ) 1, c • z ∈ κ.target ∧ κ.symm (c • z) ∈ K) :
    ∃ Φ : M ≃ₘ^n⟮I, I⟯ M, (∀ x ∉ U, Φ x = x) ∧ MapsTo Φ K (K \ {q}) := by
  have hq₀t : (0 : F) ∈ κ.target := hq₀ ▸ κ.map_source hq
  have hsymm₀ : κ.symm 0 = q := by rw [← hq₀]; exact κ.toPartialEquiv.left_inv hq
  -- A closed ball about `0` inside the coordinate image of `U`, of radius less than `‖z‖` and `R`.
  have hcont : ContinuousAt κ.symm 0 :=
    (κ.contMDiffOn_invFun.continuousOn.continuousAt (κ.open_target.mem_nhds hq₀t))
  obtain ⟨r₀, hr₀, hr₀U⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (Filter.inter_mem (κ.open_target.mem_nhds hq₀t)
      (hcont.preimage_mem_nhds (by rwa [hsymm₀])))
  obtain ⟨r, hr, hrm⟩ := exists_between (lt_min hr₀ (lt_min hR (norm_pos_iff.2 hz)))
  rw [lt_min_iff, lt_min_iff] at hrm
  obtain ⟨Θ, hΘr, hΘz⟩ := TauCeti.exists_diffeomorph_smul_eq_smul n hr hrm.2.2
  have hball : closedBall (0 : F) r ⊆ closedBall 0 r₀ := closedBall_subset_closedBall hrm.1.le
  obtain ⟨Φ, hΦκ, hΦ⟩ := κ.exists_diffeomorph_eq_symm_apply_apply Θ (isCompact_closedBall 0 r)
    (fun x hx ↦ (hr₀U (hball hx)).1) hΘr
  refine ⟨Φ, fun x hx ↦ hΦ x ?_, fun x hx ↦ ?_⟩
  · rintro ⟨y, hy, rfl⟩
    exact hx (hr₀U (hball hy)).2
  by_cases hxr : x ∈ κ.symm '' closedBall 0 r
  · -- Near `q` the point lies on the segment, and is pushed along it.
    obtain ⟨y, hy, rfl⟩ := hxr
    have hyt : y ∈ κ.target := (hr₀U (hball hy)).1
    have hys : κ.symm y ∈ κ.source := κ.toPartialEquiv.map_target hyt
    have hκy : κ (κ.symm y) = y := κ.toPartialEquiv.right_inv hyt
    have hyr : ‖κ (κ.symm y)‖ ≤ r := hκy.symm ▸ mem_closedBall_zero_iff.1 hy
    obtain ⟨c, hc, hcy⟩ := hK _ hx hys (hyr.trans hrm.2.1.le)
    have hc₁ : c ≤ 1 := by
      rw [hcy, norm_smul, Real.norm_of_nonneg hc] at hyr
      exact (lt_of_mul_lt_mul_right (hyr.trans_lt (hrm.2.2.trans_eq (one_mul _).symm))
        (norm_nonneg z)).le
    obtain ⟨c', hc', hΘc⟩ := hΘz c ⟨hc, hc₁⟩
    rw [hΦκ _ hys, hcy, hΘc]
    refine ⟨(hzK c' hc').2, fun h ↦ ?_⟩
    have h₀ : c' • z = 0 := by
      rw [← hq₀, ← mem_singleton_iff.1 h]
      exact (κ.toPartialEquiv.right_inv (hzK c' hc').1).symm
    exact smul_ne_zero hc'.1.ne' hz h₀
  · rw [hΦ x hxr]
    exact ⟨hx, fun h ↦
      hxr ⟨0, mem_closedBall_self hr.le, hsymm₀.trans (mem_singleton_iff.1 h).symm⟩⟩

end PartialDiffeomorph
