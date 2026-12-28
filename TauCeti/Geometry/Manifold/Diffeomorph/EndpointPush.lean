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
(`PartialDiffeomorph.exists_diffeomorph_mapsTo_sdiff_singleton`): it pushes the end of the segment
back along the segment.

In a normed space, for a segment ending at `0` with other endpoint `z`, the diffeomorphism is
`x ↦ x + ρ(x) ε • z`, for a bump function `ρ` at `0` and a small `ε > 0`
(`TauCeti.exists_diffeomorph_smul_eq_smul`, in `Diffeomorph/Perturbation.lean`).

This is the step by which an arc including an endpoint is reduced to an arc without that endpoint,
for instance in order to enclose a trajectory together with its limit points in an embedded ball.

## References

* J. W. Milnor, *Topology from the Differentiable Viewpoint*, University Press of Virginia, 1965,
  §4, Homogeneity Lemma.
-/

public section

open Function Metric Set Topology
open scoped ContDiff Manifold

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
theorem exists_diffeomorph_mapsTo_sdiff_singleton (κ : PartialDiffeomorph I 𝓘(ℝ, F) M F n)
    (hq : q ∈ κ.source) (hq₀ : κ q = 0) (hU : U ∈ 𝓝 q) {z : F} (hz : z ≠ 0) {R : ℝ} (hR : 0 < R)
    (hK : ∀ x ∈ K, x ∈ κ.source → ‖κ x‖ ≤ R → ∃ c : ℝ, 0 ≤ c ∧ κ x = c • z)
    (hzK : ∀ c ∈ Ioc (0 : ℝ) 1, c • z ∈ κ.target ∧ κ.symm (c • z) ∈ K) :
    ∃ Φ : M ≃ₘ^n⟮I, I⟯ M, (∀ x ∉ U, Φ x = x) ∧ MapsTo Φ K (K \ {q}) := by
  have hq₀t : (0 : F) ∈ κ.target := hq₀ ▸ κ.map_source hq
  have hsymm₀ : κ.symm 0 = q := by rw [← hq₀]; exact κ.toPartialEquiv.left_inv hq
  -- The coordinates of points of `U`, of norm less than `R` and `‖z‖`, form a neighbourhood of `0`.
  have hcont : ContinuousAt κ.symm 0 :=
    (κ.contMDiffOn_invFun.continuousOn.continuousAt (κ.open_target.mem_nhds hq₀t))
  have hN : (κ.target ∩ κ.symm ⁻¹' U) ∩ ball (0 : F) (min R ‖z‖) ∈ 𝓝 (0 : F) :=
    Filter.inter_mem (Filter.inter_mem (κ.open_target.mem_nhds hq₀t)
      (hcont.preimage_mem_nhds (by rwa [hsymm₀])))
      (ball_mem_nhds _ (lt_min hR (norm_pos_iff.2 hz)))
  -- Slide the segment along itself inside this neighbourhood.
  obtain ⟨ψ, C, hC, hCN, hψC, hψ⟩ := TauCeti.exists_diffeomorph_smul_eq_smul z hN
  obtain ⟨Φ, hΦκ, hΦ⟩ := κ.exists_diffeomorph_eq_symm_apply_apply
    (ψ.ofLE (m := n) (by exact_mod_cast le_top)) hC (fun x hx ↦ (hCN hx).1.1)
    (by simpa only [Diffeomorph.coe_ofLE] using hψC)
  simp only [Diffeomorph.coe_ofLE] at hΦκ
  refine ⟨Φ, fun x hx ↦ hΦ x ?_, fun x hx ↦ ?_⟩
  · rintro ⟨y, hy, rfl⟩
    exact hx (hCN hy).1.2
  by_cases hxC : x ∈ κ.symm '' C
  · -- Near `q` the point lies on the segment, and is pushed along it.
    obtain ⟨y, hy, rfl⟩ := hxC
    have hyt : y ∈ κ.target := (hCN hy).1.1
    have hys : κ.symm y ∈ κ.source := κ.toPartialEquiv.map_target hyt
    have hκy : κ (κ.symm y) = y := κ.toPartialEquiv.right_inv hyt
    have hyr : ‖κ (κ.symm y)‖ < min R ‖z‖ := hκy.symm ▸ mem_ball_zero_iff.1 (hCN hy).2
    rw [lt_min_iff] at hyr
    obtain ⟨c, hc, hcy⟩ := hK _ hx hys hyr.1.le
    have hc₁ : c < 1 := by
      have h := hyr.2
      rw [hcy, norm_smul, Real.norm_of_nonneg hc] at h
      exact (mul_lt_iff_lt_one_left (norm_pos_iff.2 hz)).1 h
    obtain ⟨c', hc', hψc⟩ := hψ c ⟨hc, hc₁⟩
    have hc'z := hzK c' (Ioo_subset_Ioc_self hc')
    rw [hΦκ _ hys, hcy, hψc]
    refine ⟨hc'z.2, fun h ↦ ?_⟩
    have h₀ : c' • z = 0 := by
      rw [← hq₀, ← mem_singleton_iff.1 h]
      exact (κ.toPartialEquiv.right_inv hc'z.1).symm
    exact smul_ne_zero hc'.1.ne' hz h₀
  · -- The point is not moved, and is not `q`, because `ψ` moves `0`.
    rw [hΦ x hxC]
    refine ⟨hx, fun h ↦ hxC ⟨0, ?_, hsymm₀.trans (mem_singleton_iff.1 h).symm⟩⟩
    by_contra h₀
    obtain ⟨c', hc', hψc⟩ := hψ 0 ⟨le_rfl, one_pos⟩
    rw [zero_smul, hψC 0 h₀] at hψc
    exact smul_ne_zero hc'.1.ne' hz hψc.symm

end PartialDiffeomorph
