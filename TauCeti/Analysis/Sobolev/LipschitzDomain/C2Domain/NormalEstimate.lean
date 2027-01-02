/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.C2Domain.Basic
import TauCeti.Analysis.Calculus.Gradient.GraphNormal
import Mathlib.Analysis.Calculus.ContDiff.Comp
import TauCeti.Topology.Frontier
import TauCeti.Topology.MetricSpace.HausdorffDistance

/-!
# Kress's estimates for the normal of a `C²` domain

Let `Ω ⊆ ℝ × E` be a `C²` domain with compact boundary, for instance a bounded `C²` domain with
`E` finite-dimensional, and let `ν` be its outer unit normal. Then there is a constant `L` such
that for all boundary points `x` and `y`

* `|⟪ν(x), x - y⟫| ≤ L ‖x - y‖²`: the chord `x - y` is tangent to the boundary up to second
  order, and
* `‖ν(x) - ν(y)‖ ≤ L ‖x - y‖`: the normal is Lipschitz on the boundary.

This is Kress, Lemma 6.16, which proves the planar case and refers to the literature for space;
the chart argument is the same in every dimension. In a boundary chart, where `Ω` lies above the
graph of a `C²` function `φ`, the normal at the graph point over `w` is the unit vector in the
direction `(-1, ∇φ(w))`. Near the centre of the chart `Dφ` is Lipschitz, which gives the first
estimate by Taylor's formula and the second one because normalisation is Lipschitz on vectors of
norm at least `1`. A finite cover of the compact boundary by such charts and a Lebesgue number of
the cover glue the local constants; boundary points far apart are handled by `‖ν‖ = 1`.

## Main results

* `Set.IsC2Domain.exists_forall_mem_ball_abs_inner_outerUnitNormal_le`: the two estimates near
  any point, for boundary points of a `C²` domain.
* `Set.IsC2Domain.exists_abs_inner_outerUnitNormal_le_of_isCompact_frontier`: the two estimates
  on the whole boundary of a `C²` domain with compact boundary.
* `Set.IsC2Domain.exists_abs_inner_outerUnitNormal_le`: the two estimates on the whole boundary of
  a `C²` domain with bounded boundary, `E` finite-dimensional.
* `Set.IsC2Domain.exists_abs_inner_outerUnitNormal_sub_le`: for a compact boundary, the bound
  `|⟪ν(y), z - y⟫| ≤ dist(z, ∂Ω) + L ‖z - y‖²` for a boundary point `y` and any point `z`.
* `Set.IsC2Domain.exists_norm_sub_le_two_mul_norm_add_smul_sub`: for a compact boundary, the
  points `x + t ν(x)` on the normal line through a boundary point `x` with `|t|` small satisfy
  `‖x - y‖ ≤ 2 ‖x + t ν(x) - y‖` for every boundary point `y`.
* `Set.IsC2Domain.exists_abs_le_three_mul_infDist_add_smul`: for a compact boundary, these points
  satisfy `|t| ≤ 3 dist(x + t ν(x), ∂Ω)`.
* `Set.IsC2Domain.eventually_mapsTo_sub_and_add_smul_outerUnitNormal`: sufficiently short inward
  and outward normal steps land in the domain and outside its closure, uniformly on the boundary.

## References

* R. Kress, *Linear Integral Equations*, 3rd ed., Springer, 2014, Lemma 6.16, p. 88.
-/

public section

noncomputable section

open Set Metric InnerProductSpace NormedSpace TauCeti
open scoped RealInnerProductSpace Gradient NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Set.IsC2Domain

/-- **Kress's normal estimates near a point**: for a `C²` domain `Ω` and any point `x₀` there are
a radius `r > 0` and a constant `L ≥ 0` such that `|⟪ν(x), x - y⟫| ≤ L ‖x - y‖²` and
`‖ν(x) - ν(y)‖ ≤ L ‖x - y‖` for all boundary points `x`, `y` in the ball of radius `r` about `x₀`,
where `ν` is the outer unit normal. For `x₀` off the closed boundary the ball can be chosen to miss
the boundary, so the content is at boundary points `x₀`. -/
theorem exists_forall_mem_ball_abs_inner_outerUnitNormal_le [CompleteSpace E]
    {Ω : Set (WithLp 2 (ℝ × E))} (hΩ : Ω.IsC2Domain) (x₀ : WithLp 2 (ℝ × E)) :
    ∃ r > 0, ∃ L ≥ 0, ∀ x ∈ frontier Ω ∩ ball x₀ r, ∀ y ∈ frontier Ω ∩ ball x₀ r,
      |⟪Ω.outerUnitNormal x, x - y⟫| ≤ L * ‖x - y‖ ^ 2 ∧
        ‖Ω.outerUnitNormal x - Ω.outerUnitNormal y‖ ≤ L * ‖x - y‖ := by
  by_cases hx₀ : x₀ ∉ frontier Ω
  · -- Off the closed frontier, a small ball misses the frontier.
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isClosed_frontier.isOpen_compl x₀ hx₀
    exact ⟨r, hr, 0, le_rfl, fun x hx ↦ absurd hx.1 (hball hx.2)⟩
  obtain ⟨e, φ, a, b, hex, ha, hb, -, hφ, -, hgraph⟩ :=
    (isC2Domain_iff.1 hΩ).2 x₀ (not_not.1 hx₀)
  have hφd (w : E) : DifferentiableAt ℝ φ w := hφ.differentiable two_ne_zero w
  obtain ⟨K, t, ht, hK⟩ :=
    ((hφ.fderiv_right (m := 1) (by norm_num)).contDiffAt (x := 0)).exists_lipschitzOnWith
  obtain ⟨ρ, hρ, hρt⟩ := Metric.mem_nhds_iff.1 ht
  replace hK : LipschitzOnWith K (fderiv ℝ φ) (ball 0 ρ) := hK.mono hρt
  refine ⟨min a (min b ρ), by positivity, 2 * K, by positivity, ?_⟩
  -- Boundary points near `x₀` lie in the cylinder, over the ball where `Dφ` is `K`-Lipschitz.
  have hnear {x : WithLp 2 (ℝ × E)} (hx : x ∈ ball x₀ (min a (min b ρ))) :
      e x ∈ normalCylinder a b ∧ (e x).snd ∈ ball (0 : E) ρ := by
    have hd : ‖e x‖ < min a (min b ρ) := by
      rw [← dist_zero_right, ← hex, e.dist_map]
      exact hx
    have h1 : ‖(e x).fst‖ < a :=
      (WithLp.norm_fst_le (x := e x)).trans_lt (hd.trans_le (min_le_left _ _))
    have h2 : ‖(e x).snd‖ < min b ρ :=
      (WithLp.norm_snd_le (x := e x)).trans_lt (hd.trans_le (min_le_right _ _))
    rw [Real.norm_eq_abs, abs_lt] at h1
    rw [lt_min_iff] at h2
    exact ⟨mem_normalCylinder.2 ⟨h1.1, h1.2, h2.1⟩, mem_ball_zero_iff.2 h2.2⟩
  have hnormal {x : WithLp 2 (ℝ × E)} (hx : x ∈ frontier Ω) (hxC : e x ∈ normalCylinder a b) :
      Ω.outerUnitNormal x =
        e.linearIsometryEquiv.symm (normalize (WithLp.toLp 2 ((-1 : ℝ), ∇ φ (e x).snd))) := by
    rw [outerUnitNormal_eq_of_symm_mem_iff hφ.continuous hgraph hxC hx (hφd _)]
    simp [NormedSpace.normalize, WithLp.prod_norm_eq_of_L2]
  intro x hx y hy
  obtain ⟨hxC, hwx⟩ := hnear hx.2
  obtain ⟨hyC, hwy⟩ := hnear hy.2
  have hxy : x - y = e.linearIsometryEquiv.symm (e x - e y) := by
    rw [← vsub_eq_sub (e x), ← e.map_vsub, vsub_eq_sub, LinearIsometryEquiv.symm_apply_apply]
  have hnxy : ‖e x - e y‖ = ‖x - y‖ := by
    rw [← dist_eq_norm, e.dist_map, dist_eq_norm]
  constructor
  · rw [hnormal hx.1 hxC, ← hnxy, hxy, LinearIsometryEquiv.inner_map_map]
    refine ((convex_ball (0 : E) ρ).abs_inner_normalize_toLp_neg_one_gradient_sub_le
      (fun w _ ↦ hφd w) hK hwx hwy
      (apply_fst_eq_of_mem_frontier_of_symm_mem_iff hx.1 hgraph hφ.continuous hxC)
      (apply_fst_eq_of_mem_frontier_of_symm_mem_iff hy.1 hgraph hφ.continuous hyC)).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith [K.coe_nonneg]) (sq_nonneg _)
  · rw [hnormal hx.1 hxC, hnormal hy.1 hyC, ← map_sub, LinearIsometryEquiv.norm_map, ← hnxy]
    refine (hK.norm_normalize_toLp_neg_one_gradient_sub_le hwx hwy).trans ?_
    rw [← WithLp.sub_snd]
    exact mul_le_mul_of_nonneg_left (WithLp.norm_snd_le (x := e x - e y)) (by positivity)

/-- **Kress's normal estimates** on a compact boundary: if `Ω ⊆ ℝ × E` is a `C²` domain with
compact frontier, there is a constant `L` such that `|⟪ν(x), x - y⟫| ≤ L ‖x - y‖²` and
`‖ν(x) - ν(y)‖ ≤ L ‖x - y‖` for all boundary points `x` and `y`, where `ν` is the outer unit
normal. -/
theorem exists_abs_inner_outerUnitNormal_le_of_isCompact_frontier
    {Ω : Set (WithLp 2 (ℝ × E))} (hΩ : Ω.IsC2Domain) (hc : IsCompact (frontier Ω)) :
    ∃ L : ℝ, ∀ x ∈ frontier Ω, ∀ y ∈ frontier Ω,
      |⟪Ω.outerUnitNormal x, x - y⟫| ≤ L * ‖x - y‖ ^ 2 ∧
        ‖Ω.outerUnitNormal x - Ω.outerUnitNormal y‖ ≤ L * ‖x - y‖ := by
  rcases (frontier Ω).eq_empty_or_nonempty with hempty | hne
  · exact ⟨0, by simp [hempty]⟩
  have := (hΩ.isLipschitzDomainWith one_pos).isLipschitzDomain
    |>.finiteDimensional_of_isCompact_frontier hc hne
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  choose r hr L hL hloc using hΩ.exists_forall_mem_ball_abs_inner_outerUnitNormal_le
  -- A finite subcover by local balls and a Lebesgue number `δ` of it.
  obtain ⟨t, -, hcover⟩ := hc.elim_nhds_subcover (fun x ↦ ball x (r x))
    fun x _ ↦ ball_mem_nhds x (hr x)
  have hcover' : frontier Ω ⊆ ⋃ i : t, ball (i : WithLp 2 (ℝ × E)) (r i) := by
    simpa only [Set.iUnion_subtype] using hcover
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric hc (fun _ ↦ isOpen_ball) hcover'
  have hLsum (i : t) : L i ≤ ∑ j ∈ t, L j :=
    Finset.single_le_sum (fun j _ ↦ hL j) i.property
  refine ⟨∑ j ∈ t, L j + 2 / δ, fun x hx y hy ↦ ?_⟩
  have h2δ : 0 ≤ 2 / δ := by positivity
  rcases lt_or_ge ‖x - y‖ δ with hxy | hxy
  · obtain ⟨i, hi⟩ := hleb x hx
    have hyi : y ∈ ball (i : WithLp 2 (ℝ × E)) (r i) :=
      hi (by rwa [mem_ball, dist_eq_norm, norm_sub_rev])
    obtain ⟨h1, h2⟩ := hloc i x ⟨hx, hi (mem_ball_self hδ)⟩ y ⟨hy, hyi⟩
    have hLi : L i ≤ ∑ j ∈ t, L j + 2 / δ := (hLsum i).trans (le_add_of_nonneg_right h2δ)
    exact ⟨h1.trans (mul_le_mul_of_nonneg_right hLi (sq_nonneg _)),
      h2.trans (mul_le_mul_of_nonneg_right hLi (norm_nonneg _))⟩
  · -- Far apart points: `‖ν‖ = 1` and `2 ≤ (2 / δ) ‖x - y‖`.
    have hL0 : 0 ≤ ∑ j ∈ t, L j := Finset.sum_nonneg fun j _ ↦ hL j
    have hd : 2 ≤ 2 / δ * ‖x - y‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
      linarith
    have hνx := hΩ.norm_outerUnitNormal hx
    have hνy := hΩ.norm_outerUnitNormal hy
    constructor
    · refine (abs_real_inner_le_norm _ _).trans ?_
      rw [hνx, one_mul]
      nlinarith [norm_nonneg (x - y)]
    · refine (norm_sub_le _ _).trans ?_
      rw [hνx, hνy]
      nlinarith [norm_nonneg (x - y)]

/-- **Kress's normal estimates** (Kress, Lemma 6.16): if `Ω ⊆ ℝ × E` is a `C²` domain with
bounded frontier, for instance a bounded `C²` domain, and `E` is finite-dimensional, there is a
constant `L` such that `|⟪ν(x), x - y⟫| ≤ L ‖x - y‖²` and `‖ν(x) - ν(y)‖ ≤ L ‖x - y‖` for all
boundary points `x` and `y`, where `ν` is the outer unit normal. -/
theorem exists_abs_inner_outerUnitNormal_le [FiniteDimensional ℝ E]
    {Ω : Set (WithLp 2 (ℝ × E))} (hΩ : Ω.IsC2Domain) (hb : Bornology.IsBounded (frontier Ω)) :
    ∃ L : ℝ, ∀ x ∈ frontier Ω, ∀ y ∈ frontier Ω,
      |⟪Ω.outerUnitNormal x, x - y⟫| ≤ L * ‖x - y‖ ^ 2 ∧
        ‖Ω.outerUnitNormal x - Ω.outerUnitNormal y‖ ≤ L * ‖x - y‖ :=
  hΩ.exists_abs_inner_outerUnitNormal_le_of_isCompact_frontier
    (Metric.isCompact_of_isClosed_isBounded isClosed_frontier hb)

/-- **The normal component of `z - y` for a point `z` off the boundary.** On a `C²` domain with
compact boundary there is a constant `L` such that `|⟪ν y, z - y⟫| ≤ dist(z, ∂Ω) + L |z - y|²` for
every boundary point `y` and every point `z` of the space. For `z` on the boundary this is Kress's
estimate `Set.IsC2Domain.exists_abs_inner_outerUnitNormal_le`. -/
theorem exists_abs_inner_outerUnitNormal_sub_le {Ω : Set (WithLp 2 (ℝ × E))} (hΩ : Ω.IsC2Domain)
    (hc : IsCompact (frontier Ω)) :
    ∃ L : ℝ≥0, ∀ (z : WithLp 2 (ℝ × E)), ∀ y ∈ frontier Ω,
      |⟪Ω.outerUnitNormal y, z - y⟫| ≤ infDist z (frontier Ω) + L * ‖z - y‖ ^ 2 := by
  obtain ⟨L, hL⟩ := hΩ.exists_abs_inner_outerUnitNormal_le_of_isCompact_frontier hc
  refine ⟨4 * L.toNNReal, fun z y hy ↦ ?_⟩
  -- A compact nonempty boundary forces the dimension to be finite.
  have := (hΩ.isLipschitzDomainWith one_pos).isLipschitzDomain
    |>.finiteDimensional_of_isCompact_frontier hc ⟨y, hy⟩
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨x, hx, hzx⟩ := hc.exists_infDist_eq_dist ⟨y, hy⟩ z
  have hδ : infDist z (frontier Ω) ≤ ‖z - y‖ := by
    simpa [dist_eq_norm] using infDist_le_dist_of_mem (x := z) hy
  rw [hzx, dist_eq_norm] at hδ ⊢
  have h1 : |⟪Ω.outerUnitNormal y, z - x⟫| ≤ ‖z - x‖ := by
    simpa [hΩ.norm_outerUnitNormal hy] using abs_real_inner_le_norm (Ω.outerUnitNormal y) (z - x)
  have h2 : |⟪Ω.outerUnitNormal y, x - y⟫| ≤ L * ‖x - y‖ ^ 2 := by
    rw [norm_sub_rev, ← abs_neg, ← inner_neg_right, neg_sub]
    exact (hL y hy x hx).1
  have h3 : ‖x - y‖ ≤ 2 * ‖z - y‖ := by
    linarith [norm_sub_le_norm_sub_add_norm_sub x z y, norm_sub_rev x z]
  calc |⟪Ω.outerUnitNormal y, z - y⟫|
      = |⟪Ω.outerUnitNormal y, z - x⟫ + ⟪Ω.outerUnitNormal y, x - y⟫| := by
        rw [← inner_add_right, sub_add_sub_cancel]
    _ ≤ ‖z - x‖ + L.toNNReal * ‖x - y‖ ^ 2 := (abs_add_le _ _).trans <| add_le_add h1 <|
        h2.trans (by gcongr; exact Real.le_coe_toNNReal L)
    _ ≤ ‖z - x‖ + L.toNNReal * (2 * ‖z - y‖) ^ 2 := by gcongr
    _ = _ := by push_cast; ring

/-- **Distances to the boundary along a short normal segment.** On a `C²` domain with compact
frontier there is `t₀ > 0` such that `‖x - y‖ ≤ 2 ‖x + t ν(x) - y‖` for all boundary points `x`,
`y` and all `|t| ≤ t₀`, where `ν` is the outer unit normal: moving from `x` along the normal by at
most `t₀` brings no boundary point closer than half its distance to `x`. -/
theorem exists_norm_sub_le_two_mul_norm_add_smul_sub {Ω : Set (WithLp 2 (ℝ × E))}
    (hΩ : Ω.IsC2Domain) (hc : IsCompact (frontier Ω)) :
    ∃ t₀ > 0, ∀ x ∈ frontier Ω, ∀ y ∈ frontier Ω, ∀ t : ℝ, |t| ≤ t₀ →
      ‖x - y‖ ≤ 2 * ‖x + t • Ω.outerUnitNormal x - y‖ := by
  obtain ⟨L, hL⟩ := hΩ.exists_abs_inner_outerUnitNormal_le_of_isCompact_frontier hc
  refine ⟨1 / (4 * (|L| + 1)), by positivity, fun x hx y hy t ht ↦ ?_⟩
  -- A compact nonempty boundary forces the dimension to be finite.
  have := (hΩ.isLipschitzDomainWith one_pos).isLipschitzDomain
    |>.finiteDimensional_of_isCompact_frontier hc ⟨x, hx⟩
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  set a := ‖x - y‖
  set p := ⟪x - y, Ω.outerUnitNormal x⟫
  have hp : |p| ≤ |L| * a ^ 2 := by
    have h1 := (hL x hx y hy).1
    rw [real_inner_comm] at h1
    exact h1.trans (by gcongr; exact le_abs_self L)
  -- `|x + t ν x - y|² = a² + 2 t p + t² ≥ a² / 4`, since `|2 t p| ≤ a² / 2`.
  have hsq : ‖x + t • Ω.outerUnitNormal x - y‖ ^ 2 = a ^ 2 + 2 * (t * p) + t ^ 2 := by
    rw [show x + t • Ω.outerUnitNormal x - y = (x - y) + t • Ω.outerUnitNormal x by abel,
      norm_add_sq_real, real_inner_smul_right, norm_smul, hΩ.norm_outerUnitNormal hx, mul_one,
      Real.norm_eq_abs, sq_abs]
  have htp : |t * p| ≤ a ^ 2 / 4 := by
    rw [abs_mul]
    calc |t| * |p| ≤ 1 / (4 * (|L| + 1)) * (|L| * a ^ 2) :=
          mul_le_mul ht hp (abs_nonneg _) (by positivity)
      _ ≤ a ^ 2 / 4 := by
          rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [sq_nonneg a, abs_nonneg L]
  have hw := norm_nonneg (x + t • Ω.outerUnitNormal x - y)
  nlinarith [abs_le.1 htp, sq_nonneg t, norm_nonneg (x - y)]

/-- **A short normal segment leaves the boundary at a definite rate.** On a `C²` domain with
compact frontier there is `t₀ > 0` such that, for every boundary point `x` and all `|t| ≤ t₀`, the
point `x + t ν(x)` is at distance at least `|t| / 3` from the boundary, where `ν` is the outer unit
normal. In particular it is off the boundary for `t ≠ 0`. -/
theorem exists_abs_le_three_mul_infDist_add_smul {Ω : Set (WithLp 2 (ℝ × E))}
    (hΩ : Ω.IsC2Domain) (hc : IsCompact (frontier Ω)) :
    ∃ t₀ > 0, ∀ x ∈ frontier Ω, ∀ t : ℝ, |t| ≤ t₀ →
      |t| ≤ 3 * infDist (x + t • Ω.outerUnitNormal x) (frontier Ω) := by
  obtain ⟨t₀, ht₀, h⟩ := hΩ.exists_norm_sub_le_two_mul_norm_add_smul_sub hc
  refine ⟨t₀, ht₀, fun x hx t ht ↦ ?_⟩
  -- A compact nonempty boundary forces the dimension to be finite.
  have := (hΩ.isLipschitzDomainWith one_pos).isLipschitzDomain
    |>.finiteDimensional_of_isCompact_frontier hc ⟨x, hx⟩
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  refine le_mul_infDist ⟨x, hx⟩ fun y hy ↦ ?_
  rw [dist_eq_norm]
  calc |t| = ‖(x + t • Ω.outerUnitNormal x - y) - (x - y)‖ := by
        rw [sub_sub_sub_cancel_right, add_sub_cancel_left, norm_smul, hΩ.norm_outerUnitNormal hx,
          mul_one, Real.norm_eq_abs]
    _ ≤ ‖x + t • Ω.outerUnitNormal x - y‖ + ‖x - y‖ := norm_sub_le _ _
    _ ≤ 3 * ‖x + t • Ω.outerUnitNormal x - y‖ := by linarith [h x hx y hy t ht]

open Filter Topology

/-- For all sufficiently small positive steps, uniformly on a compact `C²` boundary, moving
against the outer unit normal lands in the domain and moving along it lands outside the closure.
This allows one to take one-sided limits along the normals with a common step size. -/
theorem eventually_mapsTo_sub_and_add_smul_outerUnitNormal {Ω : Set (WithLp 2 (ℝ × E))}
    (hΩ : Ω.IsC2Domain) (hc : IsCompact (frontier Ω)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      MapsTo (fun x ↦ x - t • Ω.outerUnitNormal x) (frontier Ω) Ω ∧
      MapsTo (fun x ↦ x + t • Ω.outerUnitNormal x) (frontier Ω) (closure Ω)ᶜ := by
  obtain ⟨δ, hδ, hdist⟩ := hΩ.exists_norm_sub_le_two_mul_norm_add_smul_sub hc
  filter_upwards [Ioc_mem_nhdsGT hδ] with t ht
  have both (x) (hx : x ∈ frontier Ω) :
      x - t • Ω.outerUnitNormal x ∈ Ω ∧ x + t • Ω.outerUnitNormal x ∉ closure Ω := by
    have := (hΩ.isLipschitzDomainWith one_pos).isLipschitzDomain
      |>.finiteDimensional_of_isCompact_frontier hc ⟨x, hx⟩
    have hn := hΩ.isOuterUnitNormalAt_outerUnitNormal hx
    have side (σ : ℝ) (hσ : |σ| = 1) (U : Set (WithLp 2 (ℝ × E))) (hU : frontier U ⊆ frontier Ω)
        (hstart : ∀ᶠ s in 𝓝[>] (0 : ℝ), x + (σ * s) • Ω.outerUnitNormal x ∈ U) :
        x + (σ * t) • Ω.outerUnitNormal x ∈ U := by
      let f (s : ℝ) := x + (σ * s) • Ω.outerUnitNormal x
      have hconn := (isPreconnected_Ioc (a := 0) (b := t)).image f (by unfold f; fun_prop)
      obtain ⟨s, hsU, hs⟩ := (hstart.and (eventually_mem_set.mpr (Ioc_mem_nhdsGT ht.1))).exists
      refine hconn.subset_of_disjoint_frontier ?_ ⟨f s, mem_image_of_mem f hs, hsU⟩
        (mem_image_of_mem f (right_mem_Ioc.mpr ht.1))
      rw [Set.disjoint_left]
      rintro _ ⟨r, ⟨hr, hrt⟩, rfl⟩ hy
      -- At a second boundary point the distance estimate would force the step to vanish.
      have habs : |σ * r| = r := by rw [abs_mul, hσ, one_mul, abs_of_pos hr]
      have h := hdist x hx (f r) (hU hy) (σ * r) (habs.trans_le (hrt.trans ht.2))
      simp only [f, sub_self, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at h
      apply hr.ne'
      simpa only [f, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, habs, hn.norm_eq_one,
        mul_one, sub_self, norm_zero] using congrArg (fun y ↦ ‖y - x‖) h.symm
    constructor
    · simpa [sub_eq_add_neg] using side (-1) (by simp) Ω Subset.rfl
        (by simpa [sub_eq_add_neg] using hn.eventually_sub_smul_mem)
    · simpa using side 1 (by simp) (closure Ω)ᶜ
        (by rw [frontier_compl]; exact frontier_closure_subset)
        (by simpa using hn.eventually_add_smul_notMem_closure)
  exact ⟨fun x hx ↦ (both x hx).1, fun x hx ↦ (both x hx).2⟩

end Set.IsC2Domain
