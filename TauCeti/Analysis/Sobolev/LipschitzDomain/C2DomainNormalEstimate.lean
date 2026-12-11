/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.C2Domain
import TauCeti.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Calculus.ContDiff.Comp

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

## References

* R. Kress, *Linear Integral Equations*, 3rd ed., Springer, 2014, Lemma 6.16, p. 88.
-/

public section

noncomputable section

open Set Metric InnerProductSpace NormedSpace TauCeti
open scoped RealInnerProductSpace Gradient NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Set.IsC2Domain

omit [InnerProductSpace ℝ E] in
/-- The direction `(-1, v)` of the normal in a chart has norm `√(1 + ‖v‖²)`. -/
private theorem norm_toLp_neg_one (v : E) :
    ‖WithLp.toLp 2 ((-1 : ℝ), v)‖ = √(1 + ‖v‖ ^ 2) := by
  simp [WithLp.prod_norm_eq_of_L2]

omit [InnerProductSpace ℝ E] in
/-- The direction `(-1, v)` of the normal in a chart has norm at least `1`. -/
private theorem one_le_norm_toLp_neg_one (v : E) : 1 ≤ ‖WithLp.toLp 2 ((-1 : ℝ), v)‖ := by
  simpa using WithLp.norm_fst_le (x := WithLp.toLp 2 ((-1 : ℝ), v))

omit [InnerProductSpace ℝ E] in
/-- In a boundary chart `e` with graph `φ`, a frontier point of `Ω` inside the cylinder lies on the
graph. -/
private theorem fst_eq_of_mem_frontier [NormedSpace ℝ E] {Ω : Set (WithLp 2 (ℝ × E))}
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ} (hφ : Continuous φ)
    (hgraph : ∀ z ∈ normalCylinder a b, (e.symm z ∈ Ω ↔ φ z.snd < z.fst))
    {x : WithLp 2 (ℝ × E)} (hx : x ∈ frontier Ω) (hxC : e x ∈ normalCylinder a b) :
    (e x).fst = φ (e x).snd := by
  have hC := isOpen_normalCylinder (E := E) a b
  have hinter : e.symm ⁻¹' Ω ∩ normalCylinder a b =
      {z | φ z.snd < z.fst} ∩ normalCylinder a b := by
    ext z
    exact and_congr_left (hgraph z)
  -- `e x` is a frontier point of the image `e.symm ⁻¹' Ω` of `Ω` in chart coordinates.
  have hx' : e x ∈ frontier (e.symm ⁻¹' Ω) ∩ normalCylinder a b := by
    refine ⟨?_, hxC⟩
    rw [← e.symm.coe_toHomeomorph, ← Homeomorph.preimage_frontier, mem_preimage,
      AffineIsometryEquiv.coe_toHomeomorph, AffineIsometryEquiv.symm_apply_apply]
    exact hx
  rw [← frontier_inter_open_inter hC, hinter, frontier_inter_open_inter hC,
    frontier_setOf_lt_fst hφ] at hx'
  exact hx'.1

section Complete

variable [CompleteSpace E]

/-- **Taylor's estimate on a graph**: on the graph of `φ` over a convex set `s` on which `Dφ` is
`K`-Lipschitz, the unit vector in the direction `(-1, ∇φ)` at `p` is orthogonal to the chord
`p - q` up to `K ‖p - q‖²`. -/
private theorem abs_inner_normalize_sub_le {φ : E → ℝ} {s : Set E} (hs : Convex ℝ s)
    (hφ : ∀ w ∈ s, DifferentiableAt ℝ φ w) {K : ℝ≥0} (hK : LipschitzOnWith K (fderiv ℝ φ) s)
    {p q : WithLp 2 (ℝ × E)} (hp : p.snd ∈ s) (hq : q.snd ∈ s) (hpφ : p.fst = φ p.snd)
    (hqφ : q.fst = φ q.snd) :
    |⟪normalize (WithLp.toLp 2 ((-1 : ℝ), ∇ φ p.snd)), p - q⟫| ≤ K * ‖p - q‖ ^ 2 := by
  set u := WithLp.toLp 2 ((-1 : ℝ), ∇ φ p.snd)
  set d := q.snd - p.snd
  have htaylor : ‖φ q.snd - φ p.snd - fderiv ℝ φ p.snd d‖ ≤ K * ‖d‖ * ‖d‖ := by
    refine Convex.norm_image_sub_le_of_norm_fderiv_le' (s := s ∩ closedBall p.snd ‖d‖)
      (fun w hw ↦ hφ w hw.1)
      (fun w hw ↦ ?_) (hs.inter (convex_closedBall _ _))
      ⟨hp, mem_closedBall_self (norm_nonneg _)⟩ ⟨hq, by rw [mem_closedBall, dist_eq_norm]⟩
    refine (hK.norm_sub_le hw.1 hp).trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
    rw [← dist_eq_norm]
    exact hw.2
  have hinner : ⟪u, p - q⟫ = φ q.snd - φ p.snd - fderiv ℝ φ p.snd d := by
    simp only [u, d, WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd, WithLp.sub_fst,
      WithLp.sub_snd]
    rw [hpφ, hqφ, inner_gradient_left, Real.inner_apply, ← neg_sub q.snd p.snd, map_neg]
    ring
  have hd : ‖d‖ ≤ ‖p - q‖ := by
    rw [norm_sub_rev, ← WithLp.sub_snd]
    exact WithLp.norm_snd_le (x := p - q)
  rw [NormedSpace.normalize, real_inner_smul_left, hinner, abs_mul, abs_inv, abs_norm,
    ← Real.norm_eq_abs]
  calc ‖u‖⁻¹ * ‖φ q.snd - φ p.snd - fderiv ℝ φ p.snd d‖ ≤ 1 * (K * ‖d‖ * ‖d‖) :=
        mul_le_mul (inv_le_one_of_one_le₀ (one_le_norm_toLp_neg_one _)) htaylor (norm_nonneg _)
          zero_le_one
    _ ≤ K * ‖p - q‖ ^ 2 := by
        rw [one_mul, mul_assoc, ← sq]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hd 2) K.coe_nonneg

/-- On a set where `Dφ` is `K`-Lipschitz, the unit vector in the direction `(-1, ∇φ)` is
`2 K`-Lipschitz. -/
private theorem norm_normalize_sub_normalize_le {φ : E → ℝ} {s : Set E} {K : ℝ≥0}
    (hK : LipschitzOnWith K (fderiv ℝ φ) s) {w w' : E} (hw : w ∈ s) (hw' : w' ∈ s) :
    ‖normalize (WithLp.toLp 2 ((-1 : ℝ), ∇ φ w)) - normalize (WithLp.toLp 2 ((-1 : ℝ), ∇ φ w'))‖
      ≤ 2 * K * ‖w - w'‖ := by
  set u := WithLp.toLp 2 ((-1 : ℝ), ∇ φ w)
  set v := WithLp.toLp 2 ((-1 : ℝ), ∇ φ w')
  have hu := one_le_norm_toLp_neg_one (∇ φ w)
  have hu0 : u ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans_le hu)
  have hv0 : v ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans_le (one_le_norm_toLp_neg_one _))
  have hvu : ‖v - u‖ = ‖fderiv ℝ φ w' - fderiv ℝ φ w‖ := by
    -- `∇ φ = (toDual ℝ E).symm ∘ fderiv ℝ φ` by definition, and `toDual` is an isometry.
    simp [u, v, WithLp.prod_norm_eq_of_L2, gradient, ← map_sub]
  have hd := norm_mul_dist_sphereDirection_le ⟨normalize u, mem_sphere_zero_iff_norm.2
    (norm_normalize hu0)⟩ v u
  rw [Subtype.dist_eq, dist_eq_norm, coe_sphereDirection_of_ne_zero _ hv0,
    coe_sphereDirection_of_ne_zero _ hu0, hvu] at hd
  calc ‖normalize u - normalize v‖ ≤ ‖u‖ * ‖normalize v - normalize u‖ := by
        rw [norm_sub_rev]
        exact le_mul_of_one_le_left (norm_nonneg _) hu
    _ ≤ 2 * ‖fderiv ℝ φ w' - fderiv ℝ φ w‖ := hd
    _ ≤ 2 * K * ‖w - w'‖ := by
        rw [mul_assoc, norm_sub_rev w w']
        exact mul_le_mul_of_nonneg_left (hK.norm_sub_le hw' hw) zero_le_two

/-- **Kress's normal estimates near a point**: for a `C²` domain `Ω` and any point `x₀` there are
a radius `r > 0` and a constant `L ≥ 0` such that `|⟪ν(x), x - y⟫| ≤ L ‖x - y‖²` and
`‖ν(x) - ν(y)‖ ≤ L ‖x - y‖` for all boundary points `x`, `y` in the ball of radius `r` about `x₀`,
where `ν` is the outer unit normal. For `x₀` off the closed boundary the ball can be chosen to miss
the boundary, so the content is at boundary points `x₀`. -/
theorem exists_forall_mem_ball_abs_inner_outerUnitNormal_le {Ω : Set (WithLp 2 (ℝ × E))}
    (hΩ : Ω.IsC2Domain) (x₀ : WithLp 2 (ℝ × E)) :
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
    rw [outerUnitNormal_eq_of_symm_mem_iff hφ.continuous hgraph hxC hx (hφd _),
      NormedSpace.normalize, norm_toLp_neg_one]
  intro x hx y hy
  obtain ⟨hxC, hwx⟩ := hnear hx.2
  obtain ⟨hyC, hwy⟩ := hnear hy.2
  have hxy : x - y = e.linearIsometryEquiv.symm (e x - e y) := by
    rw [← vsub_eq_sub (e x), ← e.map_vsub, vsub_eq_sub, LinearIsometryEquiv.symm_apply_apply]
  have hnxy : ‖e x - e y‖ = ‖x - y‖ := by
    rw [← dist_eq_norm, e.dist_map, dist_eq_norm]
  constructor
  · rw [hnormal hx.1 hxC, ← hnxy, hxy, LinearIsometryEquiv.inner_map_map]
    refine (abs_inner_normalize_sub_le (convex_ball 0 ρ) (fun w _ ↦ hφd w) hK hwx hwy
      (fst_eq_of_mem_frontier hφ.continuous hgraph hx.1 hxC)
      (fst_eq_of_mem_frontier hφ.continuous hgraph hy.1 hyC)).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith [K.coe_nonneg]) (sq_nonneg _)
  · rw [hnormal hx.1 hxC, hnormal hy.1 hyC, ← map_sub, LinearIsometryEquiv.norm_map, ← hnxy]
    refine (norm_normalize_sub_normalize_le hK hwx hwy).trans ?_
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
  choose r hr L hL hloc using hΩ.exists_forall_mem_ball_abs_inner_outerUnitNormal_le
  -- A finite subcover by local balls and a Lebesgue number `δ` of it.
  obtain ⟨t, -, hcover⟩ := hc.elim_nhds_subcover (fun x ↦ ball x (r x))
    fun x _ ↦ ball_mem_nhds x (hr x)
  have hcover' : frontier Ω ⊆ ⋃ i : t, ball (i : WithLp 2 (ℝ × E)) (r i) := fun x hx ↦ by
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hcover hx)
    exact mem_iUnion.2 ⟨⟨i, hi⟩, hxi⟩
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

end Complete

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
    (hb.isCompact_closure.of_isClosed_subset isClosed_frontier subset_closure)

end Set.IsC2Domain
