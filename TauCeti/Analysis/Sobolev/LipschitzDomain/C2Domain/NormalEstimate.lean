/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.C2Domain.Basic
import TauCeti.Analysis.Calculus.Gradient.GraphNormal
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

The first estimate gives the **interior and exterior ball conditions**: at every boundary point
`x` there is `R > 0` such that the ball of radius `R` about `x - R ν(x)` lies in `Ω` and the ball
of radius `R` about `x + R ν(x)` lies outside the closure of `Ω`. A point `z` of either ball with
`z` on the boundary would satisfy `‖x - z‖² < 2 R |⟪ν(x), x - z⟫| ≤ 2 R L ‖x - z‖²`, which is
impossible once `2 R L ≤ 1`; each ball is connected and contains points of `Ω`, respectively of
the complement of its closure, close to `x` along the normal.

## Main results

* `Set.IsC2Domain.exists_forall_mem_ball_abs_inner_outerUnitNormal_le`: the two estimates near
  any point, for boundary points of a `C²` domain.
* `Set.IsC2Domain.exists_abs_inner_outerUnitNormal_le_of_isCompact_frontier`: the two estimates
  on the whole boundary of a `C²` domain with compact boundary.
* `Set.IsC2Domain.exists_abs_inner_outerUnitNormal_le`: the two estimates on the whole boundary of
  a `C²` domain with bounded boundary, `E` finite-dimensional.
* `Set.IsOuterUnitNormalAt.exists_ball_subset_of_abs_inner_le`: interior and exterior balls at a
  boundary point of any set where the first estimate holds near that point.
* `Set.IsC2Domain.exists_ball_subset`: interior and exterior balls at every boundary point of a
  `C²` domain.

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

end Set.IsC2Domain

/-! ### Interior and exterior balls -/

namespace Set.IsOuterUnitNormalAt

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {Ω : Set F} {x n : F}

/-- For a unit vector `n` and `|σ| = 1`, the ball of radius `R` about `x + (σ R) • n` misses the
frontier of `Ω` if `|⟪n, x - y⟫| ≤ L ‖x - y‖²` at the frontier points `y` of `Ω` in `ball x r`,
`2 R ≤ r` and `2 R L ≤ 1`. -/
private theorem notMem_frontier_of_mem_ball (hn : ‖n‖ = 1) {r L R σ : ℝ}
    (hL : ∀ y ∈ frontier Ω ∩ ball x r, |⟪n, x - y⟫| ≤ L * ‖x - y‖ ^ 2) (hRr : 2 * R ≤ r)
    (hRL : 2 * R * L ≤ 1) (hσ : |σ| = 1) {z : F} (hz : z ∈ ball (x + (σ * R) • n) R) :
    z ∉ frontier Ω := by
  intro hzf
  have hR : 0 < R := pos_of_mem_ball hz
  have hnR : ‖(σ * R) • n‖ = R := by
    rw [norm_smul, hn, Real.norm_eq_abs, abs_mul, hσ, abs_of_pos hR, one_mul, mul_one]
  have hlt : ‖x - z + (σ * R) • n‖ < R := by
    rw [mem_ball, dist_eq_norm] at hz
    rwa [← norm_neg, show -(x - z + (σ * R) • n) = z - (x + (σ * R) • n) by abel]
  have hzx : ‖x - z‖ < r := by
    have h := norm_sub_le (x - z + (σ * R) • n) ((σ * R) • n)
    rw [add_sub_cancel_right, hnR] at h
    linarith
  have hb := hL z ⟨hzf, by rwa [mem_ball, dist_eq_norm, norm_sub_rev]⟩
  -- Expanding `‖(x - z) + σ R n‖² < R²` gives `‖x - z‖² < -2 σ R ⟪n, x - z⟫ ≤ 2 R L ‖x - z‖²`.
  have hexp : ‖x - z + (σ * R) • n‖ ^ 2 = ‖x - z‖ ^ 2 + 2 * (σ * R) * ⟪n, x - z⟫ + R ^ 2 := by
    rw [norm_add_sq_real, hnR, inner_smul_right, real_inner_comm]
    ring
  have hsq : ‖x - z + (σ * R) • n‖ ^ 2 < R ^ 2 := pow_lt_pow_left₀ hlt (norm_nonneg _) two_ne_zero
  have hσa : -(σ * ⟪n, x - z⟫) ≤ |⟪n, x - z⟫| := by
    simpa only [abs_mul, hσ, one_mul] using neg_le_abs (σ * ⟪n, x - z⟫)
  nlinarith [mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ 2 * R)]

/-- **Interior and exterior balls at a boundary point.** Let `n` be an outer unit normal of a set
`Ω` at `x`, and suppose that `|⟪n, x - y⟫| ≤ L ‖x - y‖²` for the frontier points `y` of `Ω` in a
ball `ball x r` with `r > 0`. Then for some `R > 0` the ball of radius `R` about `x - R • n` lies
in the interior of `Ω` and the ball of radius `R` about `x + R • n` lies outside the closure of
`Ω`. Both balls have `x` on their bounding spheres. -/
theorem exists_ball_subset_of_abs_inner_le (hn : Ω.IsOuterUnitNormalAt x n) {r L : ℝ}
    (hr : 0 < r) (hL : ∀ y ∈ frontier Ω ∩ ball x r, |⟪n, x - y⟫| ≤ L * ‖x - y‖ ^ 2) :
    ∃ R > 0, ball (x - R • n) R ⊆ interior Ω ∧ ball (x + R • n) R ⊆ (closure Ω)ᶜ := by
  set R := min (r / 2) (2 * (|L| + 1))⁻¹
  have hR : 0 < R := by positivity
  have hRr : 2 * R ≤ r := by linarith [min_le_left (r / 2) (2 * (|L| + 1))⁻¹]
  have hRL : 2 * R * L ≤ 1 := by
    have h1 : 2 * R * (|L| + 1) ≤ 1 := by
      calc 2 * R * (|L| + 1) ≤ 2 * (2 * (|L| + 1))⁻¹ * (|L| + 1) := by
            gcongr
            exact min_le_right _ _
        _ = 1 := by field_simp
    nlinarith [le_abs_self L]
  -- Each ball misses the frontier, so it lies in `interior Ω ∪ (closure Ω)ᶜ`.
  have hcover (σ : ℝ) (hσ : |σ| = 1) :
      ball (x + (σ * R) • n) R ⊆ interior Ω ∪ (closure Ω)ᶜ := fun z hz ↦ by
    have hzf := notMem_frontier_of_mem_ball hn.norm_eq_one hL hRr hRL hσ hz
    by_cases hzc : z ∈ closure Ω
    · exact Or.inl (not_not.1 fun h ↦ hzf ⟨hzc, h⟩)
    · exact Or.inr hzc
  have hdisj : Disjoint (interior Ω) (closure Ω)ᶜ :=
    disjoint_compl_right_iff_subset.2 interior_subset_closure
  -- The points `x ∓ t • n` with `0 < t < 2 R` lie in the respective balls.
  have h2R : (0 : ℝ) < 2 * R := by positivity
  obtain ⟨t, htin, htout, htR⟩ := (hn.eventually_sub_smul_mem.and
    (hn.eventually_add_smul_notMem_closure.and (Ioo_mem_nhdsGT h2R))).exists
  have hdist (σ : ℝ) (hσ : |σ| = 1) : x + (σ * t) • n ∈ ball (x + (σ * R) • n) R := by
    rw [mem_ball, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, ← mul_sub, norm_smul,
      hn.norm_eq_one, mul_one, Real.norm_eq_abs, abs_mul, hσ, one_mul, abs_lt]
    constructor <;> linarith [htR.1, htR.2]
  have hneg : ∀ s : ℝ, x - s • n = x + (-1 * s) • n := fun s ↦ by
    rw [neg_one_mul, neg_smul, sub_eq_add_neg]
  have hσneg : |(-1 : ℝ)| = 1 := by norm_num
  refine ⟨R, hR, ?_, ?_⟩
  · rw [hneg]
    refine (convex_ball _ R).isPreconnected.subset_left_of_subset_union isOpen_interior
      isClosed_closure.isOpen_compl hdisj (hcover (-1) hσneg) ⟨x + (-1 * t) • n, hdist _ hσneg, ?_⟩
    have hmem : x + (-1 * t) • n ∈ Ω := hneg t ▸ htin
    have h := hcover (-1) hσneg (hdist _ hσneg)
    exact h.resolve_right (not_not.2 (subset_closure hmem))
  · have h1 := hcover 1 abs_one
    have h2 := hdist 1 abs_one
    simp only [one_mul] at h1 h2
    exact (convex_ball _ R).isPreconnected.subset_right_of_subset_union isOpen_interior
      isClosed_closure.isOpen_compl hdisj h1 ⟨x + t • n, h2, htout⟩

end Set.IsOuterUnitNormalAt

namespace Set.IsC2Domain

/-- **Interior and exterior balls of a `C²` domain.** At every boundary point `x` of a `C²` domain
`Ω ⊆ ℝ × E` with outer unit normal `ν`, there is `R > 0` such that the ball of radius `R` about
`x - R • ν(x)` lies in `Ω` and the ball of radius `R` about `x + R • ν(x)` lies outside the closure
of `Ω`. -/
theorem exists_ball_subset [CompleteSpace E] {Ω : Set (WithLp 2 (ℝ × E))} (hΩ : Ω.IsC2Domain)
    {x : WithLp 2 (ℝ × E)} (hx : x ∈ frontier Ω) :
    ∃ R > 0, ball (x - R • Ω.outerUnitNormal x) R ⊆ Ω ∧
      ball (x + R • Ω.outerUnitNormal x) R ⊆ (closure Ω)ᶜ := by
  obtain ⟨r, hr, L, -, hL⟩ := hΩ.exists_forall_mem_ball_abs_inner_outerUnitNormal_le x
  obtain ⟨R, hR, hin, hout⟩ :=
    (hΩ.isOuterUnitNormalAt_outerUnitNormal hx).exists_ball_subset_of_abs_inner_le hr
      fun y hy ↦ (hL x ⟨hx, mem_ball_self hr⟩ y hy).1
  exact ⟨R, hR, hin.trans interior_subset, hout⟩

end Set.IsC2Domain
