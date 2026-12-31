/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Normed.Affine.Convex
import TauCeti.Analysis.InnerProductSpace.Positive.Basic

/-!
# Pointwise convergence of convex functions

On an open subset of a finite-dimensional real normed space, pointwise convergence of convex
functions along any filter is locally uniform. Consequently, if convex functions on the whole space
converge pointwise to a function with a unique minimizer `x₀`, then points at which they are at
most as large as at `x₀`, in particular their minimizers, converge to `x₀`.

The statements hold for arbitrary filters. Applied to the filter `𝓝[{f | ConvexOn ℝ univ f}] q` on
the space of all functions with the topology of pointwise convergence, they say that closeness to
`q` at finitely many points controls a convex function, and its minimizers, on a compact set.

## Main statements

* `TauCeti.exists_lipschitzOnWith_ball_of_convexOn`: convex functions on an open set that converge
  pointwise are eventually Lipschitz near each point, with one constant.
* `TauCeti.tendstoLocallyUniformlyOn_of_convexOn`: pointwise convergence of convex functions on an
  open set is locally uniform.
* `TauCeti.eventually_forall_dist_lt_of_convexOn`: if convex functions `F i` converge pointwise to
  a function with unique minimizer `x₀`, then eventually every `y` with `F i y ≤ F i x₀` is close
  to `x₀`.
* `TauCeti.eventually_forall_norm_sub_symm_lt_of_convexOn`: if a convex function `f` is pointwise
  close to the quadratic form `h ↦ ⟪A h, h⟫ / 2` of a symmetric invertible operator `A`, then the
  minimizers of `f - ⟪u, ·⟫` are close to `A⁻¹ u`, uniformly for bounded `u`.

## References

* R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970, Theorem 10.8.
* N. L. Hjort and D. Pollard, *Asymptotics for minimisers of convex processes*, 1993,
  arXiv:1107.3806, Lemmas 1 and 2.
-/

public section

open Filter Metric Set
open scoped InnerProductSpace Topology

namespace TauCeti

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {p : Filter ι} {F : ι → E → ℝ} {q : E → ℝ}

/-- Convex functions on an open set that converge at every point of it are eventually Lipschitz near
each point, with one constant. -/
theorem exists_lipschitzOnWith_ball_of_convexOn {Ω : Set E} (hΩ : IsOpen Ω)
    (hF : ∀ᶠ i in p, ConvexOn ℝ Ω (F i)) (h : ∀ x ∈ Ω, Tendsto (F · x) p (𝓝 (q x))) {x : E}
    (hx : x ∈ Ω) :
    ∃ r > 0, ball x r ⊆ Ω ∧ ∃ L, ∀ᶠ i in p, LipschitzOnWith L (F i) (ball x r) := by
  -- The values at the vertices of a simplex around `x` bound `F i` from above near `x`.
  obtain ⟨b, hxb, hbΩ⟩ := exists_mem_interior_convexHull_affineBasis (hΩ.mem_nhds hx)
  obtain ⟨r, hr, hrb⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hxb)
  obtain ⟨M, hM⟩ := (finite_range fun j ↦ q (b j) + 1).bddAbove
  have hsub (j) : b j ∈ Ω := hbΩ (subset_convexHull ℝ _ (mem_range_self j))
  have hvert : ∀ᶠ i in p, ∀ j, F i (b j) ≤ M := eventually_all.2 fun j ↦
    ((h _ (hsub j)).eventually_le_const (lt_add_one _)).mono fun i hi ↦
      hi.trans (hM (mem_range_self j))
  refine ⟨r / 2, half_pos hr, (ball_subset_ball (half_le_self hr.le)).trans (hrb.trans hbΩ),
    (2 * (|M| + 2 * |q x - 1|) / (r / 2)).toNNReal, ?_⟩
  filter_upwards [hF, hvert, (h x hx).eventually_const_le (sub_one_lt _)] with i hconv hi hix
  have hvM : range b ⊆ {y ∈ Ω | F i y ≤ M} := range_subset_iff.2 fun j ↦ ⟨hsub j, hi j⟩
  have hup : ∀ y ∈ ball x r, F i y ≤ M := fun y hy ↦
    (convexHull_min hvM (hconv.convex_le M) (hrb hy)).2
  -- Reflection in `x` turns the upper bound into a lower bound.
  have hbd : ∀ y, dist y x < r → |F i y| ≤ |M| + 2 * |q x - 1| := fun y hy ↦ by
    have hy' : x + x - y ∈ ball x r := by
      rwa [mem_ball, dist_eq_norm, show x + x - y - x = x - y by abel, ← dist_eq_norm, dist_comm]
    have hmid := hconv.2 (hbΩ (hrb hy)) (hbΩ (hrb hy')) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hx' : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • (x + x - y) = x := by module
    rw [hx', smul_eq_mul, smul_eq_mul] at hmid
    have h1 := hup y hy
    have h2 := hup _ hy'
    rw [abs_le]
    constructor <;> linarith [le_abs_self M, neg_abs_le M, neg_abs_le (q x - 1),
      abs_nonneg (q x - 1)]
  simpa only [sub_half] using
    (hconv.subset (hrb.trans hbΩ) (convex_ball x r)).lipschitzOnWith_of_abs_le (half_pos hr) hbd

/-- **Pointwise convergence of convex functions is locally uniform.** Let `Ω` be an open subset of a
finite-dimensional real normed space. If the functions `F i`, eventually convex on `Ω`, converge to
`q` at every point of `Ω` along a filter, then they converge locally uniformly on `Ω`. -/
theorem tendstoLocallyUniformlyOn_of_convexOn {Ω : Set E} (hΩ : IsOpen Ω)
    (hF : ∀ᶠ i in p, ConvexOn ℝ Ω (F i)) (h : ∀ x ∈ Ω, Tendsto (F · x) p (𝓝 (q x))) :
    TendstoLocallyUniformlyOn F q p Ω := by
  rcases p.eq_or_neBot with rfl | hp
  · exact fun u _ x _ ↦ ⟨univ, univ_mem, eventually_bot⟩
  refine Metric.tendstoLocallyUniformlyOn_iff.2 fun ε hε x hx ↦ ?_
  obtain ⟨r, hr, hrΩ, L, hL⟩ := exists_lipschitzOnWith_ball_of_convexOn hΩ hF h hx
  have hxr : x ∈ ball x r := mem_ball_self hr
  -- The limit inherits the Lipschitz bound.
  have hq : ∀ y ∈ ball x r, dist (q y) (q x) ≤ L * dist y x := fun y hy ↦
    le_of_tendsto ((h y (hrΩ hy)).dist (h x hx)) (hL.mono fun i hi ↦ hi.dist_le_mul y hy x hxr)
  have hsmall : ∀ᶠ y in 𝓝 x, L * dist y x < ε / 3 := by
    have : Tendsto (fun y ↦ L * dist y x) (𝓝 x) (𝓝 (L * dist x x)) :=
      (by fun_prop : Continuous fun y ↦ L * dist y x).tendsto x
    rw [dist_self, mul_zero] at this
    exact this.eventually_lt_const (by positivity)
  refine ⟨_, mem_nhdsWithin_of_mem_nhds (inter_mem (ball_mem_nhds x hr) hsmall), ?_⟩
  filter_upwards [hL, Metric.tendsto_nhds.1 (h x hx) (ε / 3) (by positivity)] with i hi hix y hy
  have h1 := hq y hy.1
  have h2 := hi.dist_le_mul y hy.1 x hxr
  have h3 : L * dist y x < ε / 3 := hy.2
  rw [dist_comm] at hix h2
  linarith [dist_triangle4 (q y) (q x) (F i x) (F i y)]

/-- **Near-minimizers of convergent convex functions.** Let convex functions `F i` on a
finite-dimensional real normed space converge pointwise, along a filter, to a function `q` with
`q x₀ < q x` for all `x ≠ x₀`. Then for every `ε > 0`, eventually every `y` with `F i y ≤ F i x₀`,
in particular every minimizer of `F i`, satisfies `dist y x₀ < ε`. -/
theorem eventually_forall_dist_lt_of_convexOn (hF : ∀ᶠ i in p, ConvexOn ℝ univ (F i))
    (h : ∀ x, Tendsto (F · x) p (𝓝 (q x))) {x₀ : E} (hq : ∀ x ≠ x₀, q x₀ < q x) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ i in p, ∀ y, F i y ≤ F i x₀ → dist y x₀ < ε := by
  rcases p.eq_or_neBot with rfl | hp
  · exact eventually_bot
  have hlu := tendstoLocallyUniformlyOn_of_convexOn isOpen_univ hF fun x _ ↦ h x
  have hqc : ContinuousOn q univ :=
    hlu.continuousOn (hF.mono fun i hi ↦ hi.continuousOn isOpen_univ).frequently
  have hK : IsCompact (sphere x₀ ε) := isCompact_sphere x₀ ε
  obtain ⟨m, hm, hmK⟩ := hK.exists_forall_le' (hqc.mono (subset_univ _)) fun x hx ↦
    hq x (ne_of_mem_sphere hx hε.ne')
  have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1
    (hlu.mono (subset_univ _))
  have hδ : 0 < (m - q x₀) / 2 := by linarith
  filter_upwards [hF, Metric.tendstoUniformlyOn_iff.1 hu _ hδ,
    Metric.tendsto_nhds.1 (h x₀) _ hδ] with i hconv hi hi₀ y hy
  by_contra! hge
  -- The segment from `x₀` to `y` meets the sphere, where `F i` exceeds its values at the ends.
  have hd : 0 < dist y x₀ := hε.trans_le hge
  have ht : ε / dist y x₀ ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hd).2 hge⟩
  have hz : AffineMap.lineMap x₀ y (ε / dist y x₀) ∈ sphere x₀ ε := by
    rw [mem_sphere, dist_lineMap_left, Real.norm_of_nonneg ht.1, dist_comm x₀,
      div_mul_cancel₀ _ hd.ne']
  have hle : F i (AffineMap.lineMap x₀ y (ε / dist y x₀)) ≤ F i x₀ :=
    ((hconv.convex_le (F i x₀)).lineMap_mem ⟨mem_univ _, le_rfl⟩ ⟨mem_univ _, hy⟩ ht).2
  have h1 := hi _ hz
  have h2 := hmK _ hz
  rw [Real.dist_eq, abs_lt] at h1 hi₀
  linarith

/-- If the quadratic form of a symmetric invertible operator is a pointwise limit of convex
functions, then it is positive definite. -/
private theorem inner_map_self_pos_of_neBot {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {A : H ≃L[ℝ] H} (hA : (A : H →ₗ[ℝ] H).IsSymmetric)
    [hN : (𝓝[{f | ConvexOn ℝ univ f}] fun h : H ↦ ⟪A h, h⟫_ℝ / 2).NeBot] {v : H} (hv : v ≠ 0) :
    0 < ⟪A v, v⟫_ℝ := by
  set q : H → ℝ := fun h ↦ ⟪A h, h⟫_ℝ / 2
  have hpt (h : H) : Tendsto (fun f : H → ℝ ↦ f h) (𝓝[{f | ConvexOn ℝ univ f}] q) (𝓝 (q h)) :=
    ((continuous_apply h).tendsto q).mono_left nhdsWithin_le_nhds
  -- The convexity inequality at `0` between `v` and `-v` passes to the limit.
  have hpos (v : H) : 0 ≤ ⟪A v, v⟫_ℝ := by
    have h : q 0 ≤ 1 / 2 * q v + 1 / 2 * q (-v) := by
      refine le_of_tendsto_of_tendsto (hpt 0) (((hpt v).const_mul _).add ((hpt (-v)).const_mul _))
        (eventually_mem_nhdsWithin.mono fun f (hf : ConvexOn ℝ univ f) ↦ ?_)
      simpa using hf.2 (mem_univ v) (mem_univ (-v)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [q, map_zero, inner_zero_right, map_neg, inner_neg_neg] at h
    linarith
  have hA' : (A : H →ₗ[ℝ] H).IsPositive := ⟨hA, fun v ↦ by simpa using hpos v⟩
  exact (hpos v).lt_of_ne' fun h ↦
    hv (A.map_eq_zero_iff.1 (hA'.apply_eq_zero_of_inner_map_self_eq_zero h))

/-- **Minimizers of tilted convex functions close to a quadratic form.** Let `A` be a symmetric
invertible operator on a finite-dimensional real inner product space, `C` a real number and `ε > 0`.
For every convex `f` in a neighbourhood of `h ↦ ⟪A h, h⟫ / 2` for pointwise convergence, all `u`
with `‖u‖ ≤ C`, and all `y` at which `f - ⟪u, ·⟫` is at most as large as at `A⁻¹ u`, in particular
for its minimizers, `‖y - A⁻¹ u‖ < ε`. If `A` is not positive, there is no such `f` in a small
neighbourhood, and the statement is vacuous. -/
theorem eventually_forall_norm_sub_symm_lt_of_convexOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {A : H ≃L[ℝ] H}
    (hA : (A : H →ₗ[ℝ] H).IsSymmetric) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ f in 𝓝[{f | ConvexOn ℝ univ f}] fun h : H ↦ ⟪A h, h⟫_ℝ / 2, ∀ u, ‖u‖ ≤ C → ∀ y,
      f y - ⟪u, y⟫_ℝ ≤ f (A.symm u) - ⟪u, A.symm u⟫_ℝ → ‖y - A.symm u‖ < ε := by
  set q : H → ℝ := fun h ↦ ⟪A h, h⟫_ℝ / 2
  set N := 𝓝[{f : H → ℝ | ConvexOn ℝ univ f}] q
  have hsymm (v w : H) : ⟪A v, w⟫_ℝ = ⟪v, A w⟫_ℝ := hA v w
  have hconv : ∀ᶠ f in N, ConvexOn ℝ univ f := self_mem_nhdsWithin
  have hpt (h : H) : Tendsto (fun f : H → ℝ ↦ f h) N (𝓝 (q h)) :=
    ((continuous_apply h).tendsto q).mono_left nhdsWithin_le_nhds
  rcases N.eq_or_neBot with hN | hN
  · rw [hN]
    exact eventually_bot
  -- Recentre at `A⁻¹ u`: the functions `v ↦ f (v + A⁻¹ u) - f (A⁻¹ u) - ⟪u, v⟫` converge to `q`,
  -- uniformly for `‖u‖ ≤ C`.
  let F : (H → ℝ) × H → H → ℝ := fun g v ↦
    g.1 (v + A.symm g.2) - g.1 (A.symm g.2) - ⟪g.2, v⟫_ℝ
  have hFconv : ∀ᶠ g in N ×ˢ 𝓟 (closedBall 0 C), ConvexOn ℝ univ (F g) := by
    refine (hconv.prod_inl _).mono fun g hg ↦ ?_
    have h1 : ConvexOn ℝ univ fun v ↦ g.1 (v + A.symm g.2) := by
      simpa [Function.comp_def] using hg.translate_left (A.symm g.2)
    exact (h1.sub (concaveOn_const _ convex_univ)).sub ((innerₗ H g.2).concaveOn convex_univ)
  have hu {K : Set H} (hK : IsCompact K) : TendstoUniformlyOn (fun f : H → ℝ ↦ f) q N K :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1
      ((tendstoLocallyUniformlyOn_of_convexOn isOpen_univ hconv fun x _ ↦ hpt x).mono
        (subset_univ _))
  have hFq (v : H) : Tendsto (F · v) (N ×ˢ 𝓟 (closedBall 0 C)) (𝓝 (q v)) := by
    have hK : IsCompact (A.symm '' closedBall 0 C) :=
      (isCompact_closedBall 0 C).image A.symm.continuous
    refine Metric.tendsto_nhds.2 fun δ hδ ↦ eventually_prod_principal_iff.2 ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hu hK) _ (half_pos hδ),
      Metric.tendstoUniformlyOn_iff.1 (hu (hK.image (continuous_const_add v))) _ (half_pos hδ)]
      with f h1 h2 u hu
    have h3 := h1 _ (mem_image_of_mem _ hu)
    have h4 := h2 _ (mem_image_of_mem _ (mem_image_of_mem _ hu))
    have h5 : q (v + A.symm u) - q (A.symm u) - ⟪u, v⟫_ℝ = q v := by
      simp only [q, map_add, A.apply_symm_apply, inner_add_left, inner_add_right,
        hsymm v (A.symm u), real_inner_comm u v]
      ring
    rw [Real.dist_eq, abs_lt] at h3 h4 ⊢
    simp only [F]
    constructor <;> linarith
  have hq : ∀ v ≠ 0, q 0 < q v := fun v hv ↦ by
    simpa [q] using inner_map_self_pos_of_neBot hA hv
  filter_upwards [eventually_prod_principal_iff.1
    (eventually_forall_dist_lt_of_convexOn hFconv hFq hq hε)] with f hf u hu y hy
  have := hf u (mem_closedBall_zero_iff.2 hu) (y - A.symm u) (by
    simp only [F, sub_add_cancel, zero_add, inner_sub_right, inner_zero_right, sub_self]
    linarith)
  rwa [dist_zero_right] at this

end TauCeti
