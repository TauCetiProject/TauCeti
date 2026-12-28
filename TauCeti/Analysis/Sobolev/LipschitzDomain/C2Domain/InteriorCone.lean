/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.C2Domain.Basic
import TauCeti.Analysis.Normed.Affine.Isometry.Basic

/-!
# Moving into a `C²` domain, and balls that touch its boundary from inside

Let `Ω ⊆ ℝ × E` be a `C²` domain with outer unit normal `ν`, and let `x ∈ ∂Ω`. If a vector `v`
points out of `Ω` at `x`, in the sense that `⟪v, ν x⟫ > 0`, then moving a point `y ∈ closure Ω` near
`x` by `-t v` leads into `Ω`, and to a depth proportional to `t`: there is `c > 0` such that
`closedBall (y - t v) (c t) ⊆ Ω` for all `y ∈ closure Ω` near `x` and all small `t > 0`
(`Set.IsC2Domain.exists_eventually_closedBall_sub_smul_subset`). So a function on `Ω` can be
approximated near `x` by its translates along `v`, which are defined up to the boundary, with a
quantitative interior estimate at each translated point.

In a boundary chart at `x`, where `Ω` is the region above the graph of `φ` with `Dφ(0) = 0`, the
vector `-v` has a positive first component `p = ⟪v, ν x⟫`, while the graph rises by at most a small
multiple of `t` along a step of length `O(t)`.

There are two consequences for the normal direction. The points `y - h ν(y)` lie in `Ω` for all
`y ∈ ∂Ω` near a given point and all small `h > 0`
(`Set.IsC2Domain.eventually_sub_smul_outerUnitNormal_mem`). And a ball `ball z r ⊆ Ω` whose
boundary sphere contains `y ∈ ∂Ω` is centred on the normal line at `y`, `z = y - r ν(y)`
(`Set.IsC2Domain.sub_eq_dist_smul_outerUnitNormal`). If `E` is finite-dimensional and `Ω` is not the
whole space, then every point of `Ω` has a nearest boundary point, and hence lies on the normal line
there (`Set.IsC2Domain.exists_mem_frontier_eq_sub_infDist_smul_outerUnitNormal`).

## Main results

* `Set.IsC2Domain.exists_eventually_closedBall_sub_smul_subset`: translates in the direction `-v`
  lie in `Ω`, at a depth proportional to the length of the step.
* `Set.IsC2Domain.eventually_sub_smul_outerUnitNormal_mem`: the inner parallel points.
* `Set.IsC2Domain.sub_eq_dist_smul_outerUnitNormal`: the normal at a point where a ball touches the
  boundary from inside.
* `Set.IsC2Domain.exists_mem_frontier_eq_sub_infDist_smul_outerUnitNormal`: the normal line through
  a point of the domain, for `E` finite-dimensional and `Ω ≠ univ`.

## References

* R. Kress, *Linear Integral Equations*, 3rd ed., Springer, 2014, Chapter 6 (the parallel
  surfaces `x ± h ν(x)` of a `C²` boundary).
-/

public section

open Filter Metric Set Topology TauCeti
open scoped Gradient NNReal RealInnerProductSpace

namespace Set.IsC2Domain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {Ω : Set (WithLp 2 (ℝ × E))} {x y z v : WithLp 2 (ℝ × E)}

/-- In a boundary chart centred at `x`, a small neighbourhood of `x` in `Ω` is the region above the
graph of a function with an arbitrarily small Lipschitz constant, the closure of `Ω` lies on or
above this graph, and the outer unit normal at `x` is the downward vertical direction. -/
private theorem exists_chart (hΩ : Ω.IsC2Domain) (hx : x ∈ frontier Ω) {κ : ℝ≥0} (hκ : 0 < κ) :
    ∃ (e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (φ : E → ℝ),
      (∀ v, ⟪v, Ω.outerUnitNormal x⟫ = -(e.linearIsometryEquiv v).fst) ∧
      ∃ r > 0, (∀ y ∈ ball x r, (y ∈ Ω ↔ φ (e y).snd < (e y).fst)) ∧
        (∀ y ∈ ball x r, y ∈ closure Ω → φ (e y).snd ≤ (e y).fst) ∧
        ∀ y ∈ ball x r, ∀ z ∈ ball x r,
          φ (e y).snd ≤ φ (e z).snd + κ * ‖(e y).snd - (e z).snd‖ := by
  obtain ⟨e, φ, a, b, hex, ha, hb, -, hφ, hdφ, hgraph⟩ := (isC2Domain_iff.1 hΩ).2 x hx
  have hxC : e x ∈ normalCylinder a b := hex ▸ zero_mem_normalCylinder ha hb
  -- The derivative of `φ` vanishes at the origin, so `φ` is `κ`-Lipschitz near it.
  have hstrict := hφ.contDiffAt.hasStrictFDerivAt_fderiv (x := 0) two_ne_zero
  rw [hdφ] at hstrict
  obtain ⟨s, hs, hLip⟩ := hstrict.exists_lipschitzOnWith_of_nnNorm_lt κ (by simpa using hκ)
  have hU : e ⁻¹' normalCylinder a b ∩ (fun y ↦ (e y).snd) ⁻¹' s ∈ 𝓝 x := by
    refine inter_mem (((isOpen_normalCylinder a b).preimage e.continuous).mem_nhds hxC) ?_
    have he := e.continuous
    have hsnd : Continuous fun y ↦ (e y).snd := by fun_prop
    exact hsnd.continuousAt.preimage_mem_nhds (by simpa [hex] using hs)
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  have hmem (y) (hy : y ∈ ball x r) : y ∈ Ω ↔ φ (e y).snd < (e y).fst := by
    simpa using hgraph (e y) (hrU hy).1
  refine ⟨e, φ, fun v ↦ ?_, r, hr, hmem, fun y hy hyc ↦ ?_, fun y hy z hz ↦ ?_⟩
  · have h0 : ∇ φ 0 = 0 := by simp [gradient, hdφ]
    rw [outerUnitNormal_eq_of_symm_mem_iff hφ.continuous hgraph hxC hx
        (hφ.differentiable two_ne_zero _),
      ← e.linearIsometryEquiv.inner_map_map, LinearIsometryEquiv.apply_symm_apply, hex]
    simp [h0]
  · have hsub : Ω ∩ ball x r ⊆ {y | φ (e y).snd ≤ (e y).fst} :=
      fun z hz ↦ ((hmem z hz.2).1 hz.1).le
    have he := e.continuous
    have hφc := hφ.continuous
    exact closure_minimal hsub (isClosed_le (by fun_prop) (by fun_prop))
      (isOpen_ball.closure_inter ⟨hyc, hy⟩)
  · have h := hLip.dist_le_mul _ (hrU hy).2 _ (hrU hz).2
    rw [dist_eq_norm, dist_eq_norm] at h
    linarith [le_abs_self (φ (e y).snd - φ (e z).snd), Real.norm_eq_abs (φ (e y).snd - φ (e z).snd)]

/-- **Moving into a `C²` domain.** If `v` points out of the `C²` domain `Ω` at the boundary point
`x`, that is `⟪v, ν x⟫ > 0`, then there is `c > 0` such that the ball of radius `c t` about
`y - t v` lies in `Ω`, for all points `y` of the closure of `Ω` near `x` and all small `t > 0`.
(The hypothesis makes `x` a boundary point, since `ν x = 0` elsewhere.) -/
theorem exists_eventually_closedBall_sub_smul_subset (hΩ : Ω.IsC2Domain)
    (hv : 0 < ⟪v, Ω.outerUnitNormal x⟫) :
    ∃ c > 0, ∀ᶠ p in 𝓝[closure Ω] x ×ˢ 𝓝[>] (0 : ℝ), closedBall (p.1 - p.2 • v) (c * p.2) ⊆ Ω := by
  have hx : x ∈ frontier Ω := by
    by_contra hx
    simp [outerUnitNormal_eq_zero_of_notMem_frontier hx] at hv
  set p := ⟪v, Ω.outerUnitNormal x⟫
  -- The graph has slope at most `κ`, so along a step of length `(‖v‖ + p / 4) t` it rises by at
  -- most `p t / 4`, while the step rises by at least `3 p t / 4`.
  let c := p / 4
  have hc : 0 < c := by positivity
  have hκ : 0 < c / (‖v‖ + c) := by positivity
  obtain ⟨e, φ, hν, r, hr, hgraph, hgraph', hLip⟩ := hΩ.exists_chart hx (κ := ⟨_, hκ.le⟩) hκ
  refine ⟨c, hc, ?_⟩
  have h1 : ∀ᶠ y in 𝓝[closure Ω] x, y ∈ closure Ω ∧ y ∈ ball x (r / 2) :=
    eventually_mem_nhdsWithin.and (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (half_pos hr)))
  have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t < r / 2 / (‖v‖ + c) :=
    Ioo_mem_nhdsGT (by positivity)
  filter_upwards [h1.prod_mk h2]
  rintro ⟨y, t⟩ ⟨⟨hy, hyr⟩, ht, htr⟩ w hw
  dsimp only at hy hyr ht htr hw ⊢
  rw [lt_div_iff₀ (by positivity)] at htr
  have hw' : ‖w - (y - t • v)‖ ≤ c * t := by simpa [dist_eq_norm] using hw
  have hwy : ‖w - y‖ ≤ (‖v‖ + c) * t := by
    calc ‖w - y‖ = ‖(w - (y - t • v)) - t • v‖ := by congr 1; abel
      _ ≤ c * t + t * ‖v‖ := (norm_sub_le _ _).trans (by
        rw [norm_smul, Real.norm_of_nonneg ht.le]; gcongr)
      _ = _ := by ring
  have hyb : y ∈ ball x r := ball_subset_ball (by linarith) hyr
  have hwb : w ∈ ball x r := by
    rw [mem_ball] at hyr ⊢
    linarith [dist_triangle w y x, dist_eq_norm w y]
  have hmap (a b) : e a - e b = e.linearIsometryEquiv (a - b) := (e.map_vsub a b).symm
  have hsnd : ‖(e w).snd - (e y).snd‖ ≤ (‖v‖ + c) * t := by
    rw [← WithLp.sub_snd, hmap]
    exact (WithLp.norm_snd_le ℝ _).trans ((e.linearIsometryEquiv.norm_map _).trans_le hwy)
  have hfst : (e y).fst + t * p - c * t ≤ (e w).fst := by
    have h := (WithLp.norm_fst_le ℝ (e.linearIsometryEquiv (w - (y - t • v)))).trans
      ((e.linearIsometryEquiv.norm_map _).trans_le hw')
    have hdec : (e.linearIsometryEquiv (w - (y - t • v))).fst = (e w).fst - (e y).fst - t * p := by
      rw [show w - (y - t • v) = (w - y) + t • v by abel, map_add, ← hmap, map_smul]
      simp [hν v, p]
    rw [hdec, Real.norm_eq_abs] at h
    linarith [neg_abs_le ((e w).fst - (e y).fst - t * p)]
  have hrise : c / (‖v‖ + c) * ‖(e w).snd - (e y).snd‖ ≤ c * t := by
    calc _ ≤ c / (‖v‖ + c) * ((‖v‖ + c) * t) := by gcongr
      _ = c * t := by field_simp
  refine (hgraph w hwb).2 ?_
  have hgr : φ (e w).snd ≤ φ (e y).snd + c / (‖v‖ + c) * ‖(e w).snd - (e y).snd‖ :=
    hLip w hwb y hyb
  have hct : 0 < c * t := by positivity
  have hpc : t * p = 4 * (c * t) := by simp only [c]; ring
  linarith [hgraph' y hyb hy]

/-- **The inner parallel points lie in the domain**: for every point `x`, the points `y - h ν(y)`
lie in the `C²` domain `Ω` for all boundary points `y` near `x` and all small `h > 0`. -/
theorem eventually_sub_smul_outerUnitNormal_mem (hΩ : Ω.IsC2Domain) (x : WithLp 2 (ℝ × E)) :
    ∀ᶠ p in 𝓝[frontier Ω] x ×ˢ 𝓝[>] (0 : ℝ), p.1 - p.2 • Ω.outerUnitNormal p.1 ∈ Ω := by
  by_cases hx : x ∈ frontier Ω
  swap
  · have hbot : 𝓝[frontier Ω] x = ⊥ := by
      rwa [← notMem_closure_iff_nhdsWithin_eq_bot, isClosed_frontier.closure_eq]
    simp [hbot]
  -- Near `x` the normal differs from `ν x` by less than the opening of the cone at `x`.
  obtain ⟨c, hc, hcone⟩ := hΩ.exists_eventually_closedBall_sub_smul_subset (x := x)
    (v := Ω.outerUnitNormal x) (by simp [hΩ.norm_outerUnitNormal hx])
  have hν : ∀ᶠ y in 𝓝[frontier Ω] x, dist (Ω.outerUnitNormal y) (Ω.outerUnitNormal x) < c :=
    (hΩ.continuousOn_outerUnitNormal x hx).eventually (ball_mem_nhds _ hc)
  have hle : 𝓝[frontier Ω] x ≤ 𝓝[closure Ω] x := nhdsWithin_mono x frontier_subset_closure
  filter_upwards [hcone.filter_mono (Filter.prod_mono_left _ hle),
    hν.prod_mk self_mem_nhdsWithin] with ⟨y, h⟩ hsub ⟨hy, (h0 : 0 < h)⟩
  refine hsub ?_
  rw [mem_closedBall, dist_eq_norm, sub_sub_sub_cancel_left, ← smul_sub, norm_smul,
    Real.norm_of_nonneg h0.le, mul_comm, ← dist_eq_norm, dist_comm]
  gcongr

/-- **A ball that touches the boundary from inside is centred on the normal line.** If the ball
about `z` through the boundary point `y` lies in the `C²` domain `Ω`, then
`y - z = ‖y - z‖ ν(y)`. -/
theorem sub_eq_dist_smul_outerUnitNormal (hΩ : Ω.IsC2Domain) (hy : y ∈ frontier Ω)
    (hball : ball z (dist y z) ⊆ Ω) : y - z = dist y z • Ω.outerUnitNormal y := by
  set n := Ω.outerUnitNormal y
  set d := y - z
  have hn : ‖n‖ = 1 := hΩ.norm_outerUnitNormal hy
  rw [dist_eq_norm] at hball ⊢
  -- Otherwise `v = ‖d‖ n - d` points out of `Ω` at `y` and into the ball.
  by_contra hne
  have hlt : ⟪d, n⟫ < ‖d‖ := by
    refine lt_of_le_of_ne (by simpa [hn] using real_inner_le_norm d n) fun h ↦ hne ?_
    simpa [hn] using inner_eq_norm_mul_iff_real.1 (h.trans (by rw [hn, mul_one]))
  have hd : 0 < ‖d‖ := norm_pos_iff.2 fun h ↦ hne (by simp [d, h, sub_eq_zero.1 h])
  set v := ‖d‖ • n - d
  have hvn : 0 < ⟪v, n⟫ := by
    simp only [v, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn]
    linarith
  have hdv : ⟪d, v⟫ < 0 := by
    simp only [v, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    nlinarith
  obtain ⟨c, hc, hcone⟩ := hΩ.exists_eventually_closedBall_sub_smul_subset hvn
  -- For small `t > 0` the point `y + t v` lies in the ball, hence in `Ω`.
  have hmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), y + t • v ∈ Ω := by
    have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t * ‖v‖ ^ 2 < -2 * ⟪d, v⟫ :=
      nhdsWithin_le_nhds (((continuous_id.mul continuous_const).tendsto' 0 0 (by simp)).eventually
        (gt_mem_nhds (by linarith)))
    filter_upwards [hsmall, self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
    refine hball (mem_ball_iff_norm.2 (lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_))
    rw [show y + t • v - z = d + t • v by simp only [d]; abel, norm_add_sq_real,
      real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    nlinarith
  have hlim : Tendsto (fun t : ℝ ↦ (y + t • v, t)) (𝓝[>] 0) (𝓝[closure Ω] y ×ˢ 𝓝[>] 0) := by
    refine (tendsto_nhdsWithin_iff.2 ⟨?_, hmem.mono fun _ h ↦ subset_closure h⟩).prodMk tendsto_id
    exact ((by fun_prop : Continuous fun t : ℝ ↦ y + t • v).tendsto' 0 y (by simp)).mono_left
      nhdsWithin_le_nhds
  -- Moving back by `-t v` stays in the open set `Ω`, but leads to the boundary point `y`.
  obtain ⟨t, ht, ht0⟩ := ((hlim.eventually hcone).and self_mem_nhdsWithin).exists
  have hyΩ : y ∈ Ω := ht (by simpa using mul_nonneg hc.le (le_of_lt ht0))
  exact (hΩ.isOpen.frontier_eq ▸ hy).2 hyΩ

omit [CompleteSpace E] in
/-- **Every point of a `C²` domain lies on a normal line of the boundary**, if `E` is
finite-dimensional and the domain `Ω` is not the whole space: for `z ∈ Ω` there is a nearest
boundary point `y`, and `z = y - h ν(y)`, where `h = dist(z, Ωᶜ) = dist y z`. -/
theorem exists_mem_frontier_eq_sub_infDist_smul_outerUnitNormal [FiniteDimensional ℝ E]
    (hΩ : Ω.IsC2Domain) (hz : z ∈ Ω) (hne : Ω ≠ univ) :
    ∃ y ∈ frontier Ω, dist y z = infDist z Ωᶜ ∧ z = y - infDist z Ωᶜ • Ω.outerUnitNormal y := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨y, hy, hdist⟩ := exists_mem_frontier_infDist_compl_eq_dist hz hne
  rw [dist_comm] at hdist
  refine ⟨y, hy, hdist.symm, ?_⟩
  rw [hdist, ← hΩ.sub_eq_dist_smul_outerUnitNormal hy (hdist ▸ ball_infDist_compl_subset),
    sub_sub_cancel]

end Set.IsC2Domain
