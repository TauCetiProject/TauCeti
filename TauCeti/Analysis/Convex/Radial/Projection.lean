/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import TauCeti.Analysis.Convex.Gauge.Translate
import Mathlib.Analysis.Normed.Module.Ray

/-!
# Radial projection onto the frontier of a convex body

Let `K` be a convex subset of a real normed space `E` and `p` an interior point of `K`. The
**radial projection** of `K` from `p` sends a point `x ≠ p` to the point where the ray from `p`
through `x` leaves `K`:

`ψ x = p + (g (x - p))⁻¹ • (x - p)`,

where `g` is the gauge of `K` centred at `p`, `g v = gauge {v | p + v ∈ K} v`
(`TauCeti.frontierRadialProjection`). When `K` is bounded, `ψ` maps `E ∖ {p}` to the frontier
of `K` (`TauCeti.frontierRadialProjection_mem_frontier`). When `K` is moreover convex, `ψ` fixes
that frontier pointwise (`TauCeti.frontierRadialProjection_eq_self_of_mem_frontier`), and it is
continuous away from `p`.

The Lipschitz constant of the projection blows up only at its centre, at the rate `1 / ‖x - p‖`.
Suppose that `ball p ρ ⊆ K ⊆ closedBall p R` with `ρ > 0`. The gauge is then `ρ⁻¹`-Lipschitz,
and every value `ψ x` lies in `closedBall p R`. Writing `ψ x - ψ y` as
`a (u - v) + a (g v - g u) (b v)` with `u = x - p`, `v = y - p`, `a = (g u)⁻¹`, `b = (g v)⁻¹`
gives the bound

`‖ψ x - ψ y‖ ≤ R / r * (1 + R / ρ) * ‖x - y‖`

for `x, y` outside `ball p r` (`TauCeti.lipschitzOnWith_frontierRadialProjection`). Hence near a
point `x` the projection is Lipschitz with constant `2 R (1 + R / ρ) / ‖x - p‖`
(`TauCeti.lipschitzOnWith_frontierRadialProjection_ball`).

In the deformation theorem of Federer and Fleming, a current is pushed from each cube of a grid to
the boundary of the cube by a radial projection from a randomly shifted centre. The local
Lipschitz constant above is what enters the mass of the pushed current, through an integral of
`‖x - p‖ ^ (-k)` against the mass measure of a `k`-current. In dimension `n > k` that kernel is
integrable in the centre `p`, and the average over the centre is controlled by
`TauCeti.lintegral_setLIntegral_enorm_sub_rpow_le`.

Along the ray from `p` through `x`, a function convex on the closure of `K` lies below the chord
between its values at `p` and at `ψ x`. Hence, near a frontier point `z` where the frontier bound
`b` is upper semicontinuous along the frontier, the convex functions with a given upper bound at
`p` and the upper bound `b` on the frontier are uniformly bounded above by any constant greater
than `b z` (`TauCeti.eventually_forall_convexOn_lt`).

## Main declarations

* `TauCeti.frontierRadialProjection K p`: the radial projection of `K` from `p`.
* `TauCeti.frontierRadialProjection_sub`, `TauCeti.gauge_frontierRadialProjection_sub`: the
  displacement `ψ x - p` from the centre, and its gauge, which is one off the centre.
* `TauCeti.frontierRadialProjection_mem_frontier`,
  `TauCeti.frontierRadialProjection_eq_self_of_mem_frontier`: it is a retraction of `E ∖ {p}`
  onto the frontier of a bounded convex neighbourhood of `p`.
* `TauCeti.frontierRadialProjection_frontierRadialProjection`: it is idempotent.
* `Convex.eq_of_sameRay_of_mem_frontier`: each open ray from `p` meets the frontier of a convex
  neighbourhood of `p` at most once.
* `TauCeti.bijOn_frontierRadialProjection_sphere`: it maps spheres centred at `p` bijectively onto
  the frontier.
* `Convex.encard_frontier_inter_line`: a line through `p` meets the frontier in two points.
* `TauCeti.norm_frontierRadialProjection_sub_le`: its values lie in `closedBall p R` when `K`
  does.
* `TauCeti.continuousOn_frontierRadialProjection`: it is continuous away from `p`.
* `TauCeti.lipschitzOnWith_frontierRadialProjection`,
  `TauCeti.lipschitzOnWith_frontierRadialProjection_ball`: the Lipschitz bounds away from `p`,
  and `TauCeti.locallyLipschitzOn_frontierRadialProjection`: it is locally Lipschitz away from
  `p`.
* `TauCeti.eventually_forall_convexOn_lt`: a common upper bound near the frontier for convex
  functions bounded above at `p` and on the frontier.

## References

* H. Federer, *Geometric Measure Theory*, §4.2.7 (radial projection of a cube from a point and
  the averaging of its Lipschitz constant).
* L. Simon, *Introduction to Geometric Measure Theory*, Chapter 6, §4 (proof of the deformation
  theorem).
-/

public section

open Filter Metric Set Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} {p x : E}
  {ρ R r : ℝ}

/-- The **radial projection** of `K` from `p`: the point `p + (g (x - p))⁻¹ • (x - p)`, where `g`
is the gauge of `K` centred at `p`. For a bounded convex neighbourhood `K` of `p` and `x ≠ p` it is
the point where the ray from `p` through `x` leaves `K`
(`TauCeti.frontierRadialProjection_mem_frontier`). It sends `p` to itself. -/
noncomputable def frontierRadialProjection (K : Set E) (p x : E) : E :=
  p + (gauge ((p + ·) ⁻¹' K) (x - p))⁻¹ • (x - p)

theorem frontierRadialProjection_def (K : Set E) (p x : E) :
    frontierRadialProjection K p x = p + (gauge ((p + ·) ⁻¹' K) (x - p))⁻¹ • (x - p) :=
  (rfl)

@[simp]
theorem frontierRadialProjection_self (K : Set E) (p : E) :
    frontierRadialProjection K p p = p := by
  simp [frontierRadialProjection]

/-- The radial projection is constant along open rays from its centre. -/
theorem frontierRadialProjection_add_smul (K : Set E) (p v : E) {t : ℝ} (ht : 0 < t) :
    frontierRadialProjection K p (p + t • v) = frontierRadialProjection K p (p + v) := by
  rw [frontierRadialProjection_def, frontierRadialProjection_def, add_sub_cancel_left,
    add_sub_cancel_left, gauge_smul_of_nonneg ht.le, smul_eq_mul, smul_smul, mul_inv_rev,
    inv_mul_cancel_right₀ ht.ne']

/-- The displacement of the radial projection of `K` from `p` from its centre. -/
theorem frontierRadialProjection_sub (K : Set E) (p x : E) :
    frontierRadialProjection K p x - p = (gauge ((p + ·) ⁻¹' K) (x - p))⁻¹ • (x - p) :=
  add_sub_cancel_left _ _

/-- The gauge of a bounded neighbourhood `K` of `p`, centred at `p`, is positive off `p`. -/
private theorem gauge_sub_pos (hp : K ∈ 𝓝 p) (hb : Bornology.IsBounded K) (hx : x ≠ p) :
    0 < gauge ((p + ·) ⁻¹' K) (x - p) :=
  (gauge_preimage_add_sub_pos_iff hp ((NormedSpace.isVonNBounded_iff ℝ).2 hb)).2 hx

/-- For a bounded neighbourhood `K` of `p`, the radial projection of `K` from `p` has gauge one,
centred at `p`, at every `x ≠ p`. -/
theorem gauge_frontierRadialProjection_sub (hp : K ∈ 𝓝 p) (hb : Bornology.IsBounded K)
    (hx : x ≠ p) : gauge ((p + ·) ⁻¹' K) (frontierRadialProjection K p x - p) = 1 := by
  have hg := gauge_sub_pos hp hb hx
  rw [frontierRadialProjection_sub, gauge_smul_of_nonneg (inv_nonneg.2 hg.le), smul_eq_mul,
    inv_mul_cancel₀ hg.ne']

/-! ### Retraction onto the frontier -/

/-- For a bounded neighbourhood `K` of `p`, the radial projection sends every `x ≠ p` to the
frontier of `K`. No convexity is needed. -/
theorem frontierRadialProjection_mem_frontier (hp : K ∈ 𝓝 p) (hb : Bornology.IsBounded K)
    (hx : x ≠ p) : frontierRadialProjection K p x ∈ frontier K := by
  -- The point `p + (g (x - p))⁻¹ • (x - p)` is a limit of points of `K` on the ray, and it is not
  -- interior since its gauge is one.
  set s := (p + ·) ⁻¹' K
  have hs : Absorbent ℝ s := absorbent_nhds_zero (preimage_add_mem_nhds_zero hp)
  have hg : 0 < gauge s (x - p) := gauge_sub_pos hp hb hx
  suffices h : frontierRadialProjection K p x - p ∈ frontier s by
    rwa [frontier_preimage_add, mem_preimage, add_sub_cancel] at h
  rw [frontierRadialProjection_sub]
  refine ⟨?_, fun hint ↦ ?_⟩
  · -- The points `t⁻¹ • (x - p)` with `x - p ∈ t • s` and `t` decreasing to the gauge lie in `s`.
    refine mem_closure_of_frequently_of_tendsto (b := 𝓝[≥] (gauge s (x - p)))
      (f := fun t ↦ t⁻¹ • (x - p)) ?_
      (((continuousAt_inv₀ hg.ne').smul continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds)
    rw [(nhdsGE_basis _).frequently_iff]
    intro u hu
    obtain ⟨t, ht, htu, hmem⟩ := exists_lt_of_gauge_lt hs hu
    exact ⟨t, ⟨gauge_le_of_mem ht.le hmem, htu⟩,
      (mem_smul_set_iff_inv_smul_mem₀ ht.ne' _ _).1 hmem⟩
  · -- An interior point has gauge less than one.
    have h := interior_subset_gauge_lt_one s hint
    rw [mem_ofPred_eq, ← frontierRadialProjection_sub,
      gauge_frontierRadialProjection_sub hp hb hx] at h
    exact lt_irrefl _ h

/-- The radial projection fixes the frontier of a convex neighbourhood of its centre. -/
theorem frontierRadialProjection_eq_self_of_mem_frontier (hK : Convex ℝ K) (hp : K ∈ 𝓝 p)
    (hx : x ∈ frontier K) : frontierRadialProjection K p x = x := by
  rw [frontierRadialProjection, (gauge_preimage_add_sub_eq_one_iff_mem_frontier hK hp).2 hx,
    inv_one, one_smul, add_sub_cancel]

/-- Two frontier points of a convex neighbourhood `K` of `p` on one open ray from `p` are
equal. -/
theorem _root_.Convex.eq_of_sameRay_of_mem_frontier {y z : E} (hK : Convex ℝ K) (hp : K ∈ 𝓝 p)
    (hy : y ∈ frontier K) (hz : z ∈ frontier K) (h : SameRay ℝ (y - p) (z - p)) : y = z := by
  -- The radial projection from `p` is constant along the ray and fixes both points.
  have hne {w : E} (hw : w ∈ frontier K) : w - p ≠ 0 := sub_ne_zero.2 <| by
    rintro rfl
    exact hw.2 (mem_interior_iff_mem_nhds.2 hp)
  obtain ⟨r₁, r₂, hr₁, hr₂, hyz⟩ := h.exists_pos (hne hy) (hne hz)
  have key {w : E} {r : ℝ} (hr : 0 < r) (hw : w ∈ frontier K) :
      frontierRadialProjection K p (p + r • (w - p)) = w := by
    rw [frontierRadialProjection_add_smul K p _ hr, add_sub_cancel,
      frontierRadialProjection_eq_self_of_mem_frontier hK hp hw]
  rw [← key hr₁ hy, hyz, key hr₂ hz]

/-- The radial projection is idempotent. -/
@[simp]
theorem frontierRadialProjection_frontierRadialProjection (hK : Convex ℝ K) (hp : K ∈ 𝓝 p)
    (hb : Bornology.IsBounded K) (x : E) :
    frontierRadialProjection K p (frontierRadialProjection K p x) =
      frontierRadialProjection K p x := by
  rcases eq_or_ne x p with rfl | hx
  · simp
  · exact frontierRadialProjection_eq_self_of_mem_frontier hK hp
      (frontierRadialProjection_mem_frontier hp hb hx)

/-- If `K ⊆ closedBall p R`, the radial projection of `K` from an interior point `p` takes values
in `closedBall p R`. -/
theorem norm_frontierRadialProjection_sub_le (hp : K ∈ 𝓝 p)
    (hR : K ⊆ closedBall p R) (x : E) : ‖frontierRadialProjection K p x - p‖ ≤ R := by
  rw [← dist_eq_norm, ← mem_closedBall]
  rcases eq_or_ne x p with rfl | hx
  · simpa using hR (mem_of_mem_nhds hp)
  · exact closure_minimal hR isClosed_closedBall <| frontier_subset_closure <|
      frontierRadialProjection_mem_frontier hp (isBounded_closedBall.subset hR) hx

/-- The radial projection of a bounded convex neighbourhood of `p` is continuous away from
`p`. -/
theorem continuousOn_frontierRadialProjection (hK : Convex ℝ K) (hp : K ∈ 𝓝 p)
    (hb : Bornology.IsBounded K) : ContinuousOn (frontierRadialProjection K p) {p}ᶜ := by
  have hg : Continuous (gauge ((p + ·) ⁻¹' K)) :=
    continuous_gauge (hK.translate_preimage_right p) (preimage_add_mem_nhds_zero hp)
  refine continuousOn_const.add (ContinuousOn.smul ?_ (by fun_prop))
  exact ((hg.comp (by fun_prop)).continuousOn).inv₀ fun x hx ↦ (gauge_sub_pos hp hb hx).ne'

/-- For a bounded convex neighbourhood `K` of `p`, the radial projection of `K` from `p` maps every
sphere of positive radius centred at `p` bijectively onto the frontier of `K`. -/
theorem bijOn_frontierRadialProjection_sphere (hK : Convex ℝ K) (hp : K ∈ 𝓝 p)
    (hb : Bornology.IsBounded K) (hr : 0 < r) :
    BijOn (frontierRadialProjection K p) (sphere p r) (frontier K) := by
  have hne {x : E} (hx : x ∈ sphere p r) : x ≠ p := ne_of_mem_sphere hx hr.ne'
  refine ⟨fun x hx ↦ frontierRadialProjection_mem_frontier hp hb (hne hx),
    fun x hx y hy hxy ↦ ?_, fun x hx ↦ ?_⟩
  · -- Two points of the sphere on the same ray from `p` are equal.
    have ha := inv_pos.2 (gauge_sub_pos hp hb (hne hx))
    have hb := inv_pos.2 (gauge_sub_pos hp hb (hne hy))
    rw [frontierRadialProjection_def, frontierRadialProjection_def, add_right_inj] at hxy
    rw [mem_sphere_iff_norm] at hx hy
    exact sub_left_injective <| SameRay.eq_of_norm_eq (.inr <| .inr ⟨_, _, ha, hb, hxy⟩)
      (hx.trans hy.symm)
  · -- A frontier point is the image of the point of the sphere on its ray.
    have hxp : 0 < ‖x - p‖ := norm_pos_iff.2 <| sub_ne_zero.2 <| by
      rintro rfl
      exact hx.2 (mem_interior_iff_mem_nhds.2 hp)
    refine ⟨p + (r / ‖x - p‖) • (x - p), ?_, ?_⟩
    · rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ hxp.ne']
    · rw [frontierRadialProjection_add_smul _ _ _ (by positivity), add_sub_cancel,
        frontierRadialProjection_eq_self_of_mem_frontier hK hp hx]

/-- A line through an interior point `p` of a bounded convex set `K` meets the frontier of `K` in
exactly two points. -/
theorem _root_.Convex.encard_frontier_inter_line (hK : Convex ℝ K) (hp : K ∈ 𝓝 p)
    (hb : Bornology.IsBounded K) (hx : x ≠ p) : (frontier K ∩ line[ℝ, p, x]).encard = 2 := by
  have hx' : p + -(x - p) ≠ p := by simpa [sub_eq_zero, eq_comm] using hx
  -- The two points are the projections of `x` and of its reflection in `p`.
  have heq : frontier K ∩ line[ℝ, p, x] =
      {frontierRadialProjection K p x, frontierRadialProjection K p (p + -(x - p))} := by
    ext y
    simp only [mem_inter_iff, SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq,
      AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hy, t, rfl⟩
      rw [add_comm] at hy ⊢
      rcases lt_trichotomy t 0 with ht | rfl | ht
      · right
        rw [← frontierRadialProjection_add_smul K p _ (neg_pos.2 ht), neg_smul_neg,
          frontierRadialProjection_eq_self_of_mem_frontier hK hp hy]
      · rw [zero_smul, add_zero] at hy
        exact absurd (mem_interior_iff_mem_nhds.2 hp) hy.2
      · left
        rw [← frontierRadialProjection_eq_self_of_mem_frontier hK hp hy,
          frontierRadialProjection_add_smul K p _ ht, add_sub_cancel]
    · rintro (rfl | rfl)
      · exact ⟨frontierRadialProjection_mem_frontier hp hb hx, _,
          (add_comm _ _).trans (frontierRadialProjection_def K p x).symm⟩
      · refine ⟨frontierRadialProjection_mem_frontier hp hb hx',
          -(gauge ((p + ·) ⁻¹' K) (p + -(x - p) - p))⁻¹, ?_⟩
        rw [frontierRadialProjection_def, add_comm, add_sub_cancel_left, neg_smul, smul_neg]
  rw [heq, encard_pair]
  -- They lie on opposite sides of `p`.
  intro h
  have ha := inv_pos.2 (gauge_sub_pos hp hb hx)
  have hb := inv_pos.2 (gauge_sub_pos hp hb hx')
  rw [add_sub_cancel_left p (-(x - p))] at hb
  rw [frontierRadialProjection_def, frontierRadialProjection_def, add_right_inj,
    add_sub_cancel_left p (-(x - p)), smul_neg, eq_neg_iff_add_eq_zero, ← add_smul,
    smul_eq_zero] at h
  exact h.elim (add_pos ha hb).ne' (sub_ne_zero.2 hx)

/-! ### Lipschitz bounds away from the centre -/

/-- **The Lipschitz bound of the radial projection.** If `ball p ρ ⊆ K ⊆ closedBall p R` for a
convex `K` and `ρ > 0`, the radial projection of `K` from `p` is
`R / r * (1 + R / ρ)`-Lipschitz outside `ball p r`, for every `r > 0`. -/
theorem lipschitzOnWith_frontierRadialProjection (hK : Convex ℝ K) (hρ : 0 < ρ)
    (hball : ball p ρ ⊆ K) (hR : K ⊆ closedBall p R) (hr : 0 < r) :
    LipschitzOnWith (Real.toNNReal (R / r * (1 + R / ρ))) (frontierRadialProjection K p)
      (ball p r)ᶜ := by
  have hp : K ∈ 𝓝 p := Filter.mem_of_superset (ball_mem_nhds p hρ) hball
  have hb : Bornology.IsBounded K := isBounded_closedBall.subset hR
  have hR0 : 0 ≤ R := by simpa using hR (mem_of_mem_nhds hp)
  set g := gauge ((p + ·) ⁻¹' K)
  -- Points outside `ball p r` are at distance at least `r` from `p`.
  have hfar : ∀ y ∈ (ball p r)ᶜ, r ≤ ‖y - p‖ := fun y hy ↦ by
    simpa [dist_eq_norm] using hy
  have hgpos : ∀ y ∈ (ball p r)ᶜ, 0 < g (y - p) := fun y hy ↦
    gauge_sub_pos hp hb (sub_ne_zero.1 (norm_pos_iff.1 (hr.trans_le (hfar y hy))))
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  have hgx := hgpos x hx
  have hgy := hgpos y hy
  set a := (g (x - p))⁻¹
  set b := (g (y - p))⁻¹
  have ha : 0 ≤ a := inv_nonneg.2 hgx.le
  -- `ψ x - ψ y = a (u - v) + a (g v - g u) (b v)` with `u = x - p`, `v = y - p`.
  have hsplit : frontierRadialProjection K p x - frontierRadialProjection K p y =
      a • (x - y) + (a * (g (y - p) - g (x - p))) • (b • (y - p)) := by
    have hab : a * (g (y - p) - g (x - p)) * b = a - b := by
      simp only [a, b]
      field_simp
    rw [frontierRadialProjection, frontierRadialProjection, smul_smul, hab]
    simp only [sub_smul, smul_sub]
    abel
  rw [dist_eq_norm, hsplit, Real.coe_toNNReal _ (by positivity), dist_eq_norm]
  have hdiff : |g (y - p) - g (x - p)| ≤ ‖x - y‖ / ρ := by
    simpa [Real.dist_eq, dist_eq_norm, div_eq_inv_mul, norm_sub_rev x y, hρ.le] using
      (hK.lipschitzWith_gauge_preimage_add (Real.toNNReal_pos.2 hρ)
        (by simpa [hρ.le] using hball)).dist_le_mul (y - p) (x - p)
  calc ‖a • (x - y) + (a * (g (y - p) - g (x - p))) • (b • (y - p))‖
      ≤ a * ‖x - y‖ + a * |g (y - p) - g (x - p)| * R := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_of_nonneg ha]
        · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg ha,
            ← frontierRadialProjection_sub]
          gcongr
          exact norm_frontierRadialProjection_sub_le hp hR y
    _ ≤ a * ‖x - y‖ + a * (‖x - y‖ / ρ) * R := by gcongr
    _ = a * (1 + R / ρ) * ‖x - y‖ := by ring
    _ ≤ R / r * (1 + R / ρ) * ‖x - y‖ := by
        gcongr
        -- `a = (g (x - p))⁻¹ ≤ R / ‖x - p‖ ≤ R / r`, where `R > 0` as `ψ x ≠ p`.
        have hRpos : 0 < R := (norm_frontierRadialProjection_sub_le hp hR x).trans_lt' <| by
          rw [frontierRadialProjection_sub, norm_smul]
          exact mul_pos (norm_pos_iff.2 (inv_ne_zero hgx.ne')) (hr.trans_le (hfar x hx))
        rw [inv_le_comm₀ hgx (by positivity), inv_div]
        exact (div_le_div_of_nonneg_right (hfar x hx) hR0).trans
          (le_gauge_preimage_add_of_subset_closedBall hp hR)

/-- **The local Lipschitz bound of the radial projection.** If `ball p ρ ⊆ K ⊆ closedBall p R` for
a convex `K` and `ρ > 0`, then near every `x ≠ p`, on `ball x (‖x - p‖ / 2)`, the radial projection
of `K` from `p` is Lipschitz with constant `2 R (1 + R / ρ) / ‖x - p‖`. -/
theorem lipschitzOnWith_frontierRadialProjection_ball (hK : Convex ℝ K) (hρ : 0 < ρ)
    (hball : ball p ρ ⊆ K) (hR : K ⊆ closedBall p R) (hx : x ≠ p) :
    LipschitzOnWith (Real.toNNReal (2 * R * (1 + R / ρ) / ‖x - p‖)) (frontierRadialProjection K p)
      (ball x (‖x - p‖ / 2)) := by
  have hd : 0 < ‖x - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  have hsub : ball x (‖x - p‖ / 2) ⊆ (ball p (‖x - p‖ / 2))ᶜ := fun y hy ↦ by
    rw [mem_ball, dist_comm, dist_eq_norm] at hy
    rw [mem_compl_iff, mem_ball, not_lt, dist_eq_norm]
    linarith [norm_sub_le_norm_sub_add_norm_sub x y p]
  have h := (lipschitzOnWith_frontierRadialProjection hK hρ hball hR (half_pos hd)).mono hsub
  convert h using 3
  field_simp

/-- The radial projection of a bounded convex neighbourhood of `p` is locally Lipschitz away from
`p`. -/
theorem locallyLipschitzOn_frontierRadialProjection (hK : Convex ℝ K) (hp : K ∈ 𝓝 p)
    (hb : Bornology.IsBounded K) : LocallyLipschitzOn {p}ᶜ (frontierRadialProjection K p) := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hp
  obtain ⟨R, hR⟩ := hb.subset_closedBall p
  intro x hx
  have hd : 0 < ‖x - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  exact ⟨_, ball x (‖x - p‖ / 2), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (half_pos hd)),
    lipschitzOnWith_frontierRadialProjection_ball hK hρ hball hR hx⟩

/-- Near a frontier point `z` of a convex neighbourhood `K` of `p`, the gauge centred at `p` tends
to one, and the radial projection from `p` has values in the frontier and tends to `z`. The set
`K` need not be bounded. -/
private theorem tendsto_frontierRadialProjection (hK : Convex ℝ K) (hp : K ∈ 𝓝 p) {z : E}
    (hz : z ∈ frontier K) :
    Tendsto (fun x ↦ gauge ((p + ·) ⁻¹' K) (x - p)) (𝓝 z) (𝓝 1) ∧
      Tendsto (frontierRadialProjection K p) (𝓝 z) (𝓝[frontier K] z) := by
  have hgauge : Tendsto (fun x ↦ gauge ((p + ·) ⁻¹' K) (x - p)) (𝓝 z) (𝓝 1) := by
    rw [← (gauge_preimage_add_sub_eq_one_iff_mem_frontier hK hp).2 hz]
    exact ((continuous_gauge (hK.translate_preimage_right p)
      (preimage_add_mem_nhds_zero hp)).comp (continuous_sub_right p)).tendsto z
  refine ⟨hgauge, tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩⟩
  · have h : Tendsto (fun x ↦ p + (gauge ((p + ·) ⁻¹' K) (x - p))⁻¹ • (x - p)) (𝓝 z)
        (𝓝 (p + (1 : ℝ)⁻¹ • (z - p))) :=
      ((hgauge.inv₀ one_ne_zero).smul (tendsto_id.sub_const p)).const_add p
    simpa [← frontierRadialProjection_def] using h
  · filter_upwards [hgauge.eventually_const_lt one_pos] with x hx
    rw [← gauge_preimage_add_sub_eq_one_iff_mem_frontier hK hp, frontierRadialProjection_sub,
      gauge_smul_of_nonneg (inv_nonneg.2 hx.le), smul_eq_mul, inv_mul_cancel₀ hx.ne']

/-- **A uniform upper bound near the frontier for convex functions.** Let `K` be a convex
neighbourhood of `p`, and let `g` be upper semicontinuous along the frontier of `K` at a frontier
point `z`. For every `c > g z`, all functions convex on the closure of `K`, at most `M` at `p` and
at most `g` on the frontier are less than `c` on a common neighbourhood of `z` in the closure of
`K`. -/
theorem eventually_forall_convexOn_lt {g : E → ℝ} {z : E} {M c : ℝ} (hK : Convex ℝ K)
    (hp : K ∈ 𝓝 p) (hz : z ∈ frontier K) (hg : UpperSemicontinuousWithinAt g (frontier K) z)
    (hc : g z < c) :
    ∀ᶠ x in 𝓝[closure K] z, ∀ w : E → ℝ, ConvexOn ℝ (closure K) w → w p ≤ M →
      (∀ y ∈ frontier K, w y ≤ g y) → w x < c := by
  obtain ⟨hgauge, hproj⟩ := tendsto_frontierRadialProjection hK hp hz
  obtain ⟨c', hzc', hc'⟩ := exists_between hc
  have hlim : Tendsto (fun x ↦ gauge ((p + ·) ⁻¹' K) (x - p) * c' +
      (1 - gauge ((p + ·) ⁻¹' K) (x - p)) * M) (𝓝 z) (𝓝 c') := by
    simpa using (hgauge.mul_const c').add
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hgauge).mul_const M)
  filter_upwards [nhdsWithin_le_nhds (hlim.eventually_lt_const hc'),
    nhdsWithin_le_nhds (hproj.eventually (hg c' hzc')),
    nhdsWithin_le_nhds (hgauge.eventually_const_lt one_pos),
    nhdsWithin_le_nhds (tendsto_nhdsWithin_iff.1 hproj).2, self_mem_nhdsWithin]
    with x hx hxg ht0 hxf hxK w hw hwp hwg
  set t := gauge ((p + ·) ⁻¹' K) (x - p) with ht
  have ht1 : t ≤ 1 := (gauge_preimage_add_sub_le_one_iff_mem_closure hK hp).2 hxK
  have hcomb : t • frontierRadialProjection K p x + (1 - t) • p = x := by
    rw [frontierRadialProjection_def, ← ht, smul_add, smul_inv_smul₀ ht0.ne', sub_smul, one_smul]
    abel
  have h := hw.2 (frontier_subset_closure hxf) (subset_closure (mem_of_mem_nhds hp)) ht0.le
    (sub_nonneg.2 ht1) (add_sub_cancel t 1)
  rw [hcomb, smul_eq_mul, smul_eq_mul] at h
  refine h.trans_lt (lt_of_le_of_lt ?_ hx)
  gcongr
  exact (hwg _ hxf).trans hxg.le

end TauCeti
