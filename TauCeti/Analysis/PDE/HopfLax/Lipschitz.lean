/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Lipschitz
public import TauCeti.Analysis.PDE.HopfLax.Basic
import TauCeti.Analysis.Convex.Superlinear
import TauCeti.Topology.EMetricSpace.Lipschitz

/-!
# The Hopf–Lax formula for Lipschitz initial data

For a Lagrangian `L : E → ℝ` and a `K`-Lipschitz initial datum `g : E → ℝ` on a real normed space,
this file studies the Hopf–Lax value

`u (t, x) = inf_y (g y + t L ((x - y) / t))`, `t > 0`,

of `TauCeti.hopfLax`. The datum `g` need not be bounded below. Instead the Lagrangian is assumed
to grow at least with slope `K`: `K ‖w‖ - M ≤ L w` for all `w`. Then the decrease of `g` along a
path is paid for by its cost, every penalized value at `(t, x)` is at least `g x - t M`, and the
infimum is finite. This bound below on the penalized values is the hypothesis of the general
lemmas of `TauCeti.Analysis.PDE.HopfLax.Basic` (`TauCeti.hopfLax_le`, `TauCeti.le_hopfLax_iff`,
`TauCeti.hopfLax_le_add_mul`, `TauCeti.hopfLax_mono`, `TauCeti.hopfLax_add_const`, the contraction
`TauCeti.abs_hopfLax_sub_hopfLax_le` and the subsolution inequality
`TauCeti.hopfLax_add_add_smul_le`), which therefore apply to Lipschitz data. When `L` is the
Legendre transform of a Hamiltonian `H` that is at most `M` on the closed ball of radius `K`, this
growth is `TauCeti.mul_norm_sub_le_legendreTransformToReal`.

Under this growth condition `u` is an honest infimum and has the properties that make it the
candidate solution of `∂ₜ u + H (∇ₓ u) = 0`, `u (0, ·) = g`, for the convex conjugate `H` of a
convex `L`:

* `g x - t M ≤ u (t, x) ≤ g x + t L 0`, so `|u (t, x) - g x| ≤ t max M (L 0)` and `u (t, ·) → g`
  uniformly as `t → 0⁺`;
* `u (t, ·)` is `K`-Lipschitz;
* the semigroup property `u (s + t, ·) = hopfLax L (u (s, ·)) t` for `s, t > 0` and convex `L`;
* `u (·, x)` is Lipschitz on `t > 0` with constant `max M (L 0)`, so `u` is Lipschitz on the
  open half-space `t > 0` of `ℝ × E`;
* by the general lemmas, the formula is monotone in the datum and the Lagrangian, commutes with
  adding constants to the datum, and is a contraction for the supremum distance of data;
* on a proper space, the infimum is attained if `L` is lower semicontinuous and grows at least
  linearly with slope strictly greater than `K`.

## Main results

* `LipschitzWith.bddBelow_range_hopfLax_penalty`: the penalized values are bounded below, so the
  general lemmas of `TauCeti.Analysis.PDE.HopfLax.Basic` apply.
* `LipschitzWith.sub_mul_le_hopfLax`, `LipschitzWith.abs_hopfLax_sub_le`: the bounds
  `g x - t M ≤ u (t, x) ≤ g x + t L 0`.
* `LipschitzWith.lipschitzWith_hopfLax`: `u (t, ·)` is `K`-Lipschitz.
* `LipschitzWith.hopfLax_hopfLax`: the semigroup property.
* `LipschitzWith.abs_hopfLax_sub_hopfLax_le_mul`, `LipschitzWith.lipschitzOnWith_uncurry_hopfLax`,
  `LipschitzWith.lipschitzOnWith_uncurry_update_hopfLax`:
  Lipschitz continuity in time, jointly in space and time on `t > 0`, and on `[0, ∞) × E` when
  extended by the datum at time `0`.
* `LipschitzWith.exists_isMinOn_hopfLax_of_mul_norm_sub_le`: attainment under linear growth.
* `LipschitzWith.exists_isMinOn_hopfLax`: attainment for superlinear Lagrangians.
* `LipschitzWith.dist_le_of_isMinOn_hopfLax`: a uniform bound on minimizing velocities.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics 19,
  American Mathematical Society 2010, §3.3.2, Lemmas 1 and 2.
-/

public section

noncomputable section

open Set Filter Function
open scoped NNReal Topology

namespace TauCeti

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {L g : E → ℝ} {K : ℝ≥0}
  {M s t h : ℝ}

/-- For a Lipschitz datum, the infimum defining the Hopf–Lax value is bounded below at every point
as soon as it is bounded below at one. -/
theorem _root_.LipschitzWith.bddBelow_range_hopfLax_penalty_of_bddBelow
    (hg : LipschitzWith K g) {x₀ : E}
    (h : BddBelow (range fun y ↦ g y + t * L (t⁻¹ • (x₀ - y)))) (x : E) :
    BddBelow (range fun y ↦ g y + t * L (t⁻¹ • (x - y))) := by
  -- Translating the competitor keeps the Lagrangian fixed and changes only the datum.
  obtain ⟨m, hm⟩ := h
  refine ⟨m - K * ‖x₀ - x‖, ?_⟩
  rintro _ ⟨y, rfl⟩
  have h₁ := hm ⟨y + (x₀ - x), rfl⟩
  have he : x₀ - (y + (x₀ - x)) = x - y := by abel
  have h₂ := hg.dist_le_mul (y + (x₀ - x)) y
  rw [dist_self_add_left, Real.dist_eq] at h₂
  simp only [he] at h₁
  dsimp only
  linarith [le_abs_self (g (y + (x₀ - x)) - g y)]

/-- If the infimum defining the Hopf–Lax value of a Lipschitz datum is unbounded below at one
point, the value is `0` everywhere. -/
theorem _root_.LipschitzWith.hopfLax_eq_zero_of_not_bddBelow (hg : LipschitzWith K g) {x₀ : E}
    (h : ¬BddBelow (range fun y ↦ g y + t * L (t⁻¹ • (x₀ - y)))) : hopfLax L g t = 0 :=
  funext fun x ↦ by
    rw [hopfLax_def, Pi.zero_apply]
    exact Real.iInf_of_not_bddBelow fun hb ↦
      h (hg.bddBelow_range_hopfLax_penalty_of_bddBelow hb x₀)

/-- If `L` grows at least with slope `K'`, the penalized values of a `K`-Lipschitz datum at
`(t, x)` satisfy `g x + (K' - K) ‖x - y‖ - t M ≤ g y + t L (t⁻¹ (x - y))`: the decrease of `g` from
`x` to `y` is paid for by the cost, with `(K' - K) ‖x - y‖` to spare. -/
private theorem add_mul_sub_mul_le_penalty_of_lipschitzWith {K' : ℝ} (hg : LipschitzWith K g)
    (hL : ∀ w, K' * ‖w‖ - M ≤ L w) (ht : 0 < t) (x y : E) :
    g x + (K' - K) * ‖x - y‖ - t * M ≤ g y + t * L (t⁻¹ • (x - y)) := by
  have hgxy := hg.le_add_mul x y
  have hLxy := mul_le_mul_of_nonneg_left (hL (t⁻¹ • (x - y))) ht.le
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht.le)] at hLxy
  have hcost : t * (K' * (t⁻¹ * ‖x - y‖) - M) = K' * ‖x - y‖ - t * M := by
    field_simp
  rw [dist_eq_norm] at hgxy
  linarith

/-- If `L` grows at least with slope `K`, every penalized value of a `K`-Lipschitz datum at
`(t, x)` is at least `g x - t M`. -/
private theorem sub_mul_le_penalty_of_lipschitzWith (hg : LipschitzWith K g)
    (hL : ∀ w, K * ‖w‖ - M ≤ L w) (ht : 0 < t) (x y : E) :
    g x - t * M ≤ g y + t * L (t⁻¹ • (x - y)) := by
  simpa using add_mul_sub_mul_le_penalty_of_lipschitzWith hg hL ht x y

/-- For a `K`-Lipschitz datum and a Lagrangian growing at least with slope `K`, the penalized
values at `(t, x)`, `t > 0`, are bounded below, so that the general lemmas on `TauCeti.hopfLax`
apply. -/
theorem _root_.LipschitzWith.bddBelow_range_hopfLax_penalty (hg : LipschitzWith K g)
    (hL : ∀ w, K * ‖w‖ - M ≤ L w) (ht : 0 < t) (x : E) :
    BddBelow (range fun y ↦ g y + t * L (t⁻¹ • (x - y))) :=
  ⟨g x - t * M, forall_mem_range.2 (sub_mul_le_penalty_of_lipschitzWith hg hL ht x)⟩

/-- For a `K`-Lipschitz datum and a Lagrangian with `K ‖w‖ - M ≤ L w`, the Hopf–Lax value at a time
`t > 0` is at least `g x - t M`. -/
theorem _root_.LipschitzWith.sub_mul_le_hopfLax (hg : LipschitzWith K g)
    (hL : ∀ w, K * ‖w‖ - M ≤ L w) (ht : 0 < t) (x : E) : g x - t * M ≤ hopfLax L g t x :=
  le_hopfLax (sub_mul_le_penalty_of_lipschitzWith hg hL ht x)

/-- For a `K`-Lipschitz datum and a Lagrangian with `K ‖w‖ - M ≤ L w`, the Hopf–Lax value at a time
`t > 0` differs from the datum by at most `t max M (L 0)`. -/
theorem _root_.LipschitzWith.abs_hopfLax_sub_le (hg : LipschitzWith K g)
    (hL : ∀ w, K * ‖w‖ - M ≤ L w) (ht : 0 < t) (x : E) :
    |hopfLax L g t x - g x| ≤ t * max M (L 0) := by
  have hM := mul_le_mul_of_nonneg_left (le_max_left M (L 0)) ht.le
  have hL0 := mul_le_mul_of_nonneg_left (le_max_right M (L 0)) ht.le
  rw [abs_sub_le_iff]
  constructor <;> linarith [hg.sub_mul_le_hopfLax hL ht x,
    hopfLax_le_add_mul (hg.bddBelow_range_hopfLax_penalty hL ht x)]

/-- For a `K`-Lipschitz datum and a Lagrangian growing at least with slope `K`, the Hopf–Lax value
at a time `t > 0` is `K`-Lipschitz in space. -/
theorem _root_.LipschitzWith.lipschitzWith_hopfLax (hg : LipschitzWith K g)
    (hL : ∀ w, K * ‖w‖ - M ≤ L w) (ht : 0 < t) : LipschitzWith K (hopfLax L g t) := by
  refine LipschitzWith.of_le_add_mul K fun x x' ↦ ?_
  rw [← sub_le_iff_le_add]
  -- Paths ending at `x'` are translated by `x - x'` into paths ending at `x`, with the same cost.
  refine le_hopfLax fun y ↦ ?_
  have hx := hopfLax_le (hg.bddBelow_range_hopfLax_penalty hL ht x) (y + (x - x'))
  have hg' := hg.le_add_mul (y + (x - x')) y
  rw [show x - (y + (x - x')) = x' - y by abel] at hx
  rw [dist_eq_norm, show y + (x - x') - y = x - x' by abel, ← dist_eq_norm] at hg'
  linarith

/-- **The semigroup property of the Hopf–Lax formula.** For a `K`-Lipschitz datum and a convex
Lagrangian growing at least with slope `K`, solving up to time `s > 0` and then for a further time
`t > 0` from the result is solving up to time `s + t`. -/
theorem _root_.LipschitzWith.hopfLax_hopfLax (hg : LipschitzWith K g)
    (hL : ∀ w, K * ‖w‖ - M ≤ L w) (hLc : ConvexOn ℝ univ L) (hs : 0 < s) (ht : 0 < t) :
    hopfLax L (hopfLax L g s) t = hopfLax L g (s + t) := by
  funext x
  refine le_antisymm (le_hopfLax fun z ↦ ?_) (le_hopfLax fun y ↦ ?_)
  · -- Split the straight path from `z` to `x` at the point `y` it reaches at time `s`; both pieces
    -- have the velocity `(s + t)⁻¹ (x - z)` of the whole path.
    set y := z + (s / (s + t)) • (x - z)
    have hst : s + t ≠ 0 := (add_pos hs ht).ne'
    have hy₁ : s⁻¹ • (y - z) = (s + t)⁻¹ • (x - z) := by
      simp only [y, add_sub_cancel_left, smul_smul]
      congr 1
      field_simp
    have hy₂ : t⁻¹ • (x - y) = (s + t)⁻¹ • (x - z) := by
      simp only [y]
      match_scalars <;> field_simp <;> ring
    have h₁ := hopfLax_le
      ((hg.lipschitzWith_hopfLax hL hs).bddBelow_range_hopfLax_penalty hL ht x) y
    have h₂ := hopfLax_le (hg.bddBelow_range_hopfLax_penalty hL hs y) z
    rw [hy₂] at h₁
    rw [hy₁] at h₂
    linarith
  · have h := hopfLax_add_add_smul_le (x := y) (w := t⁻¹ • (x - y))
      (hg.bddBelow_range_hopfLax_penalty hL (add_pos hs ht) _) hLc hs ht.le
    rwa [smul_inv_smul₀ ht.ne', add_sub_cancel] at h

/-- For a `K`-Lipschitz datum and a convex Lagrangian with `K ‖w‖ - M ≤ L w`, the Hopf–Lax value
is Lipschitz in time on `t > 0` with constant `max M (L 0)`. -/
theorem _root_.LipschitzWith.abs_hopfLax_sub_hopfLax_le_mul (hg : LipschitzWith K g)
    (hL : ∀ w, K * ‖w‖ - M ≤ L w) (hLc : ConvexOn ℝ univ L) (hs : 0 < s) (ht : 0 < t)
    (x : E) : |hopfLax L g t x - hopfLax L g s x| ≤ max M (L 0) * |t - s| := by
  wlog hst : s ≤ t generalizing s t
  · rw [abs_sub_comm, abs_sub_comm t]
    exact this ht hs (le_of_not_ge hst)
  rcases hst.eq_or_lt with rfl | hlt
  · simp
  -- By the semigroup property, `u (t, ·)` is the Hopf–Lax value of `u (s, ·)` at time `t - s`.
  have hts : 0 < t - s := sub_pos.2 hlt
  have h := (hg.lipschitzWith_hopfLax hL hs).abs_hopfLax_sub_le hL hts x
  rw [abs_of_pos hts, mul_comm]
  rwa [hg.hopfLax_hopfLax hL hLc hs hts, add_sub_cancel] at h

/-- **The Hopf–Lax value of Lipschitz data is Lipschitz in space and time.** For a `K`-Lipschitz
datum and a convex Lagrangian with `K ‖w‖ - M ≤ L w`, the Hopf–Lax value is Lipschitz on the open
half-space `t > 0` of `ℝ × E`, with constant `K + max M (L 0)`. -/
theorem _root_.LipschitzWith.lipschitzOnWith_uncurry_hopfLax (hg : LipschitzWith K g)
    (hL : ∀ w, K * ‖w‖ - M ≤ L w) (hLc : ConvexOn ℝ univ L) :
    LipschitzOnWith (Real.toNNReal (K + max M (L 0))) (uncurry (hopfLax L g))
      (Ioi 0 ×ˢ univ) := by
  refine LipschitzOnWith.of_le_add_mul' _ fun p hp q hq ↦ ?_
  obtain ⟨t, x⟩ := p
  obtain ⟨s, y⟩ := q
  simp only [mem_prod, mem_Ioi, mem_univ, and_true] at hp hq
  -- The constant `max M (L 0)` is nonnegative because `-M ≤ L 0`.
  have hC : 0 ≤ max M (L 0) := by
    have h0 := hL 0
    rw [norm_zero, mul_zero, zero_sub] at h0
    linarith [le_max_left M (L 0), le_max_right M (L 0)]
  have hx := (hg.lipschitzWith_hopfLax hL hp).le_add_mul x y
  have hts := (le_abs_self _).trans (hg.abs_hopfLax_sub_hopfLax_le_mul hL hLc hq hp y)
  have hd₁ : dist x y ≤ dist (t, x) (s, y) := by
    rw [Prod.dist_eq]
    exact le_max_right _ _
  have hd₂ : |t - s| ≤ dist (t, x) (s, y) := by
    rw [Prod.dist_eq, ← Real.dist_eq]
    exact le_max_left _ _
  simp only [uncurry_apply_pair]
  linarith [mul_le_mul_of_nonneg_left hd₁ K.coe_nonneg, mul_le_mul_of_nonneg_left hd₂ hC]

/-- **The Hopf–Lax value is Lipschitz up to time `0`.** For a `K`-Lipschitz datum `g` and a convex
Lagrangian with `K ‖w‖ - M ≤ L w`, the Hopf–Lax value extended by `g` at time `0` is Lipschitz on
`[0, ∞) × E`, with constant `K + max M (L 0)`. -/
theorem _root_.LipschitzWith.lipschitzOnWith_uncurry_update_hopfLax (hg : LipschitzWith K g)
    (hL : ∀ w, K * ‖w‖ - M ≤ L w) (hLc : ConvexOn ℝ univ L) :
    LipschitzOnWith (Real.toNNReal (K + max M (L 0))) (uncurry (update (hopfLax L g) 0 g))
      (Ici 0 ×ˢ univ) := by
  have hpos : LipschitzOnWith (Real.toNNReal (K + max M (L 0)))
      (uncurry (update (hopfLax L g) 0 g)) (Ioi 0 ×ˢ univ) := fun p hp q hq ↦ by
    simp only [uncurry_def, update_of_ne hp.1.ne', update_of_ne hq.1.ne']
    exact hg.lipschitzOnWith_uncurry_hopfLax hL hLc hp hq
  have hcl : closure (Ioi (0 : ℝ) ×ˢ (univ : Set E)) = Ici 0 ×ˢ univ := by
    rw [closure_prod_eq, closure_Ioi, closure_univ]
  rw [← hcl]
  refine hpos.closure_of_continuousWithinAt fun ⟨t, x⟩ hp ↦ ?_
  have ht : t = 0 := by
    rw [hcl] at hp
    exact le_antisymm (not_lt.1 fun h ↦ hp.2 ⟨h, mem_univ x⟩) hp.1.1
  subst ht
  rw [ContinuousWithinAt, uncurry_apply_pair, update_self]
  have hgx : Tendsto (fun q : ℝ × E ↦ g q.2) (𝓝[Ioi 0 ×ˢ univ] (0, x)) (𝓝 (g x)) :=
    (hg.continuous.comp continuous_snd).continuousWithinAt
  refine hgx.congr_dist
    (squeeze_zero' (g := fun q : ℝ × E ↦ q.1 * max M (L 0))
      (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ ?_)
  · filter_upwards [self_mem_nhdsWithin] with q hq
    simp only [uncurry_def, update_of_ne hq.1.ne']
    rw [dist_comm, Real.dist_eq]
    exact hg.abs_hopfLax_sub_le hL hq.1 q.2
  · have hfst : Tendsto (fun q : ℝ × E ↦ q.1 * max M (L 0)) (𝓝[Ioi 0 ×ˢ univ] (0, x))
        (𝓝 (0 * max M (L 0))) :=
      (continuous_fst.mul continuous_const).continuousWithinAt
    simpa using hfst

/-- **Attainment in the Hopf–Lax formula.** On a proper space, the infimum at time `t > 0`
is attained if the lower semicontinuous Lagrangian grows at least linearly with slope
greater than the Lipschitz constant of the datum. -/
theorem _root_.LipschitzWith.exists_isMinOn_hopfLax_of_mul_norm_sub_le [ProperSpace E]
    (hg : LipschitzWith K g) (hLc : LowerSemicontinuous L) {K' : ℝ}
    (hK : (K : ℝ) < K') (hL : ∀ w, K' * ‖w‖ - M ≤ L w) (ht : 0 < t)
    (x : E) : ∃ y, IsMinOn (fun z ↦ g z + t * L (t⁻¹ • (x - z))) univ y ∧
      hopfLax L g t x = g y + t * L (t⁻¹ • (x - y)) := by
  let f := fun z ↦ g z + t * L (t⁻¹ • (x - z))
  have hf : LowerSemicontinuous f :=
    hg.continuous.lowerSemicontinuous.add <|
      (continuous_const.mul continuous_id).comp_lowerSemicontinuous
        (hLc.comp (continuous_const.smul (continuous_const.sub continuous_id)))
        (fun _ _ h ↦ mul_le_mul_of_nonneg_left h ht.le)
  have hcoe : Tendsto f (cocompact E) atTop := by
    refine tendsto_atTop_mono (fun z ↦ ?_)
      (tendsto_atTop_add_const_left _ (g x - t * M)
        ((tendsto_dist_left_cocompact_atTop x).const_mul_atTop (sub_pos.mpr hK)))
    rw [dist_eq_norm, sub_add_eq_add_sub]
    exact add_mul_sub_mul_le_penalty_of_lipschitzWith hg hL ht x z
  obtain ⟨s, hs, hfar⟩ := mem_cocompact.1 (hcoe.eventually_ge_atTop (f x))
  obtain ⟨y, _, hmin⟩ := (hf.lowerSemicontinuousOn _).exists_isMinOn
    (insert_nonempty x s) (hs.insert x)
  have hy (z : E) : f y ≤ f z := by
    by_cases hz : z ∈ s
    · exact hmin (Or.inr hz)
    · exact (hmin (Or.inl rfl)).trans (hfar hz)
  refine ⟨y, isMinOn_univ_iff.2 hy, le_antisymm
    (hopfLax_le ⟨_, forall_mem_range.2 hy⟩ y)
    (le_hopfLax hy)⟩

/-- On a proper space, a lower semicontinuous superlinear Lagrangian ensures attainment
of the Hopf–Lax infimum for every Lipschitz datum at positive times. -/
theorem _root_.LipschitzWith.exists_isMinOn_hopfLax [ProperSpace E] (hg : LipschitzWith K g)
    (hLc : LowerSemicontinuous L) (hLs : Tendsto (fun w ↦ L w / ‖w‖) (cocompact E) atTop)
    (ht : 0 < t) (x : E) : ∃ y, IsMinOn (fun z ↦ g z + t * L (t⁻¹ • (x - z))) univ y ∧
      hopfLax L g t x = g y + t * L (t⁻¹ • (x - y)) := by
  obtain ⟨M, hM⟩ := hLc.exists_forall_mul_norm_sub_le_of_superlinear hLs ((K : ℝ) + 1)
  exact hg.exists_isMinOn_hopfLax_of_mul_norm_sub_le hLc (lt_add_one _) hM ht x

/-- If `L w ≥ K' * ‖w‖ - M` with `K'` greater than the Lipschitz constant `K` of the datum,
every Hopf–Lax minimizer lies within distance `t * ((M + L 0) / (K' - K))` of its endpoint. -/
theorem _root_.LipschitzWith.dist_le_of_isMinOn_hopfLax {K' : ℝ} {x y : E}
    (hg : LipschitzWith K g) (hK : (K : ℝ) < K') (hL : ∀ w, K' * ‖w‖ - M ≤ L w)
    (ht : 0 < t) (hy : IsMinOn (fun a ↦ g a + t * L (t⁻¹ • (x - a))) univ y) :
    dist y x ≤ t * ((M + L 0) / (K' - K)) := by
  have hlo := add_mul_sub_mul_le_penalty_of_lipschitzWith hg hL ht x y
  have hhi := isMinOn_univ_iff.1 hy x
  rw [sub_self, smul_zero] at hhi
  rw [dist_comm, dist_eq_norm, ← mul_div_assoc, le_div_iff₀ (sub_pos.mpr hK)]
  linarith

end TauCeti
