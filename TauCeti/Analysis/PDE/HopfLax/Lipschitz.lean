/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Lipschitz
public import TauCeti.Analysis.PDE.HopfLax.Basic
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Convex.Superlinear

/-!
# The Hopf–Lax formula for Lipschitz initial data

For a Lagrangian `L : E → ℝ` and a `K`-Lipschitz initial datum `g : E → ℝ` on a real normed space,
this file studies the Hopf–Lax value

`u (t, x) = inf_y (g y + t L ((x - y) / t))`, `t > 0`,

of `TauCeti.hopfLax`. The datum `g` need not be bounded below, so the lemmas of
`TauCeti.Analysis.PDE.HopfLax.Basic` do not apply directly. Instead the Lagrangian is assumed to
grow at least with slope `K`: `K ‖w‖ - M ≤ L w` for all `w`. Then the decrease of `g` along a
path is paid for by its cost, every penalized value at `(t, x)` is at least `g x - t M`, and the
infimum is finite. When `L` is the Legendre transform of a Hamiltonian `H` that is at most `M` on
the closed ball of radius `K`, this growth is `TauCeti.mul_norm_sub_le_legendreTransformToReal`.

Under this growth condition `u` is an honest infimum and has the properties that make it the
candidate solution of `∂ₜ u + H (∇ₓ u) = 0`, `u (0, ·) = g`, for the convex conjugate `H` of a
convex `L`:

* `g x - t M ≤ u (t, x) ≤ g x + t L 0`, so `|u (t, x) - g x| ≤ t max M (L 0)` and `u (t, ·) → g`
  uniformly as `t → 0⁺`;
* `u (t, ·)` is `K`-Lipschitz;
* the semigroup property `u (s + t, ·) = hopfLax L (u (s, ·)) t` for `s, t > 0` and convex `L`;
* `u (·, x)` is Lipschitz on `t > 0` with constant `max M (L 0)`, so `u` is Lipschitz on the
  open half-space `t > 0` of `ℝ × E`;
* the formula is monotone in the datum and the Lagrangian, commutes with adding constants to the
  datum, and is a contraction for the supremum distance of data;
* on a proper space, for a continuous superlinear Lagrangian, the infimum is attained.

## Main results

* `LipschitzWith.hopfLax_le`, `LipschitzWith.le_hopfLax_iff`: the Hopf–Lax value is the greatest
  lower bound of the penalized values.
* `LipschitzWith.sub_mul_le_hopfLax`, `LipschitzWith.hopfLax_le_add_mul`,
  `LipschitzWith.abs_hopfLax_sub_le`: the bounds `g x - t M ≤ u (t, x) ≤ g x + t L 0`.
* `LipschitzWith.lipschitzWith_hopfLax`: `u (t, ·)` is `K`-Lipschitz.
* `LipschitzWith.hopfLax_add_add_smul_le`: the subsolution inequality
  `u (t + h, x + h w) ≤ u (t, x) + h L w` for convex `L`.
* `LipschitzWith.hopfLax_hopfLax`: the semigroup property.
* `LipschitzWith.abs_hopfLax_sub_hopfLax_le_mul`, `LipschitzWith.lipschitzOnWith_uncurry_hopfLax`:
  Lipschitz continuity in time and jointly in space and time on `t > 0`.
* `LipschitzWith.hopfLax_mono`, `LipschitzWith.hopfLax_add_const`,
  `LipschitzWith.abs_hopfLax_sub_hopfLax_le`: monotonicity, constants and contraction.
* `LipschitzWith.exists_isMinOn_hopfLax`: attainment of the infimum.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics 19,
  American Mathematical Society 2010, §3.3.2, Lemmas 1 and 2.
-/

public section

noncomputable section

open Set Filter Function
open scoped NNReal

namespace TauCeti

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {L g : E → ℝ} {K : ℝ≥0}
  {M s t h : ℝ}

/-- If `L` grows at least with slope `K`, every penalized value of a `K`-Lipschitz datum at
`(t, x)` is at least `g x - t M`: the decrease of `g` from `x` to `y` is paid for by the cost. -/
private theorem sub_mul_le_penalty_of_lipschitzWith (hg : LipschitzWith K g)
    (hL : ∀ w, K * ‖w‖ - M ≤ L w) (ht : 0 < t) (x y : E) :
    g x - t * M ≤ g y + t * L (t⁻¹ • (x - y)) := by
  have hgxy := hg.le_add_mul x y
  have hLxy := mul_le_mul_of_nonneg_left (hL (t⁻¹ • (x - y))) ht.le
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht.le)] at hLxy
  have hcost : t * (K * (t⁻¹ * ‖x - y‖) - M) = K * ‖x - y‖ - t * M := by
    field_simp
  rw [dist_eq_norm] at hgxy
  linarith

/-- Under the same hypotheses the penalized values at `(t, x)` are bounded below. -/
private theorem bddBelow_range_penalty_of_lipschitzWith (hg : LipschitzWith K g)
    (hL : ∀ w, K * ‖w‖ - M ≤ L w) (ht : 0 < t) (x : E) :
    BddBelow (range fun y ↦ g y + t * L (t⁻¹ • (x - y))) :=
  ⟨g x - t * M, forall_mem_range.2 (sub_mul_le_penalty_of_lipschitzWith hg hL ht x)⟩

/-- For a `K`-Lipschitz datum and a Lagrangian growing at least with slope `K`, the Hopf–Lax value
at a time `t > 0` is at most the penalized value at any point `y`. -/
theorem _root_.LipschitzWith.hopfLax_le (hg : LipschitzWith K g) (hL : ∀ w, K * ‖w‖ - M ≤ L w)
    (ht : 0 < t) (x y : E) : hopfLax L g t x ≤ g y + t * L (t⁻¹ • (x - y)) :=
  (hopfLax_def L g t x).trans_le (ciInf_le (bddBelow_range_penalty_of_lipschitzWith hg hL ht x) y)

/-- For a `K`-Lipschitz datum and a Lagrangian growing at least with slope `K`, the Hopf–Lax value
at a time `t > 0` is the greatest lower bound of the penalized values. -/
theorem _root_.LipschitzWith.le_hopfLax_iff (hg : LipschitzWith K g)
    (hL : ∀ w, K * ‖w‖ - M ≤ L w) (ht : 0 < t) {c : ℝ} {x : E} :
    c ≤ hopfLax L g t x ↔ ∀ y, c ≤ g y + t * L (t⁻¹ • (x - y)) :=
  ⟨fun hc y ↦ hc.trans (hg.hopfLax_le hL ht x y), le_hopfLax⟩

/-- For a `K`-Lipschitz datum and a Lagrangian with `K ‖w‖ - M ≤ L w`, the Hopf–Lax value at a time
`t > 0` is at least `g x - t M`. -/
theorem _root_.LipschitzWith.sub_mul_le_hopfLax (hg : LipschitzWith K g)
    (hL : ∀ w, K * ‖w‖ - M ≤ L w) (ht : 0 < t) (x : E) : g x - t * M ≤ hopfLax L g t x :=
  le_hopfLax (sub_mul_le_penalty_of_lipschitzWith hg hL ht x)

/-- For a `K`-Lipschitz datum and a Lagrangian growing at least with slope `K`, the Hopf–Lax value
at a time `t > 0` lies below the datum plus the cost `t L 0` of staying put. -/
theorem _root_.LipschitzWith.hopfLax_le_add_mul (hg : LipschitzWith K g)
    (hL : ∀ w, K * ‖w‖ - M ≤ L w) (ht : 0 < t) (x : E) : hopfLax L g t x ≤ g x + t * L 0 := by
  simpa using hg.hopfLax_le hL ht x x

/-- For a `K`-Lipschitz datum and a Lagrangian with `K ‖w‖ - M ≤ L w`, the Hopf–Lax value at a time
`t > 0` differs from the datum by at most `t max M (L 0)`. -/
theorem _root_.LipschitzWith.abs_hopfLax_sub_le (hg : LipschitzWith K g)
    (hL : ∀ w, K * ‖w‖ - M ≤ L w) (ht : 0 < t) (x : E) :
    |hopfLax L g t x - g x| ≤ t * max M (L 0) := by
  have hM := mul_le_mul_of_nonneg_left (le_max_left M (L 0)) ht.le
  have hL0 := mul_le_mul_of_nonneg_left (le_max_right M (L 0)) ht.le
  rw [abs_sub_le_iff]
  constructor <;> linarith [hg.sub_mul_le_hopfLax hL ht x, hg.hopfLax_le_add_mul hL ht x]

/-- For a `K`-Lipschitz datum and a Lagrangian growing at least with slope `K`, the Hopf–Lax value
at a time `t > 0` is `K`-Lipschitz in space. -/
theorem _root_.LipschitzWith.lipschitzWith_hopfLax (hg : LipschitzWith K g)
    (hL : ∀ w, K * ‖w‖ - M ≤ L w) (ht : 0 < t) : LipschitzWith K (hopfLax L g t) := by
  refine LipschitzWith.of_le_add_mul K fun x x' ↦ ?_
  rw [← sub_le_iff_le_add]
  -- Paths ending at `x'` are translated by `x - x'` into paths ending at `x`, with the same cost.
  refine le_hopfLax fun y ↦ ?_
  have hx := hg.hopfLax_le hL ht x (y + (x - x'))
  have hg' := hg.le_add_mul (y + (x - x')) y
  rw [show x - (y + (x - x')) = x' - y by abel] at hx
  rw [dist_eq_norm, show y + (x - x') - y = x - x' by abel, ← dist_eq_norm] at hg'
  linarith

/-- For a `K`-Lipschitz datum and a Lagrangian growing at least with slope `K`, the Hopf–Lax value
is monotone in the Lagrangian and the datum at times `t > 0`. -/
theorem _root_.LipschitzWith.hopfLax_mono {L' g' : E → ℝ} (hg : LipschitzWith K g)
    (hL : ∀ w, K * ‖w‖ - M ≤ L w) (ht : 0 < t) (hLL' : L ≤ L') (hgg' : g ≤ g') (x : E) :
    hopfLax L g t x ≤ hopfLax L' g' t x :=
  le_hopfLax fun y ↦ (hg.hopfLax_le hL ht x y).trans
    (add_le_add (hgg' y) (mul_le_mul_of_nonneg_left (hLL' _) ht.le))

/-- For a `K`-Lipschitz datum and a Lagrangian growing at least with slope `K`, adding a constant
to the datum adds it to the Hopf–Lax value at times `t > 0`. -/
theorem _root_.LipschitzWith.hopfLax_add_const (hg : LipschitzWith K g)
    (hL : ∀ w, K * ‖w‖ - M ≤ L w) (ht : 0 < t) (c : ℝ) (x : E) :
    hopfLax L (fun y ↦ g y + c) t x = hopfLax L g t x + c := by
  have hgc : LipschitzWith K fun y ↦ g y + c :=
    LipschitzWith.of_le_add_mul K fun a b ↦ by linarith [hg.le_add_mul a b]
  refine le_antisymm ?_ (le_hopfLax fun y ↦ by linarith [hg.hopfLax_le hL ht x y])
  rw [← sub_le_iff_le_add]
  exact le_hopfLax fun y ↦ by linarith [hgc.hopfLax_le hL ht x y]

/-- **Contraction.** For `K`-Lipschitz data within uniform distance `c` of each other and a
Lagrangian growing at least with slope `K`, the Hopf–Lax values at a time `t > 0` are within `c` of
each other. -/
theorem _root_.LipschitzWith.abs_hopfLax_sub_hopfLax_le {g' : E → ℝ} (hg : LipschitzWith K g)
    (hg' : LipschitzWith K g') (hL : ∀ w, K * ‖w‖ - M ≤ L w) (ht : 0 < t) {c : ℝ}
    (hc : ∀ y, |g y - g' y| ≤ c) (x : E) : |hopfLax L g t x - hopfLax L g' t x| ≤ c := by
  have h₁ := hg.hopfLax_mono hL ht le_rfl (g' := fun y ↦ g' y + c)
    (fun y ↦ by beta_reduce; linarith [(abs_sub_le_iff.1 (hc y)).1]) x
  have h₂ := hg'.hopfLax_mono hL ht le_rfl (g' := fun y ↦ g y + c)
    (fun y ↦ by beta_reduce; linarith [(abs_sub_le_iff.1 (hc y)).2]) x
  rw [hg'.hopfLax_add_const hL ht] at h₁
  rw [hg.hopfLax_add_const hL ht] at h₂
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- **The Hopf–Lax subsolution inequality for Lipschitz data.** For a `K`-Lipschitz datum and a
convex Lagrangian growing at least with slope `K`, moving from `(t, x)` at velocity `w` for time
`h ≥ 0` raises the Hopf–Lax value by at most `h L w`: `u (t + h, x + h w) ≤ u (t, x) + h L w` for
`t > 0`. -/
theorem _root_.LipschitzWith.hopfLax_add_add_smul_le (hg : LipschitzWith K g)
    (hL : ∀ w, K * ‖w‖ - M ≤ L w) (hLc : ConvexOn ℝ univ L) (ht : 0 < t) (hh : 0 ≤ h)
    (x w : E) : hopfLax L g (t + h) (x + h • w) ≤ hopfLax L g t x + h * L w := by
  rw [← sub_le_iff_le_add]
  refine le_hopfLax fun y ↦ ?_
  have hconv := hLc.add_mul_inv_smul_add_smul_le ht hh (x - y) w
  rw [sub_add_eq_add_sub] at hconv
  linarith [hg.hopfLax_le hL (add_pos_of_pos_of_nonneg ht hh) (x + h • w) y]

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
    have h₁ := (hg.lipschitzWith_hopfLax hL hs).hopfLax_le hL ht x y
    have h₂ := hg.hopfLax_le hL hs y z
    rw [hy₂] at h₁
    rw [hy₁] at h₂
    linarith
  · have h := hg.hopfLax_add_add_smul_le hL hLc hs ht.le y (t⁻¹ • (x - y))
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
  nlinarith [mul_le_mul_of_nonneg_left hd₁ K.coe_nonneg, mul_le_mul_of_nonneg_left hd₂ hC]

/-- **Attainment in the Hopf–Lax formula.** On a proper space, for a Lipschitz datum and a
continuous superlinear Lagrangian, the infimum defining the Hopf–Lax value at a time `t > 0` is
attained. -/
theorem _root_.LipschitzWith.exists_isMinOn_hopfLax [ProperSpace E] (hg : LipschitzWith K g)
    (hLc : Continuous L) (hLs : Tendsto (fun w ↦ L w / ‖w‖) (cocompact E) atTop) (ht : 0 < t)
    (x : E) : ∃ y, IsMinOn (fun z ↦ g z + t * L (t⁻¹ • (x - z))) univ y ∧
      hopfLax L g t x = g y + t * L (t⁻¹ • (x - y)) := by
  -- `L` grows with slope `K + 1`, so the penalized values grow like `‖x - y‖` and are coercive.
  obtain ⟨M, hM⟩ := hLc.lowerSemicontinuous.exists_forall_mul_norm_sub_le_of_superlinear hLs
    ((K : ℝ) + 1)
  have hf : Continuous fun z ↦ g z + t * L (t⁻¹ • (x - z)) :=
    hg.continuous.add (continuous_const.mul
      (hLc.comp (continuous_const.smul (continuous_const.sub continuous_id))))
  have hcoe : Tendsto (fun z ↦ g z + t * L (t⁻¹ • (x - z))) (cocompact E) atTop := by
    refine tendsto_atTop_mono (fun z ↦ ?_)
      (tendsto_atTop_add_const_left _ (g x - ‖x‖ - t * M) tendsto_norm_cocompact_atTop)
    have hgz := hg.le_add_mul x z
    have hLz := mul_le_mul_of_nonneg_left (hM (t⁻¹ • (x - z))) ht.le
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht.le)] at hLz
    have hcost : t * ((K + 1) * (t⁻¹ * ‖x - z‖) - M) = (K + 1) * ‖x - z‖ - t * M := by
      field_simp
    have hz := norm_sub_le x (x - z)
    rw [sub_sub_cancel] at hz
    rw [dist_eq_norm] at hgz
    linarith
  obtain ⟨y, hy⟩ := hf.exists_forall_le hcoe
  refine ⟨y, isMinOn_univ_iff.2 hy, le_antisymm
    ((hopfLax_def L g t x).trans_le (ciInf_le ⟨_, forall_mem_range.2 hy⟩ y))
    (le_hopfLax hy)⟩

end TauCeti
