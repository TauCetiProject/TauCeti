/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Topology.Compactness.Normed

/-!
# The punctured remainder form of the Fréchet derivative

A map `f` has Fréchet derivative `L` at `x` exactly when the relative remainder
`‖f (x + h) - f x - L h‖ / ‖h‖` tends to `0` as `h → 0` with `h ≠ 0`. This is
Mathlib's `hasFDerivAt_iff_isLittleO_nhds_zero` with the increment `0` removed from the filter,
which is the form in which difference quotients are usually compared. For relative derivatives
`HasFDerivWithinAt f L s x`, `HasFDerivWithinAt.exists_ball_remainder_le` extracts the quantitative
ball bound `‖f y - f x - L (y - x)‖ ≤ ε * ‖y - x‖` on `ball x δ ∩ s`, and
`HasFDerivWithinAt.exists_ball_dist_le_add_one_mul` deduces the `(‖L‖ + 1)` distance bound at `x`.

For a family of maps `F p` that is jointly `C¹` at the graph of `x`, the remainder is moreover
small uniformly over a compact set `K` of parameters `p`, at base points `x p` depending
continuously on `p`:
`‖F p (x p + h) - F p (x p) - fderiv ℝ (F p) (x p) h‖ ≤ ε ‖h‖` for all `‖h‖ ≤ δ`
(`IsCompact.exists_pos_forall_norm_sub_sub_fderiv_le`). This follows from the mean value
inequality and the uniform continuity of the derivative at the compact graph of `x`
(`IsCompact.exists_pos_forall_norm_fderiv_sub_le`). It is the
form in which a time-dependent vector field is linearized along a periodic orbit.
In particular `F p` is Lipschitz with a constant independent of `p ∈ K` on balls of a radius
independent of `p` about `x p` (`IsCompact.exists_pos_forall_norm_sub_le_mul_norm_sub`), and so
Lipschitz at `x p` (`IsCompact.exists_pos_forall_norm_sub_le_mul`).

For a family that is jointly `C²` at the graph of `x` the remainder is quadratic, uniformly over
`K`, in the two-point form
`‖F p (x p + a) - F p (x p + b) - fderiv ℝ (F p) (x p) (a - b)‖ ≤ L max ‖a‖ ‖b‖ ‖a - b‖`
(`IsCompact.exists_pos_forall_norm_sub_sub_fderiv_sub_le_mul`). This is the bound on the nonlinear
part of a map that a Newton iteration needs.

All of these assume regularity only at the points `(p, x p)`, `p ∈ K`. Since `C^k` regularity at
a point holds near it, it then holds on a neighbourhood of uniform radius about the compact graph,
which is where the mean value inequality is applied.

If `g` has derivative `g'` within `s` and `g'` is `α`-Hölder with constant `H` on `s`, then along
a segment from `x` to `x + w` in `s` the first-order remainder is at most `H ‖w‖^(1 + α)`
(`HolderOnWith.norm_image_sub_sub_le_of_hasFDerivWithinAt`).
For a map `g` whose derivative is `L`-Lipschitz on the whole space the remainders are bounded
globally, with explicit constants: `‖g (a + b) - g a - Dg(a) b‖ ≤ L ‖b‖²`
(`LipschitzWith.norm_add_sub_sub_fderiv_le`, the case `α = 1`, `s = univ`), the increment
`p ↦ g (p + b) - g p` is `L ‖b‖`-Lipschitz (`LipschitzWith.norm_add_sub_sub_add_sub_le`), and
`q ↦ g (a + q) - Dg(a) q` is `L r`-Lipschitz on the ball of radius `r`
(`LipschitzWith.norm_add_sub_add_sub_fderiv_le`). A `C²` map with bounded second derivative has a
Lipschitz derivative (`ContDiff.exists_lipschitzWith_fderiv`). If `g` is `C²` with `L`-Lipschitz
second derivative, the remainder `p ↦ g (p + b) - g p - Dg(p) b` is `L ‖b‖²`-Lipschitz, because the
second derivative is symmetric (`LipschitzWith.norm_add_sub_sub_fderiv_sub_add_sub_sub_fderiv_le`).
These are the estimates that make superposition operators differentiable on Hölder spaces.
-/

public section

open Filter Topology Set Metric
open scoped NNReal

namespace TauCeti

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {L : E →L[𝕜] F} {x : E}

/-- The punctured remainder form of a Fréchet derivative: `f` has derivative `L` at `x` exactly
when `‖f (x + h) - f x - L h‖ / ‖h‖ → 0` as `h → 0`, `h ≠ 0`. -/
theorem hasFDerivAt_iff_tendsto_norm_div_nhdsNE :
    HasFDerivAt f L x ↔ Tendsto (fun h ↦ ‖f (x + h) - f x - L h‖ / ‖h‖) (𝓝[≠] 0) (𝓝 0) := by
  -- The remainder vanishes at `h = 0`, so the point `0` can be removed from the filter.
  have hpunct : HasFDerivAt f L x ↔
      (fun h ↦ f (x + h) - f x - L h) =o[𝓝[≠] 0] fun h ↦ h := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, ← nhdsNE_sup_pure 0, Asymptotics.isLittleO_sup,
      Asymptotics.isLittleO_pure]
    simp
  rw [hpunct, ← Asymptotics.isLittleO_norm_norm,
    Asymptotics.isLittleO_iff_tendsto (by simp +contextual)]

/-- If the linear-approximation error `‖f y - f x - L (y - x)‖` is at most `‖y - x‖`, then
`dist (f y) (f x) ≤ (‖L‖ + 1) * dist y x`. -/
theorem _root_.ContinuousLinearMap.dist_le_add_one_mul_of_norm_sub_le (L : E →L[𝕜] F) {y : E}
    (h : ‖f y - f x - L (y - x)‖ ≤ ‖y - x‖) :
    dist (f y) (f x) ≤ (‖L‖ + 1) * dist y x := by
  rw [dist_eq_norm, dist_eq_norm, ← sub_add_cancel (f y - f x) (L (y - x))]
  exact (norm_add_le _ _).trans (by nlinarith [L.le_opNorm (y - x), norm_nonneg L])

/-- Quantitative `δ`-ball remainder bound for `HasFDerivWithinAt`: for every `ε > 0`, there
exists `δ > 0` such that `‖f y - f x - L (y - x)‖ ≤ ε * ‖y - x‖` for all `y ∈ ball x δ ∩ s`. -/
theorem _root_.HasFDerivWithinAt.exists_ball_remainder_le {s : Set E}
    (hf : HasFDerivWithinAt f L s x) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ y ∈ ball x δ, y ∈ s → ‖f y - f x - L (y - x)‖ ≤ ε * ‖y - x‖ :=
  eventually_nhds_iff_ball.mp (eventually_nhdsWithin_iff.mp (hf.isLittleO.bound hε))

/-- Near a relative differentiability point, `f` satisfies `dist (f y) (f x) ≤ (‖L‖ + 1) * dist y x`
on `ball x δ ∩ s`. -/
theorem _root_.HasFDerivWithinAt.exists_ball_dist_le_add_one_mul {s : Set E}
    (hf : HasFDerivWithinAt f L s x) :
    ∃ δ > 0, ∀ y ∈ ball x δ, y ∈ s → dist (f y) (f x) ≤ (‖L‖ + 1) * dist y x := by
  obtain ⟨δ, hδ, hδb⟩ := hf.exists_ball_remainder_le zero_lt_one
  exact ⟨δ, hδ, fun y hy hys =>
    L.dist_le_add_one_mul_of_norm_sub_le (by simpa only [one_mul] using hδb y hy hys)⟩

end TauCeti

section CompactFamily

variable {P E G : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] {F : P → E → G} {K : Set P}
  {x : P → E}

/-- The derivative of a jointly `Cⁿ` family is jointly `Cᵐ` for `m + 1 ≤ n`. -/
private theorem contDiffAt_fderiv_uncurry {q : P × E} {m n : WithTop ℕ∞}
    (hF : ContDiffAt ℝ n (Function.uncurry F) q) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (Function.uncurry fun (p : P) (y : E) => fderiv ℝ (F p) y) q :=
  ContDiffAt.fderiv (f := fun (q : P × E) (y : E) => F q.1 y)
    (hF.comp (q, q.2) (contDiffAt_fst.fst.prodMk contDiffAt_snd)) contDiffAt_snd hmn

/-- Joint `C¹` regularity at a compact graph gives differentiability of `F p` on balls of a uniform
radius about `x p`. -/
private theorem IsCompact.exists_pos_forall_differentiableAt (hK : IsCompact K)
    (hF : ∀ p ∈ K, ContDiffAt ℝ 1 (Function.uncurry F) (p, x p)) (hx : ContinuousOn x K) :
    ∃ r > 0, ∀ p ∈ K, ∀ y : E, ‖y - x p‖ < r → DifferentiableAt ℝ (F p) y := by
  -- The points of joint `C¹` regularity form an open set containing the compact graph of `x`.
  have hU : IsOpen {q : P × E | ContDiffAt ℝ 1 (Function.uncurry F) q} :=
    isOpen_iff_mem_nhds.2 fun _ hq => hq.eventually (by simp)
  have hQ : IsCompact ((fun p => (p, x p)) '' K) :=
    hK.image_of_continuousOn (continuousOn_id.prodMk hx)
  obtain ⟨r, hr, hrU⟩ :=
    hQ.exists_thickening_subset_open hU (by rintro _ ⟨p, hp, rfl⟩; exact hF p hp)
  refine ⟨r, hr, fun p hp y hy => ?_⟩
  have hpy : ContDiffAt ℝ 1 (Function.uncurry F) (p, y) := hrU <| mem_thickening_iff.2
    ⟨(p, x p), ⟨p, hp, rfl⟩, by rwa [Prod.dist_eq, dist_self, max_eq_right dist_nonneg,
      dist_eq_norm]⟩
  exact (hpy.comp y (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt one_ne_zero

/-- **Uniform continuity of the derivative at a compact family of base points.** Let
`F : P → E → G` be jointly `C¹` at the points `(p, x p)`, where `x : P → E` is continuous on a
compact set `K` and `p ∈ K`. For every `ε > 0` there is `δ > 0` such that
`‖fderiv ℝ (F p) y - fderiv ℝ (F p) (x p)‖ ≤ ε` for every `p ∈ K` and every `y` with
`‖y - x p‖ ≤ δ`. -/
theorem IsCompact.exists_pos_forall_norm_fderiv_sub_le (hK : IsCompact K)
    (hF : ∀ p ∈ K, ContDiffAt ℝ 1 (Function.uncurry F) (p, x p)) (hx : ContinuousOn x K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ p ∈ K, ∀ y : E, ‖y - x p‖ ≤ δ →
      ‖fderiv ℝ (F p) y - fderiv ℝ (F p) (x p)‖ ≤ ε :=
  -- The derivative is continuous, so uniformly continuous, at the compact graph of `x`.
  hK.exists_pos_forall_norm_sub_le (Φ := fun q : P × E => fderiv ℝ (F q.1) q.2) hx
    (fun p hp => (contDiffAt_fderiv_uncurry (m := 0) (hF p hp) (by simp)).continuousAt) hε

/-- **Uniform first-order approximation over a compact parameter set.** Let `F : P → E → G` be
jointly `C¹` at the points `(p, x p)`, where `x : P → E` is continuous on a compact set `K` and
`p ∈ K`. For every `ε > 0` there is `δ > 0` such that
`‖F p (x p + h) - F p (x p) - fderiv ℝ (F p) (x p) h‖ ≤ ε ‖h‖` for every `p ∈ K` and every `h`
with `‖h‖ ≤ δ`. -/
theorem IsCompact.exists_pos_forall_norm_sub_sub_fderiv_le (hK : IsCompact K)
    (hF : ∀ p ∈ K, ContDiffAt ℝ 1 (Function.uncurry F) (p, x p)) (hx : ContinuousOn x K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ p ∈ K, ∀ h : E, ‖h‖ ≤ δ →
      ‖F p (x p + h) - F p (x p) - fderiv ℝ (F p) (x p) h‖ ≤ ε * ‖h‖ := by
  obtain ⟨δ, hδ, hclose⟩ := hK.exists_pos_forall_norm_fderiv_sub_le hF hx hε
  obtain ⟨r, hr, hdiff⟩ := hK.exists_pos_forall_differentiableAt hF hx
  refine ⟨min δ (r / 2), by positivity, fun p hp h hh => ?_⟩
  have hx0 : x p ∈ closedBall (x p) ‖h‖ := mem_closedBall_self (norm_nonneg h)
  have hxh : x p + h ∈ closedBall (x p) ‖h‖ := by simp [mem_closedBall, dist_eq_norm]
  have hball {y : E} (hy : y ∈ closedBall (x p) ‖h‖) : ‖y - x p‖ ≤ min δ (r / 2) := by
    rw [← dist_eq_norm]; exact (mem_closedBall.1 hy).trans hh
  have hbound (y : E) (hy : y ∈ closedBall (x p) ‖h‖) :
      ‖fderiv ℝ (F p) y - fderiv ℝ (F p) (x p)‖ ≤ ε :=
    hclose p hp y ((hball hy).trans (min_le_left _ _))
  simpa using (convex_closedBall (x p) ‖h‖).norm_image_sub_le_of_norm_fderiv_le'
    (fun y hy => hdiff p hp y (by linarith [hball hy, min_le_right δ (r / 2)])) hbound hx0 hxh

/-- **Uniform Lipschitz bound on balls about a compact family of base points.** Let `F : P → E → G`
be jointly `C¹` at the points `(p, x p)`, where `x : P → E` is continuous on a compact set `K` and
`p ∈ K`. Then there are `δ > 0` and `L` such that `‖F p (x p + a) - F p (x p + b)‖ ≤ L ‖a - b‖`
for every `p ∈ K` and all increments `a`, `b` of norm at most `δ`. -/
theorem IsCompact.exists_pos_forall_norm_sub_le_mul_norm_sub (hK : IsCompact K)
    (hF : ∀ p ∈ K, ContDiffAt ℝ 1 (Function.uncurry F) (p, x p)) (hx : ContinuousOn x K) :
    ∃ δ > 0, ∃ L, ∀ p ∈ K, ∀ a b : E, ‖a‖ ≤ δ → ‖b‖ ≤ δ →
      ‖F p (x p + a) - F p (x p + b)‖ ≤ L * ‖a - b‖ := by
  -- The derivative is within `1` of its value at `x p` on balls of a fixed radius, and that
  -- value is bounded on `K`.
  obtain ⟨δ, hδ, hclose⟩ := hK.exists_pos_forall_norm_fderiv_sub_le hF hx one_pos
  obtain ⟨r, hr, hdiff⟩ := hK.exists_pos_forall_differentiableAt hF hx
  have hD (p : P) (hp : p ∈ K) :
      ContinuousAt (fun q : P × E => fderiv ℝ (F q.1) q.2) (p, x p) :=
    (contDiffAt_fderiv_uncurry (m := 0) (hF p hp) (by simp)).continuousAt
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn fun p hp =>
    (hD p hp).comp_continuousWithinAt (f := fun p => (p, x p)) ((continuousOn_id.prodMk hx) p hp)
  set ρ := min δ (r / 2)
  refine ⟨ρ, by positivity, B + 1, fun p hp a b ha hb => ?_⟩
  have hxa : x p + a ∈ closedBall (x p) ρ := by simpa [mem_closedBall, dist_eq_norm]
  have hxb : x p + b ∈ closedBall (x p) ρ := by simpa [mem_closedBall, dist_eq_norm]
  have hbound (y : E) (hy : y ∈ closedBall (x p) ρ) : ‖fderiv ℝ (F p) y‖ ≤ B + 1 := by
    rw [mem_closedBall, dist_eq_norm] at hy
    calc ‖fderiv ℝ (F p) y‖
        = ‖fderiv ℝ (F p) (x p) + (fderiv ℝ (F p) y - fderiv ℝ (F p) (x p))‖ := by
          rw [add_sub_cancel]
      _ ≤ B + 1 := norm_add_le_of_le (hB p hp) (hclose p hp y (hy.trans (min_le_left _ _)))
  have hdiff' (y : E) (hy : y ∈ closedBall (x p) ρ) : DifferentiableAt ℝ (F p) y := by
    rw [mem_closedBall, dist_eq_norm] at hy
    exact hdiff p hp y (by linarith [min_le_right δ (r / 2)])
  simpa [add_sub_add_left_eq_sub] using
    (convex_closedBall (x p) ρ).norm_image_sub_le_of_norm_fderiv_le hdiff' hbound hxb hxa

/-- **Uniform Lipschitz bound at a compact family of base points.** Let `F : P → E → G` be jointly
`C¹` at the points `(p, x p)`, where `x : P → E` is continuous on a compact set `K` and `p ∈ K`.
Then there are `δ > 0` and `L` such that `‖F p y - F p (x p)‖ ≤ L ‖y - x p‖` for every `p ∈ K`
and every `y` with `‖y - x p‖ ≤ δ`. -/
theorem IsCompact.exists_pos_forall_norm_sub_le_mul (hK : IsCompact K)
    (hF : ∀ p ∈ K, ContDiffAt ℝ 1 (Function.uncurry F) (p, x p)) (hx : ContinuousOn x K) :
    ∃ δ > 0, ∃ L, ∀ p ∈ K, ∀ y : E, ‖y - x p‖ ≤ δ → ‖F p y - F p (x p)‖ ≤ L * ‖y - x p‖ := by
  obtain ⟨δ, hδ, L, hL⟩ := hK.exists_pos_forall_norm_sub_le_mul_norm_sub hF hx
  refine ⟨δ, hδ, L, fun p hp y hy => ?_⟩
  simpa using hL p hp (y - x p) 0 hy (by simpa using hδ.le)

/-- **Uniform quadratic remainder over a compact parameter set.** Let `F : P → E → G` be jointly
`C²` at the points `(p, x p)`, where `x : P → E` is continuous on a compact set `K` and `p ∈ K`.
Then there are `δ > 0` and `L` such that for every `p ∈ K` and all increments `a`, `b` of norm at
most `δ`, `‖F p (x p + a) - F p (x p + b) - fderiv ℝ (F p) (x p) (a - b)‖ ≤ L max ‖a‖ ‖b‖ ‖a - b‖`.
For `b = 0` this is the second-order Taylor estimate at `x p`; in the two-point form it is the
Lipschitz bound on the nonlinear part of `F p` that drives a Newton iteration. -/
theorem IsCompact.exists_pos_forall_norm_sub_sub_fderiv_sub_le_mul (hK : IsCompact K)
    (hF : ∀ p ∈ K, ContDiffAt ℝ 2 (Function.uncurry F) (p, x p)) (hx : ContinuousOn x K) :
    ∃ δ > 0, ∃ L, ∀ p ∈ K, ∀ a b : E, ‖a‖ ≤ δ → ‖b‖ ≤ δ →
      ‖F p (x p + a) - F p (x p + b) - fderiv ℝ (F p) (x p) (a - b)‖ ≤
        L * max ‖a‖ ‖b‖ * ‖a - b‖ := by
  -- The derivative `(p, y) ↦ fderiv ℝ (F p) y` is jointly `C¹`, hence Lipschitz at `x p`.
  obtain ⟨δ, hδ, L, hL⟩ := hK.exists_pos_forall_norm_sub_le_mul
    (fun p hp => contDiffAt_fderiv_uncurry (hF p hp) (by norm_num)) hx
  obtain ⟨r, hr, hdiff⟩ :=
    hK.exists_pos_forall_differentiableAt (fun p hp => (hF p hp).of_le one_le_two) hx
  set ρ := min δ (r / 2)
  refine ⟨ρ, by positivity, max L 0, fun p hp a b ha hb => ?_⟩
  set m := max ‖a‖ ‖b‖
  have hm : m ≤ ρ := max_le ha hb
  have hxa : x p + a ∈ closedBall (x p) m := by simp [mem_closedBall, dist_eq_norm, m]
  have hxb : x p + b ∈ closedBall (x p) m := by simp [mem_closedBall, dist_eq_norm, m]
  have hbound (y : E) (hy : y ∈ closedBall (x p) m) :
      ‖fderiv ℝ (F p) y - fderiv ℝ (F p) (x p)‖ ≤ max L 0 * m := by
    rw [mem_closedBall, dist_eq_norm] at hy
    calc ‖fderiv ℝ (F p) y - fderiv ℝ (F p) (x p)‖ ≤ L * ‖y - x p‖ :=
          hL p hp y (hy.trans (hm.trans (min_le_left _ _)))
      _ ≤ max L 0 * ‖y - x p‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      _ ≤ max L 0 * m := mul_le_mul_of_nonneg_left hy (le_max_right _ _)
  have hdiff' (y : E) (hy : y ∈ closedBall (x p) m) : DifferentiableAt ℝ (F p) y := by
    rw [mem_closedBall, dist_eq_norm] at hy
    exact hdiff p hp y (by linarith [min_le_right δ (r / 2)])
  simpa [add_sub_add_left_eq_sub] using
    (convex_closedBall (x p) m).norm_image_sub_le_of_norm_fderiv_le' hdiff' hbound hxb hxa

/-- **Quadratic remainder at a point.** If `f : E → G` is `C²` at `x₀`, there are `δ > 0` and `L`
such that `‖f (x₀ + a) - f (x₀ + b) - fderiv ℝ f x₀ (a - b)‖ ≤ L max ‖a‖ ‖b‖ ‖a - b‖` for all
increments `a`, `b` of norm at most `δ`. This is
`IsCompact.exists_pos_forall_norm_sub_sub_fderiv_sub_le_mul` for a single map. -/
theorem ContDiffAt.exists_pos_forall_norm_sub_sub_fderiv_sub_le_mul {f : E → G} {x₀ : E}
    (hf : ContDiffAt ℝ 2 f x₀) :
    ∃ δ > 0, ∃ L, ∀ a b : E, ‖a‖ ≤ δ → ‖b‖ ≤ δ →
      ‖f (x₀ + a) - f (x₀ + b) - fderiv ℝ f x₀ (a - b)‖ ≤ L * max ‖a‖ ‖b‖ * ‖a - b‖ := by
  -- The constant family `fun _ : ℝ ↦ f` over the compact parameter set `{0}`.
  obtain ⟨δ, hδ, L, hL⟩ := isCompact_singleton.exists_pos_forall_norm_sub_sub_fderiv_sub_le_mul
    (F := fun (_ : ℝ) ↦ f) (x := fun _ ↦ x₀) (K := {0})
    (fun p _ ↦ by
      simpa [Function.uncurry_def, Function.comp_def] using hf.comp (p, x₀) contDiffAt_snd)
    continuousOn_const
  exact ⟨δ, hδ, L, hL 0 (mem_singleton 0)⟩

end CompactFamily

section LipschitzDerivative

/-! ### Taylor remainders of maps with Hölder or Lipschitz derivatives -/

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {g : E → F} {L : ℝ≥0}

/-- **First-order Taylor bound for a Hölder derivative.** If `g` has derivative `g'` within `s`
and `g'` is `α`-Hölder with constant `H` on `s`, then for a segment from `x` to `x + w` contained
in `s`, the error of the linear approximation is at most `H ‖w‖^(1 + α)`. -/
theorem HolderOnWith.norm_image_sub_sub_le_of_hasFDerivWithinAt {s : Set E}
    {g' : E → E →L[ℝ] F} {H α : ℝ≥0} (hH : HolderOnWith H α g' s)
    (hg : ∀ y ∈ s, HasFDerivWithinAt g (g' y) s y) {x w : E}
    (hxw : segment ℝ x (x + w) ⊆ s) :
    ‖g (x + w) - g x - g' x w‖ ≤ H * ‖w‖ ^ (1 + (α : ℝ)) := by
  have hx : x ∈ segment ℝ x (x + w) := left_mem_segment ℝ x (x + w)
  -- On the segment, `g'` stays within `H ‖w‖^α` of `g' x`, so the mean value inequality for a
  -- derivative minus a fixed linear map bounds the linear remainder from `x` to `x + w`.
  have hbound : ∀ y ∈ segment ℝ x (x + w), ‖g' y - g' x‖ ≤ H * ‖w‖ ^ (α : ℝ) := by
    intro y hy
    have hyx : dist y x ≤ ‖w‖ := by
      simpa [dist_comm] using segment_subset_closedBall_left x (x + w) hy
    rw [← dist_eq_norm]
    exact (hH.dist_le (hxw hy) (hxw hx)).trans (by gcongr)
  have hmvt := (convex_segment x (x + w)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun y hy => (hg y (hxw hy)).mono hxw) hbound hx (right_mem_segment ℝ x (x + w))
  rw [Real.rpow_add' (norm_nonneg w) (by positivity), Real.rpow_one, mul_comm (‖w‖)]
  simpa only [add_sub_cancel_left, mul_assoc] using hmvt

/-- The first-order Taylor remainder of a map whose derivative is `L`-Lipschitz is at most
`L ‖b‖²`. -/
theorem LipschitzWith.norm_add_sub_sub_fderiv_le (hL : LipschitzWith L (fderiv ℝ g))
    (hg : Differentiable ℝ g) (a b : E) :
    ‖g (a + b) - g a - fderiv ℝ g a b‖ ≤ L * ‖b‖ * ‖b‖ := by
  have h := (hL.holderWith.holderOnWith univ).norm_image_sub_sub_le_of_hasFDerivWithinAt
    (fun y _ ↦ (hg y).hasFDerivAt.hasFDerivWithinAt) (subset_univ (segment ℝ a (a + b)))
  rw [NNReal.coe_one, one_add_one_eq_two, Real.rpow_two, sq, ← mul_assoc] at h
  exact h

/-- The increment `p ↦ g (p + b) - g p` of a map whose derivative is `L`-Lipschitz is
`L ‖b‖`-Lipschitz. -/
theorem LipschitzWith.norm_add_sub_sub_add_sub_le (hL : LipschitzWith L (fderiv ℝ g))
    (hg : Differentiable ℝ g) (a a' b : E) :
    ‖g (a + b) - g a - (g (a' + b) - g a')‖ ≤ L * ‖b‖ * ‖a - a'‖ := by
  have hd : ∀ p, HasFDerivAt (fun p ↦ g (p + b) - g p)
      (fderiv ℝ g (p + b) - fderiv ℝ g p) p := fun p ↦ by
    exact (((hg (p + b)).hasFDerivAt.comp (f := fun x ↦ x + b) p
      ((hasFDerivAt_id p).add_const b)).sub (hg p).hasFDerivAt).congr_fderiv (by simp)
  have h := convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le (C := L * ‖b‖)
    (fun p _ ↦ (hd p).hasFDerivWithinAt) (fun p _ ↦ ?_) (mem_univ a') (mem_univ a)
  · simpa using h
  · simpa [dist_eq_norm] using hL.dist_le_mul (p + b) p

/-- On the ball of radius `r`, the map `q ↦ g (a + q) - Dg(a) q` is `L r`-Lipschitz when the
derivative of `g` is `L`-Lipschitz. -/
theorem LipschitzWith.norm_add_sub_add_sub_fderiv_le (hL : LipschitzWith L (fderiv ℝ g))
    (hg : Differentiable ℝ g) (a : E) {b b' : E} {r : ℝ} (hb : ‖b‖ ≤ r) (hb' : ‖b'‖ ≤ r) :
    ‖g (a + b) - g (a + b') - fderiv ℝ g a (b - b')‖ ≤ L * r * ‖b - b'‖ := by
  have hd : ∀ q, HasFDerivAt (fun q ↦ g (a + q)) (fderiv ℝ g (a + q)) q := fun q ↦ by
    exact ((hg (a + q)).hasFDerivAt.comp (f := fun x ↦ a + x) q
      ((hasFDerivAt_id q).const_add a)).congr_fderiv (by simp)
  have h := (convex_closedBall (0 : E) r).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (φ := fderiv ℝ g a) (C := L * r) (fun q _ ↦ (hd q).hasFDerivWithinAt) (fun q hq ↦ ?_)
    (by simpa using hb') (by simpa using hb)
  · simpa using h
  · calc ‖fderiv ℝ g (a + q) - fderiv ℝ g a‖ ≤ L * ‖q‖ := by
          simpa [dist_eq_norm] using hL.dist_le_mul (a + q) a
      _ ≤ L * r := by gcongr; simpa using hq

/-- A `C²` map whose second iterated derivative is bounded has a Lipschitz derivative. -/
theorem ContDiff.exists_lipschitzWith_fderiv (hg : ContDiff ℝ 2 g)
    (hb : ∃ C, ∀ y, ‖iteratedFDeriv ℝ 2 g y‖ ≤ C) : ∃ L : ℝ≥0, LipschitzWith L (fderiv ℝ g) := by
  obtain ⟨C, hC⟩ := hb
  refine ⟨C.toNNReal, lipschitzWith_of_nnNorm_fderiv_le
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiable (by simp)) fun y ↦ ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm, ← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
  exact (hC y).trans (Real.le_coe_toNNReal C)

/-- For a `C²` map whose second derivative is `L`-Lipschitz, the first-order Taylor remainder
`p ↦ g (p + b) - g p - Dg(p) b` is `L ‖b‖²`-Lipschitz. -/
theorem LipschitzWith.norm_add_sub_sub_fderiv_sub_add_sub_sub_fderiv_le
    (hL : LipschitzWith L (fderiv ℝ (fderiv ℝ g))) (hg : ContDiff ℝ 2 g) (a a' b : E) :
    ‖g (a + b) - g a - fderiv ℝ g a b - (g (a' + b) - g a' - fderiv ℝ g a' b)‖ ≤
      L * ‖b‖ * ‖b‖ * ‖a - a'‖ := by
  have hg1 : Differentiable ℝ g := hg.differentiable (by simp)
  have hg2 : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiable (by simp)
  have hd : ∀ p, HasFDerivAt (fun p ↦ g (p + b) - g p - fderiv ℝ g p b)
      (fderiv ℝ g (p + b) - fderiv ℝ g p - fderiv ℝ (fderiv ℝ g) p b) p := fun p ↦ by
    have hsymm : (fderiv ℝ (fderiv ℝ g) p).flip b = fderiv ℝ (fderiv ℝ g) p b := by
      ext v
      exact (hg.contDiffAt.isSymmSndFDerivAt (by simp)) v b
    have h := (((hg1 (p + b)).hasFDerivAt.comp (f := fun x ↦ x + b) p
      ((hasFDerivAt_id p).add_const b)).sub
      (hg1 p).hasFDerivAt).sub ((hg2 p).hasFDerivAt.clm_apply (hasFDerivAt_const b p))
    exact h.congr_fderiv (by simp [hsymm])
  have h := convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun p _ ↦ (hd p).hasFDerivWithinAt) (fun p _ ↦ hL.norm_add_sub_sub_fderiv_le hg2 p b)
    (mem_univ a') (mem_univ a)
  simpa using h

end LipschitzDerivative

