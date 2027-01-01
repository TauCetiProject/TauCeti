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
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import TauCeti.Analysis.Calculus.MeanValue.Lipschitz
import TauCeti.Analysis.Calculus.MeanValue.Quadratic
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
The nonlinear remainder `h ↦ f (x + h) - L h` of `f` at `x` has derivative zero at the origin
(`HasFDerivAt.hasFDerivAt_comp_add_sub_zero`).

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
part of a map that a Newton iteration needs. For a single map that is `C²` at the points of a
compact set `K`, the remainder truncated at `1` is at most `C ‖v‖²` for all base points in `K` and
increments `v` of any size (`IsCompact.exists_min_eNorm_add_sub_sub_fderiv_le`).

All of these compact-family results assume regularity only at the points `(p, x p)`, `p ∈ K`.
Since `C^k` regularity at a point holds near it, it then holds on a neighbourhood of uniform radius
about the compact graph, which is where the mean value inequality is applied.

The same two-point bound holds for a single map `g` that is differentiable on a closed ball about
`c` and whose derivative is Lipschitz at the centre there, `‖Dg(y) - Dg(c)‖ ≤ L ‖y - c‖`
(`TauCeti.norm_sub_sub_fderiv_sub_le_mul`, from the quadratic mean value inequality
`Convex.norm_image_sub_sub_le_of_norm_fderiv_sub_le`); applied to a gradient whose Hessian is
Lipschitz at a minimizer it bounds the secant error of a quasi-Newton step.

If `g` has derivative `g'` within `s` and `g'` is `α`-Hölder with constant `H` on `s`, then along
a segment from `x` to `x + w` in `s` the first-order remainder is at most `H ‖w‖^(1 + α)`
(`HolderOnWith.norm_image_sub_sub_le_of_hasFDerivWithinAt`).

For a map `g` whose derivative is `L`-Lipschitz on the whole space the remainder is bounded
globally, with an explicit constant: `‖g (a + b) - g a - Dg(a) b‖ ≤ L ‖b‖²`
(`LipschitzWith.norm_add_sub_sub_fderiv_le`, the case `α = 1`, `s = univ`), and between two points
of a convex set on which the derivative is `L`-Lipschitz the remainder is at most `L ‖y - x‖²`
(`LipschitzOnWith.norm_sub_sub_fderiv_le`). If `g` moreover has compact support, the bound
improves by the factor `1 / (1 + ‖a‖²)`, up to the constant
(`HasCompactSupport.exists_norm_add_sub_sub_fderiv_le`): for large `a` both `g a` and `Dg(a)`
vanish, and `g (a + b)` can be nonzero only if `b` is at least comparable to `a`. This decay
compensates a quadratic growth in `a` of the squared increments. More generally, if
`g` is differentiable on the closed ball of radius `‖b‖` about `a` and `‖Dg(a + w) - M‖ ≤ φ ‖w‖`
for `‖w‖ ≤ ‖b‖`, with `M` continuous linear and `φ` monotone on `[0, ‖b‖]`, then
`‖g (a + b) - g a - M b‖ ≤ ∫₀^‖b‖ φ` (`TauCeti.norm_add_sub_sub_le_integral`). The case
`M = Dg(a)` bounds the remainder (`TauCeti.norm_add_sub_sub_fderiv_le_integral`), and `M = 0`
bounds the increment `‖g (a + b) - g a‖`. A map with differentiable derivative and second
derivative bounded by `C` has a `C`-Lipschitz derivative
(`TauCeti.lipschitzWith_fderiv_of_norm_iteratedFDeriv_le`; `ContDiff.exists_lipschitzWith_fderiv`
is the case of a `C²` map, and `ContDiff.norm_fderiv_le_and_lipschitzWith_fderiv` that of a `C²`
map whose first derivative is bounded by `C` as well). If
`g` is `C²` with `L`-Lipschitz second derivative, the remainder `p ↦ g (p + b) - g p - Dg(p) b` is
`L ‖b‖²`-Lipschitz, because the second derivative is symmetric
(`LipschitzWith.norm_add_sub_sub_fderiv_sub_add_sub_sub_fderiv_le`).
These are the estimates that make superposition operators differentiable on Hölder spaces.

Strict differentiability of `f : E × F → G` at a single point `(c₀, z₀)` already gives a Lipschitz
bound in the second variable, uniform in the first, with any constant exceeding the norm of the
partial derivative in the second variable
(`HasStrictFDerivAt.exists_mem_nhds_eventually_lipschitzOnWith_prodMk_of_nnNorm_lt`). When that
partial derivative vanishes the constant can be taken arbitrarily small. In particular, for a
`C^n` family `V c` with `C^n` base points `x c`, the remainders `z ↦ V c (x c + z) - A z` against
the derivative `A` of `V c₀` at `x c₀` are `ε`-Lipschitz on one neighbourhood of `0` for all `c`
near `c₀` (`ContDiffAt.exists_mem_nhds_eventually_lipschitzOnWith_comp_add_sub`). This is how the
nonlinear remainders of a family of vector fields at a family of zeros are made uniformly small.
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

/-- If `f` has derivative `L` at `x`, the nonlinear remainder `h ↦ f (x + h) - L h` of `f` at `x`
has derivative zero at the origin. -/
theorem _root_.HasFDerivAt.hasFDerivAt_comp_add_sub_zero (hf : HasFDerivAt f L x) :
    HasFDerivAt (fun h ↦ f (x + h) - L h) (0 : E →L[𝕜] F) 0 := by
  have hfx : HasFDerivAt (fun h ↦ f (x + h)) L 0 := by
    rw [hasFDerivAt_comp_add_left]
    simpa using hf
  simpa only [Pi.sub_def, sub_self] using hfx.sub L.hasFDerivAt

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

/-- **Two-point quadratic remainder from a Lipschitz derivative at a point.** If `g` is
differentiable on the closed ball of radius `r` about `c` and
`‖Dg(y) - Dg(c)‖ ≤ L ‖y - c‖` there, then for increments `a`, `b` of norm at most `r`,
`‖g (c + a) - g (c + b) - Dg(c) (a - b)‖ ≤ L max ‖a‖ ‖b‖ ‖a - b‖`. Only the derivative at the
centre `c` is compared with the others, so no Lipschitz bound between two other points is
needed. -/
theorem TauCeti.norm_sub_sub_fderiv_sub_le_mul {g : E → G} {c : E} {r L : ℝ}
    (hd : ∀ y ∈ closedBall c r, DifferentiableAt ℝ g y)
    (hL : ∀ y ∈ closedBall c r, ‖fderiv ℝ g y - fderiv ℝ g c‖ ≤ L * ‖y - c‖) {a b : E}
    (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) :
    ‖g (c + a) - g (c + b) - fderiv ℝ g c (a - b)‖ ≤ L * max ‖a‖ ‖b‖ * ‖a - b‖ := by
  have hca : c + a ∈ closedBall c r := by simpa [mem_closedBall, dist_eq_norm] using ha
  have hcb : c + b ∈ closedBall c r := by simpa [mem_closedBall, dist_eq_norm] using hb
  rcases lt_or_ge L 0 with hL0 | hL0
  · -- A negative constant forces `a = b = 0`.
    have h0 {v : E} (hv : c + v ∈ closedBall c r) : v = 0 := by
      have h := (norm_nonneg _).trans (hL _ hv)
      rw [add_sub_cancel_left] at h
      exact norm_eq_zero.1 (le_antisymm (nonpos_of_mul_nonneg_right h hL0) (norm_nonneg v))
    simp [h0 hca, h0 hcb]
  have h := (convex_closedBall c r).norm_image_sub_sub_le_of_norm_fderiv_sub_le hd hL hcb hca
  rw [add_sub_add_left_eq_sub, add_sub_cancel_left, add_sub_cancel_left] at h
  -- The arithmetic mean of `‖a‖` and `‖b‖` is at most their maximum.
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  nlinarith [le_max_left ‖a‖ ‖b‖, le_max_right ‖a‖ ‖b‖]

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
  refine ⟨min δ (r / 2), by positivity, L, fun p hp a b ha hb => ?_⟩
  refine TauCeti.norm_sub_sub_fderiv_sub_le_mul (fun y hy => ?_) (fun y hy => ?_) ha hb
  all_goals rw [mem_closedBall, dist_eq_norm] at hy
  · exact hdiff p hp y (by linarith [min_le_right δ (r / 2)])
  · exact hL p hp y (hy.trans (min_le_left _ _))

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

/-- Let `f` be `C²` at every point of a compact set `K`. For base points in `K`, the first-order
Taylor remainder of `f`, truncated at `1`, is at most a constant multiple of the squared increment,
for increments of any size. -/
theorem IsCompact.exists_min_eNorm_add_sub_sub_fderiv_le {f : E → G} {K : Set E} (hK : IsCompact K)
    (hf : ∀ x ∈ K, ContDiffAt ℝ 2 f x) :
    ∃ C : ℝ≥0, ∀ x ∈ K, ∀ v, min ‖f (x + v) - f x - fderiv ℝ f x v‖ₑ 1 ≤ C * ‖v‖ₑ ^ 2 := by
  -- The constant family `fun _ ↦ f`, with base points given by the identity of `K`.
  obtain ⟨δ, hδ, L, hL⟩ := hK.exists_pos_forall_norm_sub_sub_fderiv_sub_le_mul
    (F := fun _ : E ↦ f) (x := id) (fun p hp ↦ (hf p hp).comp (p, p) contDiffAt_snd)
    continuousOn_id
  refine ⟨max L.toNNReal (δ⁻¹ ^ 2).toNNReal, fun x hx v ↦ ?_⟩
  have key {c : ℝ} (hc : min ‖f (x + v) - f x - fderiv ℝ f x v‖ 1 ≤ c * ‖v‖ ^ 2) :
      min ‖f (x + v) - f x - fderiv ℝ f x v‖ₑ 1 ≤ c.toNNReal * ‖v‖ₑ ^ 2 := by
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_one, ← ENNReal.ofReal_min,
      ← ENNReal.ofReal_pow (norm_nonneg v), ← ENNReal.ofReal, ← ENNReal.ofReal_mul' (by positivity)]
    exact ENNReal.ofReal_le_ofReal hc
  rcases le_total ‖v‖ δ with hv | hv
  · -- Small increments: the quadratic bound at the points of `K`.
    refine (key (c := L) ((min_le_left _ _).trans ?_)).trans (by gcongr; exact le_max_left _ _)
    simpa [mul_assoc, sq] using hL x hx v 0 hv (by simpa using hδ.le)
  · -- Large increments: `1 ≤ (‖v‖ / δ)²`.
    refine (key (c := δ⁻¹ ^ 2) ((min_le_right _ _).trans ?_)).trans
      (by gcongr; exact le_max_right _ _)
    rw [← mul_pow]
    exact one_le_pow₀ (by rwa [inv_mul_eq_div, one_le_div hδ])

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

/-- The first-order Taylor remainder between two points of a convex set `s`, of a map
differentiable at every point of `s` whose derivative is `L`-Lipschitz on `s`, is at most
`L ‖y - x‖²`. -/
theorem LipschitzOnWith.norm_sub_sub_fderiv_le {s : Set E} (hL : LipschitzOnWith L (fderiv ℝ g) s)
    (hg : ∀ y ∈ s, DifferentiableAt ℝ g y) (hs : Convex ℝ s) {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    ‖g y - g x - fderiv ℝ g x (y - x)‖ ≤ L * ‖y - x‖ ^ 2 := by
  have h := hL.holderOnWith.norm_image_sub_sub_le_of_hasFDerivWithinAt
    (fun z hz ↦ (hg z hz).hasFDerivAt.hasFDerivWithinAt) (x := x) (w := y - x)
    (by rw [add_sub_cancel]; exact hs.segment_subset hx hy)
  rwa [add_sub_cancel, NNReal.coe_one, one_add_one_eq_two, Real.rpow_two] at h

/-- The first-order Taylor remainder of a map whose derivative is `L`-Lipschitz is at most
`L ‖b‖²`. -/
theorem LipschitzWith.norm_add_sub_sub_fderiv_le (hL : LipschitzWith L (fderiv ℝ g))
    (hg : Differentiable ℝ g) (a b : E) :
    ‖g (a + b) - g a - fderiv ℝ g a b‖ ≤ L * ‖b‖ * ‖b‖ := by
  simpa [sq, mul_assoc] using (hL.lipschitzOnWith (s := univ)).norm_sub_sub_fderiv_le
    (fun y _ ↦ hg y) convex_univ (mem_univ a) (mem_univ (a + b))

/-- The derivative of a compactly supported `C²` map is Lipschitz. -/
theorem HasCompactSupport.exists_lipschitzWith_fderiv (hgc : HasCompactSupport g)
    (hg : ContDiff ℝ 2 g) : ∃ L : ℝ≥0, LipschitzWith L (fderiv ℝ g) :=
  ContDiff.lipschitzWith_of_hasCompactSupport (hgc.fderiv ℝ)
    (hg.fderiv_right (m := 1) one_add_one_eq_two.le) one_ne_zero

/-- **The Taylor remainder of a compactly supported map.** If `g` is differentiable with compact
support and a Lipschitz derivative, then for some constant `C`, all points `x` and all increments
`h`, `‖g (x + h) - g x - Dg(x) h‖ ≤ C ‖h‖² / (1 + ‖x‖²)`. -/
theorem HasCompactSupport.exists_norm_add_sub_sub_fderiv_le (hgc : HasCompactSupport g)
    (hg : Differentiable ℝ g) (hL : LipschitzWith L (fderiv ℝ g)) :
    ∃ C, 0 ≤ C ∧ ∀ x h, ‖g (x + h) - g x - fderiv ℝ g x h‖ ≤ C * ‖h‖ ^ 2 / (1 + ‖x‖ ^ 2) := by
  obtain ⟨M, hM⟩ := hgc.exists_bound_of_continuous hg.continuous
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  obtain ⟨R, hR, hsupp⟩ := hgc.isCompact.isBounded.subset_closedBall_lt 0 0
  refine ⟨L * (1 + 4 * R ^ 2) + 8 * M + M * R⁻¹ ^ 2, by positivity, fun x h ↦ ?_⟩
  rw [le_div_iff₀ (by positivity)]
  rcases le_or_gt ‖x‖ (2 * R) with hx | hx
  · -- Near the support the derivative is Lipschitz.
    have h1 := hL.norm_add_sub_sub_fderiv_le hg x h
    have h2 : ‖x‖ ^ 2 ≤ 4 * R ^ 2 := by nlinarith [norm_nonneg x]
    calc ‖g (x + h) - g x - fderiv ℝ g x h‖ * (1 + ‖x‖ ^ 2)
        ≤ (L * ‖h‖ * ‖h‖) * (1 + 4 * R ^ 2) := by gcongr
      _ = L * (1 + 4 * R ^ 2) * ‖h‖ ^ 2 := by ring
      _ ≤ _ := by gcongr; linarith [show 0 ≤ 8 * M + M * R⁻¹ ^ 2 by positivity]
  · -- Away from it only `g (x + h)` can be nonzero, and only for `‖h‖ ≥ ‖x‖ / 2`.
    have hxs : x ∉ tsupport g := fun hxs ↦ by
      have := mem_closedBall_zero_iff.1 (hsupp hxs)
      linarith
    rw [image_eq_zero_of_notMem_tsupport hxs, fderiv_of_notMem_tsupport ℝ hxs]
    by_cases hxh : g (x + h) = 0
    · simp only [hxh, sub_zero, FunLike.coe_zero, Pi.zero_apply, norm_zero, zero_mul]
      positivity
    have h1 : ‖x + h‖ ≤ R := mem_closedBall_zero_iff.1 (hsupp (subset_tsupport g hxh))
    have h2 : ‖x‖ ≤ 2 * ‖h‖ := by linarith [norm_sub_le_norm_add x h]
    have h3 : 1 ≤ R⁻¹ ^ 2 * ‖h‖ ^ 2 := by
      rw [← mul_pow]
      exact one_le_pow₀ (by rw [inv_mul_eq_div, one_le_div hR]; linarith)
    have h4 : ‖x‖ ^ 2 ≤ 8 * ‖h‖ ^ 2 := by nlinarith [norm_nonneg x]
    simp only [sub_zero, FunLike.coe_zero, Pi.zero_apply]
    calc ‖g (x + h)‖ * (1 + ‖x‖ ^ 2) ≤ M * (R⁻¹ ^ 2 * ‖h‖ ^ 2 + 8 * ‖h‖ ^ 2) := by
          gcongr
          exact hM _
      _ = (8 * M + M * R⁻¹ ^ 2) * ‖h‖ ^ 2 := by ring
      _ ≤ _ := by
          gcongr
          linarith [show 0 ≤ L * (1 + 4 * R ^ 2) by positivity]

/-- **The remainder of an affine approximation under a modulus.** Let `f` be differentiable at
every point of the closed ball of radius `‖v‖` about `ω`, let `L` be a continuous linear map with
`‖f'(ω + w) - L‖ ≤ φ ‖w‖` for `‖w‖ ≤ ‖v‖`, and let `φ` be monotone on `[0, ‖v‖]`. Then
`‖f(ω + v) - f(ω) - L v‖ ≤ ∫₀^‖v‖ φ`. For `L = 0` this bounds the increment
`‖f(ω + v) - f(ω)‖`. -/
theorem TauCeti.norm_add_sub_sub_le_integral {f : E → F} (ω v : E) (L : E →L[ℝ] F) {φ : ℝ → ℝ}
    (hf : ∀ w, ‖w‖ ≤ ‖v‖ → DifferentiableAt ℝ f (ω + w)) (hφ : MonotoneOn φ (Icc 0 ‖v‖))
    (hφf : ∀ w, ‖w‖ ≤ ‖v‖ → ‖fderiv ℝ f (ω + w) - L‖ ≤ φ ‖w‖) :
    ‖f (ω + v) - f ω - L v‖ ≤ ∫ t in (0 : ℝ)..‖v‖, φ t := by
  rcases eq_or_ne v 0 with rfl | hv₀
  · simp
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv₀
  set u := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvpos.ne']
  have hscale : ‖v‖ • u = v := by rw [smul_smul, mul_inv_cancel₀ hvpos.ne', one_smul]
  have htu {t : ℝ} (ht : 0 ≤ t) : ‖t • u‖ = t := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, hu, mul_one]
  -- The remainder along the segment and its derivative.
  set R : ℝ → F := fun t ↦ f (ω + t • u) - L (t • u)
  have hR {t : ℝ} (ht : t ∈ Icc 0 ‖v‖) :
      HasDerivAt R ((fderiv ℝ f (ω + t • u) - L) u) t := by
    have hl : HasDerivAt (fun s : ℝ ↦ s • u) u t := by
      simpa using (hasDerivAt_id t).smul_const u
    have h₁ := (hf (t • u) ((htu ht.1).trans_le ht.2)).hasFDerivAt.comp_hasDerivAt t
      (hl.const_add ω)
    have h₂ := L.hasFDerivAt.comp_hasDerivAt t hl
    -- `R` is the difference of the two composites.
    exact (h₁.sub h₂).congr_deriv (by simp)
  have hbound : ∀ᵐ t, t ∈ Ioo 0 ‖v‖ → ‖deriv R t‖ ≤ φ t := Filter.Eventually.of_forall
    fun t ht ↦ by
      rw [(hR (Ioo_subset_Icc_self ht)).deriv]
      calc _ ≤ ‖fderiv ℝ f (ω + t • u) - L‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ φ t := by
          simpa only [hu, mul_one, htu ht.1.le] using
            hφf (t • u) ((htu ht.1.le).trans_le ht.2.le)
  have hlin : ‖R ‖v‖ - R 0‖ ≤ ∫ t in (0 : ℝ)..‖v‖, φ t :=
    norm_sub_le_integral_of_norm_deriv_le_of_le hvpos.le
      (fun _ ht ↦ (hR ht).continuousAt.continuousWithinAt)
      (fun _ ht ↦ (hR (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt) hbound
      (hφ.mono (uIcc_of_le hvpos.le).le).intervalIntegrable
  simpa only [R, hscale, zero_smul, add_zero, map_zero, sub_zero, sub_right_comm] using hlin

/-- **The linearization remainder under a modulus for the derivative.** Let `f` be differentiable
at every point of the closed ball of radius `‖v‖` about `ω`, with
`‖f'(ω + w) - f'(ω)‖ ≤ φ ‖w‖` for `‖w‖ ≤ ‖v‖` and `φ` monotone on `[0, ‖v‖]`. Then
`‖f(ω + v) - f(ω) - f'(ω) v‖ ≤ ∫₀^‖v‖ φ`. -/
theorem TauCeti.norm_add_sub_sub_fderiv_le_integral {f : E → F} (ω v : E) {φ : ℝ → ℝ}
    (hf : ∀ w, ‖w‖ ≤ ‖v‖ → DifferentiableAt ℝ f (ω + w)) (hφ : MonotoneOn φ (Icc 0 ‖v‖))
    (hφf : ∀ w, ‖w‖ ≤ ‖v‖ → ‖fderiv ℝ f (ω + w) - fderiv ℝ f ω‖ ≤ φ ‖w‖) :
    ‖f (ω + v) - f ω - fderiv ℝ f ω v‖ ≤ ∫ t in (0 : ℝ)..‖v‖, φ t :=
  TauCeti.norm_add_sub_sub_le_integral ω v _ hf hφ hφf

/-- If the derivative of `g` is differentiable and the second iterated derivative of `g` is bounded
by `C`, then the derivative of `g` is Lipschitz with constant `C`. The second derivative need not be
continuous. -/
theorem TauCeti.lipschitzWith_fderiv_of_norm_iteratedFDeriv_le {C : ℝ}
    (hg : Differentiable ℝ (fderiv ℝ g)) (hC : ∀ y, ‖iteratedFDeriv ℝ 2 g y‖ ≤ C) :
    LipschitzWith C.toNNReal (fderiv ℝ g) :=
  TauCeti.lipschitzWith_of_norm_fderiv_le hg fun y ↦ by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact hC y

/-- A `C²` map whose second iterated derivative is bounded has a Lipschitz derivative. -/
theorem ContDiff.exists_lipschitzWith_fderiv (hg : ContDiff ℝ 2 g)
    (hb : ∃ C, ∀ y, ‖iteratedFDeriv ℝ 2 g y‖ ≤ C) : ∃ L : ℝ≥0, LipschitzWith L (fderiv ℝ g) :=
  hb.elim fun C hC ↦ ⟨C.toNNReal, TauCeti.lipschitzWith_fderiv_of_norm_iteratedFDeriv_le
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiable (by simp)) hC⟩

/-- If the first two iterated derivatives of a `C²` map are bounded by `C`, then its derivative is
bounded by `C` and `C`-Lipschitz. -/
theorem ContDiff.norm_fderiv_le_and_lipschitzWith_fderiv {C : ℝ≥0} (hg : ContDiff ℝ 2 g)
    (h₁ : ∀ y, ‖iteratedFDeriv ℝ 1 g y‖ ≤ C) (h₂ : ∀ y, ‖iteratedFDeriv ℝ 2 g y‖ ≤ C) :
    (∀ y, ‖fderiv ℝ g y‖ ≤ C) ∧ LipschitzWith C (fderiv ℝ g) :=
  ⟨fun y ↦ norm_iteratedFDeriv_one (𝕜 := ℝ) g ▸ h₁ y, by
    simpa only [Real.toNNReal_coe] using TauCeti.lipschitzWith_fderiv_of_norm_iteratedFDeriv_le
      ((hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) h₂⟩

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

section PartialLipschitz

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {f : E × F → G} {f' : E × F →L[𝕜] G} {c₀ : E} {z₀ : F}

/-- **Lipschitz bound in the second variable, uniform in the first.** If `f : E × F → G` is
strictly differentiable at `(c₀, z₀)` and `K` exceeds the norm of its partial derivative
`f' ∘L inr` in the second variable, then on a fixed neighbourhood of `z₀` the maps `z ↦ f (c, z)`
are `K`-Lipschitz for every `c` near `c₀`. This is the parametric form of
`HasStrictFDerivAt.exists_lipschitzOnWith_of_nnNorm_lt`, which it applies to `f - f'`. -/
theorem HasStrictFDerivAt.exists_mem_nhds_eventually_lipschitzOnWith_prodMk_of_nnNorm_lt
    (hf : HasStrictFDerivAt f f' (c₀, z₀)) (K : ℝ≥0)
    (hK : ‖f' ∘L ContinuousLinearMap.inr 𝕜 E F‖₊ < K) :
    ∃ t ∈ 𝓝 z₀, ∀ᶠ c in 𝓝 c₀, LipschitzOnWith K (fun z ↦ f (c, z)) t := by
  set L := f' ∘L ContinuousLinearMap.inr 𝕜 E F
  -- `f - f'` has strict derivative `0`, so it is `(K - ‖L‖)`-Lipschitz on a product neighbourhood.
  obtain ⟨s, hs, hHs⟩ := (hf.sub f'.hasStrictFDerivAt).exists_lipschitzOnWith_of_nnNorm_lt
    (K - ‖L‖₊) (by simpa using hK)
  obtain ⟨u, hu, t, ht, hut⟩ := mem_nhds_prod_iff.1 hs
  refine ⟨t, ht, mem_of_superset hu fun c hc ↦ LipschitzOnWith.of_dist_le_mul fun z hz z' hz' ↦ ?_⟩
  have hsplit : f (c, z) - f (c, z') = ((f - f') (c, z) - (f - f') (c, z')) + L (z - z') := by
    simp only [Pi.sub_apply, L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
    have : f' (0, z - z') = f' (c, z) - f' (c, z') := by
      rw [← map_sub, Prod.mk_sub_mk, sub_self]
    rw [this]
    abel
  have hH := hHs.dist_le_mul (c, z) (hut ⟨hc, hz⟩) (c, z') (hut ⟨hc, hz'⟩)
  simp only [dist_eq_norm, Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero, norm_nonneg,
    sup_of_le_right, NNReal.coe_sub hK.le, coe_nnNorm] at hH
  simp only [dist_eq_norm, hsplit]
  calc _ ≤ (K - ‖L‖) * ‖z - z'‖ + ‖L‖ * ‖z - z'‖ := norm_add_le_of_le hH (L.le_opNorm _)
    _ = K * ‖z - z'‖ := by ring

end PartialLipschitz

section RemainderFamily

variable {𝕜 Λ E F : Type*} [RCLike 𝕜] [NormedAddCommGroup Λ] [NormedSpace 𝕜 Λ]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : Λ → E → F} {A : E →L[𝕜] F} {x : Λ → E} {c₀ : Λ} {x₀ : E} {n : WithTop ℕ∞}

/-- **The remainders of a smooth family at a moving base point.** If `(c, z) ↦ V c z` is `C^n`,
`n ≠ 0`, at `(c₀, x₀)`, the base point `x` is `C^n` at `c₀` with `x c₀ = x₀`, and `V c₀` has
derivative `A` at `x₀`, then the remainder `(c, z) ↦ V c (x c + z) - A z` is `C^n` at `(c₀, 0)`.
Its partial derivative in `z` vanishes there
(`HasFDerivAt.hasFDerivAt_comp_add_sub_zero`), so for every `ε > 0` the remainders of `V c` at
`x c` are `ε`-Lipschitz on one neighbourhood of `0` for all `c` near `c₀`
(`HasStrictFDerivAt.exists_mem_nhds_eventually_lipschitzOnWith_prodMk_of_nnNorm_lt`). -/
theorem ContDiffAt.exists_mem_nhds_eventually_lipschitzOnWith_comp_add_sub
    (hV : ContDiffAt 𝕜 n (fun p : Λ × E ↦ V p.1 p.2) (c₀, x₀)) (hn : n ≠ 0)
    (hA : HasFDerivAt (V c₀) A x₀) (hxc₀ : x c₀ = x₀) (hx : ContDiffAt 𝕜 n x c₀) :
    ContDiffAt 𝕜 n (fun p : Λ × E ↦ V p.1 (x p.1 + p.2) - A p.2) (c₀, 0) ∧
      ∀ ε : ℝ≥0, 0 < ε → ∃ t ∈ 𝓝 (0 : E),
        ∀ᶠ c in 𝓝 c₀, LipschitzOnWith ε (fun z ↦ V c (x c + z) - A z) t := by
  set G : Λ × E → F := fun p ↦ V p.1 (x p.1 + p.2) - A p.2
  have hV' : ContDiffAt 𝕜 n (fun p : Λ × E ↦ V p.1 p.2) (c₀, x c₀ + 0) := by
    rwa [add_zero, hxc₀]
  have hG : ContDiffAt 𝕜 n G (c₀, 0) :=
    (hV'.comp (c₀, 0) (contDiffAt_fst.prodMk ((hx.comp _ contDiffAt_fst).add contDiffAt_snd))).sub
      (A.contDiff.contDiffAt.comp _ contDiffAt_snd)
  have hG0 : HasFDerivAt (fun z ↦ G (c₀, z)) (0 : E →L[𝕜] F) 0 := by
    simpa only [G, hxc₀] using hA.hasFDerivAt_comp_add_sub_zero
  -- The partial derivative of `G` in `z` at `(c₀, 0)` is the derivative of `G (c₀, ·)`, zero.
  have hDinr : fderiv 𝕜 G (c₀, 0) ∘L .inr 𝕜 Λ E = 0 :=
    (((hG.differentiableAt hn).hasFDerivAt).comp (0 : E) (hasFDerivAt_prodMk_right c₀ 0)).unique
      hG0
  exact ⟨hG, fun ε hε ↦ (hG.hasStrictFDerivAt_fderiv hn
    ).exists_mem_nhds_eventually_lipschitzOnWith_prodMk_of_nnNorm_lt ε (by simpa [hDinr] using hε)⟩

end RemainderFamily
