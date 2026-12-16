/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Analysis.Calculus.Monotone
import TauCeti.Analysis.Calculus.PowerGrowth
import TauCeti.Topology.MetricSpace.Holder

/-!
# Gradient Hölder bounds from tangent growth

Let `u` be a real function on a real inner product space and `Ω` a set. A slope `p` supports `u`
at `x` relative to `Ω` when `u x + ⟪y - x, p⟫ ≤ u y` for every `y ∈ Ω`; a function convex on an
open subset of a finite-dimensional space has such a slope at each point
(`ConvexOn.exists_forall_add_inner_le`). A one-sided power bound of order `1 + α`, `α > 0`, above
a supporting plane at `x` makes `u` differentiable at `x` with gradient the slope of that plane,
and controls the distance from that slope to the supporting slopes at nearby points. Uniform
tangent growth and bounded supporting slopes on a set give the standard `HolderOnWith` bound for
the gradient there. A local comparison of the tangent errors in the two directions gives this
growth by a scalar differential inequality along rays, which only needs to hold almost
everywhere.

Neither differentiability nor a global Lipschitz bound is assumed: differentiability is a
conclusion on the set where the hypotheses hold, and only the supporting slopes near that set are
assumed bounded. This is the form needed for Brenier potentials, which need not be differentiable
outside the source domain.

## Main statements

* `TauCeti.norm_sub_le_of_tangent_growth` — tangent growth at `x` bounds the distance from its
  slope to the supporting slopes at nearby points;
* `TauCeti.hasGradientAt_of_tangent_growth` — tangent growth of order `1 + α`, `α > 0`, above a
  supporting plane makes its slope the gradient;
* `TauCeti.exists_holderOnWith_gradient_of_tangent_growth` — uniform tangent growth and bounded
  supporting slopes give a differentiable function with Hölder gradient;
* `TauCeti.exists_holderOnWith_gradient_of_soft_comparison` — a uniform comparison of tangent
  errors gives the same conclusion, with exponent `κ⁻¹`.

## References

The soft-comparison implication follows the tangent-growth argument of Forzani and Maldonado,
Nonlinear Analysis 57 (2004), 815–829, Theorem 7. The proof is adapted from the
[KLS formalization](https://github.com/human-ai-mathematics/kls-lean/blob/65810c73f9dd7945fc646ab484cb19d673f5291d/formalization/FunctionalInequalities/Analysis/Convex/Section/Engulfing.lean).
-/

public section

open Set Metric Filter
open scoped Gradient NNReal RealInnerProductSpace Topology

namespace TauCeti

/-- **Power growth from supporting lines.** Let `0 ≤ a`, and let `f ≥ 0` on `[0, 1]` have at each
`s ∈ (0, 1]` a supporting line on `[0, 1]` whose slope `σ` satisfies `a f(s) ≤ s σ`. Then
`f t ≤ t ^ a f(1)` for every `t ∈ (0, 1]`. The supporting slope is the derivative wherever `f` is
differentiable, which is almost everywhere since `f` is monotone. -/
private lemma le_rpow_mul_of_forall_supporting {f : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ f t)
    (hsupp : ∀ s ∈ Ioc (0 : ℝ) 1, ∃ σ, (∀ t ∈ Icc (0 : ℝ) 1, f s + (t - s) * σ ≤ f t) ∧
      a * f s ≤ s * σ)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) : f t ≤ t ^ a * f 1 := by
  have hIcc : Icc t 1 ⊆ Ioc 0 1 := fun s hs => ⟨ht.1.trans_le hs.1, hs.2⟩
  -- `f` is monotone on `[t, 1]`, since the supporting slopes there are nonnegative.
  have hmono : MonotoneOn f (Icc t 1) := by
    intro s hs s' hs' hss'
    obtain ⟨σ, hσ, haσ⟩ := hsupp s (hIcc hs)
    have hfs := mul_nonneg ha (hf s (Ioc_subset_Icc_self (hIcc hs)))
    have hσ0 : 0 ≤ σ := by nlinarith [(hIcc hs).1]
    nlinarith [hσ s' (Ioc_subset_Icc_self (hIcc hs')), mul_nonneg (sub_nonneg.2 hss') hσ0]
  -- At a point of differentiability the derivative is the supporting slope.
  have hae : ∀ᵐ s, s ∈ Ioo t 1 →
      a * f s ≤ s * (1 + 0 * s) * deriv f s + 0 * s ^ (⌊a⌋₊ + 1) := by
    filter_upwards [(hmono.mono Ioo_subset_Icc_self).ae_differentiableWithinAt_of_mem]
      with s hd hs
    obtain ⟨σ, hσ, haσ⟩ := hsupp s (hIcc (Ioo_subset_Icc_self hs))
    have hd' := (hd hs).differentiableAt (Ioo_mem_nhds hs.1 hs.2)
    have hmin : IsLocalMin (fun τ => f τ - τ * σ) s := by
      filter_upwards [Icc_mem_nhds (ht.1.trans hs.1) hs.2] with τ hτ
      linarith [hσ τ hτ]
    have hderiv := hmin.hasDerivAt_eq_zero (hd'.hasDerivAt.sub (hasDerivAt_mul_const σ))
    simp only [zero_mul, add_zero, mul_one]
    rwa [show deriv f s = σ by linarith]
  have key := rpow_mul_add_le_rpow_mul_add_of_mul_le_mul_deriv_add (n := ⌊a⌋₊ + 1) ht.1 ht.2
    le_rfl (by exact_mod_cast Nat.lt_floor_add_one a) le_rfl hmono
    (hf t (Ioc_subset_Icc_self ht)) hae
  simpa using key

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A one-sided tangent growth bound at `x` with slope `p` on `closedBall x r` bounds the distance
from `p` to any slope `q` supporting `u` on that ball at a point `y ≠ x` with `‖y - x‖ ≤ r / 2`,
provided the plane of slope `p` at `x` lies below `u` at `y`, with the same power exponent. -/
theorem norm_sub_le_of_tangent_growth {u : E → ℝ} {x y p q : E} {C α : ℝ≥0} {r : ℝ}
    (hxy : y ≠ x) (hp : u x + ⟪y - x, p⟫ ≤ u y)
    (hq : ∀ z ∈ closedBall x r, u y + ⟪z - y, q⟫ ≤ u z)
    (hgrowth : ∀ z ∈ closedBall x r, u z ≤ u x + ⟪z - x, p⟫ + C * ‖z - x‖ ^ (1 + (α : ℝ)))
    (hy : ‖y - x‖ ≤ r / 2) :
    ‖q - p‖ ≤ 2 ^ (1 + (α : ℝ)) * C * ‖y - x‖ ^ (α : ℝ) := by
  set v : E := q - p with hv_def
  rcases eq_or_ne v 0 with hv | hv
  · rw [hv, norm_zero]
    positivity
  have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hspos : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  set s : ℝ := ‖y - x‖
  -- Test the slopes against the vector `w` of length `s` in the direction of `v`.
  set w : E := (s / ‖v‖) • v with hw_def
  have hvw : ⟪w, v⟫ = s * ‖v‖ := by
    rw [hw_def, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  have hyw : ‖y + w - x‖ ≤ 2 * s := by
    rw [add_sub_right_comm, two_mul]
    refine (norm_add_le _ _).trans_eq ?_
    rw [hw_def, norm_smul, Real.norm_of_nonneg (div_pos hspos hvpos).le,
      div_mul_cancel₀ _ hvpos.ne']
  have hmem : y + w ∈ closedBall x r := mem_closedBall_iff_norm.2 (hyw.trans (by linarith))
  refine le_of_mul_le_mul_left ?_ hspos
  calc s * ‖v‖ = ⟪w, v⟫ := hvw.symm
    _ ≤ u (y + w) - u x - ⟪y + w - x, p⟫ := by
      -- `u` lies above the plane of slope `q` at `y`, and that plane above the one at `x`.
      have h := hq (y + w) hmem
      rw [add_sub_cancel_left] at h
      rw [hv_def, inner_sub_right, add_sub_right_comm y w x, inner_add_left]
      linarith only [h, hp]
    _ ≤ C * ‖y + w - x‖ ^ (1 + (α : ℝ)) := by linarith only [hgrowth (y + w) hmem]
    _ ≤ C * (2 * s) ^ (1 + (α : ℝ)) := by gcongr
    _ = s * (2 ^ (1 + (α : ℝ)) * C * s ^ (α : ℝ)) := by
      rw [Real.mul_rpow zero_le_two hspos.le, Real.rpow_add hspos, Real.rpow_one]
      ring

/-- A slope `p` supporting `u` near `x`, above which `u` grows at most like `‖· - x‖ ^ (1 + α)`
with `α > 0`, is the gradient of `u` at `x`. -/
theorem hasGradientAt_of_tangent_growth [CompleteSpace E] {u : E → ℝ} {x p : E} {C α : ℝ≥0}
    (hα : 0 < α) {r : ℝ} (hr : 0 < r) (hp : ∀ z ∈ closedBall x r, u x + ⟪z - x, p⟫ ≤ u z)
    (hgrowth : ∀ z ∈ closedBall x r, u z ≤ u x + ⟪z - x, p⟫ + C * ‖z - x‖ ^ (1 + (α : ℝ))) :
    HasGradientAt u p x := by
  rw [hasGradientAt_iff_isLittleO]
  refine Asymptotics.isLittleO_iff.2 fun c hc => ?_
  have hα' : (0 : ℝ) < α := hα
  have hlim : Tendsto (fun z => (C : ℝ) * ‖z - x‖ ^ (α : ℝ)) (𝓝 x) (𝓝 0) := by
    have hcont : Continuous fun z => (C : ℝ) * ‖z - x‖ ^ (α : ℝ) :=
      continuous_const.mul ((continuous_id.sub continuous_const).norm.rpow_const
        fun _ => Or.inr hα'.le)
    simpa [Real.zero_rpow hα'.ne'] using hcont.tendsto x
  filter_upwards [hlim.eventually (gt_mem_nhds hc), closedBall_mem_nhds x hr] with z hz hzr
  have h1 := hp z hzr
  have h2 := hgrowth z hzr
  rw [Real.rpow_one_add' (norm_nonneg _) (by positivity)] at h2
  rw [real_inner_comm, Real.norm_eq_abs, abs_le]
  constructor
  · nlinarith [norm_nonneg (z - x)]
  · nlinarith [norm_nonneg (z - x)]

/-- **Hölder gradients from tangent growth.** Let `0 < α` and `0 < r`, and let `K` be a set whose
closed `r`-balls lie in `Ω`. Suppose that `u` has a slope supporting it relative to `Ω` at each
point of `K`, that these slopes are bounded by `L`, and that above each such plane `u` grows at most
like `C ‖· - x‖ ^ (1 + α)` on the closed `r`-ball. Then `u` is differentiable at every point of `K`
and its gradient is `α`-Hölder on `K`. -/
theorem exists_holderOnWith_gradient_of_tangent_growth [CompleteSpace E] {u : E → ℝ}
    {Ω K : Set E} {C α : ℝ≥0} (hα : 0 < α) {r L : ℝ} (hr : 0 < r)
    (hΩ : ∀ x ∈ K, closedBall x r ⊆ Ω)
    (hsub : ∀ x ∈ K, ∃ p, ∀ y ∈ Ω, u x + ⟪y - x, p⟫ ≤ u y)
    (hL : ∀ x ∈ K, ∀ p, (∀ y ∈ Ω, u x + ⟪y - x, p⟫ ≤ u y) → ‖p‖ ≤ L)
    (hgrowth : ∀ x ∈ K, ∀ p, (∀ y ∈ Ω, u x + ⟪y - x, p⟫ ≤ u y) → ∀ z ∈ closedBall x r,
      u z ≤ u x + ⟪z - x, p⟫ + C * ‖z - x‖ ^ (1 + (α : ℝ))) :
    (∀ x ∈ K, DifferentiableAt ℝ u x) ∧ ∃ C' : ℝ≥0, HolderOnWith C' α (gradient u) K := by
  have hgrad (x : E) (hx : x ∈ K) (p : E) (hp : ∀ y ∈ Ω, u x + ⟪y - x, p⟫ ≤ u y) :
      HasGradientAt u p x :=
    hasGradientAt_of_tangent_growth hα hr (fun z hz => hp z (hΩ x hx hz)) (hgrowth x hx p hp)
  -- The gradient at a point of `K` is its supporting slope.
  have hsupp (x : E) (hx : x ∈ K) : ∀ y ∈ Ω, u x + ⟪y - x, ∇ u x⟫ ≤ u y := by
    obtain ⟨p, hp⟩ := hsub x hx
    rwa [(hgrad x hx p hp).gradient]
  refine ⟨fun x hx => (hgrad x hx _ (hsupp x hx)).differentiableAt, _,
    HolderOnWith.of_dist_lt_of_dist_le (K := (2 ^ (1 + (α : ℝ)) * (C : ℝ)).toNNReal)
      (D := (2 * L).toNNReal) (δ := (r / 2).toNNReal) (Real.toNNReal_pos.2 (half_pos hr))
      (fun x hx y hy hxy => ?_) fun x hx y hy => ?_⟩
  · rw [Real.coe_toNNReal _ (half_pos hr).le, dist_eq_norm, norm_sub_rev] at hxy
    rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm, norm_sub_rev x,
      norm_sub_rev (∇ u x)]
    rcases eq_or_ne y x with rfl | hyx
    · simp only [sub_self, norm_zero]
      positivity
    exact norm_sub_le_of_tangent_growth hyx (hsupp x hx y (hΩ x hx
      (mem_closedBall_iff_norm.2 (by linarith)))) (fun z hz => hsupp y hy z (hΩ x hx hz))
      (hgrowth x hx _ (hsupp x hx)) hxy.le
  · refine (dist_le_norm_add_norm _ _).trans ((Real.le_coe_toNNReal _).trans' ?_)
    linarith [hL x hx _ (hsupp x hx), hL y hy _ (hsupp y hy)]

/-- **Tangent growth along a ray from a soft comparison.** Let `p` support `u` at `x` relative to
`Ω`, which contains the segment from `x` to `x + w`, let every point of that segment other than `x`
carry a supporting slope, and let the tangent error at `x` be at most `κ` times the reverse tangent
error, for every supporting slope at each such point. Then the tangent error at `x` grows at most
like `t ^ (1 + κ⁻¹)` along the segment. -/
private lemma sub_inner_le_rpow_mul_of_soft {u : E → ℝ} {Ω : Set E} {x p w : E} {κ : ℝ}
    (hκ : 0 < κ) (hΩ : ∀ t ∈ Icc (0 : ℝ) 1, x + t • w ∈ Ω)
    (hp : ∀ y ∈ Ω, u x + ⟪y - x, p⟫ ≤ u y)
    (hsub : ∀ s ∈ Ioc (0 : ℝ) 1, ∃ q, ∀ y ∈ Ω, u (x + s • w) + ⟪y - (x + s • w), q⟫ ≤ u y)
    (hsoft : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q, (∀ y ∈ Ω, u (x + s • w) + ⟪y - (x + s • w), q⟫ ≤ u y) →
      u (x + s • w) - u x - ⟪x + s • w - x, p⟫ ≤
        κ * (u x - u (x + s • w) - ⟪x - (x + s • w), q⟫))
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    u (x + t • w) - u x - t * ⟪w, p⟫ ≤ t ^ (1 + κ⁻¹) * (u (x + w) - u x - ⟪w, p⟫) := by
  have h := le_rpow_mul_of_forall_supporting (f := fun τ => u (x + τ • w) - u x - τ * ⟪w, p⟫)
    (a := 1 + κ⁻¹) (by positivity) (fun τ hτ => ?_) (fun s hs => ?_) ht
  · simpa only [one_smul, one_mul] using h
  · have := hp _ (hΩ τ hτ)
    rw [add_sub_cancel_left, real_inner_smul_left] at this
    linarith
  · obtain ⟨q, hq⟩ := hsub s hs
    refine ⟨⟪w, q⟫ - ⟪w, p⟫, fun τ hτ => ?_, ?_⟩
    · have := hq _ (hΩ τ hτ)
      rw [show x + τ • w - (x + s • w) = (τ - s) • w by module, real_inner_smul_left] at this
      linarith
    · have := hsoft s hs q hq
      rw [add_sub_cancel_left, show x - (x + s • w) = (-s) • w by module, real_inner_smul_left,
        real_inner_smul_left] at this
      refine le_of_mul_le_mul_left ?_ hκ
      rw [← mul_assoc, mul_add, mul_one, mul_inv_cancel₀ hκ.ne']
      nlinarith

/-- **Tangent growth from a soft comparison.** Under the hypotheses of
`TauCeti.exists_holderOnWith_gradient_of_soft_comparison` at a point `x` with supporting slope `p`,
`u` grows at most like `2 L r / r ^ (1 + κ⁻¹) ‖· - x‖ ^ (1 + κ⁻¹)` above the plane of slope `p` on
the closed `r`-ball about `x`. -/
private lemma le_add_inner_add_mul_rpow_of_soft {u : E → ℝ} {Ω : Set E} {x p : E} {r L κ : ℝ}
    (hr : 0 < r) (hκ : 0 < κ) (hΩ : closedBall x r ⊆ Ω) (hp : ∀ y ∈ Ω, u x + ⟪y - x, p⟫ ≤ u y)
    (hsub : ∀ z ∈ closedBall x r, ∃ q, ∀ y ∈ Ω, u z + ⟪y - z, q⟫ ≤ u y)
    (hL : ∀ z ∈ closedBall x r, ∀ q, (∀ y ∈ Ω, u z + ⟪y - z, q⟫ ≤ u y) → ‖q‖ ≤ L)
    (hsoft : ∀ z ∈ closedBall x r, ∀ q, (∀ y ∈ Ω, u z + ⟪y - z, q⟫ ≤ u y) →
      u z - u x - ⟪z - x, p⟫ ≤ κ * (u x - u z - ⟪x - z, q⟫))
    {z : E} (hz : z ∈ closedBall x r) :
    u z ≤ u x + ⟪z - x, p⟫ + 2 * L * r / r ^ (1 + κ⁻¹) * ‖z - x‖ ^ (1 + κ⁻¹) := by
  have hpL := hL x (mem_closedBall_self hr.le) p hp
  rcases eq_or_ne z x with rfl | hzx
  · simp only [sub_self, inner_zero_left, norm_zero, add_zero]
    rw [Real.zero_rpow (by positivity), mul_zero, add_zero]
  have hd : 0 < ‖z - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hzx)
  -- The segment from `x` through `z` to the point `x + w` at distance `r`.
  set w : E := (r / ‖z - x‖) • (z - x) with hw_def
  have hw : ‖w‖ = r := by
    rw [hw_def, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hd.ne']
  have hseg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : x + t • w ∈ closedBall x r := by
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, hw, Real.norm_of_nonneg ht.1]
    nlinarith [ht.2]
  have ht : ‖z - x‖ / r ∈ Ioc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hr).2 (mem_closedBall_iff_norm.1 hz)⟩
  have hzw : x + (‖z - x‖ / r) • w = z := by
    rw [hw_def, smul_smul, show ‖z - x‖ / r * (r / ‖z - x‖) = 1 by field_simp, one_smul,
      add_sub_cancel]
  have hray := sub_inner_le_rpow_mul_of_soft hκ (fun t ht => hΩ (hseg t ht)) hp
    (fun s hs => hsub _ (hseg s (Ioc_subset_Icc_self hs)))
    (fun s hs => hsoft _ (hseg s (Ioc_subset_Icc_self hs))) ht
  rw [hzw, ← real_inner_smul_left, ← add_sub_cancel_left x ((‖z - x‖ / r) • w), hzw] at hray
  -- At the end of the segment the tangent error is at most `2 L r`.
  have hend : u (x + w) - u x - ⟪w, p⟫ ≤ 2 * L * r := by
    have hxw : x + w ∈ closedBall x r := by simpa using hseg 1 ⟨zero_le_one, le_rfl⟩
    obtain ⟨q, hq⟩ := hsub _ hxw
    have h1 := hq x (hΩ (mem_closedBall_self hr.le))
    rw [show x - (x + w) = -w by abel, inner_neg_left] at h1
    have h2 := real_inner_le_norm w q
    have h3 := neg_le_of_abs_le (abs_real_inner_le_norm w p)
    rw [hw] at h2 h3
    nlinarith [hL _ hxw q hq]
  have hpow : 0 ≤ (‖z - x‖ / r) ^ (1 + κ⁻¹) := by positivity
  calc u z ≤ u x + ⟪z - x, p⟫ + (‖z - x‖ / r) ^ (1 + κ⁻¹) * (2 * L * r) := by
        nlinarith [mul_le_mul_of_nonneg_left hend hpow]
    _ = _ := by
      rw [Real.div_rpow hd.le hr.le]
      ring

/-- **Hölder gradients from a soft comparison.** Let `0 < r` and `0 < κ`, and let `K` be a set
whose closed `r`-balls lie in `Ω`. Suppose that every point of these balls carries a slope
supporting `u` relative to `Ω`, that all such slopes are bounded by `L`, and that for `x ∈ K`, `z`
in the closed `r`-ball about `x` and supporting slopes `p` at `x` and `q` at `z`, the tangent
error at `x` is at most `κ` times the reverse one:
`u z - u x - ⟪z - x, p⟫ ≤ κ (u x - u z - ⟪x - z, q⟫)`. Then `u` is differentiable at every point
of `K` and its gradient is `κ⁻¹`-Hölder on `K`. -/
theorem exists_holderOnWith_gradient_of_soft_comparison [CompleteSpace E] {u : E → ℝ}
    {Ω K : Set E} {r L : ℝ} (hr : 0 < r) (hΩ : ∀ x ∈ K, closedBall x r ⊆ Ω)
    (hsub : ∀ x ∈ K, ∀ z ∈ closedBall x r, ∃ q, ∀ y ∈ Ω, u z + ⟪y - z, q⟫ ≤ u y)
    (hL : ∀ x ∈ K, ∀ z ∈ closedBall x r, ∀ q, (∀ y ∈ Ω, u z + ⟪y - z, q⟫ ≤ u y) → ‖q‖ ≤ L)
    {κ : ℝ≥0} (hκ : 0 < κ)
    (hsoft : ∀ x ∈ K, ∀ p, (∀ y ∈ Ω, u x + ⟪y - x, p⟫ ≤ u y) → ∀ z ∈ closedBall x r, ∀ q,
      (∀ y ∈ Ω, u z + ⟪y - z, q⟫ ≤ u y) → u z - u x - ⟪z - x, p⟫ ≤ κ * (u x - u z - ⟪x - z, q⟫)) :
    (∀ x ∈ K, DifferentiableAt ℝ u x) ∧ ∃ C : ℝ≥0, HolderOnWith C κ⁻¹ (gradient u) K := by
  have hκ' : (0 : ℝ) < κ := hκ
  set A : ℝ := 2 * L * r / r ^ (1 + (κ : ℝ)⁻¹)
  refine exists_holderOnWith_gradient_of_tangent_growth (C := A.toNNReal) (inv_pos.2 hκ) hr hΩ
    (fun x hx => hsub x hx x (mem_closedBall_self hr.le))
    (fun x hx p hp => hL x hx x (mem_closedBall_self hr.le) p hp)
    fun x hx p hp z hz => ?_
  have h := le_add_inner_add_mul_rpow_of_soft hr hκ' (hΩ x hx) hp (hsub x hx) (hL x hx)
    (hsoft x hx p hp) hz
  rw [NNReal.coe_inv]
  refine h.trans ?_
  gcongr
  exact Real.le_coe_toNNReal _

end TauCeti
