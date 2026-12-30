/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import TauCeti.Analysis.Complex.SiegelDomain.Kernel
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Classification.Siegel
import TauCeti.Analysis.InnerProductSpace.LinearIsometry.ImInner

/-!
# Displacement estimates in the Siegel domain

Let `e` be a unitary splitting of the coordinates of the complex unit ball, with pole `b`, and let
the parabolic group `P = N ⋊ (M × A)` of the Siegel domain act on the ball through
`TauCeti.SiegelParabolic.toProjective`. In the coordinates of the Siegel domain the invariant
distance is

`cosh (d(x, y) / √2) ^ 2 = ‖K(x, y)‖ ^ 2 / (ρ(x) * ρ(y))`,

where `ρ` is the height and `K` is the kernel `TauCeti.siegelKernel`. So the displacement
`d(p • x, x)` of an element of `P` is an elementary function of the coordinates of `x`.

The displacement of the vertical translation by `t` is `√2 * arsinh (|t| / (2 * ρ))`, which depends
only on the height. Along a vertical ray `y ↦ (u, v + i y)`, the displacement of an element with
dilation factor `s` tends to `√2 * |log s|`, so to `0` for a parabolic element.

For a parabolic element `γ` with fixed point `b`, the points of small displacement lie deep in the
horoballs at `b`: for every `c` there is `ε > 0` such that `d(γ • x, x) < ε` implies `ρ(x) > c`.
The displacement of a Heisenberg translation which is not vertical is not bounded on a horosphere,
so there is no such inclusion in the other direction.

## Main results

All declarations are in the namespace `TauCeti`.

* `cosh_dist_div_sq_eq_siegelKernel` and `sinh_dist_div_sq_eq_siegelKernel`: the
  distance in the coordinates of the Siegel domain.
* `SiegelHeisenberg.cosh_dist_toProjective_of_smul_div_sq`: the displacement of a Heisenberg
  translation.
* `SiegelHeisenberg.dist_toProjective_of_zero_smul`: the displacement of a vertical
  translation.
* `SiegelParabolic.tendsto_dist_toProjective_smul`: the displacement along a vertical ray.
* `Matrix.ProjectiveIndefiniteUnitaryGroup.exists_forall_dist_smul_lt_mem_horoball`: the points of
  small displacement of an element without fixed point in the ball lie in a given horoball.

## References

* N. Mok, *Projective algebraicity of minimal compactifications of complex-hyperbolic space
  forms of finite volume*, Progr. Math. 296 (2012), §1.
-/

public section

open Complex Filter Metric Topology WithLp
open scoped InnerProductSpace
open TauCeti.Matrix TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup

namespace TauCeti

attribute [local instance] trivialMulDistribMulAction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-! ### The distance in the coordinates of the Siegel domain -/

section Distance

variable {q : Type*} [Fintype q] (e : EuclideanSpace ℂ q ≃ₗᵢ[ℂ] WithLp 2 (E × ℂ))

/-- The Cayley transform maps the points of the ball to the Siegel domain. -/
theorem siegelCayley_toBall_mem_siegelDomain (x : HyperbolicBall ℂ q) :
    siegelCayley (e x.toBall) ∈ siegelDomain E :=
  siegelCayley_image_ball.le
    ⟨_, mem_ball_zero_iff.2 ((e.norm_map _).trans_lt x.norm_toBall_lt_one), rfl⟩

/-- Every point of the Siegel domain is the Cayley transform of a point of the ball. -/
theorem exists_siegelCayley_toBall_eq {z : E × ℂ} (hz : z ∈ siegelDomain E) :
    ∃ x : HyperbolicBall ℂ q, siegelCayley (e x.toBall) = z := by
  obtain ⟨w, hw, rfl⟩ := siegelCayley_image_ball.ge hz
  exact ⟨⟨⟨e.symm w, by simpa using hw⟩⟩, by simp⟩

/-- **The invariant distance in the coordinates of the Siegel domain**, in terms of the kernel
`TauCeti.siegelKernel` and the heights. -/
theorem cosh_dist_div_sq_eq_siegelKernel (x y : HyperbolicBall ℂ q) :
    Real.cosh (dist x y / √2) ^ 2 =
      ‖siegelKernel (siegelCayley (e x.toBall)) (siegelCayley (e y.toBall))‖ ^ 2 /
        (siegelHeight (siegelCayley (e x.toBall)) * siegelHeight (siegelCayley (e y.toBall))) := by
  have hs (z : HyperbolicBall ℂ q) : e z.toBall ∈ siegelCayley.source :=
    ball_subset_siegelCayley_source
      (mem_ball_zero_iff.2 ((e.norm_map _).trans_lt z.norm_toBall_lt_one))
  have hn (z : HyperbolicBall ℂ q) : ‖1 - (e z.toBall).snd‖ ≠ 0 :=
    norm_ne_zero_iff.2 (sub_ne_zero_of_ne (mem_siegelCayley_source.1 (hs z)).symm)
  have hx := hn x
  have hy := hn y
  rw [HyperbolicBall.dist_def, cosh_ballDist_div_sq x.norm_toBall_lt_one y.norm_toBall_lt_one,
    siegelKernel_siegelCayley (hs x) (hs y), siegelHeight_siegelCayley, siegelHeight_siegelCayley,
    e.norm_map, e.norm_map, e.inner_map_map, norm_div, norm_mul, RCLike.norm_conj,
    div_mul_div_comm, div_pow, mul_pow, div_div_div_cancel_right₀ (by positivity)]

/-- The hyperbolic sine of the invariant distance in the coordinates of the Siegel domain. -/
theorem sinh_dist_div_sq_eq_siegelKernel (x y : HyperbolicBall ℂ q) :
    Real.sinh (dist x y / √2) ^ 2 =
      ‖siegelKernel (siegelCayley (e x.toBall)) (siegelCayley (e y.toBall))‖ ^ 2 /
        (siegelHeight (siegelCayley (e x.toBall)) * siegelHeight (siegelCayley (e y.toBall))) -
          1 := by
  rw [← cosh_dist_div_sq_eq_siegelKernel, Real.cosh_sq]
  ring

end Distance

variable {q : Type*} [Fintype q] [DecidableEq q] (e : EuclideanSpace ℂ q ≃ₗᵢ[ℂ] WithLp 2 (E × ℂ))

/-! ### Heisenberg translations -/

namespace SiegelHeisenberg

/-- A Heisenberg translation acts on the Siegel domain by its affine formula. -/
theorem siegelCayley_toProjective_smul (n : SiegelHeisenberg E) (x : HyperbolicBall ℂ q) :
    siegelCayley (e (toProjective e n • x).toBall) = n • siegelCayley (e x.toBall) := by
  rw [← SiegelParabolic.toProjective_inl, HyperbolicBall.toBall_smul,
    SiegelParabolic.siegelCayley_toProjective_smul, SiegelParabolic.inl_smul]

/-- **The displacement of a Heisenberg translation** by `(a, t)` at a point with horizontal
coordinate `u` and height `ρ`:
`cosh (d / √2) ^ 2 = ((ρ + ‖a‖ ^ 2 / 2) ^ 2 + (2 * Im ⟪a, u⟫ - t / 2) ^ 2) / ρ ^ 2`. -/
theorem cosh_dist_toProjective_of_smul_div_sq (a : E) (t : ℝ) (x : HyperbolicBall ℂ q) :
    Real.cosh (dist (toProjective e (.of a t) • x) x / √2) ^ 2 =
      ((siegelHeight (siegelCayley (e x.toBall)) + ‖a‖ ^ 2 / 2) ^ 2 +
        (2 * (⟪a, (siegelCayley (e x.toBall)).1⟫_ℂ).im - t / 2) ^ 2) /
          siegelHeight (siegelCayley (e x.toBall)) ^ 2 := by
  rw [dist_comm, cosh_dist_div_sq_eq_siegelKernel e, siegelCayley_toProjective_smul,
    siegelHeight_smul, ← sq]
  generalize siegelCayley (e x.toBall) = z
  have hre : (siegelKernel z (of a t • z)).re = siegelHeight z + ‖a‖ ^ 2 / 2 := by
    rw [re_siegelKernel, siegelHeight_smul, of_smul, sub_add_cancel_left, norm_neg]
    ring
  have him : (siegelKernel z (of a t • z)).im = 2 * (⟪a, z.1⟫_ℂ).im - t / 2 := by
    have h1 : (⟪z.1, z.1⟫_ℂ).im = 0 := inner_self_im (𝕜 := ℂ) z.1
    have h2 : (⟪z.1, a⟫_ℂ).im = -(⟪a, z.1⟫_ℂ).im := by
      rw [← inner_conj_symm z.1 a, conj_im]
    have h3 : (z.2 + 2 * I * ⟪a, z.1⟫_ℂ + I * ‖a‖ ^ 2 + t).re =
        z.2.re - 2 * (⟪a, z.1⟫_ℂ).im + t := by
      simp [← ofReal_pow]
      ring
    rw [im_siegelKernel, of_smul, h3, inner_add_right, add_im, h1, h2]
    ring
  rw [← hre, ← him, ← normSq_eq_norm_sq, normSq_apply]
  ring

/-- **The displacement of a vertical translation** by `t` depends only on the height `ρ`: it is
`√2 * arsinh (|t| / (2 * ρ))`. -/
theorem dist_toProjective_of_zero_smul (t : ℝ) (x : HyperbolicBall ℂ q) :
    dist (toProjective e (.of 0 t) • x) x =
      √2 * Real.arsinh (|t| / (2 * siegelHeight (siegelCayley (e x.toBall)))) := by
  have hρ := mem_siegelDomain.1 (siegelCayley_toBall_mem_siegelDomain e x)
  have h := cosh_dist_toProjective_of_smul_div_sq e 0 t x
  set ρ := siegelHeight (siegelCayley (e x.toBall))
  set d := dist (toProjective e (.of 0 t) • x) x with hd
  have hsinh : Real.sinh (d / √2) = |t| / (2 * ρ) := by
    refine (pow_left_inj₀ (Real.sinh_nonneg_iff.2 (by positivity)) (by positivity)
      two_ne_zero).1 ?_
    rw [Real.cosh_sq, ← eq_sub_iff_add_eq] at h
    rw [h, div_pow, sq_abs]
    simp
    field_simp
    ring
  rw [← hsinh, Real.arsinh_sinh, mul_div_cancel₀ _ (by positivity)]

end SiegelHeisenberg

namespace SiegelParabolic

/-! ### The displacement along vertical rays -/

/-- The displacement at the point `(u, v + i y)` of an element of the parabolic group with dilation
factor `s`, as a function of `y⁻¹` which is continuous at `0`. -/
private theorem dist_toProjective_smul_eq (p : SiegelParabolic E) {u : E} {v : ℂ} {y : ℝ}
    (hy0 : 0 < y) {x : HyperbolicBall ℂ q} (hx : siegelCayley (e x.toBall) = (u, v + y * I)) :
    dist (toProjective e p • x) x =
      √2 * Real.arsinh √(‖siegelKernel (u, v) (p • (u, v)) * ((y⁻¹ : ℝ) : ℂ) +
        ((1 + p.scale ^ 2) / 2 : ℝ)‖ ^ 2 /
          (p.scale ^ 2 * (siegelHeight (u, v) * y⁻¹ + 1) ^ 2) - 1) := by
  set s := p.scale with hsdef
  set z : E × ℂ := (u, v) with hz
  -- The kernel and the heights are affine functions of `y`.
  have hK : siegelKernel ((u, v + y * I) : E × ℂ) (p • (u, v + y * I)) =
      siegelKernel z (p • z) + ((1 + s ^ 2) / 2 * y : ℝ) := by
    simp only [hz, siegelKernel_def, smul_def, ← hsdef]
    rw [← SiegelHeisenberg.of_right_left p.left, SiegelHeisenberg.of_smul,
      SiegelHeisenberg.of_smul]
    simp only [map_add, map_mul, conj_ofReal, conj_I]
    push_cast
    linear_combination (-(y : ℂ) * (1 + (s : ℂ) ^ 2) / 2) * I_sq
  have hρ : siegelHeight ((u, v + y * I) : E × ℂ) = siegelHeight z + y := by
    simp [hz, siegelHeight_def]
    ring
  have h := sinh_dist_div_sq_eq_siegelKernel e x (toProjective e p • x)
  rw [HyperbolicBall.toBall_smul, siegelCayley_toProjective_smul, hx, siegelHeight_smul, hK, hρ,
    ← hsdef] at h
  have hyC : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy0.ne'
  have h1 : siegelKernel z (p • z) + ((1 + s ^ 2) / 2 * y : ℝ) =
      (siegelKernel z (p • z) * ((y⁻¹ : ℝ) : ℂ) + ((1 + s ^ 2) / 2 : ℝ)) * (y : ℂ) := by
    push_cast
    field_simp
  have h2 : siegelHeight z + y = (siegelHeight z * y⁻¹ + 1) * y := by field_simp
  have h3 (k : ℝ) : (k * y) ^ 2 / ((siegelHeight z * y⁻¹ + 1) * y *
      (s ^ 2 * ((siegelHeight z * y⁻¹ + 1) * y))) =
        k ^ 2 / (s ^ 2 * (siegelHeight z * y⁻¹ + 1) ^ 2) := by
    rw [← mul_div_mul_right (k ^ 2) _ (pow_ne_zero 2 hy0.ne')]
    congr 1 <;> ring
  rw [h1, h2, norm_mul, norm_real, Real.norm_of_nonneg hy0.le, h3] at h
  rw [← h, Real.sqrt_sq (Real.sinh_nonneg_iff.2 (by positivity)), Real.arsinh_sinh,
    mul_div_cancel₀ _ (by positivity), dist_comm]

/-- **The displacement along a vertical ray**: if `x y` has the coordinates `(u, v + i y)`, the
displacement at `x y` of an element of the parabolic group with dilation factor `s` tends to
`√2 * |log s|` as `y → ∞`. For the elements of `M ⬝ N`, and so for all parabolic ones, the limit is
`0`. -/
theorem tendsto_dist_toProjective_smul (p : SiegelParabolic E) {u : E} {v : ℂ}
    {x : ℝ → HyperbolicBall ℂ q}
    (hx : ∀ᶠ y in atTop, siegelCayley (e (x y).toBall) = (u, v + y * I)) :
    Tendsto (fun y ↦ dist (toProjective e p • x y) (x y)) atTop (𝓝 (√2 * |Real.log p.scale|)) := by
  have hs := p.scale_pos
  have hcont : ContinuousAt (fun r : ℝ ↦ √2 * Real.arsinh √(‖siegelKernel (u, v) (p • (u, v)) *
      (r : ℂ) + ((1 + p.scale ^ 2) / 2 : ℝ)‖ ^ 2 /
        (p.scale ^ 2 * (siegelHeight (u, v) * r + 1) ^ 2) - 1)) 0 := by
    refine ContinuousAt.mul continuousAt_const (ContinuousAt.arsinh (ContinuousAt.sqrt
      ((ContinuousAt.div (by fun_prop) (by fun_prop) ?_).sub continuousAt_const)))
    simp [hs.ne']
  -- At `r = 0` the argument of the root is `sinh (log s) ^ 2`.
  have hlim : ‖((1 + p.scale ^ 2) / 2 : ℝ)‖ ^ 2 / p.scale ^ 2 - 1 =
      Real.sinh |Real.log p.scale| ^ 2 := by
    rw [← Real.abs_sinh, sq_abs, Real.sinh_log hs, Real.norm_eq_abs, sq_abs]
    field_simp
    ring
  have h := (hcont.tendsto.comp tendsto_inv_atTop_zero).congr' (f₂ := fun y ↦
    dist (toProjective e p • x y) (x y)) <| by
      filter_upwards [hx, eventually_gt_atTop 0] with y hy hy0
      exact (dist_toProjective_smul_eq e p hy0 hy).symm
  simpa only [ofReal_zero, mul_zero, zero_add, one_pow, mul_one, norm_real, hlim,
    Real.sqrt_sq (Real.sinh_nonneg_iff.2 (abs_nonneg _)), Real.arsinh_sinh] using h

/-! ### Points of small displacement -/

/-- If the horizontal part `a` of an element `(a, t) U` of `M ⬝ N` is of the form `u₀ - U u₀`, a
Heisenberg translation conjugates the element to `(0, τ) U`. -/
private theorem exists_smul_smul_eq (U : E ≃ₗᵢ[ℂ] E) (u₀ : E) (t : ℝ) :
    ∃ τ : ℝ, ∀ w : E × ℂ,
      (.inl (.of (u₀ - U u₀) t) * .inr (U, 1) : SiegelParabolic E) •
        SiegelHeisenberg.of u₀ 0 • w = SiegelHeisenberg.of u₀ 0 • (U w.1, w.2 + τ) := by
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, (SiegelHeisenberg.of u₀ 0)⁻¹ * .of (u₀ - U u₀) t * .of (U u₀) 0 =
      SiegelHeisenberg.of 0 τ := by
    rw [SiegelHeisenberg.inv_of, SiegelHeisenberg.of_mul_of, SiegelHeisenberg.of_mul_of]
    exact ⟨_, SiegelHeisenberg.of_inj.2 ⟨by abel, rfl⟩⟩
  refine ⟨τ, fun w ↦ ?_⟩
  have h1 : ((U (SiegelHeisenberg.of u₀ 0 • w).1, (SiegelHeisenberg.of u₀ 0 • w).2) : E × ℂ) =
      SiegelHeisenberg.of (U u₀) 0 • (U w.1, w.2) := by
    simp [SiegelHeisenberg.of_smul]
  have h2 : SiegelHeisenberg.of (0 : E) τ • ((U w.1, w.2) : E × ℂ) = (U w.1, w.2 + τ) :=
    SiegelHeisenberg.of_zero_smul τ _
  rw [mul_smul, inl_smul, inr_smul, Positive.val_one, ofReal_one, one_smul, one_pow, one_mul,
    h1, ← mul_smul, ← h2, ← hτ, ← mul_smul, mul_assoc,
    mul_inv_cancel_left]

/-- An element of `M ⬝ N` without fixed point in the Siegel domain moves the horizontal coordinate
of every point by at least `δ`, or the kernel of the point and its image has imaginary part at
least `δ` in absolute value. -/
private theorem exists_le_norm_sub_or_le_abs_im_siegelKernel [FiniteDimensional ℂ E]
    {p : SiegelParabolic E} (hs : p.scale = 1) (hfix : ∀ z ∈ siegelDomain E, p • z ≠ z) :
    ∃ δ > 0, ∀ z : E × ℂ, δ ≤ ‖(p • z).1 - z.1‖ ∨ δ ≤ |(siegelKernel z (p • z)).im| := by
  obtain ⟨a, t, U, rfl⟩ : ∃ (a : E) (t : ℝ) (U : E ≃ₗᵢ[ℂ] E),
      p = .inl (.of a t) * .inr (U, 1) := by
    refine ⟨p.left.right.toAdd, p.left.left.toAdd, p.right.1, ?_⟩
    have hr : p.right = (p.right.1, 1) := Prod.ext rfl (Subtype.ext ((scale_def p).symm.trans hs))
    rw [SiegelHeisenberg.of_right_left, ← hr, SemidirectProduct.inl_left_mul_inr_right]
  let S : E →ₗ[ℂ] E := LinearMap.id - U.toLinearEquiv.toLinearMap
  have hS (u : E) : S u = u - U u := rfl
  by_cases ha : a ∈ LinearMap.range S
  · obtain ⟨u₀, rfl⟩ := ha
    obtain ⟨τ, hτ⟩ := exists_smul_smul_eq U u₀ t
    rw [← hS] at hτ
    -- After conjugation the element is `(u, v) ↦ (U u, v + τ)`, with `τ ≠ 0`.
    have hτ0 : τ ≠ 0 := by
      rintro rfl
      refine hfix (SiegelHeisenberg.of u₀ 0 • ((0 : E), I)) (by simp [mem_siegelDomain]) ?_
      rw [hτ]
      simp
    obtain ⟨C, hC, hCU⟩ := U.toLinearIsometry.exists_abs_im_inner_apply_le
    refine ⟨min 1 (|τ| / (4 * (C + 1))), by positivity, fun z ↦ or_iff_not_imp_left.2 fun hz ↦ ?_⟩
    obtain ⟨w, rfl⟩ : ∃ w, SiegelHeisenberg.of u₀ 0 • w = z :=
      ⟨(SiegelHeisenberg.of u₀ 0)⁻¹ • z, smul_inv_smul _ _⟩
    rw [hτ] at hz ⊢
    rw [SiegelHeisenberg.siegelKernel_smul_smul, im_siegelKernel]
    simp only [SiegelHeisenberg.of_smul, add_sub_add_right_eq_sub, not_le, lt_min_iff] at hz
    obtain ⟨hz1, hz2⟩ := hz
    have h1 : |(⟪w.1, U w.1⟫_ℂ).im| ≤ C * ‖U w.1 - w.1‖ ^ 2 := hCU w.1
    have h2 : C * ‖U w.1 - w.1‖ ^ 2 ≤ |τ| / 4 := by
      rw [lt_div_iff₀ (by positivity)] at hz2
      nlinarith [norm_nonneg (U w.1 - w.1), mul_nonneg hC (norm_nonneg (U w.1 - w.1))]
    have h3 : |τ| / (4 * (C + 1)) ≤ |τ| / 4 := by gcongr; linarith
    have h4 : (w.2.re - (w.2 + (τ : ℂ)).re) / 2 - (⟪w.1, U w.1⟫_ℂ).im =
        -(τ / 2 + (⟪w.1, U w.1⟫_ℂ).im) := by
      rw [add_re, ofReal_re]
      ring
    have h5 := abs_sub_abs_le_abs_add (τ / 2) (⟪w.1, U w.1⟫_ℂ).im
    rw [abs_div, abs_two] at h5
    rw [h4, abs_neg]
    linarith [min_le_right 1 (|τ| / (4 * (C + 1)))]
  · -- The horizontal displacement is the distance from `a` to a point of the range of `1 - U`.
    have hcl : IsClosed (LinearMap.range S : Set E) := Submodule.isClosed_of_finiteDimensional _
    refine ⟨infDist a (LinearMap.range S), (hcl.notMem_iff_infDist_pos ⟨0, zero_mem _⟩).1 ha,
      fun z ↦ .inl ((infDist_le_dist_of_mem (LinearMap.mem_range_self S z.1)).trans_eq ?_)⟩
    rw [mul_smul, inl_smul, inr_smul, SiegelHeisenberg.of_smul, hS, dist_eq_norm]
    simp only [Positive.val_one, ofReal_one, one_smul]
    congr 1
    abel

/-- The points of small displacement of an element of `M ⬝ N` without fixed point have large
height. -/
private theorem exists_forall_dist_lt_lt_siegelHeight [FiniteDimensional ℂ E]
    {p : SiegelParabolic E} (hs : p.scale = 1) (hfix : ∀ z ∈ siegelDomain E, p • z ≠ z) {c : ℝ}
    (hc : 0 < c) : ∃ ε > 0, ∀ x : HyperbolicBall ℂ q, dist (toProjective e p • x) x < ε →
      c < siegelHeight (siegelCayley (e x.toBall)) := by
  obtain ⟨δ, hδ, h⟩ := exists_le_norm_sub_or_le_abs_im_siegelKernel hs hfix
  refine ⟨√2 * Real.arsinh (min (δ / √c) (δ / c)),
    mul_pos (by positivity) (Real.arsinh_pos_iff.2 (by positivity)), fun x hx ↦ ?_⟩
  by_contra! hρc
  have hρ := mem_siegelDomain.1 (siegelCayley_toBall_mem_siegelDomain e x)
  have hsq := sinh_dist_div_sq_eq_siegelKernel e x (toProjective e p • x)
  rw [HyperbolicBall.toBall_smul, siegelCayley_toProjective_smul, siegelHeight_smul, hs, one_pow,
    one_mul, dist_comm] at hsq
  have hlt : Real.sinh (dist (toProjective e p • x) x / √2) < min (δ / √c) (δ / c) := by
    rw [← Real.sinh_arsinh (min (δ / √c) (δ / c)), Real.sinh_lt_sinh, div_lt_iff₀' (by positivity)]
    exact hx
  have hsinh0 : 0 ≤ Real.sinh (dist (toProjective e p • x) x / √2) :=
    Real.sinh_nonneg_iff.2 (by positivity)
  have h1 := pow_lt_pow_left₀ (hlt.trans_le (min_le_left _ _)) hsinh0 two_ne_zero
  have h2 := pow_lt_pow_left₀ (hlt.trans_le (min_le_right _ _)) hsinh0 two_ne_zero
  rw [div_pow, Real.sq_sqrt hc.le, lt_div_iff₀ hc] at h1
  rw [div_pow, lt_div_iff₀ (by positivity)] at h2
  have hre := re_siegelKernel (siegelCayley (e x.toBall)) (p • siegelCayley (e x.toBall))
  rw [siegelHeight_smul, hs, one_pow, one_mul, norm_sub_rev] at hre
  have hz := h (siegelCayley (e x.toBall))
  set ρ := siegelHeight (siegelCayley (e x.toBall))
  set K := siegelKernel (siegelCayley (e x.toBall)) (p • siegelCayley (e x.toBall))
  set r := ‖(p • siegelCayley (e x.toBall)).1 - (siegelCayley (e x.toBall)).1‖
  set S := Real.sinh (dist (toProjective e p • x) x / √2) ^ 2
  have hS0 : 0 ≤ S := sq_nonneg _
  have hK : S * ρ ^ 2 = ρ * r ^ 2 + r ^ 4 / 4 + K.im ^ 2 := by
    have : ‖K‖ ^ 2 = K.re ^ 2 + K.im ^ 2 := by rw [← normSq_eq_norm_sq, normSq_apply]; ring
    rw [hsq, this, hre]
    field_simp
    ring
  rcases hz with hr | hi
  · have hr2 : δ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hδ.le hr 2
    have h3 : ρ * δ ^ 2 ≤ ρ * (S * ρ) := by
      nlinarith [mul_le_mul_of_nonneg_left hr2 hρ.le, sq_nonneg K.im, sq_nonneg (r ^ 2)]
    nlinarith [le_of_mul_le_mul_left h3 hρ, mul_le_mul_of_nonneg_left hρc hS0]
  · have hi2 : δ ^ 2 ≤ K.im ^ 2 := by
      rw [← sq_abs K.im]
      exact pow_le_pow_left₀ hδ.le hi 2
    have h3 : S * ρ ^ 2 ≤ S * c ^ 2 := by gcongr
    nlinarith [mul_nonneg hρ.le (sq_nonneg r), sq_nonneg (r ^ 2)]

end SiegelParabolic

/-- **The points of small displacement lie in horoballs**: if `γ` has no fixed point in the ball
and fixes the boundary point `b`, for every level `c` there is `ε > 0` such that every point moved
by `γ` a distance less than `ε` lies in the horoball at `b` of level `c`. This applies to parabolic
elements. The displacement of a loxodromic element is bounded below, so for small `ε` there are no
such points. -/
theorem Matrix.ProjectiveIndefiniteUnitaryGroup.exists_forall_dist_smul_lt_mem_horoball
    {γ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ} {b : sphere (0 : EuclideanSpace ℂ q) 1}
    (hγ : MulAction.fixedBy (ball (0 : EuclideanSpace ℂ q) 1) γ = ∅) (h : γ • b = b) (c : ℝ) :
    ∃ ε > 0, ∀ x : HyperbolicBall ℂ q, dist (γ • x) x < ε →
      (x.toBall : EuclideanSpace ℂ q) ∈ horoball ℂ (b : EuclideanSpace ℂ q) c := by
  rcases isParabolic_or_isLoxodromic_of_fixedBy_ball_eq_empty hγ with hpar | hlox
  · obtain ⟨e, he⟩ := exists_siegelPole_eq b
    rw [← he] at h
    obtain ⟨p, rfl⟩ := (SiegelParabolic.range_toProjective e).ge h
    obtain ⟨hs, hfix⟩ := (SiegelParabolic.isParabolic_toProjective_iff e).1 hpar
    obtain ⟨ε, hε, hx⟩ := SiegelParabolic.exists_forall_dist_lt_lt_siegelHeight e hs hfix
      (lt_max_of_lt_right one_pos : 0 < max c 1)
    refine ⟨ε, hε, fun x hxε ↦ mem_horoball.2 ⟨x.norm_toBall_lt_one, ?_⟩⟩
    rw [← he, ← siegelHeight_siegelCayley_eq_horosphericalHeight_siegelPole]
    exact (le_max_left c 1).trans_lt (hx x hxε)
  · exact ⟨_, hlox.translationLength_pos, fun x hx ↦
      absurd hx (translationLength_le_dist_smul _ γ x).not_gt⟩

end TauCeti
