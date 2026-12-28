/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
import TauCeti.Analysis.Normed.Group.WeightedVariance
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Topology.MetricSpace.Reach

/-!
# Completing the square for a weighted sum of squared distances

In a real inner product space, a weighted sum `a ‖y‖² + b ‖x - y‖²` of the squared distances from
`y` to the two points `0` and `x` is, as a function of `y`, a multiple of the squared distance
from `y` to the weighted centre `(b / (a + b)) • x`, plus a constant:

`a ‖y‖² + b ‖x - y‖² = (a + b) ‖y - (b / (a + b)) • x‖² + (a b / (a + b)) ‖x‖²`

whenever `a + b ≠ 0`. This is the identity behind products of Gaussians being Gaussians.

Specialized to the weights `1 - t` and `t` for `t ∈ [0, 1]`, it is the identity
`d(x, (1 - t) a + t b) ^ 2 + t (1 - t) d(a, b) ^ 2 = (1 - t) d(x, a) ^ 2 + t d(x, b) ^ 2`,
which we record in `ℝ≥0∞` for use in extended-valued integral estimates.

The squared norm of `‖x‖ • y - ‖x‖⁻¹ • x` also has the polynomial expansion
`‖x‖² ‖y‖² - 2 ⟪x, y⟫ + 1` when `‖x‖ ≠ 0`. This normalized reflection identity is used in
spherical inversion.

Along a line `t ↦ x + t • ξ`, the squared distance to a point `y` is the quadratic polynomial
`‖x - y‖² + 2 ⟪ξ, x - y⟫ t + ‖ξ‖² t²` in `t`. Factoring `‖q - q₀‖²` out of `‖q - (q₀ + h)‖²` when
`q ≠ q₀` writes the displaced squared distance in terms of the dimensionless quadratic perturbation
`(2 ⟪q - q₀, h⟫ - ‖h‖²) / ‖q - q₀‖²`, bounded in absolute value by `2 (‖h‖ / δ) + (‖h‖ / δ)²`
whenever `‖q - q₀‖ ≥ δ > 0`.

## Main declarations

* `TauCeti.norm_add_smul_le_norm_sub_smul_iff`: the comparison `‖u + a v‖ ≤ ‖u - b v‖` for real
  `a` and `b`, in a real or complex inner product space, as an inequality between `‖v‖²` and
  `Re ⟪v, u⟫`.
* `TauCeti.mul_norm_sq_add_mul_norm_sub_sq`: the completed-square identity above.
* `TauCeti.sub_one_mul_norm_sub_center_sq`: the translated identity for weights `r` and `-1`
  when the two reference points have squared separation `(r - 1) ^ 2 * ρ ^ 2`.
* `TauCeti.norm_sq_div_two_add_norm_sub_sq_div`: its case `a = 1 / 2`, `b = 1 / (2τ)`. For
  `τ > 0` this objective is minimized exactly at `x / (1 + τ)`, the proximal point of
  `‖·‖² / 2` at `x`.
* `TauCeti.norm_smul_add_smul_sq_of_add_eq_one`: for weights `a + b = 1`, the squared norm of
  `a • x + b • y` is `a ‖x‖² + b ‖y‖² - a b ‖x - y‖²`.
* `TauCeti.edist_smul_add_smul_sq_add`: the convex-combination form of the identity, for extended
  distances.
* `TauCeti.norm_sq_norm_smul_sub_inv_norm_smul`: the squared norm of the normalized reflection
  vector as a polynomial.
* `TauCeti.norm_add_smul_sub_sq`: the squared distance along a line as a quadratic polynomial.
* `TauCeti.norm_smul_add_smul_sq_real_inner`: the squared norm of `a • x + b • y` as a quadratic
  polynomial in `a` and `b`.
* `TauCeti.monotoneOn_norm_smul_sub`: along a ray `t ↦ t • a`, `t ≥ 1`, the distance to a point
  `b` with `‖b‖ ≤ ‖a‖` increases.
* `TauCeti.norm_add_smul_sub_sq_sub_sq_of_inner_eq_zero`: along a line tangent at `q` to the sphere
  `‖x - c‖ = R`, the function `‖x - c‖² - R²` is `t² ‖v‖²`.
* `TauCeti.norm_sub_mul_inner_div_smul_sq_le`: if `‖h‖ ≠ 0` and `γ ‖r‖ ‖h‖ ≤ |⟪r, h⟫|` with
  `γ ≥ 0`, then removing `ν ∈ [0, 2]` times the projection of `r` on `h` multiplies `‖r‖²` by
  at most `1 - ν (2 - ν) γ²`.
* `TauCeti.norm_sub_add_sq_eq`: the factored squared distance `‖q - (q₀ + h)‖²` for `q ≠ q₀`.
* `TauCeti.eq_zero_of_eventually_norm_sub_smul_sq_le`: if `‖r - s • l‖² ≤ ‖r‖²` for all real `s`
  near `0`, then `l = 0`, so `‖r‖²` is never a local maximum along a nonconstant line through `r`.
* `TauCeti.abs_two_mul_inner_sub_norm_sq_div_le`: Cauchy–Schwarz bound on
  `|(2 ⟪w, h⟫ - ‖h‖²) / ‖w‖²|` when `‖w‖ ≥ δ > 0`.
* `TauCeti.norm_sub_le_add_div_sub_inner`: for unit vectors `a` and `ν`, the distance `‖a - ν‖`
  is bounded by `η / 2 + 1 / η - 1 / η * ⟪ν, a⟫` for every `η > 0`.
* `TauCeti.one_sub_div_mul_norm_sq_sub_le_norm_sub_sq`: if `‖q‖ ≤ a r` with `0 ≤ a ≤ L`, then
  `(1 - a / L) ‖p‖² - (L - a) a r² ≤ ‖p - q‖²`.
* `Finset.sum_mul_norm_sub_sq_eq` and `Finset.sum_mul_edist_sq_eq`: for finitely many points
  `x i` and weights `w i` summing to `1`, the weighted sum of the squared distances from `y` is
  the squared distance from `y` to the weighted mean `m = ∑ i, w i • x i` plus the weighted sum
  of the squared distances from `m`. This is the weighted variance decomposition in a real inner
  product space, of which the two-point identity above is the case of two points.
* `Finset.sum_mul_norm_sub_sq_update_add_update`: exchanging the `j`th points of two
  configurations changes the sum of their weighted variances by
  `2 w j (⟪m x - m y, x j - y j⟫ - w j ‖x j - y j‖ ^ 2)`, where `m` is the weighted mean.
* `Finset.sum_norm_sub_sq_le_iff_dist_eq_infDist`: a point `p` of a set `S` minimizes the sum of
  the squared distances to finitely many points `x i` over `S` exactly when it is a nearest point
  of `S` to their mean.
-/

public section

open scoped ENNReal NNReal

namespace TauCeti

open scoped InnerProductSpace in
/-- For real `a` and `b`, the inequality `‖u + a v‖ ≤ ‖u - b v‖` holds if and only if
`(a² - b²) ‖v‖² ≤ -2 (a + b) Re ⟪v, u⟫`. The case `a = 1 - θ`, `b = θ` is the criterion behind the
stability of the θ-method. -/
theorem norm_add_smul_le_norm_sub_smul_iff {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (a b : ℝ) (u v : E) :
    ‖u + (a : 𝕜) • v‖ ≤ ‖u - (b : 𝕜) • v‖ ↔
      (a ^ 2 - b ^ 2) * ‖v‖ ^ 2 ≤ -2 * (a + b) * RCLike.re ⟪v, u⟫_𝕜 := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_add_sq (𝕜 := 𝕜), norm_sub_sq (𝕜 := 𝕜)]
  simp only [inner_smul_right, RCLike.re_ofReal_mul, norm_smul, mul_pow, RCLike.norm_ofReal,
    sq_abs, inner_re_symm u v]
  constructor <;> intro h <;> linarith

open scoped RealInnerProductSpace

variable {F : Type*} [SeminormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The squared seminorm of `‖x‖ • y - x / ‖x‖` expands to a polynomial in `x` and `y`.
Its seminorm is `‖x‖ ‖y - x*‖` for the reflection `x* = x / ‖x‖²` of `x` through the unit
sphere. The polynomial is defined at `x = 0` as well. -/
theorem norm_sq_norm_smul_sub_inv_norm_smul {x : F} (hx : ‖x‖ ≠ 0) (y : F) :
    ‖‖x‖ • y - ‖x‖⁻¹ • x‖ ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2 - 2 * ⟪x, y⟫ + 1 := by
  rw [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, real_inner_comm x y]
  simp only [norm_smul, Real.norm_eq_abs, abs_norm, abs_inv, mul_pow, inv_pow]
  field_simp

/-- Along the line `t ↦ x + t • ξ`, the squared distance to `y` is the quadratic polynomial
`‖x - y‖ ^ 2 + 2 * ⟪ξ, x - y⟫ * t + ‖ξ‖ ^ 2 * t ^ 2` in `t`. -/
theorem norm_add_smul_sub_sq (x ξ y : F) (t : ℝ) :
    ‖x + t • ξ - y‖ ^ 2 = ‖x - y‖ ^ 2 + 2 * ⟪ξ, x - y⟫ * t + ‖ξ‖ ^ 2 * t ^ 2 := by
  rw [add_sub_right_comm, norm_add_sq_real, real_inner_smul_right, real_inner_comm, norm_smul,
    mul_pow, Real.norm_eq_abs, sq_abs]
  ring

/-- **Tangent lines to a sphere.** If `‖q - c‖ = R` and `v ⊥ q - c`, then along the tangent line
`q + t v` the function `‖x - c‖² - R²`, which defines the sphere, is `t² ‖v‖²`. -/
theorem norm_add_smul_sub_sq_sub_sq_of_inner_eq_zero {c q v : F} {R : ℝ} (hq : ‖q - c‖ = R)
    (hv : ⟪q - c, v⟫ = 0) (t : ℝ) :
    ‖q + t • v - c‖ ^ 2 - R ^ 2 = t ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_add_smul_sub_sq, hq, real_inner_comm, hv]
  ring

/-- A shrunken projection step along a correlated direction contracts the squared norm. If
`‖h‖ ≠ 0` and `γ ‖r‖ ‖h‖ ≤ |⟪r, h⟫|` with `γ ≥ 0`, then for `0 ≤ ν ≤ 2` the step
`r - ν (⟪r, h⟫ / ‖h‖²) h`, which removes `ν` times the projection of `r` on `h`, has squared
norm at most `(1 - ν (2 - ν) γ²) ‖r‖²`. -/
theorem norm_sub_mul_inner_div_smul_sq_le {r h : F} {γ ν : ℝ} (hγ : 0 ≤ γ) (hν : 0 ≤ ν)
    (hν2 : ν ≤ 2) (hcorr : γ * ‖r‖ * ‖h‖ ≤ |⟪r, h⟫|) (hh : ‖h‖ ≠ 0) :
    ‖r - (ν * (⟪r, h⟫ / ‖h‖ ^ 2)) • h‖ ^ 2 ≤ (1 - ν * (2 - ν) * γ ^ 2) * ‖r‖ ^ 2 := by
  have hn : 0 < ‖h‖ ^ 2 := pow_pos ((norm_nonneg h).lt_of_ne' hh) 2
  -- The squared norm of the step is `‖r‖² - ν (2 - ν) ⟪r, h⟫² / ‖h‖²`.
  have hid : ‖r - (ν * (⟪r, h⟫ / ‖h‖ ^ 2)) • h‖ ^ 2 =
      ‖r‖ ^ 2 - ν * (2 - ν) * ⟪r, h⟫ ^ 2 / ‖h‖ ^ 2 := by
    have := norm_add_smul_sub_sq r h 0 (-(ν * (⟪r, h⟫ / ‖h‖ ^ 2)))
    simp only [sub_zero, neg_smul, ← sub_eq_add_neg, real_inner_comm r h] at this
    rw [this]
    field_simp
    ring
  -- Squaring the correlation bound gives `γ² ‖r‖² ‖h‖² ≤ ⟪r, h⟫²`.
  have hsq : γ ^ 2 * ‖r‖ ^ 2 * ‖h‖ ^ 2 ≤ ⟪r, h⟫ ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hcorr 2
    rwa [sq_abs, mul_pow, mul_pow] at this
  have hdiv : ν * (2 - ν) * γ ^ 2 * ‖r‖ ^ 2 ≤ ν * (2 - ν) * ⟪r, h⟫ ^ 2 / ‖h‖ ^ 2 := by
    rw [le_div_iff₀ hn]
    linarith [mul_le_mul_of_nonneg_left hsq (mul_nonneg hν (sub_nonneg.2 hν2))]
  rw [hid]
  linarith

/-- The squared norm of a linear combination `a • x + b • y` is a quadratic polynomial in the
coefficients. -/
theorem norm_smul_add_smul_sq_real_inner (a b : ℝ) (x y : F) :
    ‖a • x + b • y‖ ^ 2 = a ^ 2 * ‖x‖ ^ 2 + 2 * (a * b) * ⟪x, y⟫ + b ^ 2 * ‖y‖ ^ 2 := by
  simp only [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- The squared norm along an affine line is a quadratic polynomial in its parameter. -/
theorem norm_add_smul_sq_real_inner (x ξ : F) (t : ℝ) :
    ‖x + t • ξ‖ ^ 2 = ‖x‖ ^ 2 + 2 * t * ⟪x, ξ⟫ + t ^ 2 * ‖ξ‖ ^ 2 := by
  rw [← sub_zero (x + t • ξ), norm_add_smul_sub_sq, sub_zero, real_inner_comm ξ x]
  ring

/-- The inner product with the direction vector along an affine line. -/
theorem inner_add_smul_self_right (a u : F) (t : ℝ) :
    inner ℝ (a + t • u) u = inner ℝ a u + t * ‖u‖ ^ 2 := by
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]

/-- The inner product with the direction vector is monotone along an affine line. -/
theorem monotone_inner_add_smul_self_right (a u : F) :
    Monotone fun t : ℝ ↦ inner ℝ (a + t • u) u := by
  intro s t hst
  simp only [inner_add_smul_self_right]
  gcongr

/-- The inner product with a direction vector of nonzero seminorm, `‖u‖ ≠ 0`, is strictly
monotone along an affine line. -/
theorem strictMono_inner_add_smul_self_right (a : F) {u : F} (hu : ‖u‖ ≠ 0) :
    StrictMono fun t : ℝ ↦ inner ℝ (a + t • u) u := by
  intro s t hst
  simp only [inner_add_smul_self_right]
  gcongr

/-- The norm along an affine line is nondecreasing for nonnegative parameters when the
inner product of the starting point and the direction is nonnegative. -/
theorem monotoneOn_norm_add_smul_of_inner_nonneg {a u : F} (hout : 0 ≤ inner ℝ a u) :
    MonotoneOn (fun t : ℝ ↦ ‖a + t • u‖) (Set.Ici 0) := by
  intro s hs t _ hst
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_add_smul_sq_real_inner, norm_add_smul_sq_real_inner]
  have hlinear : 2 * s * inner ℝ a u ≤ 2 * t * inner ℝ a u :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hst (by norm_num)) hout
  have hquad : s ^ 2 * ‖u‖ ^ 2 ≤ t ^ 2 * ‖u‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hst 2) (sq_nonneg _)
  exact add_le_add (add_le_add_right hlinear _) hquad

/-- Along the ray `t ↦ t • a`, the distance `‖t • a - b‖` to a point `b` with `‖b‖ ≤ ‖a‖`
increases for `t ≥ 1`. -/
theorem monotoneOn_norm_smul_sub {a b : F} (hab : ‖b‖ ≤ ‖a‖) :
    MonotoneOn (fun t : ℝ ↦ ‖t • a - b‖) (Set.Ici 1) := by
  have hab' : ⟪a, b⟫ ≤ ‖a‖ ^ 2 :=
    (real_inner_le_norm a b).trans (by nlinarith [norm_nonneg a, norm_nonneg b])
  have hout : 0 ≤ ⟪a - b, a⟫ := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm]
    linarith
  have hray : ∀ t : ℝ, t • a - b = (a - b) + (t - 1) • a := fun t ↦ by
    rw [sub_smul, one_smul]
    abel
  intro u hu v hv huv
  simp only [hray]
  exact monotoneOn_norm_add_smul_of_inner_nonneg hout (sub_nonneg.2 hu) (sub_nonneg.2 hv)
    (by linarith)

/-- Moving forward along a direction with nonnegative inner product with the starting point does
not decrease the norm. -/
theorem norm_le_norm_add_smul_of_inner_nonneg {a u : F} (hout : 0 ≤ inner ℝ a u) {s : ℝ}
    (hs : 0 ≤ s) : ‖a‖ ≤ ‖a + s • u‖ := by
  simpa only [zero_smul, add_zero] using
    monotoneOn_norm_add_smul_of_inner_nonneg hout Set.self_mem_Ici hs hs

/-- The norm strictly increases along an affine line at the parameters with the sign of the inner
product of the starting point with the direction. -/
theorem norm_lt_norm_add_smul_of_mul_inner_pos {a u : F} {t : ℝ} (h : 0 < t * inner ℝ a u) :
    ‖a‖ < ‖a + t • u‖ := by
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [norm_add_smul_sq_real_inner]
  nlinarith [mul_nonneg (sq_nonneg t) (sq_nonneg ‖u‖)]

/-- `-2 t ≤ a² / 2 + 2 t² / a²` for `t = ⟪g, ε⟫` and `a = ‖g‖`. -/
theorem neg_two_mul_inner_le (g ε : F) :
    -2 * ⟪g, ε⟫ ≤ ‖g‖ ^ 2 / 2 + 2 * (⟪g, ε⟫ ^ 2 / ‖g‖ ^ 2) := by
  by_cases hg' : ‖g‖ = 0
  · have hi : ⟪g, ε⟫ = 0 := by
      have h := abs_real_inner_le_norm g ε
      rw [hg', zero_mul] at h
      exact abs_nonpos_iff.1 h
    simp [hg', hi]
  have h : 0 ≤ (‖g‖ ^ 2 + 2 * ⟪g, ε⟫) ^ 2 / (2 * ‖g‖ ^ 2) := by positivity
  have he : (‖g‖ ^ 2 + 2 * ⟪g, ε⟫) ^ 2 / (2 * ‖g‖ ^ 2) =
      ‖g‖ ^ 2 / 2 + 2 * ⟪g, ε⟫ + 2 * (⟪g, ε⟫ ^ 2 / ‖g‖ ^ 2) := by
    field_simp [hg']
    ring
  linarith

/-- **Completing the square** for a weighted sum of squared distances: if `a + b ≠ 0`, then
`a ‖y‖² + b ‖x - y‖² = (a + b) ‖y - (b / (a + b)) • x‖² + (a b / (a + b)) ‖x‖²`. -/
theorem mul_norm_sq_add_mul_norm_sub_sq {a b : ℝ} (hab : a + b ≠ 0) (x y : F) :
    a * ‖y‖ ^ 2 + b * ‖x - y‖ ^ 2 =
      (a + b) * ‖y - (b / (a + b)) • x‖ ^ 2 + a * b / (a + b) * ‖x‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    real_inner_smul_right, real_inner_comm]
  field_simp
  ring

/-- The completed square for the weighted difference between the squared distances to `a`
and `b`, when their squared separation is `(r - 1) ^ 2 * ρ ^ 2`. -/
theorem sub_one_mul_norm_sub_center_sq (x a b : F) (ρ r : ℝ)
    (hr : r - 1 ≠ 0) (hab : ‖b - a‖ ^ 2 = (r - 1) ^ 2 * ρ ^ 2) :
    (r - 1) * ‖x - (a + (-1 / (r - 1)) • (b - a))‖ ^ 2 =
      r * ‖x - a‖ ^ 2 - ‖x - b‖ ^ 2 + r * (r - 1) * ρ ^ 2 := by
  have hdiff : (b - a) - (x - a) = b - x := by abel
  have hcenter : (x - a) - (-1 / (r - 1)) • (b - a) =
      x - (a + (-1 / (r - 1)) • (b - a)) := by abel
  have h := mul_norm_sq_add_mul_norm_sub_sq (a := r) (b := -1)
    (by simpa only [sub_eq_add_neg] using hr) (b - a) (x - a)
  rw [← sub_eq_add_neg, hdiff, norm_sub_rev b x, hcenter, hab] at h
  have hconst : r * (-1) / (r - 1) * ((r - 1) ^ 2 * ρ ^ 2) =
      -(r * (r - 1) * ρ ^ 2) := by
    field_simp
  rw [hconst] at h
  linarith only [h]

/-- **Completing the square** for `‖y‖² / 2 + ‖x - y‖² / (2τ)`: if `τ ≠ 0` and `1 + τ ≠ 0`, it is
`‖x‖² / (2 (1 + τ))` plus `(1 + τ) / (2τ)` times the squared distance from `y` to
`x / (1 + τ)`. -/
theorem norm_sq_div_two_add_norm_sub_sq_div {τ : ℝ} (hτ : τ ≠ 0) (hτ' : 1 + τ ≠ 0) (x y : F) :
    ‖y‖ ^ 2 / 2 + ‖x - y‖ ^ 2 / (2 * τ) =
      ‖x‖ ^ 2 / (2 * (1 + τ)) + (1 + τ) / (2 * τ) * ‖y - (1 + τ)⁻¹ • x‖ ^ 2 := by
  have h₀ : 2⁻¹ + (2 * τ)⁻¹ = (1 + τ) / (2 * τ) := by field_simp; ring
  have h₁ : (2 * τ)⁻¹ / ((1 + τ) / (2 * τ)) = (1 + τ)⁻¹ := by field_simp
  have h := mul_norm_sq_add_mul_norm_sub_sq (a := 2⁻¹) (b := (2 * τ)⁻¹)
    (by rw [h₀]; simp [hτ, hτ']) x y
  rw [h₀, h₁] at h
  field_simp at h ⊢
  linear_combination h

/-- For weights `a` and `b` summing to `1`, the squared norm of the affine combination
`a • x + b • y` is `a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2`. -/
theorem norm_smul_add_smul_sq_of_add_eq_one {a b : ℝ} (hab : a + b = 1) (x y : F) :
    ‖a • x + b • y‖ ^ 2 = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
    real_inner_smul_left, real_inner_smul_right]
  simp only [Real.norm_eq_abs, mul_pow, sq_abs]
  linear_combination (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) * hab

/-- The completed square at the weights `1 - t` and `t`, for extended distances: for `t ∈ [0, 1]`,
`d(x, (1 - t) a + t b) ^ 2 + t (1 - t) d(a, b) ^ 2 = (1 - t) d(x, a) ^ 2 + t d(x, b) ^ 2`. -/
theorem edist_smul_add_smul_sq_add {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (x a b : F) :
    edist x ((1 - t) • a + t • b) ^ 2 + ENNReal.ofReal (t * (1 - t)) * edist a b ^ 2 =
      ENNReal.ofReal (1 - t) * edist x a ^ 2 + ENNReal.ofReal t * edist x b ^ 2 := by
  have h₀ : 0 ≤ t := ht.1
  have h₁ : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  -- The point at which `mul_norm_sq_add_mul_norm_sub_sq` measures the distance from `x`.
  have hcomb : x - a - t • (b - a) = x - ((1 - t) • a + t • b) := by module
  have key := mul_norm_sq_add_mul_norm_sub_sq (a := 1 - t) (b := t) (by simp) (b - a) (x - a)
  rw [sub_add_cancel, one_mul, div_one, div_one, sub_sub_sub_cancel_right, norm_sub_rev b x,
    norm_sub_rev b a, hcomb] at key
  simp only [edist_dist, dist_eq_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul h₁, ← ENNReal.ofReal_mul h₀,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  linarith

/-- For unit vectors `a` and `ν` and `η > 0`, `‖a - ν‖ ≤ η / 2 + 1 / η - 1 / η * ⟪ν, a⟫`. The
distance between two unit vectors is thus bounded by a constant plus a multiple of the deficit
`1 - ⟪ν, a⟫` of their inner product. -/
theorem norm_sub_le_add_div_sub_inner {a ν : F} {η : ℝ} (ha : ‖a‖ = 1) (hν : ‖ν‖ = 1)
    (hη : 0 < η) : ‖a - ν‖ ≤ η / 2 + 1 / η - 1 / η * ⟪ν, a⟫ := by
  -- For unit vectors, `‖a - ν‖² = 2 (1 - ⟪a, ν⟫)`, and `2 η ‖a - ν‖ ≤ η² + ‖a - ν‖²`.
  have h := norm_sub_sq_real a ν
  rw [ha, hν, real_inner_comm] at h
  have heq : η / 2 + 1 / η - 1 / η * ⟪ν, a⟫ = (η ^ 2 + ‖a - ν‖ ^ 2) / (2 * η) := by
    field_simp
    linarith
  rw [heq, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (‖a - ν‖ - η)]

/-- **A lower bound for `‖p - q‖²` when `q` is small.** If `‖q‖ ≤ a r` with `0 ≤ a ≤ L`, then
`(1 - a / L) ‖p‖² - (L - a) a r² ≤ ‖p - q‖²`. After multiplying by `L a`, the difference of
the two sides is at least the square `(a ‖p‖ - L ‖q‖)²`. -/
theorem one_sub_div_mul_norm_sq_sub_le_norm_sub_sq {a L r : ℝ} (ha0 : 0 ≤ a) (haL : a ≤ L)
    {p q : F} (hq : ‖q‖ ≤ a * r) :
    (1 - a / L) * ‖p‖ ^ 2 - (L - a) * a * r ^ 2 ≤ ‖p - q‖ ^ 2 := by
  have hpq : ⟪p, q⟫ ≤ ‖p‖ * ‖q‖ := real_inner_le_norm p q
  have hq0 : 0 ≤ ‖q‖ := norm_nonneg q
  rw [norm_sub_sq_real]
  rcases ha0.eq_or_lt with rfl | ha0'
  · have : ‖q‖ = 0 := le_antisymm (by simpa using hq) hq0
    rw [this] at hpq ⊢
    norm_num at hpq ⊢
    linarith
  have hL : 0 < L := ha0'.trans_le haL
  have hq2 : ‖q‖ ^ 2 ≤ (a * r) ^ 2 := pow_le_pow_left₀ hq0 hq 2
  have hX : 0 ≤ L * a * (a / L * ‖p‖ ^ 2 - 2 * (‖p‖ * ‖q‖) + ‖q‖ ^ 2 + (L - a) * a * r ^ 2) := by
    have he : L * a * (a / L * ‖p‖ ^ 2 - 2 * (‖p‖ * ‖q‖) + ‖q‖ ^ 2 + (L - a) * a * r ^ 2) =
        (a * ‖p‖ - L * ‖q‖) ^ 2 + L * (L - a) * ((a * r) ^ 2 - ‖q‖ ^ 2) := by
      field_simp
      ring
    rw [he]
    have : 0 ≤ L * (L - a) := mul_nonneg hL.le (by linarith)
    nlinarith [sq_nonneg (a * ‖p‖ - L * ‖q‖)]
  have hX' := (mul_nonneg_iff_of_pos_left (by positivity : 0 < L * a)).1 hX
  have hsplit : (1 - a / L) * ‖p‖ ^ 2 = ‖p‖ ^ 2 - a / L * ‖p‖ ^ 2 := by ring
  rw [hsplit]
  nlinarith

/-- Factoring out `‖q - q₀‖²` from the squared distance to a displaced point `q₀ + h` when
`q ≠ q₀`. -/
theorem norm_sub_add_sq_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {q q₀ : E} (hq : q ≠ q₀) (h : E) :
    ‖q - (q₀ + h)‖ ^ 2 =
      ‖q - q₀‖ ^ 2 * (1 - (2 * ⟪q - q₀, h⟫ - ‖h‖ ^ 2) / ‖q - q₀‖ ^ 2) := by
  have hw : ‖q - q₀‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 hq))
  rw [sub_add_eq_sub_sub, norm_sub_sq_real, mul_sub, mul_one, mul_div_cancel₀ _ hw]
  ring

open Filter Topology in
/-- If `‖r - s • l‖² ≤ ‖r‖²` for all real `s` near `0`, then `l = 0`: by the parallelogram law,
the values at `s` and `-s` add up to `2 ‖r‖² + 2 s² ‖l‖²`. -/
theorem eq_zero_of_eventually_norm_sub_smul_sq_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {r l : E} (h : ∀ᶠ s in 𝓝 (0 : ℝ), ‖r - s • l‖ ^ 2 ≤ ‖r‖ ^ 2) :
    l = 0 := by
  have hneg : ∀ᶠ s in 𝓝 (0 : ℝ), ‖r - (-s) • l‖ ^ 2 ≤ ‖r‖ ^ 2 :=
    (continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).eventually h
  obtain ⟨s, ⟨h₁, h₂⟩, hs⟩ :=
    (((h.and hneg).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : {s : ℝ | s ≠ 0} ∈ 𝓝[≠] 0)).exists
  rw [neg_smul, sub_neg_eq_add] at h₂
  have hpar := parallelogram_law_with_norm ℝ r (s • l)
  have hsl : ‖s • l‖ ^ 2 ≤ 0 := by linarith
  exact (smul_eq_zero.1 (norm_eq_zero.1 ((sq_nonpos_iff _).1 hsl))).resolve_left hs

/-- Uniform Cauchy–Schwarz bound on the dimensionless perturbation `(2 ⟪w, h⟫ - ‖h‖²) / ‖w‖²`
when `‖w‖ ≥ δ > 0`. -/
theorem abs_two_mul_inner_sub_norm_sq_div_le {w h : F} {δ : ℝ} (hδ : 0 < δ) (hw : δ ≤ ‖w‖) :
    |(2 * ⟪w, h⟫ - ‖h‖ ^ 2) / ‖w‖ ^ 2| ≤ 2 * (‖h‖ / δ) + (‖h‖ / δ) ^ 2 := by
  have hw₀ : 0 < ‖w‖ := hδ.trans_le hw
  have hdiv : ‖h‖ / ‖w‖ ≤ ‖h‖ / δ := div_le_div_of_nonneg_left (norm_nonneg h) hδ hw
  calc |(2 * ⟪w, h⟫ - ‖h‖ ^ 2) / ‖w‖ ^ 2|
    _ = |2 * ⟪w, h⟫ - ‖h‖ ^ 2| / ‖w‖ ^ 2 := by
        rw [abs_div, abs_of_pos (pow_pos hw₀ 2)]
    _ ≤ (2 * (‖w‖ * ‖h‖) + ‖h‖ ^ 2) / ‖w‖ ^ 2 := by
        gcongr
        refine (abs_sub _ _).trans (add_le_add ?_ (le_of_eq (abs_of_nonneg (sq_nonneg ‖h‖))))
        rw [abs_mul, abs_of_pos zero_lt_two]
        gcongr
        exact abs_real_inner_le_norm w h
    _ = 2 * (‖h‖ / ‖w‖) + (‖h‖ / ‖w‖) ^ 2 := by
        field_simp
    _ ≤ 2 * (‖h‖ / δ) + (‖h‖ / δ) ^ 2 := by gcongr

end TauCeti

namespace Finset

open scoped RealInnerProductSpace

variable {ι F : Type*} [SeminormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **The weighted variance decomposition** in a real inner product space. If the weights `w i`
sum to `1` over `s`, then for every `y` the weighted sum `∑ i ∈ s, w i * ‖y - x i‖ ^ 2` equals
`‖y - m‖ ^ 2 + ∑ i ∈ s, w i * ‖m - x i‖ ^ 2`, where `m = ∑ i ∈ s, w i • x i` is the weighted
mean of the `x i`. The weights may be negative. -/
theorem sum_mul_norm_sub_sq_eq (s : Finset ι) {w : ι → ℝ} (hw : ∑ i ∈ s, w i = 1) (y : F)
    (x : ι → F) :
    ∑ i ∈ s, w i * ‖y - x i‖ ^ 2 =
      ‖y - ∑ i ∈ s, w i • x i‖ ^ 2 + ∑ i ∈ s, w i * ‖∑ j ∈ s, w j • x j - x i‖ ^ 2 := by
  set m := ∑ i ∈ s, w i • x i
  -- The deviations from the weighted mean have weighted sum zero.
  have hdev : ∑ i ∈ s, w i • (m - x i) = 0 := by
    simp only [smul_sub, sum_sub_distrib, ← sum_smul, hw, one_smul, m, sub_self]
  have hexpand (i : ι) : w i * ‖y - x i‖ ^ 2 =
      w i * ‖y - m‖ ^ 2 + 2 * ⟪y - m, w i • (m - x i)⟫ + w i * ‖m - x i‖ ^ 2 := by
    rw [← sub_add_sub_cancel y m (x i), norm_add_sq_real, real_inner_smul_right]
    ring
  rw [sum_congr rfl fun i _ ↦ hexpand i, sum_add_distrib, sum_add_distrib, ← sum_mul, hw,
    ← mul_sum, ← inner_sum, hdev, inner_zero_right]
  ring

/-- **The weighted variance decomposition** for extended distances. If the nonnegative weights
`w i` sum to `1` over `s`, then for every `y`,
`∑ i ∈ s, w i * d(y, x i) ^ 2 = d(y, m) ^ 2 + ∑ i ∈ s, w i * d(m, x i) ^ 2`, where
`m = ∑ i ∈ s, w i • x i` is the weighted mean of the `x i`. This is the form in which the
identity enters lower Lebesgue integrals. -/
theorem sum_mul_edist_sq_eq (s : Finset ι) {w : ι → ℝ≥0} (hw : ∑ i ∈ s, w i = 1) (y : F)
    (x : ι → F) :
    ∑ i ∈ s, (w i : ℝ≥0∞) * edist y (x i) ^ 2 =
      edist y (∑ i ∈ s, (w i : ℝ) • x i) ^ 2 +
        ∑ i ∈ s, (w i : ℝ≥0∞) * edist (∑ j ∈ s, (w j : ℝ) • x j) (x i) ^ 2 := by
  rw [sum_mul_edist_sq_eq_ofReal, sum_mul_edist_sq_eq_ofReal, edist_dist, dist_eq_norm,
    ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_add (by positivity) (sum_nonneg fun i _ ↦ by positivity),
    sum_mul_norm_sub_sq_eq s (w := fun i ↦ (w i : ℝ)) (by exact_mod_cast hw)]

/-- **Exchanging one point of two configurations.** For weights `w i` summing to `1` over `s` and
`j ∈ s`, write `C x = ∑ i ∈ s, w i * ‖m x - x i‖ ^ 2` for the weighted variance of a configuration
`x` about its weighted mean `m x = ∑ k ∈ s, w k • x k`. Exchanging the `j`th points of `x` and `y`
changes `C x + C y` by `2 w j (⟪m x - m y, x j - y j⟫ - w j ‖x j - y j‖ ^ 2)`. The weights may be
negative. -/
theorem sum_mul_norm_sub_sq_update_add_update [DecidableEq ι] (s : Finset ι) {w : ι → ℝ}
    (hw : ∑ i ∈ s, w i = 1) {j : ι} (hj : j ∈ s) (x y : ι → F) :
    ∑ i ∈ s, w i * ‖∑ k ∈ s, w k • Function.update x j (y j) k - Function.update x j (y j) i‖ ^ 2 +
        ∑ i ∈ s, w i *
          ‖∑ k ∈ s, w k • Function.update y j (x j) k - Function.update y j (x j) i‖ ^ 2 =
      ∑ i ∈ s, w i * ‖∑ k ∈ s, w k • x k - x i‖ ^ 2 +
        ∑ i ∈ s, w i * ‖∑ k ∈ s, w k • y k - y i‖ ^ 2 +
        2 * w j * (⟪∑ k ∈ s, w k • x k - ∑ k ∈ s, w k • y k, x j - y j⟫ -
          w j * ‖x j - y j‖ ^ 2) := by
  -- The weighted variance is the weighted second moment minus the squared norm of the mean.
  have hC (z : ι → F) : ∑ i ∈ s, w i * ‖∑ k ∈ s, w k • z k - z i‖ ^ 2 =
      ∑ i ∈ s, w i * ‖z i‖ ^ 2 - ‖∑ k ∈ s, w k • z k‖ ^ 2 := by
    have h := s.sum_mul_norm_sub_sq_eq hw 0 z
    simp only [zero_sub, norm_neg] at h
    linarith
  -- Replacing the `j`th point by `a` changes only the `j`th summand of the second moment and of
  -- the weighted mean.
  have hQ (z : ι → F) (a : F) : ∑ i ∈ s, w i * ‖Function.update z j a i‖ ^ 2 =
      ∑ i ∈ s, w i * ‖z i‖ ^ 2 + w j * (‖a‖ ^ 2 - ‖z j‖ ^ 2) := by
    simp only [Function.apply_update (fun i v ↦ w i * ‖v‖ ^ 2), sum_update_of_mem hj,
      sum_eq_add_sum_sdiff_singleton_of_mem hj fun i ↦ w i * ‖z i‖ ^ 2]
    ring
  have hm (z : ι → F) (a : F) : ∑ k ∈ s, w k • Function.update z j a k =
      ∑ k ∈ s, w k • z k + w j • (a - z j) := by
    rw [sum_congr rfl fun k _ ↦ Function.apply_update (fun k v ↦ w k • v) z j a k,
      sum_update_of_mem hj, sum_eq_add_sum_sdiff_singleton_of_mem hj fun k ↦ w k • z k, smul_sub]
    abel
  simp only [hC]
  simp only [hQ, hm]
  simp only [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    inner_sub_left, inner_sub_right, norm_sub_rev (y j) (x j)]
  ring

/-- **Least squares on a set.** A point `p` of a set `S` minimizes `q ↦ ∑ i ∈ s, ‖x i - q‖ ^ 2`
over `S` exactly when it is a nearest point of `S` to the mean `(#s)⁻¹ • ∑ i ∈ s, x i` of the
finitely many points `x i`, `s` nonempty. -/
theorem sum_norm_sub_sq_le_iff_dist_eq_infDist {s : Finset ι} (hs : s.Nonempty) (x : ι → F)
    {S : Set F} {p : F} (hp : p ∈ S) :
    (∀ q ∈ S, ∑ i ∈ s, ‖x i - p‖ ^ 2 ≤ ∑ i ∈ s, ‖x i - q‖ ^ 2) ↔
      dist ((#s : ℝ)⁻¹ • ∑ i ∈ s, x i) p = Metric.infDist ((#s : ℝ)⁻¹ • ∑ i ∈ s, x i) S := by
  set m := (#s : ℝ)⁻¹ • ∑ i ∈ s, x i
  have hc : (0 : ℝ) < #s := by exact_mod_cast hs.card_pos
  have hw : ∑ _i ∈ s, (#s : ℝ)⁻¹ = 1 := by
    rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc.ne']
  -- The sum of squares is `#s` times the squared distance to `m`, plus a constant.
  have hsum (y : F) : ∑ i ∈ s, ‖x i - y‖ ^ 2 =
      #s * (dist m y ^ 2 + ∑ i ∈ s, (#s : ℝ)⁻¹ * ‖m - x i‖ ^ 2) := by
    have h := sum_mul_norm_sub_sq_eq s hw y x
    rw [← smul_sum, ← mul_sum] at h
    rw [dist_comm, dist_eq_norm, ← h, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
    exact sum_congr rfl fun i _ ↦ by rw [norm_sub_rev]
  have hle (q : F) : ∑ i ∈ s, ‖x i - p‖ ^ 2 ≤ ∑ i ∈ s, ‖x i - q‖ ^ 2 ↔ dist m p ≤ dist m q := by
    rw [hsum, hsum, mul_le_mul_iff_right₀ hc, add_le_add_iff_right,
      pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero]
  simp only [hle]
  simpa only [TauCeti.mem_nearestPoints_iff, and_iff_right hp] using
    (TauCeti.mem_nearestPoints_iff_forall_dist_le (K := S) (x := m) (y := p)).symm

end Finset
