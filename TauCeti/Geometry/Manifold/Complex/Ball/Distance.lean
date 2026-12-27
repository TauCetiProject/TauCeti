/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.HyperbolicBall
public import TauCeti.Geometry.Manifold.Complex.Ball.Isometry
public import TauCeti.Geometry.Manifold.Riemannian.Distance
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.ArcLength
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance

/-!
# The Riemannian distance of the complex unit ball

The open unit ball of `EuclideanSpace ℂ q` with the metric of the Kähler form
`ω = -i∂∂bar log (1 - ‖x‖²)` (`TauCeti.ComplexUnitBall.riemannianMetric`) is the ball model of
complex hyperbolic space. This file computes its Riemannian distance: it is the closed form
`TauCeti.ballDist`, that is

`cosh² (d(x, y) / √2) = ‖1 - ⟪x, y⟫‖² / ((1 - ‖x‖²) (1 - ‖y‖²))`.

The ball gets this distance as its metric space structure, for which it is a Riemannian manifold in
the sense of `IsRiemannianManifold`, a proper space, and hence complete.

For the proof, `U(1, q)` acts transitively by isometries of both distances, so one point may be
taken to be the origin. The distance of the origin and a point `x` is computed in every
finite-dimensional complex inner product space `E`:

* the curve `s ↦ tanh (s / √2) • v` has unit speed for a unit vector `v`, so the distance is at
  most `√2 * artanh ‖x‖`;
* the function `x ↦ √2 * artanh (re ⟪v, x⟫)` is `1`-Lipschitz, so the distance is at least
  `√2 * artanh ‖x‖`. This is the Schwarz–Pick inequality for the linear form `⟪v, ·⟫`
  (`TauCeti.ComplexUnitBall.sqrt_two_mul_norm_inner_div_le_norm`).

## Main definitions

* `TauCeti.ComplexUnitBall.radialLine`: the unit speed line `s ↦ tanh (s / √2) • v` through the
  origin, for a unit vector `v`.
* `TauCeti.ComplexUnitBall.instMetricSpace`: the distance `TauCeti.ballDist` on the ball of
  `EuclideanSpace ℂ q`.
* `TauCeti.ComplexUnitBall.isometryEquivHyperbolicBall`: the ball as a complex manifold is isometric
  to `TauCeti.HyperbolicBall ℂ q`.

## Main results

* `TauCeti.ComplexUnitBall.norm_curveVelocity_radialLine`,
  `TauCeti.ComplexUnitBall.pathELength_radialLine`: the radial lines have unit speed.
* `TauCeti.ComplexUnitBall.riemannianEDist_zero_left`: the Riemannian distance from the origin is
  `√2 * artanh ‖x‖`.
* `TauCeti.ComplexUnitBall.riemannianEDist_eq_ofReal_ballDist`: **the Riemannian distance of the
  ball is `TauCeti.ballDist`**.
* `TauCeti.ComplexUnitBall.instIsRiemannianManifold`, `TauCeti.ComplexUnitBall.instProperSpace` and
  `TauCeti.ComplexUnitBall.completeSpace_ofRiemannianMetric`: the ball is a complete Riemannian
  manifold.
* `TauCeti.ComplexUnitBall.isometry_map`: the sub-balls through the origin are isometrically
  embedded as metric spaces, and not only as Riemannian manifolds.

## References

* W. M. Goldman, *Complex Hyperbolic Geometry*, Oxford Mathematical Monographs, Oxford University
  Press (1999), Chapter 3.
-/

public section

open Bundle Manifold Set TauCeti.Manifold
open scoped ContDiff ENNReal Manifold NNReal

noncomputable section

namespace TauCeti.ComplexUnitBall

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-! ### The radial lines -/

/-- The line `s ↦ tanh (s / √2) • v` through the origin of the ball, for a unit vector `v`. It has
unit speed for the complex hyperbolic metric
(`TauCeti.ComplexUnitBall.norm_curveVelocity_radialLine`). -/
def radialLine (v : Metric.sphere (0 : E) 1) (s : ℝ) : ComplexUnitBall E :=
  mk (Real.tanh (s / √2) • (v : E)) <| by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one]
    exact Real.abs_tanh_lt_one _

variable (v : Metric.sphere (0 : E) 1)

@[simp]
theorem coe_radialLine (s : ℝ) : (radialLine v s : E) = Real.tanh (s / √2) • (v : E) :=
  coe_mk _ _

@[simp]
theorem radialLine_zero : radialLine v 0 = 0 :=
  ext (by simp)

/-- Every point `x` lies on a radial line, at the parameter `√2 * artanh ‖x‖`, provided that there
is a unit vector at all. -/
theorem exists_radialLine_eq [Nontrivial E] (x : ComplexUnitBall E) :
    ∃ v : Metric.sphere (0 : E) 1, radialLine v (√2 * Real.artanh ‖(x : E)‖) = x := by
  obtain ⟨v, hv, hvx⟩ : ∃ v : E, ‖v‖ = 1 ∧ ‖(x : E)‖ • v = x := by
    rcases eq_or_ne (x : E) 0 with hx | hx
    · obtain ⟨v, hv⟩ := exists_norm_eq E zero_le_one
      exact ⟨v, hv, by simp [hx]⟩
    · exact ⟨‖(x : E)‖⁻¹ • (x : E), by simp [norm_smul, hx],
        smul_inv_smul₀ (norm_ne_zero_iff.2 hx) _⟩
  refine ⟨⟨v, mem_sphere_zero_iff_norm.2 hv⟩, ext ?_⟩
  rw [coe_radialLine, mul_div_cancel_left₀ _ (by positivity),
    Real.tanh_artanh ⟨by linarith [norm_nonneg (x : E)], x.norm_coe_lt_one⟩, hvx]

/-- The derivative of a radial line, read in `E`. -/
theorem hasDerivAt_coe_radialLine (s : ℝ) :
    HasDerivAt (fun t ↦ (radialLine v t : E))
      (((1 - Real.tanh (s / √2) ^ 2) / √2) • (v : E)) s := by
  have h : HasDerivAt (fun t ↦ Real.tanh (t / √2)) ((1 - Real.tanh (s / √2) ^ 2) / √2) s := by
    have := (Real.hasDerivAt_tanh (s / √2)).comp s ((hasDerivAt_id s).div_const √2)
    rwa [← Real.one_sub_tanh_sq, mul_one_div] at this
  simpa only [coe_radialLine] using h.smul_const (v : E)

/-- The radial lines are analytic. -/
theorem contMDiff_radialLine {n : ℕ∞ω} : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) n (radialLine v) := by
  rw [← contMDiff_coe_comp_iff, contMDiff_iff_contDiff,
    show coe ∘ radialLine v = fun s ↦ Real.tanh (s / √2) • (v : E) from funext (coe_radialLine v)]
  exact (Real.contDiff_tanh.comp (contDiff_id.div_const _)).smul contDiff_const

/-- The velocity of a radial line, read in `E`. -/
theorem curveVelocity_radialLine (s : ℝ) :
    tangentSpaceCastModel 𝓘(ℝ, E) (radialLine v s) (curveVelocity 𝓘(ℝ, E) (radialLine v) s) =
      ((1 - Real.tanh (s / √2) ^ 2) / √2) • (v : E) := by
  rw [curveVelocity_apply]
  -- `tangentSpaceCastModel` is the identity of the model space by definition
  exact (mfderiv_apply_of_hasFDerivAt_coe (hasDerivAt_coe_radialLine v s).hasFDerivAt 1).trans
    (one_smul ℝ _)

variable [FiniteDimensional ℂ E]

/-- **The radial lines have unit speed.** -/
@[simp]
theorem norm_curveVelocity_radialLine (s : ℝ) :
    ‖curveVelocity 𝓘(ℝ, E) (radialLine v) s‖ = 1 := by
  have hv : ‖(v : E)‖ = 1 := norm_eq_of_mem_sphere v
  have ht : 0 < 1 - Real.tanh (s / √2) ^ 2 := sub_pos.2 (Real.tanh_sq_lt_one _)
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_def, curveVelocity_radialLine,
    coe_radialLine]
  simp only [← Complex.coe_smul, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K,
    norm_smul, norm_mul, hv, Complex.norm_real, Complex.conj_ofReal, Real.norm_eq_abs, mul_pow,
    sq_abs, div_pow, h2, one_pow, mul_one, Complex.coe_algebraMap, Complex.ofReal_one]
  field_simp
  ring

/-- A radial line has Riemannian length `b - a` on `[a, b]`. -/
@[simp]
theorem pathELength_radialLine (a b : ℝ) :
    pathELength 𝓘(ℝ, E) (radialLine v) a b = ENNReal.ofReal (b - a) :=
  TauCeti.Manifold.pathELength_eq_of_norm_curveVelocity_eq_one fun t _ ↦
    norm_curveVelocity_radialLine v t

/-! ### The Schwarz–Pick inequality for a linear form -/

/-- The real inequality behind `TauCeti.ComplexUnitBall.sqrt_two_mul_norm_inner_div_le_norm`. -/
private theorem sq_div_sq_le {a b c d p r w : ℝ} (hr : 0 < r) (hp : 0 ≤ p) (hw : 0 ≤ w)
    (hab : 0 ≤ a * b) (habcd : a * b ≤ c + d) (hdpw : d ^ 2 ≤ p * w)
    (hra : r + p = 1 - a ^ 2) :
    b ^ 2 / (1 - a ^ 2) ^ 2 ≤ (w + b ^ 2) / r + c ^ 2 / r ^ 2 := by
  -- Cauchy–Schwarz: `(c + d)² ≤ (c² / r + w) (r + p)`.
  have h1 : 2 * (c * d * r) ≤ c ^ 2 * p + w * r ^ 2 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have := mul_le_mul_of_nonneg_left hdpw (by positivity : 0 ≤ 4 * (c * r) ^ 2)
    nlinarith [sq_nonneg (c ^ 2 * p - w * r ^ 2)]
  have h2 : (a * b) ^ 2 * r ≤ (c ^ 2 + w * r) * (r + p) := by
    have h3 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hab habcd 2) hr.le
    have h4 := mul_le_mul_of_nonneg_right hdpw hr.le
    nlinarith
  have h3 : b ^ 2 * r ≤ (r + p) * ((w + b ^ 2) * r + c ^ 2) := by
    have : b ^ 2 * r = b ^ 2 * r * (r + p) + (a * b) ^ 2 * r := by rw [hra]; ring
    nlinarith
  rw [← hra, div_add_div _ _ hr.ne' (by positivity),
    div_le_div_iff₀ (by positivity) (by positivity)]
  have : 0 ≤ (r + p) * ((w + b ^ 2) * r + c ^ 2) := by positivity
  calc b ^ 2 * (r * r ^ 2) = b ^ 2 * r * (r * r) := by ring
    _ ≤ (r + p) * ((w + b ^ 2) * r + c ^ 2) * (r * (r + p)) := by gcongr; linarith
    _ = ((w + b ^ 2) * r ^ 2 + r * c ^ 2) * (r + p) ^ 2 := by ring

omit [FiniteDimensional ℂ E] in
/-- Removing from `y` its component along a unit vector `v`. -/
private theorem norm_sub_inner_smul_sq (y : E) :
    ‖y - inner ℂ (v : E) y • (v : E)‖ ^ 2 = ‖y‖ ^ 2 - ‖inner ℂ (v : E) y‖ ^ 2 := by
  have hv : ‖(v : E)‖ = 1 := norm_eq_of_mem_sphere v
  have h : inner ℂ y (inner ℂ (v : E) y • (v : E)) = ((‖inner ℂ (v : E) y‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_smul_right, ← inner_conj_symm y (v : E), Complex.mul_conj']
    norm_cast
  rw [norm_sub_sq (𝕜 := ℂ), h, norm_smul, hv, RCLike.re_to_complex, Complex.ofReal_re]
  ring

/-- **The Schwarz–Pick inequality for the linear form `⟪v, ·⟫`** with `‖v‖ = 1`, which maps the ball
to the unit disc: `√2 ‖⟪v, w⟫‖ / (1 - ‖⟪v, x⟫‖²)` is at most the norm of the tangent vector `w` at
`x`. The left side is the norm of `⟪v, w⟫` at the point `⟪v, x⟫` of the disc. -/
theorem sqrt_two_mul_norm_inner_div_le_norm (x : ComplexUnitBall E)
    (w : TangentSpace 𝓘(ℝ, E) x) :
    √2 * ‖inner ℂ (v : E) (tangentSpaceCastModel 𝓘(ℝ, E) x w)‖ /
      (1 - ‖inner ℂ (v : E) (x : E)‖ ^ 2) ≤ ‖w‖ := by
  have hv : ‖(v : E)‖ = 1 := norm_eq_of_mem_sphere v
  set u : E := tangentSpaceCastModel 𝓘(ℝ, E) x w
  have hx := x.one_sub_norm_sq_pos
  -- The components of `x` and `u` orthogonal to `v`.
  set x' : E := (x : E) - inner ℂ (v : E) (x : E) • (v : E)
  set u' : E := u - inner ℂ (v : E) u • (v : E)
  have hx' : ‖x'‖ ^ 2 = ‖(x : E)‖ ^ 2 - ‖inner ℂ (v : E) (x : E)‖ ^ 2 := norm_sub_inner_smul_sq v _
  have hu' : ‖u'‖ ^ 2 = ‖u‖ ^ 2 - ‖inner ℂ (v : E) u‖ ^ 2 := norm_sub_inner_smul_sq v _
  have hinner : inner ℂ x' u' =
      inner ℂ (x : E) u - starRingEnd ℂ (inner ℂ (v : E) (x : E)) * inner ℂ (v : E) u := by
    simp only [x', u', inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      inner_self_eq_norm_sq_to_K, hv, inner_conj_symm]
    simp
  have key := sq_div_sq_le (a := ‖inner ℂ (v : E) (x : E)‖) (b := ‖inner ℂ (v : E) u‖)
    (c := ‖inner ℂ (x : E) u‖) (d := ‖inner ℂ x' u'‖) (p := ‖x'‖ ^ 2) (w := ‖u'‖ ^ 2) hx
    (by positivity) (by positivity) (by positivity)
    (by
      calc ‖inner ℂ (v : E) (x : E)‖ * ‖inner ℂ (v : E) u‖
          = ‖inner ℂ (x : E) u - inner ℂ x' u'‖ := by
            rw [hinner, sub_sub_cancel, norm_mul, RCLike.norm_conj]
        _ ≤ _ := norm_sub_le _ _)
    (by rw [← mul_pow]; gcongr; exact norm_inner_le_norm _ _)
    (by rw [hx']; ring)
  rw [hu', sub_add_cancel] at key
  refine le_of_sq_le_sq ?_ (norm_nonneg w)
  rw [norm_sq_def, div_pow, mul_pow, Real.sq_sqrt zero_le_two, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left key zero_le_two

/-! ### The distance from the origin -/

/-- The function `x ↦ √2 * artanh (re ⟪v, x⟫)`, written with logarithms, whose value at the point of
parameter `s` of the radial line of `v` is `s`. -/
private def radialCoordinate (x : E) : ℝ :=
  √2 / 2 * (Real.log (1 + (inner ℂ (v : E) x).re) - Real.log (1 - (inner ℂ (v : E) x).re))

omit [FiniteDimensional ℂ E] in
private theorem radialCoordinate_radialLine (s : ℝ) :
    radialCoordinate v (radialLine v s : E) = s := by
  have hv : ‖(v : E)‖ = 1 := norm_eq_of_mem_sphere v
  have ht := Real.tanh_bijOn.mapsTo (mem_univ (s / √2))
  have hi : (inner ℂ (v : E) (radialLine v s : E)).re = Real.tanh (s / √2) := by
    rw [coe_radialLine, ← Complex.coe_smul, inner_smul_right, inner_self_eq_norm_sq_to_K, hv]
    simp [-Complex.ofReal_tanh]
  rw [radialCoordinate, hi, ← Real.log_div (by linarith [ht.1]) (by linarith [ht.2])]
  have h := Real.artanh_eq_half_log (Ioo_subset_Icc_self ht)
  rw [Real.artanh_tanh] at h
  have h2 : √2 ≠ 0 := by positivity
  field_simp at h ⊢
  linarith

omit [FiniteDimensional ℂ E] in
private theorem abs_re_inner_le (x : E) :
    |(inner ℂ (v : E) x).re| ≤ ‖inner ℂ (v : E) x‖ ∧ ‖inner ℂ (v : E) x‖ ≤ ‖x‖ :=
  ⟨Complex.abs_re_le_norm _, (norm_inner_le_norm _ _).trans_eq
    (by rw [norm_eq_of_mem_sphere, one_mul])⟩

omit [FiniteDimensional ℂ E] in
private theorem hasFDerivAt_radialCoordinate {x : E} (hx : ‖x‖ < 1) :
    HasFDerivAt (radialCoordinate v)
      ((√2 / (1 - (inner ℂ (v : E) x).re ^ 2)) •
        (Complex.reCLM.comp ((innerSL ℂ (v : E)).restrictScalars ℝ))) x := by
  obtain ⟨h1, h2⟩ := abs_re_inner_le v x
  have h := abs_lt.1 (h1.trans_lt (h2.trans_lt hx))
  have hre : HasFDerivAt (fun y ↦ (inner ℂ (v : E) y).re)
      (Complex.reCLM.comp ((innerSL ℂ (v : E)).restrictScalars ℝ)) x :=
    (Complex.reCLM.comp ((innerSL ℂ (v : E)).restrictScalars ℝ)).hasFDerivAt
  have hp : 1 + (inner ℂ (v : E) x).re ≠ 0 := by linarith
  have hm : 1 - (inner ℂ (v : E) x).re ≠ 0 := by linarith
  have hpm : 1 - (inner ℂ (v : E) x).re ^ 2 ≠ 0 := by
    rw [show 1 - (inner ℂ (v : E) x).re ^ 2 =
      (1 + (inner ℂ (v : E) x).re) * (1 - (inner ℂ (v : E) x).re) by ring]
    exact mul_ne_zero hp hm
  refine (((hre.const_add 1).log hp).sub ((hre.const_sub 1).log hm) |>.const_mul
    (√2 / 2)).congr_fderiv ?_
  ext w
  simp only [smul_apply, sub_apply, neg_apply, smul_eq_mul]
  field_simp
  ring

omit [FiniteDimensional ℂ E] in
private theorem contMDiff_radialCoordinate :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 fun x : ComplexUnitBall E ↦ radialCoordinate v x :=
  contMDiff_comp_coe fun x hx ↦ by
    obtain ⟨h1, h2⟩ := abs_re_inner_le v x
    have h := abs_lt.1 (h1.trans_lt (h2.trans_lt hx))
    have hre : ContDiffAt ℝ 1 (fun y ↦ (inner ℂ (v : E) y).re) x :=
      (Complex.reCLM.comp ((innerSL ℂ (v : E)).restrictScalars ℝ)).contDiff.contDiffAt
    exact contDiffAt_const.mul (((contDiffAt_const.add hre).log (by linarith)).sub
      ((contDiffAt_const.sub hre).log (by linarith)))

/-- The function `x ↦ √2 * artanh (re ⟪v, x⟫)` does not increase distances. -/
private theorem edist_radialCoordinate_le (x y : ComplexUnitBall E) :
    edist (radialCoordinate v x) (radialCoordinate v y) ≤ riemannianEDist 𝓘(ℝ, E) x y := by
  rw [IsRiemannianManifold.out (I := 𝓘(ℝ, ℝ)), ← one_mul (riemannianEDist 𝓘(ℝ, E) x y),
    ← ENNReal.coe_one]
  refine TauCeti.Manifold.riemannianEDist_le_mul (contMDiff_radialCoordinate v) one_ne_zero
    (fun x w ↦ ?_) x y
  rw [NNReal.coe_one, one_mul]
  obtain ⟨h1, h2⟩ := abs_re_inner_le v (x : E)
  set u : E := tangentSpaceCastModel 𝓘(ℝ, E) x w
  have hpos : 0 < 1 - ‖inner ℂ (v : E) (x : E)‖ ^ 2 := by
    nlinarith [norm_nonneg (inner ℂ (v : E) (x : E)), h2.trans_lt x.norm_coe_lt_one]
  have hle : (inner ℂ (v : E) (x : E)).re ^ 2 ≤ ‖inner ℂ (v : E) (x : E)‖ ^ 2 := sq_le_sq' (by
    linarith [(abs_le.1 h1).1]) (abs_le.1 h1).2
  refine le_trans ?_ (sqrt_two_mul_norm_inner_div_le_norm v x w)
  have hd : ‖mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun x : ComplexUnitBall E ↦ radialCoordinate v x) x w‖ =
      ‖√2 / (1 - (inner ℂ (v : E) (x : E)).re ^ 2) * (inner ℂ (v : E) u).re‖ := by
    rw [norm_tangentSpace_vectorSpace]
    -- the tangent spaces of the ball and of `ℝ` are the model spaces by definition
    exact congrArg norm
      (mfderiv_comp_coe_apply (hasFDerivAt_radialCoordinate v x.norm_coe_lt_one) u)
  have hpos' : 0 < 1 - (inner ℂ (v : E) (x : E)).re ^ 2 := by linarith
  rw [hd, norm_mul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div]
  gcongr
  exact Complex.abs_re_le_norm _

/-- **The Riemannian distance from the origin** of the ball is `√2 * artanh ‖x‖`. -/
theorem riemannianEDist_zero_left (x : ComplexUnitBall E) :
    riemannianEDist 𝓘(ℝ, E) 0 x = ENNReal.ofReal (√2 * Real.artanh ‖(x : E)‖) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · rw [show x = 0 from ext (Subsingleton.elim _ _)]
    simp
  obtain ⟨v, hv⟩ := exists_radialLine_eq x
  have hs : 0 ≤ √2 * Real.artanh ‖(x : E)‖ :=
    mul_nonneg (Real.sqrt_nonneg 2) (Real.artanh_nonneg (norm_nonneg _))
  apply le_antisymm
  · simpa using riemannianEDist_le_pathELength (contMDiff_radialLine v).contMDiffOn
      (radialLine_zero v) hv hs
  · have h := edist_radialCoordinate_le v (radialLine v 0)
      (radialLine v (√2 * Real.artanh ‖(x : E)‖))
    rwa [radialCoordinate_radialLine, radialCoordinate_radialLine, hv, radialLine_zero,
      edist_comm, edist_dist, Real.dist_eq, sub_zero, abs_of_nonneg hs] at h

end InnerProductSpace

/-! ### The distance of the ball of `ℂⁿ` -/

section EuclideanSpace

variable {q : Type*} [Fintype q]

/-- The Riemannian distance of the ball is invariant under `U(1, q)`. -/
theorem riemannianEDist_smul [DecidableEq q] (g : Matrix.indefiniteUnitaryGroup (Fin 1) q ℂ)
    (x y : ComplexUnitBall (EuclideanSpace ℂ q)) :
    riemannianEDist 𝓘(ℝ, EuclideanSpace ℂ q) (g • x) (g • y) =
      riemannianEDist 𝓘(ℝ, EuclideanSpace ℂ q) x y := by
  simpa only [unitaryToIsom_apply] using (unitaryToIsom g).riemannianEDist_eq x y

/-- **The Riemannian distance of the complex hyperbolic metric is `TauCeti.ballDist`.** -/
theorem riemannianEDist_eq_ofReal_ballDist (x y : ComplexUnitBall (EuclideanSpace ℂ q)) :
    riemannianEDist 𝓘(ℝ, EuclideanSpace ℂ q) x y =
      ENNReal.ofReal (ballDist (x : EuclideanSpace ℂ q) y) := by
  classical
  obtain ⟨g, z, hz, hx, hy, hd⟩ :=
    exists_ballMap_eq_and_ballDist_eq x.norm_coe_lt_one y.norm_coe_lt_one
  have hx' : g • (0 : ComplexUnitBall (EuclideanSpace ℂ q)) = x :=
    ext (by rw [coe_smul, coe_zero, hx])
  have hy' : g • mk z hz = y := ext (by rw [coe_smul, coe_mk, hy])
  rw [hd, ← hx', ← hy', riemannianEDist_smul, riemannianEDist_zero_left, coe_mk]

/-- The ball as a complex manifold is homeomorphic to the ball with its invariant metric. This is an
isometry for the Riemannian distance (`TauCeti.ComplexUnitBall.isometryEquivHyperbolicBall`). -/
def homeomorphHyperbolicBall :
    ComplexUnitBall (EuclideanSpace ℂ q) ≃ₜ HyperbolicBall ℂ q :=
  (isOpenEmbedding_coe.isEmbedding.toHomeomorph.trans (.setCongr range_coe)).trans
    HyperbolicBall.homeomorphBall.symm

@[simp]
theorem coe_toBall_homeomorphHyperbolicBall (x : ComplexUnitBall (EuclideanSpace ℂ q)) :
    ((homeomorphHyperbolicBall x).toBall : EuclideanSpace ℂ q) = x := by
  rw [homeomorphHyperbolicBall, Homeomorph.trans_apply, HyperbolicBall.homeomorphBall_symm_apply]
  -- both homeomorphisms onto the subset `Metric.ball 0 1` keep the underlying vector
  rfl

@[simp]
theorem coe_homeomorphHyperbolicBall_symm (x : HyperbolicBall ℂ q) :
    (homeomorphHyperbolicBall.symm x : EuclideanSpace ℂ q) = x.toBall := by
  rw [← coe_toBall_homeomorphHyperbolicBall, Homeomorph.apply_symm_apply]

/-- **The ball of `ℂⁿ` with the distance `TauCeti.ballDist`.** It induces the topology of the ball,
and it is the Riemannian distance (`TauCeti.ComplexUnitBall.instIsRiemannianManifold`). -/
instance instMetricSpace : MetricSpace (ComplexUnitBall (EuclideanSpace ℂ q)) :=
  homeomorphHyperbolicBall.isEmbedding.comapMetricSpace _

/-- The distance of the ball is `TauCeti.ballDist`. -/
theorem dist_def (x y : ComplexUnitBall (EuclideanSpace ℂ q)) :
    dist x y = ballDist (x : EuclideanSpace ℂ q) y := by
  -- the distance is by definition that of the images in `HyperbolicBall ℂ q`
  change dist (homeomorphHyperbolicBall x) (homeomorphHyperbolicBall y) = _
  simp [HyperbolicBall.dist_def]

/-- The distance from the origin is `√2 * artanh ‖x‖`. -/
protected theorem dist_zero_left (x : ComplexUnitBall (EuclideanSpace ℂ q)) :
    dist 0 x = √2 * Real.artanh ‖(x : EuclideanSpace ℂ q)‖ := by
  rw [dist_def, coe_zero, ballDist_zero_left]

/-- **The distance of the ball in terms of the Hermitian form**:
`cosh² (d(x, y) / √2) = ‖1 - ⟪x, y⟫‖² / ((1 - ‖x‖²) (1 - ‖y‖²))`. -/
theorem cosh_dist_div_sq (x y : ComplexUnitBall (EuclideanSpace ℂ q)) :
    Real.cosh (dist x y / √2) ^ 2 = ‖1 - inner ℂ (x : EuclideanSpace ℂ q) y‖ ^ 2 /
      ((1 - ‖(x : EuclideanSpace ℂ q)‖ ^ 2) * (1 - ‖(y : EuclideanSpace ℂ q)‖ ^ 2)) := by
  rw [dist_def, cosh_ballDist_div_sq x.norm_coe_lt_one y.norm_coe_lt_one]

/-- **The distance of the ball is the Riemannian distance of the complex hyperbolic metric.** -/
instance instIsRiemannianManifold : IsRiemannianManifold 𝓘(ℝ, EuclideanSpace ℂ q)
    (ComplexUnitBall (EuclideanSpace ℂ q)) where
  out x y := by rw [riemannianEDist_eq_ofReal_ballDist, edist_dist, dist_def]

/-- The ball as a complex manifold, with its Riemannian distance, is isometric to the ball with its
invariant metric. -/
def isometryEquivHyperbolicBall :
    ComplexUnitBall (EuclideanSpace ℂ q) ≃ᵢ HyperbolicBall ℂ q where
  toEquiv := homeomorphHyperbolicBall.toEquiv
  isometry_toFun := .of_dist_eq fun x y ↦ by simp [dist_def, HyperbolicBall.dist_def]

@[simp]
theorem isometryEquivHyperbolicBall_apply (x : ComplexUnitBall (EuclideanSpace ℂ q)) :
    isometryEquivHyperbolicBall x = homeomorphHyperbolicBall x :=
  (rfl)

@[simp]
theorem isometryEquivHyperbolicBall_symm_apply (x : HyperbolicBall ℂ q) :
    isometryEquivHyperbolicBall.symm x = homeomorphHyperbolicBall.symm x :=
  (rfl)

/-- **Closed balls of the complex hyperbolic metric are compact.** In particular the ball is
complete. -/
instance instProperSpace : ProperSpace (ComplexUnitBall (EuclideanSpace ℂ q)) where
  isCompact_closedBall x r := by
    have h := isometryEquivHyperbolicBall.preimage_closedBall (isometryEquivHyperbolicBall x) r
    rw [IsometryEquiv.symm_apply_apply] at h
    rw [← h]
    exact isometryEquivHyperbolicBall.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall _ _)

/-- **The complex hyperbolic metric is complete**, for the metric space structure which
`TauCeti.MetricSpace.ofRiemannianMetric` associates to a Riemannian metric. -/
theorem completeSpace_ofRiemannianMetric :
    @CompleteSpace (ComplexUnitBall (EuclideanSpace ℂ q))
      (MetricSpace.ofRiemannianMetric 𝓘(ℝ, EuclideanSpace ℂ q)
        (ComplexUnitBall (EuclideanSpace ℂ q))).toPseudoMetricSpace.toUniformSpace :=
  MetricSpace.completeSpace_ofRiemannianMetric 𝓘(ℝ, EuclideanSpace ℂ q) _

/-- `U(1, q)` acts on the ball by isometries of the Riemannian distance. -/
instance instIsIsometricSMul [DecidableEq q] :
    IsIsometricSMul (Matrix.indefiniteUnitaryGroup (Fin 1) q ℂ)
      (ComplexUnitBall (EuclideanSpace ℂ q)) where
  isometry_smul g x y := by
    rw [IsRiemannianManifold.out (I := 𝓘(ℝ, EuclideanSpace ℂ q)), riemannianEDist_smul,
      ← IsRiemannianManifold.out]

/-- **The sub-balls through the origin are isometrically embedded**: for a linear isometry `L` the
map of balls it induces preserves the Riemannian distance, and not only the metric tensor
(`TauCeti.ComplexUnitBall.inner_mfderiv_map`). -/
theorem isometry_map {p : Type*} [Fintype p] (L : EuclideanSpace ℂ p →ₗᵢ[ℂ] EuclideanSpace ℂ q) :
    Isometry (map L) :=
  Isometry.of_dist_eq fun x y ↦ by
    simp only [dist_def, ballDist_def, coe_map, L.norm_map, L.inner_map_map]

/-- **The radial lines are geodesic lines**: isometric embeddings of `ℝ`. -/
theorem isometry_radialLine (v : Metric.sphere (0 : EuclideanSpace ℂ q) 1) :
    Isometry (radialLine v) :=
  Isometry.of_dist_eq fun s t ↦ by
    rw [dist_def, coe_radialLine, coe_radialLine, Real.dist_eq, ← Complex.coe_smul,
      ← Complex.coe_smul]
    exact ballDist_tanh_smul (𝕜 := ℂ) (norm_eq_of_mem_sphere v) s t

end EuclideanSpace

end TauCeti.ComplexUnitBall
