/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Topology.Algebra.Module.Determinant
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.Holder.MeanValue
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.MeanInequalities.Pow
import TauCeti.LinearAlgebra.Determinant.RankOne
import TauCeti.Topology.MetricSpace.Holder

/-!
# Radial rescalings of a real inner product space

For a *radial profile* `b : ℝ → ℝ`, the radial rescaling `TauCeti.radialRescale b` of a real
normed space `E` is `ρ x = b ‖x‖ • x`: it moves each point along its ray from the origin,
to `b r` times its position at radius `r = ‖x‖`. Only the values of `b` on `[0, ∞)` matter.
The support conditions, the derivative at the origin and non-injectivity hold in any real normed
space; the derivative away from the origin, smoothness, the Jacobian and the Lipschitz and Hölder
bounds use an inner product.

Away from the origin, at a radius where `b` is differentiable, the derivative of `ρ` is
`b r • id + (b' r / r) • ⟪x, ·⟫ x`: multiplication by `b r` on the orthogonal complement of `x` and
by `b r + r b' r` along `x`. Its Jacobian determinant is therefore

`det (Dρ x) = b r ^ (n - 1) * (b r + r * b' r)`,  `n = dim E`

(`TauCeti.det_fderiv_radialRescale`); in the plane, `ℂ` or `ℝ²`, this is `b r (b r + r b' r)`.
When `b` vanishes near `0` and is smooth on `(0, ∞)`, the map `ρ` is smooth, including at the
origin, where it vanishes identically nearby. When moreover `b` is nondecreasing on `(0, ∞)`, it is
nonnegative there and the Jacobian is nonnegative everywhere
(`TauCeti.det_fderiv_radialRescale_nonneg`).

With a profile vanishing on `[0, δ]` and equal to `1` on `[R, ∞)`, the rescaling collapses the
closed ball of radius `δ` to the origin, is the identity off the open ball of radius `R`, maps
every ball about the origin into itself, and has nonnegative Jacobian
(`TauCeti.exists_radialRescale`). Such a map is not injective, so a nonnegative Jacobian does not
make it a diffeomorphism (`TauCeti.not_injective_radialRescale`). In a disc coordinate centred at
a point of a surface, it collapses a small disc to the point without leaving a larger disc and
without reversing orientation anywhere. This is the radial modification in the proof of the
recognition theorem for symplectic manifolds that are standard at infinity, which straightens a
diffeomorphism of `S² × S²` on neighbourhoods of the two cap spheres while keeping both coordinate
planes positive for the pulled-back symplectic form.

## Main declarations

* `TauCeti.radialRescale`: the radial rescaling `x ↦ b ‖x‖ • x`.
* `TauCeti.hasFDerivAt_radialRescale`, `TauCeti.hasFDerivAt_radialRescale_zero`: its derivative
  away from and at the origin.
* `TauCeti.contDiff_radialRescale`: smoothness for a profile smooth on `(0, ∞)` and vanishing near
  `0`.
* `TauCeti.exists_forall_norm_smul_sub_smul_sq_eq`: the squared distance of `p • x` and `q • y` as
  a convex combination of `(p * ‖x‖ - q * ‖y‖) ^ 2` and `(p * ‖x‖ + q * ‖y‖) ^ 2`, with weights that
  do not depend on `p` and `q`.
* `TauCeti.holderWith_radialRescale`: if `r ↦ r * b r` is `α`-Hölder on `[0, ∞)` with constant `K`,
  then the rescaling is `α`-Hölder with constant `2 ^ (1 - α) * K`.
* `TauCeti.lipschitzWith_radialRescale`: if `r ↦ r * b r` is `K`-Lipschitz on `[0, ∞)`, then so
  is the rescaling.
* `TauCeti.exists_norm_fderiv_radialRescale_le`: the derivative is bounded for a `C¹` profile with
  compact support.
* `TauCeti.det_fderiv_radialRescale`: the Jacobian `b r ^ (n - 1) * (b r + r * b' r)`.
* `TauCeti.det_fderiv_radialRescale_nonneg`: the Jacobian is nonnegative for a nondecreasing
  profile vanishing near `0`.
* `TauCeti.exists_radialRescale`: a smooth radial rescaling collapsing a closed ball, fixing the
  complement of a larger ball, preserving balls about the origin, with nonnegative Jacobian.
* `TauCeti.exists_collapse_closedBall`: its translate collapsing a closed ball about any point.
* `TauCeti.exists_family_collapse_closedBall`: the straight-line isotopy from the identity to it.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  American Mathematical Society Colloquium Publications **52** (2012), the proof of
  Theorem 9.4.7 (the radial cutoff `ρ(ζ) = b(|ζ|) ζ` in a disc coordinate).
-/

public section

open Set Metric Filter Module
open scoped Topology ContDiff

namespace TauCeti

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {b : ℝ → ℝ} {x : E}

/-- The radial rescaling `x ↦ b ‖x‖ • x` of a real normed space with radial profile
`b : ℝ → ℝ`. Only the values of `b` on `[0, ∞)` matter. -/
noncomputable def radialRescale (b : ℝ → ℝ) (x : E) : E := b ‖x‖ • x

theorem radialRescale_apply (b : ℝ → ℝ) (x : E) : radialRescale b x = b ‖x‖ • x := (rfl)

@[simp]
theorem radialRescale_zero (b : ℝ → ℝ) : radialRescale b (0 : E) = 0 := by
  simp [radialRescale_apply]

theorem norm_radialRescale (b : ℝ → ℝ) (x : E) : ‖radialRescale b x‖ = |b ‖x‖| * ‖x‖ := by
  rw [radialRescale_apply, norm_smul, Real.norm_eq_abs]

theorem radialRescale_of_eq_zero (h : b ‖x‖ = 0) : radialRescale b x = 0 := by
  simp [radialRescale_apply, h]

theorem radialRescale_of_eq_one (h : b ‖x‖ = 1) : radialRescale b x = x := by
  simp [radialRescale_apply, h]

/-- A profile vanishing on `[0, δ]` collapses the closed ball of radius `δ` to the origin. -/
theorem eqOn_radialRescale_closedBall {δ : ℝ} (h : ∀ r ∈ Icc 0 δ, b r = 0) :
    EqOn (radialRescale b) 0 (closedBall (0 : E) δ) := fun x hx =>
  radialRescale_of_eq_zero (h _ ⟨norm_nonneg x, mem_closedBall_zero_iff.1 hx⟩)

/-- A profile equal to `1` on `[R, ∞)` gives the identity outside the open ball of radius `R`. -/
theorem eqOn_radialRescale_compl_ball {R : ℝ} (h : ∀ r, R ≤ r → b r = 1) :
    EqOn (radialRescale b) id (ball (0 : E) R)ᶜ := fun x hx =>
  radialRescale_of_eq_one (h _ (by simpa using hx))

/-- A radial rescaling does not increase the norm of `x` when `|b ‖x‖| ≤ 1`. -/
theorem norm_radialRescale_le (h : |b ‖x‖| ≤ 1) : ‖radialRescale b x‖ ≤ ‖x‖ := by
  rw [norm_radialRescale]
  exact mul_le_of_le_one_left (norm_nonneg x) h

/-- A profile with `|b| ≤ 1` on `[0, ∞)` maps every open ball about the origin into itself. -/
theorem mapsTo_radialRescale_ball (h : ∀ r, 0 ≤ r → |b r| ≤ 1) (R : ℝ) :
    MapsTo (radialRescale b) (ball (0 : E) R) (ball 0 R) := fun x hx => by
  rw [mem_ball_zero_iff] at hx ⊢
  exact (norm_radialRescale_le (h _ (norm_nonneg x))).trans_lt hx

/-- A profile with `|b| ≤ 1` on `[0, ∞)` maps every closed ball about the origin into itself. -/
theorem mapsTo_radialRescale_closedBall (h : ∀ r, 0 ≤ r → |b r| ≤ 1) (R : ℝ) :
    MapsTo (radialRescale b) (closedBall (0 : E) R) (closedBall 0 R) := fun x hx => by
  rw [mem_closedBall_zero_iff] at hx ⊢
  exact (norm_radialRescale_le (h _ (norm_nonneg x))).trans hx

/-- A radial rescaling whose profile vanishes at a positive radius `δ` is not injective on a
nontrivial space, whatever the sign of its Jacobian: it sends the sphere of radius `δ` and the
origin to the origin. -/
theorem not_injective_radialRescale [Nontrivial E] {δ : ℝ} (hδ : 0 < δ) (h : b δ = 0) :
    ¬Function.Injective (radialRescale (E := E) b) := by
  obtain ⟨v, hv⟩ := exists_norm_eq E hδ.le
  have hv0 : v ≠ 0 := norm_pos_iff.1 (hv ▸ hδ)
  intro hinj
  refine hv0 (hinj ?_)
  rw [radialRescale_zero, radialRescale_of_eq_zero (hv ▸ h)]

/-- At the origin, the derivative of `x ↦ b ‖x‖ • x` is multiplication by `b 0`, as soon as `b` is
right-continuous at `0`. -/
theorem hasFDerivAt_radialRescale_zero (hb : ContinuousWithinAt b (Ici 0) 0) :
    HasFDerivAt (radialRescale b) (b 0 • ContinuousLinearMap.id ℝ E) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have ht : Tendsto (fun h : E => b ‖h‖ - b 0) (𝓝 0) (𝓝 0) := by
    simpa using (hb.tendsto.comp (by simpa using tendsto_norm_sub_self_nhdsGE (0 : E))).sub_const
      (b 0)
  refine (((Asymptotics.isLittleO_one_iff ℝ).2 ht).smul_isBigO
    (Asymptotics.isBigO_refl id (𝓝 (0 : E)))).congr (fun h => ?_) fun h => ?_
  · simp [radialRescale_apply, sub_smul]
  · simp

/-- A profile vanishing near `0` (on the right) gives a rescaling vanishing near the origin. -/
theorem radialRescale_eventuallyEq_zero (h0 : b =ᶠ[𝓝[≥] 0] 0) :
    radialRescale b =ᶠ[𝓝 (0 : E)] 0 := by
  have : Tendsto (fun h : E => ‖h‖) (𝓝 0) (𝓝[≥] 0) := by
    simpa using tendsto_norm_sub_self_nhdsGE (0 : E)
  filter_upwards [this.eventually h0] with y hy
  exact radialRescale_of_eq_zero hy

end NormedSpace

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {b : ℝ → ℝ} {x : E}

/-- Away from the origin, the derivative of `x ↦ b ‖x‖ • x` is
`b ‖x‖ • id + (b' / ‖x‖) • ⟪x, ·⟫ x`, where `b'` is the derivative of `b` at `‖x‖`. -/
theorem hasFDerivAt_radialRescale {b' : ℝ} (hx : x ≠ 0) (hb : HasDerivAt b b' ‖x‖) :
    HasFDerivAt (radialRescale b)
      (b ‖x‖ • ContinuousLinearMap.id ℝ E + ((b' / ‖x‖) • innerSL ℝ x).smulRight x) x := by
  have h := (hb.comp_hasFDerivAt x (hasFDerivAt_norm_of_ne hx)).smul (hasFDerivAt_id x)
  rw [smul_smul, ← div_eq_mul_inv] at h
  exact h

/-- Away from the origin, the radial rescaling is `C^n` wherever its profile is. -/
theorem contDiffAt_radialRescale {n : WithTop ℕ∞} (hx : x ≠ 0) (hb : ContDiffAt ℝ n b ‖x‖) :
    ContDiffAt ℝ n (radialRescale b) x :=
  (hb.comp x (contDiffAt_norm ℝ hx)).smul contDiffAt_id

/-- A profile that is `C^n` on `(0, ∞)` and vanishes near `0` gives a `C^n` radial rescaling. -/
theorem contDiff_radialRescale {n : WithTop ℕ∞} (hb : ContDiffOn ℝ n b (Ioi 0))
    (h0 : b =ᶠ[𝓝[≥] 0] 0) : ContDiff ℝ n (radialRescale (E := E) b) := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  rcases eq_or_ne x 0 with rfl | hx
  · exact contDiffAt_const.congr_of_eventuallyEq (radialRescale_eventuallyEq_zero h0)
  · exact contDiffAt_radialRescale hx (hb.contDiffAt (Ioi_mem_nhds (norm_pos_iff.2 hx)))

open scoped InnerProductSpace in
/-- **Distances of rescaled vectors.** For two vectors `x` and `y` of a real inner product space
there is a weight `θ ∈ [0, 1]`, namely `(1 - cos ∠(x, y)) / 2` when `x` and `y` are nonzero, such
that for all real `p` and `q`,
`‖p • x - q • y‖ ^ 2 = (1 - θ) * (p * ‖x‖ - q * ‖y‖) ^ 2 + θ * (p * ‖x‖ + q * ‖y‖) ^ 2`.
This is a convex combination of the values for vectors of the same norms on the same ray and on
opposite rays. -/
theorem exists_forall_norm_smul_sub_smul_sq_eq (x y : E) :
    ∃ θ ∈ Icc (0 : ℝ) 1, ∀ p q : ℝ, ‖p • x - q • y‖ ^ 2 =
      (1 - θ) * (p * ‖x‖ - q * ‖y‖) ^ 2 + θ * (p * ‖x‖ + q * ‖y‖) ^ 2 := by
  obtain ⟨θ, hθ, h⟩ : ∃ θ ∈ Icc (0 : ℝ) 1, ⟪x, y⟫_ℝ = (1 - 2 * θ) * (‖x‖ * ‖y‖) := by
    have h := abs_le.1 (abs_real_inner_div_norm_mul_norm_le_one x y)
    refine ⟨(1 - ⟪x, y⟫_ℝ / (‖x‖ * ‖y‖)) / 2, ⟨by linarith [h.2], by linarith [h.1]⟩, ?_⟩
    rcases eq_or_ne (‖x‖ * ‖y‖) 0 with h0 | h0
    · rw [h0, mul_zero]
      exact abs_eq_zero.1 (le_antisymm (h0 ▸ abs_real_inner_le_norm x y) (abs_nonneg _))
    · rw [mul_div_cancel₀ _ (two_ne_zero' ℝ), sub_sub_cancel, div_mul_cancel₀ _ h0]
  refine ⟨θ, hθ, fun p q => ?_⟩
  rw [norm_sub_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, h]
  ring

/-- The concavity step of `holderWith_radialRescale`: the bounds `|u| ≤ C |d| ^ α` and
`|v| ≤ C |s| ^ α` pass to the quadratic means with weights `1 - θ` and `θ`. -/
private theorem one_sub_mul_sq_add_mul_sq_le {C α θ d s u v : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hθ : θ ∈ Icc (0 : ℝ) 1) (hu : |u| ≤ C * |d| ^ α) (hv : |v| ≤ C * |s| ^ α) :
    (1 - θ) * u ^ 2 + θ * v ^ 2 ≤ C ^ 2 * ((1 - θ) * d ^ 2 + θ * s ^ 2) ^ α := by
  have hsq {u d : ℝ} (h : |u| ≤ C * |d| ^ α) : u ^ 2 ≤ C ^ 2 * (d ^ 2) ^ α := by
    rw [← sq_abs u, ← sq_abs d, ← Real.rpow_pow_comm (abs_nonneg d), ← mul_pow]
    gcongr
  calc (1 - θ) * u ^ 2 + θ * v ^ 2
      ≤ (1 - θ) * (C ^ 2 * (d ^ 2) ^ α) + θ * (C ^ 2 * (s ^ 2) ^ α) :=
        add_le_add (mul_le_mul_of_nonneg_left (hsq hu) (sub_nonneg.2 hθ.2))
          (mul_le_mul_of_nonneg_left (hsq hv) hθ.1)
    _ = C ^ 2 * ((1 - θ) • (d ^ 2) ^ α + θ • (s ^ 2) ^ α) := by
        simp only [smul_eq_mul]
        ring
    _ ≤ C ^ 2 * ((1 - θ) * d ^ 2 + θ * s ^ 2) ^ α := by
        gcongr
        exact (Real.concaveOn_rpow hα0 hα1).2 (mem_Ici.2 (sq_nonneg d)) (mem_Ici.2 (sq_nonneg s))
          (sub_nonneg.2 hθ.2) hθ.1 (sub_add_cancel 1 θ)

/-- **A radial rescaling is as Hölder as its radial part, up to a factor.** If `r ↦ r * b r` is
`α`-Hölder on `[0, ∞)` with constant `K`, then the radial rescaling `x ↦ b ‖x‖ • x` is `α`-Hölder
with constant `2 ^ (1 - α) * K`. For `α ≤ 1` and the profile `r ↦ r ^ (α - 1)`, with `K = 1`, there
is equality at opposite vectors `x` and `-x`. For `1 < α` both functions vanish. -/
theorem holderWith_radialRescale {K α : NNReal}
    (hb : HolderOnWith K α (fun r => r * b r) (Ici 0)) :
    HolderWith (2 ^ (1 - α : ℝ) * K) α (radialRescale (E := E) b) := by
  rcases lt_or_ge 1 α with hα | hα
  · -- For `1 < α` the Hölder function `x ↦ ‖x‖ * b ‖x‖` is constant, so the rescaling vanishes.
    have h (x : E) : ‖x‖ * b ‖x‖ = 0 := by
      simpa using (hb.comp_lipschitzOnWith lipschitzWith_one_norm.lipschitzOnWith
        fun x _ => norm_nonneg x).eq_of_one_lt hα isOpen_univ isPreconnected_univ (mem_univ x)
          (mem_univ 0)
    have h0 : radialRescale (E := E) b = fun _ => 0 := funext fun x =>
      smul_eq_zero.2 ((mul_eq_zero.1 (h x)).symm.imp_right norm_eq_zero.1)
    exact h0 ▸ .const
  have hρ {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) : |r * b r - s * b s| ≤ K * |r - s| ^ (α : ℝ) := by
    simpa [Real.dist_eq] using hb.dist_le (mem_Ici.2 hr) (mem_Ici.2 hs)
  have hρ0 {r : ℝ} (hr : 0 ≤ r) : |r * b r| ≤ K * r ^ (α : ℝ) := by
    simpa [abs_of_nonneg hr] using hρ hr le_rfl
  refine holderOnWith_univ.1 (.of_dist_le fun x _ y _ => ?_)
  -- The estimate for two vectors with the norms of `x` and `y`, on the same ray and on opposite
  -- rays.
  have hsub : |‖x‖ * b ‖x‖ - ‖y‖ * b ‖y‖| ≤
      2 ^ (1 - α : ℝ) * K * |‖x‖ - ‖y‖| ^ (α : ℝ) := by
    refine (hρ (norm_nonneg x) (norm_nonneg y)).trans ?_
    gcongr
    exact le_mul_of_one_le_left K.coe_nonneg (Real.one_le_rpow one_le_two (sub_nonneg.2 hα))
  have hadd : |‖x‖ * b ‖x‖ + ‖y‖ * b ‖y‖| ≤
      2 ^ (1 - α : ℝ) * K * |‖x‖ + ‖y‖| ^ (α : ℝ) := by
    calc _ ≤ K * ‖x‖ ^ (α : ℝ) + K * ‖y‖ ^ (α : ℝ) :=
          (abs_add_le _ _).trans (add_le_add (hρ0 (norm_nonneg x)) (hρ0 (norm_nonneg y)))
      _ ≤ K * (2 ^ (1 - α : ℝ) * (‖x‖ + ‖y‖) ^ (α : ℝ)) := by
          rw [← mul_add]
          gcongr
          exact Real.rpow_add_rpow_le_mul_rpow_add (norm_nonneg x) (norm_nonneg y) α.coe_nonneg hα
      _ = _ := by rw [abs_of_nonneg (by positivity)]; ring
  -- The squared distances of `x` and `y` and of their images are the convex combinations of these
  -- two cases with the same weights.
  obtain ⟨θ, hθ, h⟩ := exists_forall_norm_smul_sub_smul_sq_eq x y
  have h1 : ‖x - y‖ ^ 2 = (1 - θ) * (‖x‖ - ‖y‖) ^ 2 + θ * (‖x‖ + ‖y‖) ^ 2 := by simpa using h 1 1
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_ofNat,
    radialRescale_apply, radialRescale_apply]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, Real.rpow_pow_comm (norm_nonneg _), h, h1, mul_comm (b _), mul_comm (b _)]
  exact one_sub_mul_sq_add_mul_sq_le α.coe_nonneg hα hθ hsub hadd

/-- **A radial rescaling is as Lipschitz as its radial part.** If `r ↦ r * b r` is `K`-Lipschitz
on `[0, ∞)`, then the radial rescaling `x ↦ b ‖x‖ • x` is `K`-Lipschitz. This is the case `α = 1` of
`holderWith_radialRescale`. -/
theorem lipschitzWith_radialRescale {K : NNReal}
    (hb : LipschitzOnWith K (fun r => r * b r) (Ici 0)) :
    LipschitzWith K (radialRescale (E := E) b) :=
  holderWith_one.1 (by simpa using holderWith_radialRescale (holderOnWith_one.2 hb))

/-- The radial rescaling has bounded derivative when its profile is `C¹` with compact support. The
space may be infinite-dimensional, in which case the support of the rescaling need not be
compact. -/
theorem exists_norm_fderiv_radialRescale_le (hb : ContDiff ℝ 1 b) (hbc : HasCompactSupport b) :
    ∃ C, ∀ x : E, ‖fderiv ℝ (radialRescale b) x‖ ≤ C := by
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (hbc.mul_left (f := id))
    (contDiff_id.mul hb) one_ne_zero
  exact ⟨C, fun _ ↦ norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_radialRescale hC.lipschitzOnWith)⟩

/-- The Jacobian determinant of `x ↦ b ‖x‖ • x` away from the origin is
`b r ^ (n - 1) * (b r + r * b')`, for `r = ‖x‖`, `n = dim E` and `b'` the derivative of `b` at `r`.
In the plane it is `b r * (b r + r * b')`. -/
theorem det_fderiv_radialRescale [FiniteDimensional ℝ E] {b' : ℝ} (hx : x ≠ 0)
    (hb : HasDerivAt b b' ‖x‖) :
    (fderiv ℝ (radialRescale b) x).det = b ‖x‖ ^ (finrank ℝ E - 1) * (b ‖x‖ + ‖x‖ * b') := by
  have : Nontrivial E := ⟨⟨x, 0, hx⟩⟩
  have hcoe : ((b ‖x‖ • ContinuousLinearMap.id ℝ E + ((b' / ‖x‖) • innerSL ℝ x).smulRight x :
      E →L[ℝ] E) : E →ₗ[ℝ] E) =
      b ‖x‖ • 1 + (((b' / ‖x‖) • innerSL ℝ x : E →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ).smulRight x := by
    ext y
    simp
  rw [(hasFDerivAt_radialRescale hx hb).fderiv, ContinuousLinearMap.det, hcoe,
    LinearMap.det_smul_one_add_smulRight finrank_pos]
  have : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  congr 2
  simp only [ContinuousLinearMap.coe_coe, FunLike.coe_smul, Pi.smul_apply,
    innerSL_apply_apply, real_inner_self_eq_norm_sq, smul_eq_mul]
  field_simp

/-- For a profile differentiable and nondecreasing on `(0, ∞)` and vanishing near `0`, the radial
rescaling has nonnegative Jacobian determinant everywhere. -/
theorem det_fderiv_radialRescale_nonneg [FiniteDimensional ℝ E]
    (hb : DifferentiableOn ℝ b (Ioi 0)) (h0 : b =ᶠ[𝓝[≥] 0] 0) (hmono : MonotoneOn b (Ioi 0))
    (x : E) : 0 ≤ (fderiv ℝ (radialRescale b) x).det := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [(radialRescale_eventuallyEq_zero h0).fderiv_eq, fderiv_zero, Pi.zero_apply,
      ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_zero, LinearMap.det_zero]
    positivity
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hd : HasDerivAt b (deriv b ‖x‖) ‖x‖ :=
    ((hb ‖x‖ hr).differentiableAt (Ioi_mem_nhds hr)).hasDerivAt
  have hb' : 0 ≤ deriv b ‖x‖ := by
    rw [← derivWithin_of_isOpen isOpen_Ioi (mem_Ioi.mpr hr)]
    exact hmono.derivWithin_nonneg
  -- `b` vanishes at some radius in `(0, ‖x‖)`, so monotonicity gives `0 ≤ b ‖x‖`.
  have hbx : 0 ≤ b ‖x‖ := by
    obtain ⟨s, hs0, hs⟩ := ((h0.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)).and
      (Ioo_mem_nhdsGT hr)).exists
    have h := hmono hs.1 hr hs.2.le
    rwa [hs0, Pi.zero_apply] at h
  rw [det_fderiv_radialRescale hx hd]
  positivity

/-- For radii `0 < δ < R` there is a smooth radial rescaling of a finite-dimensional real inner
product space that collapses the closed ball of radius `δ` to the origin, is the identity outside
the open ball of radius `R`, maps every open and every closed ball about the origin into itself,
and has nonnegative Jacobian determinant everywhere. Its profile is
`r ↦ smoothTransition ((r - δ) / (R - δ))`. -/
theorem exists_radialRescale [FiniteDimensional ℝ E] {δ R : ℝ} (hδ : 0 < δ) (hδR : δ < R) :
    ∃ b : ℝ → ℝ, ContDiff ℝ ∞ (radialRescale (E := E) b) ∧
      EqOn (radialRescale b) 0 (closedBall (0 : E) δ) ∧
      EqOn (radialRescale b) id (ball (0 : E) R)ᶜ ∧
      (∀ r, MapsTo (radialRescale b) (ball (0 : E) r) (ball 0 r)) ∧
      (∀ r, MapsTo (radialRescale b) (closedBall (0 : E) r) (closedBall 0 r)) ∧
      ∀ x : E, 0 ≤ (fderiv ℝ (radialRescale b) x).det := by
  have hRδ : 0 < R - δ := sub_pos.2 hδR
  let b : ℝ → ℝ := fun r => Real.smoothTransition ((r - δ) / (R - δ))
  have hb : ContDiff ℝ ∞ b :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hzero : ∀ r ≤ δ, b r = 0 := fun r hr =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hRδ.le)
  have h0 : b =ᶠ[𝓝[≥] 0] 0 :=
    mem_nhdsWithin_of_mem_nhds <| mem_of_superset (Iio_mem_nhds hδ) fun r hr => hzero r hr.le
  have hmono : Monotone b := Real.smoothTransition.monotone.comp fun r s hrs =>
    div_le_div_of_nonneg_right (by linarith) hRδ.le
  have hone : ∀ r, R ≤ r → b r = 1 := fun r hr =>
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ hRδ).2 (by linarith))
  have habs : ∀ r, 0 ≤ r → |b r| ≤ 1 := fun r _ =>
    abs_le.2 ⟨by linarith [Real.smoothTransition.nonneg ((r - δ) / (R - δ))],
      Real.smoothTransition.le_one _⟩
  exact ⟨b, contDiff_radialRescale hb.contDiffOn h0,
    eqOn_radialRescale_closedBall fun r hr => hzero r hr.2, eqOn_radialRescale_compl_ball hone,
    mapsTo_radialRescale_ball habs, mapsTo_radialRescale_closedBall habs,
    det_fderiv_radialRescale_nonneg (hb.differentiable (by simp)).differentiableOn h0
      (hmono.monotoneOn _)⟩

/-- **A radial collapse about a point.** For radii `0 < δ < R` and a point `c` of a
finite-dimensional real inner product space, there is a smooth map sending the closed ball of
radius `δ` about `c` to `c`, fixing every point outside the open ball of radius `R` about `c`,
mapping every open and every closed ball about `c` into itself, and of nonnegative Jacobian
determinant everywhere. It is constructed as the radial rescaling of
`TauCeti.exists_radialRescale`, translated to `c`. -/
theorem exists_collapse_closedBall [FiniteDimensional ℝ E] (c : E) {δ R : ℝ} (hδ : 0 < δ)
    (hδR : δ < R) :
    ∃ g : E → E, ContDiff ℝ ∞ g ∧ (∀ x ∈ closedBall c δ, g x = c) ∧
      (∀ x ∉ ball c R, g x = x) ∧ (∀ r, MapsTo g (ball c r) (ball c r)) ∧
      (∀ r, MapsTo g (closedBall c r) (closedBall c r)) ∧ ∀ x, 0 ≤ (fderiv ℝ g x).det := by
  obtain ⟨b, hρ, hρ0, hρ1, hρU, hρB, hρdet⟩ := exists_radialRescale (E := E) hδ hδR
  set ρ := radialRescale (E := E) b
  refine ⟨fun x ↦ c + ρ (x - c), contDiff_const.add (hρ.comp (contDiff_id.sub contDiff_const)),
    fun x hx ↦ ?_, fun x hx ↦ ?_, fun r x hx ↦ ?_, fun r x hx ↦ ?_, fun x ↦ ?_⟩
  · simp only [hρ0 (mem_closedBall_zero_iff.2 (mem_closedBall_iff_norm.1 hx)), Pi.zero_apply,
      add_zero]
  · have h : x - c ∉ ball (0 : E) R := by rwa [mem_ball_zero_iff, ← mem_ball_iff_norm]
    simp only [hρ1 h, id, add_sub_cancel]
  · simpa [mem_ball_iff_norm] using hρU r (mem_ball_zero_iff.2 (mem_ball_iff_norm.1 hx))
  · simpa [mem_closedBall_iff_norm] using
      hρB r (mem_closedBall_zero_iff.2 (mem_closedBall_iff_norm.1 hx))
  · rw [fderiv_const_add, fderiv_comp_sub]
    exact hρdet _

/-- **The straight-line isotopy of a radial collapse.** For radii `0 < δ < R` and a point `c` of
a finite-dimensional real inner product space, there is a family of maps `Φ t`, jointly smooth in
`(t, x)`, such that `Φ 0` is the identity, every `Φ t` fixes every point outside the open ball of
radius `R` about `c`, every `Φ t` with `t ∈ [0, 1]` maps every open and every closed ball about
`c` into itself, and `Φ 1` sends the closed ball of radius `δ` about `c` to `c` and has
nonnegative Jacobian determinant everywhere. It is constructed as the straight-line interpolation
`Φ t x = x + t • (g x - x)` between the identity and the radial collapse `g` of
`TauCeti.exists_collapse_closedBall`; balls are preserved for `t ∈ [0, 1]` by convexity. -/
theorem exists_family_collapse_closedBall [FiniteDimensional ℝ E] (c : E) {δ R : ℝ}
    (hδ : 0 < δ) (hδR : δ < R) :
    ∃ Φ : ℝ → E → E, ContDiff ℝ ∞ (fun q : ℝ × E ↦ Φ q.1 q.2) ∧ Φ 0 = id ∧
      (∀ t, ∀ x ∉ ball c R, Φ t x = x) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ r, MapsTo (Φ t) (ball c r) (ball c r)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ r, MapsTo (Φ t) (closedBall c r) (closedBall c r)) ∧
      (∀ x ∈ closedBall c δ, Φ 1 x = c) ∧ ∀ x, 0 ≤ (fderiv ℝ (Φ 1) x).det := by
  obtain ⟨g, hg, hgD, hgK, hgU, hgB, hgdet⟩ := exists_collapse_closedBall c hδ hδR
  have hconvex {s : Set E} (hs : Convex ℝ s) (hgs : MapsTo g s s) {t : ℝ} (ht : t ∈ Icc 0 1) :
      MapsTo (fun x ↦ x + t • (g x - x)) s s := fun x hx ↦ hs.add_smul_sub_mem hx (hgs hx) ht
  refine ⟨fun t x ↦ x + t • (g x - x),
    contDiff_snd.add (contDiff_fst.smul ((hg.comp contDiff_snd).sub contDiff_snd)),
    funext fun x ↦ by simp, fun t x hx ↦ by simp only [hgK x hx, sub_self, smul_zero, add_zero],
    fun t ht r ↦ hconvex (convex_ball c r) (hgU r) ht,
    fun t ht r ↦ hconvex (convex_closedBall c r) (hgB r) ht, ?_, ?_⟩
  · simpa only [one_smul, add_sub_cancel] using hgD
  · simpa only [one_smul, add_sub_cancel] using hgdet

end InnerProductSpace

end TauCeti
