/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.SpecialFunctions.SmoothTransition.Integral
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Radial
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Distance.SquaredComparison
import TauCeti.Geometry.Manifold.Riemannian.Hessian.SquaredDistance
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.SmallBalls
import TauCeti.MeasureTheory.Integral.DistRpow

/-!
# The potential estimate on a closed Riemannian manifold

Let `M` be a closed Riemannian manifold of dimension `n ≥ 3`, and let `u ≥ 0` satisfy `-Δ u ≤ g`,
where `Δ = div grad` and `0 ≤ g ≤ m`. This file proves that for every `ρ > 0`

`u ≤ C (m ρ² + ρ^(2 - n) ∫ g + ∫ u)`,

with `C` depending only on `M`. In Euclidean space the first two terms are the bounds for the
Newtonian potential `∫ |x - y|^(2 - n) g(y) dy`, split into the parts `|x - y| < ρ` and
`|x - y| ≥ ρ`. A source which is large but has small integral is therefore not as harmful as its
size suggests: if `m = r` and `∫ g ≤ A` in dimension four, the choice `ρ = r^(-1/4)` bounds the
potential by a multiple of `√r`.

## The test function

No Green's function is constructed. Fix `p` and write `d = d(p, ·)` and `a = n / 2 - 1`. The
function `(ε² + d²)^(-a)` is a regularized fundamental solution of the Euclidean Laplacian. On `M`
the bound `Δ d² ≥ 2 n - K d²`
(`IsCompact.exists_pos_isNormalDomain_ball_sub_mul_le_laplaceBeltrami_dist_sq`) shows that it is
superharmonic up to an error of order `(ε² + d²)^(-a)`, and adding the less singular
`(ε² + d²)^(-(a - 1/4))` makes it superharmonic near `p`. Composing with a smooth convex function
that vanishes on a half-line cuts it off away from `p`, and changes the Laplacian by a bounded
amount. The resulting smooth function `ψ` satisfies, uniformly in `p` and in small `ε`,

* `0 ≤ ψ ≤ 2 d^(2 - n)`;
* `Δ ψ ≤ B` everywhere, and `Δ ψ ≤ -c ε^(-n)` on the ball of radius `ε` about `p`.

Integrating `Δ ψ` against `u` bounds the average of `u` over the ball of radius `ε` by
`∫ ψ g + B ∫ u`, and `ε → 0` gives the value at `p`. The same identity with `u = 1` bounds the
volume of balls by a multiple of the `n`-th power of the radius, which is what is needed to estimate
`∫ ψ g`.

## Main results

* `TauCeti.Manifold.exists_forall_le_of_neg_laplaceBeltrami_le`: the potential estimate.

## References

* T. Aubin, *Some Nonlinear Problems in Riemannian Geometry*, Springer, 1998, Section 4.2, for the
  Green's function of the Laplacian of a closed manifold and its bound by `d^(2 - n)`.
* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 2, where such an estimate bounds the curvature of
  large-parameter solutions.
-/

public section

open Bundle Filter MeasureTheory Metric Module Set
open scoped ContDiff ENNReal Manifold NNReal Topology

noncomputable section

namespace TauCeti.Manifold

/-! ### The radial profile -/

/-- The regularized fundamental solution `(δ + t) ^ (-a)`, `δ = ε²`, corrected by the less singular
term `(δ + t) ^ (-(a - 1 / 4))`. -/
private def radialKernel (a δ t : ℝ) : ℝ := (δ + t) ^ (-a) + (δ + t) ^ (-(a - 1 / 4))

/-- The derivative of `radialKernel a δ`. -/
private def radialKernel' (a δ t : ℝ) : ℝ :=
  -(a * (δ + t) ^ (-a - 1)) - (a - 1 / 4) * (δ + t) ^ (-(a - 1 / 4) - 1)

/-- The second derivative of `radialKernel a δ`. -/
private def radialKernel'' (a δ t : ℝ) : ℝ :=
  a * (a + 1) * (δ + t) ^ (-a - 2) + (a - 1 / 4) * (a + 3 / 4) * (δ + t) ^ (-(a - 1 / 4) - 2)

private theorem hasDerivAt_radialKernel {a δ t : ℝ} (ht : 0 < δ + t) :
    HasDerivAt (radialKernel a δ) (radialKernel' a δ t) t ∧
      HasDerivAt (radialKernel' a δ) (radialKernel'' a δ t) t := by
  have hrpow (p : ℝ) : HasDerivAt (fun t : ℝ ↦ (δ + t) ^ p) (p * (δ + t) ^ (p - 1)) t :=
    (((hasDerivAt_id t).const_add δ).rpow_const (.inl ht.ne')).congr_deriv (by simp)
  refine ⟨((hrpow (-a)).add (hrpow (-(a - 1 / 4)))).congr_deriv ?_,
    (((hrpow (-a - 1)).const_mul a).neg.sub
      ((hrpow (-(a - 1 / 4) - 1)).const_mul (a - 1 / 4))).congr_deriv ?_⟩
  · rw [radialKernel']; ring
  · rw [radialKernel'', show -a - 1 - 1 = -a - 2 by ring,
      show -(a - 1 / 4) - 1 - 1 = -(a - 1 / 4) - 2 by ring]
    ring

/-- The kernel is superharmonic for a radial operator close to the Euclidean Laplacian in dimension
`2 a + 2`, with a definite contribution where `t` is at most of the order of `δ`. -/
private theorem radialKernel_superharmonic {a K δ t L : ℝ} (ha : 1 / 2 ≤ a) (hK : 0 ≤ K)
    (hδ : 0 < δ) (ht : 0 ≤ t) (h1 : δ + t ≤ 1) (hKw : 4 * K * (δ + t) ^ (3 / 4 : ℝ) ≤ 1)
    (hL : 4 * (a + 1) - K * t ≤ L) :
    radialKernel' a δ t * L + 4 * t * radialKernel'' a δ t ≤
      -(4 * a * (a + 1) * (δ * (δ + t) ^ (-a - 2))) := by
  have hw : 0 < δ + t := by linarith
  -- In terms of `z = (δ + t) ^ (1 / 4)` everything is a polynomial times `X = (δ + t) ^ (-a - 2)`.
  set z := (δ + t) ^ (1 / 4 : ℝ) with hz_def
  set X := (δ + t) ^ (-a - 2) with hX_def
  have hz : 0 < z := Real.rpow_pos_of_pos hw _
  have hX : 0 < X := Real.rpow_pos_of_pos hw _
  have hz1 : z ≤ 1 := Real.rpow_le_one hw.le h1 (by norm_num)
  have hz3 : z ^ 3 = (δ + t) ^ (3 / 4 : ℝ) := by
    rw [hz_def, ← Real.rpow_natCast, ← Real.rpow_mul hw.le]; norm_num
  have hz4 : z ^ 4 = δ + t := by
    rw [hz_def, ← Real.rpow_natCast, ← Real.rpow_mul hw.le]; norm_num
  have e1 : (δ + t) ^ (-a - 1) = X * z ^ 4 := by
    rw [hz4, hX_def, ← Real.rpow_add_one hw.ne']; congr 1; ring
  have e2 : (δ + t) ^ (-(a - 1 / 4) - 2) = X * z := by
    rw [hX_def, hz_def, ← Real.rpow_add hw]; congr 1; ring
  have e3 : (δ + t) ^ (-(a - 1 / 4) - 1) = X * z ^ 5 := by
    rw [show X * z ^ 5 = X * z * z ^ 4 by ring, ← e2, hz4, ← Real.rpow_add_one hw.ne']
    congr 1; ring
  rw [radialKernel', radialKernel'', e1, e2, e3]
  rw [← hz3] at hKw
  have hb : 0 < a - 1 / 4 := by linarith
  have htz : t ≤ z ^ 4 := by linarith
  -- The coefficient of `X` on the left side is at most that on the right side.
  have hL' : (a * z ^ 4 + (a - 1 / 4) * z ^ 5) * (4 * (a + 1) - K * t) ≤
      (a * z ^ 4 + (a - 1 / 4) * z ^ 5) * L := by gcongr
  have herr : K * t * (a * z ^ 4 + (a - 1 / 4) * z ^ 5) ≤ (a - 1 / 4) * z ^ 5 := by
    have h5 : z ^ 5 ≤ z ^ 4 := pow_le_pow_of_le_one hz.le hz1 (by norm_num)
    calc K * t * (a * z ^ 4 + (a - 1 / 4) * z ^ 5)
        ≤ K * z ^ 4 * (a * z ^ 4 + a * z ^ 4) := by gcongr; linarith
      _ = 4 * K * z ^ 3 * (a / 2 * z ^ 5) := by ring
      _ ≤ 1 * ((a - 1 / 4) * z ^ 5) := by gcongr; linarith
      _ = _ := one_mul _
  have hmain : 4 * ((a - 1 / 4) * z) * ((a + 3 / 4) * t) ≤
      4 * ((a - 1 / 4) * z) * ((a + 3 / 4) * z ^ 4) := by gcongr
  have hδz : t = z ^ 4 - δ := by linarith
  have hcoef : -(a * z ^ 4 + (a - 1 / 4) * z ^ 5) * L +
      4 * t * (a * (a + 1) + (a - 1 / 4) * (a + 3 / 4) * z) ≤ -(4 * a * (a + 1) * δ) := by
    have h4 : 4 * a * (a + 1) * t = 4 * a * (a + 1) * z ^ 4 - 4 * a * (a + 1) * δ := by
      rw [hδz]; ring
    linarith
  calc _ = X * (-(a * z ^ 4 + (a - 1 / 4) * z ^ 5) * L +
        4 * t * (a * (a + 1) + (a - 1 / 4) * (a + 3 / 4) * z)) := by ring
    _ ≤ X * -(4 * a * (a + 1) * δ) := by gcongr
    _ = _ := by ring

/-- Where the kernel is at most `s`, its gradient term `4 t U'(t)²` is bounded in terms of `s`. -/
private theorem four_mul_radialKernel'_sq_le {a δ t s : ℝ} (ha : 1 / 2 ≤ a) (hδ : 0 < δ)
    (ht : 0 ≤ t) (h1 : δ + t ≤ 1) (hs : radialKernel a δ t ≤ s) :
    4 * t * radialKernel' a δ t ^ 2 ≤ 16 * a ^ 2 * s ^ (2 + 1 / a) := by
  have hw : 0 < δ + t := by linarith
  have ha0 : 0 < a := by linarith
  have hle : (δ + t) ^ (-a) ≤ s :=
    (le_add_of_nonneg_right (Real.rpow_nonneg hw.le _)).trans hs
  have h' : |radialKernel' a δ t| ≤ 2 * a * (δ + t) ^ (-a - 1) := by
    have hmono : (δ + t) ^ (-(a - 1 / 4) - 1) ≤ (δ + t) ^ (-a - 1) :=
      Real.rpow_le_rpow_of_exponent_ge hw h1 (by linarith)
    have h₁ : 0 ≤ (δ + t) ^ (-a - 1) := Real.rpow_nonneg hw.le _
    have h₂ : 0 ≤ (δ + t) ^ (-(a - 1 / 4) - 1) := Real.rpow_nonneg hw.le _
    have h₃ : (a - 1 / 4) * (δ + t) ^ (-(a - 1 / 4) - 1) ≤ a * (δ + t) ^ (-a - 1) :=
      mul_le_mul (by linarith) hmono h₂ ha0.le
    have h₄ : 0 ≤ (a - 1 / 4) * (δ + t) ^ (-(a - 1 / 4) - 1) := mul_nonneg (by linarith) h₂
    rw [radialKernel', abs_le]
    constructor <;> nlinarith [mul_nonneg ha0.le h₁]
  have hpow : (δ + t) * ((δ + t) ^ (-a - 1)) ^ 2 = ((δ + t) ^ (-a)) ^ (2 + 1 / a) := by
    rw [← Real.rpow_mul hw.le, ← Real.rpow_natCast, ← Real.rpow_mul hw.le,
      ← Real.rpow_one_add' hw.le (by push_cast; linarith)]
    congr 1
    field_simp
    push_cast
    ring
  calc 4 * t * radialKernel' a δ t ^ 2
      ≤ 4 * (δ + t) * (2 * a * (δ + t) ^ (-a - 1)) ^ 2 := by
        rw [← sq_abs]
        gcongr
        linarith
    _ = 16 * a ^ 2 * ((δ + t) * ((δ + t) ^ (-a - 1)) ^ 2) := by ring
    _ ≤ _ := by rw [hpow]; gcongr

/-- The kernel cut off by composing with the primitive of the smooth transition function, which is
convex, vanishes on `(-∞, 0]` and has slope one on `[1, ∞)`. -/
private def radialProfile (a δ s t : ℝ) : ℝ := smoothTransitionIntegral (radialKernel a δ t - s)

private theorem deriv_radialProfile {a δ s t : ℝ} (ht : 0 < δ + t) :
    deriv (radialProfile a δ s) t =
        Real.smoothTransition (radialKernel a δ t - s) * radialKernel' a δ t ∧
      deriv (deriv (radialProfile a δ s)) t =
        deriv Real.smoothTransition (radialKernel a δ t - s) * radialKernel' a δ t ^ 2 +
          Real.smoothTransition (radialKernel a δ t - s) * radialKernel'' a δ t := by
  have h₁ {t : ℝ} (ht : 0 < δ + t) : HasDerivAt (radialProfile a δ s)
      (Real.smoothTransition (radialKernel a δ t - s) * radialKernel' a δ t) t :=
    (hasDerivAt_smoothTransitionIntegral _).comp t ((hasDerivAt_radialKernel ht).1.sub_const s)
  refine ⟨(h₁ ht).deriv, ?_⟩
  have h : deriv (radialProfile a δ s) =ᶠ[𝓝 t]
      fun t ↦ Real.smoothTransition (radialKernel a δ t - s) * radialKernel' a δ t := by
    filter_upwards [lt_mem_nhds (show -δ < t by linarith)] with t' ht'
    exact (h₁ (by linarith)).deriv
  have hS' : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (radialKernel a δ t - s))
      (radialKernel a δ t - s) :=
    (Real.smoothTransition.contDiff.differentiable one_ne_zero).differentiableAt.hasDerivAt
  rw [h.deriv_eq]
  refine ((hS'.comp t ((hasDerivAt_radialKernel ht).1.sub_const s)).mul
    (hasDerivAt_radialKernel ht).2).deriv.trans ?_
  simp only [Function.comp_apply]
  ring

/-- The radial operator applied to the profile, in terms of the kernel. -/
private theorem radialProfile_operator_eq {a δ s t L : ℝ} (hw : 0 < δ + t) :
    deriv (radialProfile a δ s) t * L + 4 * t * deriv (deriv (radialProfile a δ s)) t =
      Real.smoothTransition (radialKernel a δ t - s) *
          (radialKernel' a δ t * L + 4 * t * radialKernel'' a δ t) +
        deriv Real.smoothTransition (radialKernel a δ t - s) *
          (4 * t * radialKernel' a δ t ^ 2) := by
  rw [(deriv_radialProfile hw).1, (deriv_radialProfile hw).2]
  ring

private theorem contDiffAt_radialProfile {a δ s t : ℝ} (hw : 0 < δ + t) :
    ContDiffAt ℝ ∞ (radialProfile a δ s) t := by
  have hp (p : ℝ) : ContDiffAt ℝ ∞ (fun t ↦ (δ + t) ^ p) t :=
    (contDiffAt_const.add contDiffAt_id).rpow_const_of_ne hw.ne'
  exact contDiff_smoothTransitionIntegral.contDiffAt.comp t
    (((hp _).add (hp _)).sub contDiffAt_const)

/-- The profile is at most twice the unregularized fundamental solution. -/
private theorem radialProfile_le {a δ s t : ℝ} (ha : 1 / 2 ≤ a) (hδ : 0 < δ) (hs : 0 ≤ s)
    (ht : 0 < t) (h1 : δ + t ≤ 1) : radialProfile a δ s t ≤ 2 * t ^ (-a) := by
  have h₁ : (δ + t) ^ (-a) ≤ t ^ (-a) :=
    Real.rpow_le_rpow_of_nonpos ht (by linarith) (by linarith)
  have h₂ : (δ + t) ^ (-(a - 1 / 4)) ≤ (δ + t) ^ (-a) :=
    Real.rpow_le_rpow_of_exponent_ge (by linarith) h1 (by linarith)
  refine (smoothTransitionIntegral_le_max _).trans (max_le ?_ (by positivity))
  rw [radialKernel]
  linarith

/-- The radial operator is bounded above on the profile: the cutoff contributes only where the
kernel lies between `s` and `s + 1`. -/
private theorem radialProfile_operator_le {a K δ s t L L₁ : ℝ} (ha : 1 / 2 ≤ a) (hK : 0 ≤ K)
    (hδ : 0 < δ) (hs : 0 ≤ s) (ht : 0 ≤ t) (h1 : δ + t ≤ 1)
    (hKw : 4 * K * (δ + t) ^ (3 / 4 : ℝ) ≤ 1) (hL : 4 * (a + 1) - K * t ≤ L)
    (hL₁ : ∀ x, ‖deriv Real.smoothTransition x‖ ≤ L₁) :
    deriv (radialProfile a δ s) t * L + 4 * t * deriv (deriv (radialProfile a δ s)) t ≤
      L₁ * (16 * a ^ 2 * (s + 1) ^ (2 + 1 / a)) := by
  have hL₁0 : 0 ≤ L₁ := (norm_nonneg _).trans (hL₁ 0)
  rw [radialProfile_operator_eq (by linarith)]
  have h₁ : Real.smoothTransition (radialKernel a δ t - s) *
      (radialKernel' a δ t * L + 4 * t * radialKernel'' a δ t) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Real.smoothTransition.nonneg _)
      ((radialKernel_superharmonic ha hK hδ ht h1 hKw hL).trans (neg_nonpos.2 (by positivity)))
  have h₂ : deriv Real.smoothTransition (radialKernel a δ t - s) *
      (4 * t * radialKernel' a δ t ^ 2) ≤ L₁ * (16 * a ^ 2 * (s + 1) ^ (2 + 1 / a)) := by
    rcases le_or_gt (radialKernel a δ t) (s + 1) with h | h
    · exact mul_le_mul ((le_abs_self _).trans (hL₁ _))
        (four_mul_radialKernel'_sq_le ha hδ ht h1 h) (by positivity) hL₁0
    · rw [Real.smoothTransition.deriv_of_one_le (by linarith), zero_mul]
      positivity
  linarith

/-- Near the centre the kernel exceeds `s + 1`, so the cutoff is inactive and the radial operator is
at most a negative multiple of `ε ^ (-n)`, for `n = 2 a + 2`. -/
private theorem radialProfile_operator_le_neg {a K ε s t L : ℝ} (ha : 1 / 2 ≤ a) (hK : 0 ≤ K)
    (hε : 0 < ε) (hs : 0 ≤ s) (ht : 0 ≤ t) (h1 : ε ^ 2 + t ≤ 1)
    (hKw : 4 * K * (ε ^ 2 + t) ^ (3 / 4 : ℝ) ≤ 1) (hL : 4 * (a + 1) - K * t ≤ L)
    (hεs : ε ^ 2 ≤ (s + 1) ^ (-(1 / a)) / 2) (htε : t ≤ ε ^ 2) :
    deriv (radialProfile a (ε ^ 2) s) t * L + 4 * t * deriv (deriv (radialProfile a (ε ^ 2) s)) t ≤
      -(4 * a * (a + 1) * 2 ^ (-a - 2) * ε ^ (-(2 * a + 2))) := by
  have ha0 : 0 < a := by linarith
  have hδ : 0 < ε ^ 2 := by positivity
  have hw : 0 < ε ^ 2 + t := by positivity
  have hbig : s + 1 ≤ radialKernel a (ε ^ 2) t := by
    calc s + 1 = ((s + 1) ^ (-(1 / a))) ^ (-a) := by
          rw [← Real.rpow_mul (by positivity)]
          field_simp
          rw [Real.rpow_one]
      _ ≤ (ε ^ 2 + t) ^ (-a) := Real.rpow_le_rpow_of_nonpos hw (by linarith) (by linarith)
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  rw [radialProfile_operator_eq hw, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.deriv_of_one_le (by linarith), one_mul, zero_mul, add_zero]
  refine (radialKernel_superharmonic ha hK hδ ht h1 hKw hL).trans (neg_le_neg ?_)
  have hpow : 2 ^ (-a - 2) * ε ^ (-(2 * a + 2)) ≤ ε ^ 2 * (ε ^ 2 + t) ^ (-a - 2) := by
    calc 2 ^ (-a - 2) * ε ^ (-(2 * a + 2)) = ε ^ 2 * (2 * ε ^ 2) ^ (-a - 2) := by
          rw [Real.mul_rpow two_pos.le hδ.le, ← Real.rpow_natCast ε 2, ← Real.rpow_mul hε.le,
            mul_left_comm, ← Real.rpow_add hε]
          congr 2
          push_cast
          ring
      _ ≤ _ := by
          gcongr ?_ * ?_
          exact Real.rpow_le_rpow_of_nonpos hw (by linarith) (by linarith)
  calc _ = 4 * a * (a + 1) * (2 ^ (-a - 2) * ε ^ (-(2 * a + 2))) := by ring
    _ ≤ _ := by gcongr

/-- **The radial profile.** For a dimension `n = 2 a + 2 ≥ 3`, a constant `K` and a small radius
`R`, there are functions `G`, one for each small `ε`, vanishing on `[R², ∞)`, with
`0 ≤ G(t) ≤ 2 t^(-a)`, and such that `G'(t) L + 4 t G''(t) ≤ B` for `t ≤ R²` and
`L ≥ 2 n - K t`, with the bound `-c ε^(-n)` when `t ≤ ε²`. -/
private theorem exists_radialProfile {a K R : ℝ} (ha : 1 / 2 ≤ a) (hK : 0 ≤ K) (hR : 0 < R)
    (hR1 : 2 * R ^ 2 ≤ 1) (hKR : 4 * K * (2 * R ^ 2) ^ (3 / 4 : ℝ) ≤ 1) :
    ∃ B > 0, ∃ c > 0, ∃ ε₀ > 0, ε₀ ≤ R ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∃ G : ℝ → ℝ,
      (∀ t, 0 ≤ t → ContDiffAt ℝ ∞ G t) ∧ (∀ t, 0 ≤ G t) ∧
      (∀ t, 0 < t → G t ≤ 2 * t ^ (-a)) ∧ (∀ t, R ^ 2 ≤ t → G t = 0) ∧
      (∀ t, 0 ≤ t → t ≤ R ^ 2 → ∀ L, 4 * (a + 1) - K * t ≤ L →
        deriv G t * L + 4 * t * deriv (deriv G) t ≤ B) ∧
      ∀ t, 0 ≤ t → t ≤ ε ^ 2 → ∀ L, 4 * (a + 1) - K * t ≤ L →
        deriv G t * L + 4 * t * deriv (deriv G) t ≤ -(c * ε ^ (-(2 * a + 2))) := by
  have ha0 : 0 < a := by linarith
  obtain ⟨L₁, hL₁⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  have hL₁0 : 0 ≤ L₁ := (norm_nonneg _).trans (hL₁ 0)
  set s := radialKernel a 0 (R ^ 2) with hs_def
  have hs : 0 < s := by rw [hs_def, radialKernel]; positivity
  set θ := (s + 1) ^ (-(1 / a)) / 2
  have hθ : 0 < θ := by positivity
  refine ⟨L₁ * (16 * a ^ 2 * (s + 1) ^ (2 + 1 / a)) + 1, by positivity,
    4 * a * (a + 1) * 2 ^ (-a - 2), by positivity, min R √θ, by positivity, min_le_left _ _,
    fun ε hε hεR ↦ ?_⟩
  have hδ : 0 < ε ^ 2 := by positivity
  have hδR : ε ^ 2 ≤ R ^ 2 := by gcongr; exact hεR.trans (min_le_left _ _)
  have hδθ : ε ^ 2 ≤ θ := by
    have := pow_le_pow_left₀ hε.le (hεR.trans (min_le_right _ _)) 2
    rwa [Real.sq_sqrt hθ.le] at this
  -- The two hypotheses on `δ + t`, for `t ≤ R²`.
  have hw1 {t : ℝ} (htR : t ≤ R ^ 2) : ε ^ 2 + t ≤ 1 := by linarith
  have hwK {t : ℝ} (ht : 0 ≤ t) (htR : t ≤ R ^ 2) :
      4 * K * (ε ^ 2 + t) ^ (3 / 4 : ℝ) ≤ 1 := by
    refine le_trans ?_ hKR
    gcongr
    linarith
  have hzero (t : ℝ) (ht : R ^ 2 ≤ t) : radialKernel a (ε ^ 2) t ≤ s := by
    have hR2 : 0 < R ^ 2 := by positivity
    rw [hs_def, radialKernel, radialKernel, zero_add]
    gcongr ?_ + ?_ <;> exact Real.rpow_le_rpow_of_nonpos hR2 (by linarith) (by linarith)
  refine ⟨radialProfile a (ε ^ 2) s, fun t ht ↦ contDiffAt_radialProfile (by positivity),
    fun t ↦ smoothTransitionIntegral_nonneg _, fun t ht ↦ ?_,
    fun t ht ↦ smoothTransitionIntegral_of_nonpos (by linarith [hzero t ht]),
    fun t ht htR L hL ↦ ?_, fun t ht htε L hL ↦ ?_⟩
  · rcases le_or_gt (R ^ 2) t with h | h
    · rw [radialProfile, smoothTransitionIntegral_of_nonpos (by linarith [hzero t h])]
      positivity
    exact radialProfile_le ha hδ hs.le ht (hw1 h.le)
  · linarith [radialProfile_operator_le ha hK hδ hs.le ht (hw1 htR) (hwK ht htR) hL hL₁]
  · exact radialProfile_operator_le_neg ha hK hε hs.le ht (hw1 (htε.trans hδR))
      (hwK ht (htε.trans hδR)) hL hδθ htε

/-! ### The test function -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- **The test function.** On a closed Riemannian manifold of dimension `n ≥ 3` there are, for every
centre `p` and every small `ε`, smooth functions `ψ` with `0 ≤ ψ ≤ 2 d(p, ·)^(2 - n)` whose
Laplacian is at most `B` everywhere and at most `-c ε^(-n)` on the ball of radius `ε` about `p`. -/
private theorem exists_testFunction (hn : 3 ≤ finrank ℝ E) :
    ∃ B > 0, ∃ c > 0, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ p : M, ∃ ψ : M → ℝ,
      ContMDiff I 𝓘(ℝ) ∞ ψ ∧ (∀ y, 0 ≤ ψ y) ∧
      (∀ y, y ≠ p → ψ y ≤ 2 * dist p y ^ (2 - (finrank ℝ E : ℝ))) ∧
      (∀ y, laplaceBeltrami I ψ y ≤ B) ∧
      ∀ y, dist p y ≤ ε → laplaceBeltrami I ψ y ≤ -(c * ε ^ (-(finrank ℝ E : ℝ))) := by
  have hn' : (3 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hn
  obtain ⟨r, hr, K, hK, hball⟩ :=
    (isCompact_univ (X := M)).exists_pos_isNormalDomain_ball_sub_mul_le_laplaceBeltrami_dist_sq
      (I := I)
  -- Choose the radius `R` of the support.
  obtain ⟨R, ⟨⟨hR1, hKR⟩, hRr⟩, hR⟩ : ∃ R : ℝ, ((2 * R ^ 2 ≤ 1 ∧
      4 * K * (2 * R ^ 2) ^ (3 / 4 : ℝ) ≤ 1) ∧ R < r) ∧ 0 < R := by
    have h₁ : Tendsto (fun R : ℝ ↦ 2 * R ^ 2) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) 0 0 (by simp)
    have h₂ : Tendsto (fun R : ℝ ↦ 4 * K * (2 * R ^ 2) ^ (3 / 4 : ℝ)) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (continuous_const.mul
        ((by fun_prop : Continuous fun R : ℝ ↦ 2 * R ^ 2).rpow_const fun _ ↦ .inr (by norm_num)))
          0 0 (by simp)
    exact ((((h₁.eventually (ge_mem_nhds one_pos)).and (h₂.eventually (ge_mem_nhds one_pos))).and
      (gt_mem_nhds hr)).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
        |>.exists (f := 𝓝[>] 0)
  obtain ⟨B, hB, c, hc, ε₀, hε₀, hε₀R, hprofile⟩ :=
    exists_radialProfile (a := (finrank ℝ E : ℝ) / 2 - 1) (by linarith) hK hR hR1 hKR
  refine ⟨B, hB, c, hc, ε₀, hε₀, fun ε hε hεε₀ p ↦ ?_⟩
  obtain ⟨G, hGs, hG0, hGle, hGR, hGB, hGc⟩ := hprofile ε hε hεε₀
  obtain ⟨hnorm, hΔd⟩ := hball p (mem_univ p)
  have hΔ (y : M) (hy : dist p y ≤ R) := hnorm.laplaceBeltrami_comp_dist_sq (G := G) subset_rfl
    (mem_ball'.2 (hy.trans_lt hRr)) ((hGs _ (sq_nonneg _)).of_le (by simp))
  have hL (y : M) (hy : dist p y ≤ R) :
      4 * ((finrank ℝ E : ℝ) / 2 - 1 + 1) - K * dist p y ^ 2 ≤
        laplaceBeltrami I (fun y ↦ dist p y ^ 2) y :=
    (hΔd y (mem_ball'.2 (hy.trans_lt hRr))).trans' (by linarith)
  refine ⟨fun y ↦ G (dist p y ^ 2), hnorm.contMDiff_comp_dist_sq subset_rfl hR.le hRr hGs hGR,
    fun y ↦ hG0 _, fun y hy ↦ ?_, fun y ↦ ?_, fun y hy ↦ ?_⟩
  · have hd : 0 < dist p y := dist_pos.2 hy.symm
    refine (hGle _ (by positivity)).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd.le]
    congr 2
    push_cast
    ring
  · rcases le_or_gt (dist p y) R with hy | hy
    · rw [hΔ y hy]
      exact hGB _ (sq_nonneg _) (by gcongr) _ (hL y hy)
    · have hev : (fun y ↦ G (dist p y ^ 2)) =ᶠ[𝓝 y] fun _ ↦ 0 := by
        filter_upwards [(isOpen_lt continuous_const (continuous_const.dist continuous_id)).mem_nhds
          hy] with z (hz : R < dist p z)
        exact hGR _ (by gcongr)
      rw [← laplaceBeltrami_congr_of_eventuallyEq I contMDiffAt_const hev.symm,
        laplaceBeltrami_const]
      exact hB.le
  · have hyR : dist p y ≤ R := hy.trans (hεε₀.trans hε₀R)
    rw [hΔ y hyR]
    refine (hGc _ (sq_nonneg _) (by gcongr) _ (hL y hyR)).trans_eq ?_
    congr 4
    ring

/-! ### The potential estimate -/

variable [MeasurableSpace M] [BorelSpace M]

/-- Smoothness supplies the Riemannian bundle continuity used to define the volume. -/
local instance : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)

omit [IsRiemannianManifold I M] in
/-- Integrating the Laplacian of the test function against a nonnegative function `u` bounds the
integral of `u` over a small ball. -/
private theorem mul_setIntegral_closedBall_le {ψ u : M → ℝ} {B m ε : ℝ} {p : M}
    (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hu : ContMDiff I 𝓘(ℝ) 2 u) (hu0 : ∀ y, 0 ≤ u y)
    (hB : 0 ≤ B) (hψB : ∀ y, laplaceBeltrami I ψ y ≤ B)
    (hψm : ∀ y, dist p y ≤ ε → laplaceBeltrami I ψ y ≤ -m) :
    m * ∫ y in closedBall p ε, u y ∂riemannianVolume I M ≤
      ∫ y, ψ y * -laplaceBeltrami I u y ∂riemannianVolume I M +
        B * ∫ y, u y ∂riemannianVolume I M := by
  have hint {f : M → ℝ} (hf : Continuous f) : Integrable f (riemannianVolume I M) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hψ2 : ContMDiff I 𝓘(ℝ) 2 ψ := hψ.of_le (by simp)
  have hgreen := integral_mul_laplaceBeltrami_right_eq_left hψ2
    (HasCompactSupport.of_compactSpace ψ) hu
  have hle : ∫ y, laplaceBeltrami I ψ y * u y ∂riemannianVolume I M ≤
      ∫ y, (B * u y - (closedBall p ε).indicator (fun y ↦ m * u y) y) ∂riemannianVolume I M := by
    refine integral_mono (hint ((continuous_laplaceBeltrami hψ2).mul hu.continuous))
      (((hint hu.continuous).const_mul B).sub
        (((hint hu.continuous).const_mul m).indicator measurableSet_closedBall)) fun y ↦ ?_
    by_cases hy : y ∈ closedBall p ε
    · simp only [indicator_of_mem hy]
      nlinarith [mul_le_mul_of_nonneg_right (hψm y (mem_closedBall'.1 hy)) (hu0 y),
        mul_nonneg hB (hu0 y)]
    · simp only [indicator_of_notMem hy, sub_zero]
      exact mul_le_mul_of_nonneg_right (hψB y) (hu0 y)
  rw [integral_sub ((hint hu.continuous).const_mul B)
    (((hint hu.continuous).const_mul m).indicator measurableSet_closedBall),
    integral_indicator measurableSet_closedBall, integral_const_mul, integral_const_mul] at hle
  simp only [mul_neg, integral_neg, hgreen]
  linarith

/-- The balls of a closed Riemannian manifold of dimension `n ≥ 3` have volume at most a constant
times the `n`-th power of the radius. -/
private theorem exists_forall_riemannianVolume_closedBall_le (hn : 3 ≤ finrank ℝ E) :
    ∃ C : ℝ≥0, ∀ (x : M) (r : ℝ), 0 < r →
      riemannianVolume I M (closedBall x r) ≤ C * ENNReal.ofReal (r ^ (finrank ℝ E : ℝ)) := by
  obtain ⟨B, hB, c, hc, ε₀, hε₀, htest⟩ := exists_testFunction (I := I) (M := M) hn
  set v := (riemannianVolume I M).real univ
  have : 0 ≤ v := measureReal_nonneg
  set n : ℝ := (finrank ℝ E : ℝ)
  refine ⟨(max (B * v / c) (v / ε₀ ^ n)).toNNReal, fun x r hr ↦ ?_⟩
  have hrn : 0 < r ^ n := Real.rpow_pos_of_pos hr n
  rw [← ofReal_measureReal (by finiteness), ← ENNReal.ofReal_coe_nnreal,
    Real.coe_toNNReal _ (le_max_of_le_left (by positivity)), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases le_or_gt r ε₀ with hr₀ | hr₀
  · obtain ⟨ψ, hψ, -, -, hψB, hψc⟩ := htest r hr hr₀ x
    have h := mul_setIntegral_closedBall_le (u := fun _ ↦ 1) hψ contMDiff_const
      (fun _ ↦ zero_le_one) hB.le hψB hψc
    simp only [laplaceBeltrami_const, neg_zero, mul_zero, integral_zero, zero_add,
      integral_const, measureReal_restrict_apply_univ, smul_eq_mul, mul_one] at h
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) hrn.le)
    rw [Real.rpow_neg hr.le, ← div_eq_mul_inv, div_mul_eq_mul_div, div_le_iff₀ hrn] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith
  · refine (measureReal_mono (subset_univ _)).trans (le_trans ?_
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hrn.le))
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    gcongr

/-- The balls of a closed Riemannian manifold with small radius `r` have volume at least a constant
times `r ^ n`. -/
private theorem exists_pos_mul_rpow_le_riemannianVolume_closedBall :
    ∃ κ > 0, ∃ R > 0, ∀ (x : M) (r : ℝ), 0 < r → r ≤ R →
      κ * r ^ (finrank ℝ E : ℝ) ≤ (riemannianVolume I M).real (closedBall x r) := by
  obtain ⟨R, hR, U, -, hU, hbound⟩ :=
    (isCompact_univ (X := M)).exists_pos_exists_isOpen_superset_riemannianVolume_eball_lower_bound
      (I := I) (c := 1 / 2) (by norm_num)
  set V := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (finrank ℝ E))) 1)
  have hV : V ≠ ⊤ := measure_ball_lt_top.ne
  have hV0 : 0 < V := measure_ball_pos _ _ one_pos
  refine ⟨(((1 / 2 : ℝ≥0) : ℝ≥0∞) * V).toReal, ENNReal.toReal_pos (mul_ne_zero (by simp) hV0.ne')
    (ENNReal.mul_ne_top ENNReal.coe_ne_top hV), R, hR, fun x r hr hrR ↦ ?_⟩
  have h := (hbound x (hU (mem_univ x)) r hr hrR).trans
    (measure_mono (eball_ofReal.trans_subset ball_subset_closedBall))
  have h' := ENNReal.toReal_mono (measure_ne_top _ _) h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le,
    ← Real.rpow_natCast] at h'

omit [I.Boundaryless] [IsRiemannianManifold I M] in
/-- The integral over a small ball of a kernel with the singularity `d ^ (2 - n)` at the centre, for
a measure with volume growth of order `n`. -/
private theorem setIntegral_ball_le_of_le_dist_rpow {A : ℝ≥0} {n ρ : ℝ} (hn : 0 < n) (hρ : 0 < ρ)
    {p : M} (hA : ∀ r : ℝ, 0 < r → riemannianVolume I M (closedBall p r) ≤
      A * ENNReal.ofReal (r ^ n)) {ψ : M → ℝ} (hψ : Continuous ψ) (hψ0 : ∀ y, 0 ≤ ψ y)
    (hψle : ∀ y, y ≠ p → ψ y ≤ 2 * dist p y ^ (2 - n)) :
    ∫ y in ball p ρ, ψ y ∂riemannianVolume I M ≤
      2 * (A * (max 1 (2 ^ (n - 2) / (1 - 2 ^ (-2 : ℝ))) * ρ ^ 2)) := by
  set k : ℝ := max 1 (2 ^ (n - 2) / (1 - 2 ^ (-2 : ℝ)))
  have : 0 < k := one_pos.trans_le (le_max_left _ _)
  have hp : riemannianVolume I M {p} = 0 := measure_singleton_eq_zero_of_measure_closedBall_le
    ENNReal.coe_ne_top hn one_pos fun r hr _ ↦ hA r hr
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall hψ0) hψ.aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  calc ∫⁻ y in ball p ρ, ENNReal.ofReal (ψ y) ∂riemannianVolume I M
      ≤ ∫⁻ y in ball p ρ, 2 * ENNReal.ofReal (dist y p ^ (2 - n)) ∂riemannianVolume I M := by
        refine lintegral_mono_ae (ae_restrict_of_ae ?_)
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 hp] with y hy
        rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul two_pos.le, dist_comm]
        exact ENNReal.ofReal_le_ofReal (hψle y hy)
    _ ≤ 2 * (A * ENNReal.ofReal (k * ρ ^ (2 : ℝ))) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
        gcongr
        exact setLIntegral_ball_ofReal_dist_rpow_sub_le (fun r hr _ ↦ hA r hr) two_pos
    _ = _ := by
        rw [ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_mul A.coe_nonneg,
          ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal, Real.rpow_two]

/-- The bound for `∫ ψ g`, with the kernel `ψ` split at distance `ρ` from its pole. -/
private theorem exists_forall_integral_mul_le (hn : 3 ≤ finrank ℝ E) :
    ∃ C > 0, ∀ ρ : ℝ, 0 < ρ → ∀ (p : M) (ψ g : M → ℝ) (m : ℝ), Continuous ψ → (∀ y, 0 ≤ ψ y) →
      (∀ y, y ≠ p → ψ y ≤ 2 * dist p y ^ (2 - (finrank ℝ E : ℝ))) →
      Integrable g (riemannianVolume I M) → (∀ y, 0 ≤ g y) → (∀ y, g y ≤ m) →
      ∫ y, ψ y * g y ∂riemannianVolume I M ≤
        C * (m * ρ ^ 2 + ρ ^ (2 - (finrank ℝ E : ℝ)) * ∫ y, g y ∂riemannianVolume I M) := by
  have hn' : (3 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hn
  obtain ⟨A, hA⟩ := exists_forall_riemannianVolume_closedBall_le (I := I) (M := M) hn
  set n : ℝ := (finrank ℝ E : ℝ)
  set k : ℝ := max 1 (2 ^ (n - 2) / (1 - 2 ^ (-2 : ℝ)))
  have : 0 < k := one_pos.trans_le (le_max_left _ _)
  refine ⟨2 * (A * k) + 2, by positivity, fun ρ hρ p ψ g m hψ hψ0 hψle hg hg0 hgm ↦ ?_⟩
  have hm : 0 ≤ m := (hg0 p).trans (hgm p)
  have hI : 0 ≤ ∫ y, g y ∂riemannianVolume I M := integral_nonneg hg0
  have hψi : Integrable ψ (riemannianVolume I M) :=
    hψ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace ψ)
  have hψg : Integrable (fun y ↦ ψ y * g y) (riemannianVolume I M) :=
    integrableOn_univ.1 (hg.integrableOn.continuousOn_mul hψ.continuousOn isCompact_univ)
  -- Near the pole, the volume growth bounds the integral of the kernel.
  have hnear := setIntegral_ball_le_of_le_dist_rpow (by linarith) hρ (hA p) hψ hψ0 hψle
  have h₁ : ∫ y in ball p ρ, ψ y * g y ∂riemannianVolume I M ≤ 2 * (A * k) * (m * ρ ^ 2) := by
    calc _ ≤ ∫ y in ball p ρ, ψ y * m ∂riemannianVolume I M :=
          setIntegral_mono hψg.integrableOn (hψi.mul_const m).integrableOn fun y ↦
            mul_le_mul_of_nonneg_left (hgm y) (hψ0 y)
      _ ≤ 2 * (A * (k * ρ ^ 2)) * m := by
          rw [integral_mul_const]
          gcongr
      _ = _ := by ring
  -- Away from the pole, the kernel is at most `2 ρ ^ (2 - n)`.
  have h₂ : ∫ y in (ball p ρ)ᶜ, ψ y * g y ∂riemannianVolume I M ≤
      2 * (ρ ^ (2 - n) * ∫ y, g y ∂riemannianVolume I M) := by
    calc _ ≤ ∫ y in (ball p ρ)ᶜ, 2 * ρ ^ (2 - n) * g y ∂riemannianVolume I M := by
          refine setIntegral_mono_on hψg.integrableOn (hg.const_mul _).integrableOn
            measurableSet_ball.compl fun y hy ↦ mul_le_mul_of_nonneg_right ?_ (hg0 y)
          have hy' : ρ ≤ dist p y := by simpa [dist_comm] using hy
          refine (hψle y (dist_pos.1 (hρ.trans_le hy')).symm).trans ?_
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hρ hy' (by linarith)) two_pos.le
      _ ≤ ∫ y, 2 * ρ ^ (2 - n) * g y ∂riemannianVolume I M :=
          setIntegral_le_integral (hg.const_mul _)
            (.of_forall fun y ↦ mul_nonneg (by positivity) (hg0 y))
      _ = _ := by rw [integral_const_mul, mul_assoc]
  have h₃ : 0 ≤ m * ρ ^ 2 := by positivity
  have h₄ : 0 ≤ ρ ^ (2 - n) * ∫ y, g y ∂riemannianVolume I M := by positivity
  have h₅ : 0 ≤ 2 * (A * k) := by positivity
  rw [← integral_add_compl measurableSet_ball hψg]
  linarith [mul_nonneg h₅ h₄]

/-- **The potential estimate.** Let `M` be a closed Riemannian manifold of dimension `n ≥ 3`. There
is a constant `C` such that every nonnegative `C²` function `u` with `-Δ u ≤ g`, where the
integrable function `g` satisfies `0 ≤ g ≤ m`, is bounded by

`C (m ρ² + ρ^(2 - n) ∫ g + ∫ u)` for every `ρ > 0`.

The first two terms are the bounds for the Newtonian potential of `g` near and away from its pole.
The free parameter `ρ` serves to balance them. -/
theorem exists_forall_le_of_neg_laplaceBeltrami_le (hn : 3 ≤ finrank ℝ E) :
    ∃ C > 0, ∀ ρ : ℝ, 0 < ρ → ∀ (u g : M → ℝ) (m : ℝ), ContMDiff I 𝓘(ℝ) 2 u → (∀ x, 0 ≤ u x) →
      Integrable g (riemannianVolume I M) → (∀ x, 0 ≤ g x) → (∀ x, g x ≤ m) →
      (∀ x, -laplaceBeltrami I u x ≤ g x) → ∀ x,
        u x ≤ C * (m * ρ ^ 2 + ρ ^ (2 - (finrank ℝ E : ℝ)) * ∫ y, g y ∂riemannianVolume I M +
          ∫ y, u y ∂riemannianVolume I M) := by
  obtain ⟨B, hB, c, hc, ε₀, hε₀, htest⟩ := exists_testFunction (I := I) (M := M) hn
  obtain ⟨κ, hκ, R, hR, hvol⟩ :=
    exists_pos_mul_rpow_le_riemannianVolume_closedBall (I := I) (M := M)
  obtain ⟨A, hA, hsplit⟩ := exists_forall_integral_mul_le (I := I) (M := M) hn
  set n : ℝ := (finrank ℝ E : ℝ)
  refine ⟨(A + B) / (c * κ), by positivity, fun ρ hρ u g m hu hu0 hg hg0 hgm hle x ↦ ?_⟩
  have hint {f : M → ℝ} (hf : Continuous f) : Integrable f (riemannianVolume I M) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hm : 0 ≤ m := (hg0 x).trans (hgm x)
  set P := m * ρ ^ 2 + ρ ^ (2 - n) * ∫ y, g y ∂riemannianVolume I M
  set N := ∫ y, u y ∂riemannianVolume I M
  have hI : 0 ≤ ∫ y, g y ∂riemannianVolume I M := integral_nonneg hg0
  have hP : 0 ≤ P := by positivity
  have hN : 0 ≤ N := integral_nonneg hu0
  refine le_of_forall_sub_le fun η hη ↦ ?_
  rcases le_or_gt (u x - η) 0 with hneg | hpos
  · exact hneg.trans (by positivity)
  -- On a small ball about `x` the function `u` exceeds `u x - η`.
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hu.continuous.continuousAt.eventually (lt_mem_nhds (sub_lt_self (u x) hη)))
  set ε := min (min ε₀ R) (δ / 2)
  have hε : 0 < ε := by positivity
  obtain ⟨ψ, hψ, hψ0, hψle, hψB, hψc⟩ :=
    htest ε hε ((min_le_left _ _).trans (min_le_left _ _)) x
  have hmain := mul_setIntegral_closedBall_le hψ hu hu0 hB.le hψB hψc
  have hψΔ : ∫ y, ψ y * -laplaceBeltrami I u y ∂riemannianVolume I M ≤ A * P := by
    exact (integral_mono (hint (hψ.continuous.mul (continuous_laplaceBeltrami hu).neg))
      (integrableOn_univ.1 (hg.integrableOn.continuousOn_mul hψ.continuous.continuousOn
        isCompact_univ)) fun y ↦ mul_le_mul_of_nonneg_left (hle y) (hψ0 y)).trans
          (hsplit ρ hρ x ψ g m hψ.continuous hψ0 hψle hg hg0 hgm)
  have hlow : (u x - η) * (κ * ε ^ n) ≤ ∫ y in closedBall x ε, u y ∂riemannianVolume I M := by
    calc _ ≤ (u x - η) * (riemannianVolume I M).real (closedBall x ε) := by
          gcongr
          exact hvol x ε hε ((min_le_left _ _).trans (min_le_right _ _))
      _ = ∫ _ in closedBall x ε, (u x - η) ∂riemannianVolume I M := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ _ := setIntegral_mono_on (integrable_const _).integrableOn
          (hint hu.continuous).integrableOn measurableSet_closedBall fun y hy ↦
            (hball y (closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hδ))
              hy)).le
  have hkey : (u x - η) * (c * κ) ≤ A * P + B * N := by
    calc (u x - η) * (c * κ) = c * ε ^ (-n) * ((u x - η) * (κ * ε ^ n)) := by
          rw [Real.rpow_neg hε.le]
          field_simp
      _ ≤ c * ε ^ (-n) * ∫ y in closedBall x ε, u y ∂riemannianVolume I M := by gcongr
      _ ≤ _ := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg hA.le hN, mul_nonneg hB.le hP]

end TauCeti.Manifold
