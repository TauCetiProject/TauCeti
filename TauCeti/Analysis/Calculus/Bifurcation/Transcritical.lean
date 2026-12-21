/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Normed.Module.QuadraticMap
import TauCeti.Dynamics.FixedPoints.Persistence

/-!
# Transcritical bifurcation at a zero with vanishing derivative

Let `f s : E → E` be a one-parameter family of maps of a finite-dimensional real normed space with
a *trivial zero* `x₀`, `f s x₀ = 0` for every `s` near `t`, at which the derivative of `f t`
vanishes entirely: `D(f t)_{x₀} = 0`. Suppose that the derivative `A (s, x) = D(f s)_x` is
differentiable at `(t, x₀)`, with derivative `(σ, h) ↦ σ M + Q h`, so that `M = ∂ₛ D(f s)_{x₀}` and
`Q = D²(f t)_{x₀}`. Near `(t, x₀)` the family is then, to second order,

`f s x ≈ (s - t) M (x - x₀) + Q (x - x₀) (x - x₀) / 2`,

and its zeros near `x₀` are found by rescaling `x = x₀ + (s - t) w`: the zeros of `f s` correspond
to the zeros of `w ↦ (s - t)⁻² f s (x₀ + (s - t) w)`, which tends, together with its derivative and
uniformly for `w` in compact sets, to the quadratic map

`G w = M w + Q w w / 2`

as `s` tends to `t`. Suppose that the quadratic part is *definite*, `Q w w ≠ 0` for `w ≠ 0`, and
that every zero of `G` is nondegenerate, `M + Q w` being injective at each of them (in particular
`M` itself is injective, at the zero `0`). Then
(`TauCeti.exists_mem_nhds_setOf_apply_eq_zero_transcritical`) there is a neighbourhood `U` of `x₀`
such that

* `x₀` is the only zero of `f t` in `U`;
* for `s ≠ t` near `t`, the zeros of `f s` in `U` are the points `x₀ + (s - t) e(w)`, for `w` in
  the finite set of zeros of `G`, with `e(w)` as close to `w` as wanted; `f s` is differentiable
  there, and the sign of `det D(f s)` is `sign ((s - t) ^ dim E) · sign det (M + Q w)`.

So each nonzero zero `w` of `G` gives a branch of zeros `x₀ + (s - t) e(w)` of the family that
passes through the trivial zero at `s = t` and leaves it on opposite sides, `≈ x₀ + (s - t) w`, for
`s < t` and `s > t`: the zeros exchange across `x₀`, as in the transcritical bifurcation of a
family of real functions with a trivial zero. In dimension two a definite quadratic map `E → E`
exists, for instance `z ↦ conj z²` on `ℂ`. This is the quadratic part met in the third iterate of
a map of the plane at a fixed point whose derivative is a rotation by a third of a turn: in a
complex coordinate in which that rotation is multiplication by `ω = exp (2πi / 3)`, the terms in
`z²` and `z conj z` of the map cancel from its third iterate and the term `c conj z²` becomes
`3 ω² c conj z²` (Meyer). The reading on fixed points of iterates, where an orbit of period `m`
passes through the fixed point, is `TauCeti.Dynamics.PeriodicPts.Transcritical.Bifurcation`.

**The proof.** The derivative condition and the vanishing of `A (t, x₀)` give
`‖D(f s)_x - (s - t) M - Q (x - x₀)‖ ≤ η (|s - t| + ‖x - x₀‖)` near `(t, x₀)`, for any `η > 0`;
since `Q` is symmetric (`second_derivative_symmetric_of_eventually`), this is the derivative of
`x ↦ f s x - (s - t) M (x - x₀) - Q (x - x₀) (x - x₀) / 2`, which vanishes at `x₀`, and the mean
value inequality gives the second-order expansion of `f s` above with an error
`η (|s - t| + ‖x - x₀‖) ‖x - x₀‖`. Definiteness gives `c > 0` with `c ‖w‖² ≤ ‖Q w w‖`
(`QuadraticMap.Anisotropic.exists_pos_mul_norm_sq_le`), so the quadratic term dominates and `f s`
has no zero `x ≠ x₀` with `‖x - x₀‖ > R |s - t|` for a suitable `R`. In the remaining region
`‖x - x₀‖ ≤ R |s - t|` the rescaled maps are `C¹`-close to `G` on the closed ball of radius `R`, and
the persistence of nondegenerate fixed points on a compact set
(`IsCompact.exists_pos_forall_exists_bijOn_fixedPoints_inter`), applied to `w ↦ w - G w`, matches
their zeros with those of `G`, keeping the signs of the Jacobians.

## Main results

* `TauCeti.exists_mem_nhds_setOf_apply_eq_zero_transcritical`: the zeros of the family near a
  trivial zero with vanishing derivative and definite quadratic part.

## References

* M. G. Crandall and P. H. Rabinowitz, *Bifurcation from simple eigenvalues*, J. Funct. Anal. 8
  (1971), 321–340, for the transcritical bifurcation from a trivial branch of zeros.
* K. R. Meyer, *Generic bifurcation of periodic points*, Trans. Amer. Math. Soc. 149 (1970),
  95–107, for the rescaling at a resonance of order three.
-/

public section

open Filter Function Metric Set Topology
open scoped Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {f : ℝ → E → E} {t : ℝ} {x₀ : E} {M : E →L[ℝ] E} {Q : E →L[ℝ] E →L[ℝ] E}

/-- The derivative of the quadratic map `w ↦ L w + Q w w / 2` is `L + Q w`, for a symmetric `Q`. -/
private theorem hasFDerivAt_add_smul_apply_self (hQs : ∀ v w, Q v w = Q w v) (L : E →L[ℝ] E)
    (w : E) : HasFDerivAt (fun w ↦ L w + (2⁻¹ : ℝ) • Q w w) (L + Q w) w := by
  have hQ := Q.hasFDerivAt_of_bilinear (hasFDerivAt_id w) (hasFDerivAt_id w)
  refine (L.hasFDerivAt.add (hQ.const_smul (2⁻¹ : ℝ))).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, ContinuousLinearMap.precompR_apply,
    ContinuousLinearMap.precompL_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.comp_id, ContinuousLinearMap.id_apply, add_right_inj, id_eq]
  rw [hQs v w]
  module

/-- The second partial derivative `Q` of `f t` at `x₀` is symmetric. -/
private theorem apply_comm_of_hasFDerivAt
    (hdiff : ∀ᶠ p in 𝓝 (t, x₀), DifferentiableAt ℝ (f p.1) p.2)
    (hA : HasFDerivAt (fun p : ℝ × E ↦ fderiv ℝ (f p.1) p.2)
      ((ContinuousLinearMap.fst ℝ ℝ E).smulRight M + Q.comp (ContinuousLinearMap.snd ℝ ℝ E))
      (t, x₀)) (v w : E) : Q v w = Q w v := by
  -- Restrict to the slice `s = t`, where the derivative of `x ↦ D(f t)_x` at `x₀` is `Q`.
  have hc : HasFDerivAt (fun x : E ↦ (t, x)) (ContinuousLinearMap.inr ℝ ℝ E) x₀ :=
    hasFDerivAt_prodMk_right t x₀
  have hQ : HasFDerivAt (fun x ↦ fderiv ℝ (f t) x) Q x₀ := by
    refine (hA.comp x₀ hc).congr_fderiv ?_
    ext v w
    simp
  have hf : ∀ᶠ y in 𝓝 x₀, HasFDerivAt (f t) (fderiv ℝ (f t) y) y :=
    (hc.continuousAt.eventually hdiff).mono fun y hy ↦ hy.hasFDerivAt
  exact second_derivative_symmetric_of_eventually hf hQ v w

/-- The derivative of the family is, to first order at `(t, x₀)`, `(s - t) M + Q (x - x₀)`. -/
private theorem eventually_norm_fderiv_sub_le
    (hA : HasFDerivAt (fun p : ℝ × E ↦ fderiv ℝ (f p.1) p.2)
      ((ContinuousLinearMap.fst ℝ ℝ E).smulRight M + Q.comp (ContinuousLinearMap.snd ℝ ℝ E))
      (t, x₀)) (hD : fderiv ℝ (f t) x₀ = 0) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ p : ℝ × E in 𝓝 (t, x₀), ‖fderiv ℝ (f p.1) p.2 - ((p.1 - t) • M + Q (p.2 - x₀))‖ ≤
      η * (|p.1 - t| + ‖p.2 - x₀‖) := by
  filter_upwards [hA.isLittleO.def hη] with p hp
  simp only [hD, sub_zero, add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_fst', Prod.fst_sub, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_snd', Prod.snd_sub] at hp
  refine hp.trans (mul_le_mul_of_nonneg_left ?_ hη.le)
  rw [Prod.norm_def, Real.norm_eq_abs]
  exact max_le_add_of_nonneg (abs_nonneg _) (norm_nonneg _)

/-- **The second-order expansion of the family.** Near `(t, x₀)`,
`‖f s x - (s - t) M (x - x₀) - Q (x - x₀) (x - x₀) / 2‖ ≤ η (|s - t| + ‖x - x₀‖) ‖x - x₀‖`. -/
private theorem eventually_norm_sub_le
    (hdiff : ∀ᶠ p in 𝓝 (t, x₀), DifferentiableAt ℝ (f p.1) p.2)
    (hA : HasFDerivAt (fun p : ℝ × E ↦ fderiv ℝ (f p.1) p.2)
      ((ContinuousLinearMap.fst ℝ ℝ E).smulRight M + Q.comp (ContinuousLinearMap.snd ℝ ℝ E))
      (t, x₀)) (h0 : ∀ᶠ s in 𝓝 t, f s x₀ = 0) (hD : fderiv ℝ (f t) x₀ = 0) {η : ℝ}
    (hη : 0 < η) :
    ∀ᶠ p : ℝ × E in 𝓝 (t, x₀),
      ‖f p.1 p.2 - ((p.1 - t) • M (p.2 - x₀) + (2⁻¹ : ℝ) • Q (p.2 - x₀) (p.2 - x₀))‖ ≤
        η * (|p.1 - t| + ‖p.2 - x₀‖) * ‖p.2 - x₀‖ := by
  have hQs := apply_comm_of_hasFDerivAt hdiff hA
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hdiff.and (eventually_norm_fderiv_sub_le hA hD hη)).and
      ((continuous_fst.tendsto (t, x₀)).eventually h0))
  refine Metric.eventually_nhds_iff_ball.2 ⟨r, hr, fun p hp ↦ ?_⟩
  obtain ⟨s, x⟩ := p
  -- On the ball of radius `‖x - x₀‖` about `x₀`, the slice `{s} × ·` stays in the good ball.
  set ρ := ‖x - x₀‖
  have hmem : ∀ y ∈ closedBall x₀ ρ, (s, y) ∈ ball (t, x₀) r := fun y hy ↦ by
    rw [mem_ball, Prod.dist_eq] at hp ⊢
    have hρ : ρ = dist x x₀ := (dist_eq_norm x x₀).symm
    exact max_lt (lt_of_le_of_lt (le_max_left _ _) hp)
      (lt_of_le_of_lt (mem_closedBall.1 hy) (hρ ▸ lt_of_le_of_lt (le_max_right _ _) hp))
  have hk : ∀ y ∈ closedBall x₀ ρ, HasFDerivWithinAt
      (fun y ↦ f s y - ((s - t) • M (y - x₀) + (2⁻¹ : ℝ) • Q (y - x₀) (y - x₀)))
      (fderiv ℝ (f s) y - ((s - t) • M + Q (y - x₀))) (closedBall x₀ ρ) y := fun y hy ↦ by
    have hm := (hasFDerivAt_add_smul_apply_self hQs ((s - t) • M) (y - x₀)).comp y
      ((hasFDerivAt_id y).sub_const x₀)
    rw [ContinuousLinearMap.comp_id] at hm
    exact ((hball _ (hmem y hy)).1.1.hasFDerivAt.sub hm).hasFDerivWithinAt
  have hbound : ∀ y ∈ closedBall x₀ ρ,
      ‖fderiv ℝ (f s) y - ((s - t) • M + Q (y - x₀))‖ ≤ η * (|s - t| + ρ) := fun y hy ↦
    ((hball _ (hmem y hy)).1.2).trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (by simpa [← dist_eq_norm] using hy) _) hη.le)
  have h := (convex_closedBall x₀ ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le hk hbound
    (mem_closedBall_self (norm_nonneg _)) (mem_closedBall.2 (by rw [dist_eq_norm]))
  have hx₀ : f s x₀ = 0 := (hball _ (hmem x₀ (mem_closedBall_self (norm_nonneg _)))).2
  simpa [hx₀] using h

/-- **No zeros outside the rescaled region.** There is `R > 0`, larger than the norm of every zero
of `w ↦ M w + Q w w / 2`, such that near `(t, x₀)` the family has no zero `x` with
`R |s - t| < ‖x - x₀‖`: there the quadratic term `Q (x - x₀) (x - x₀) / 2` dominates. -/
private theorem exists_pos_eventually_apply_ne_zero [FiniteDimensional ℝ E]
    (hdiff : ∀ᶠ p in 𝓝 (t, x₀), DifferentiableAt ℝ (f p.1) p.2)
    (hA : HasFDerivAt (fun p : ℝ × E ↦ fderiv ℝ (f p.1) p.2)
      ((ContinuousLinearMap.fst ℝ ℝ E).smulRight M + Q.comp (ContinuousLinearMap.snd ℝ ℝ E))
      (t, x₀)) (h0 : ∀ᶠ s in 𝓝 t, f s x₀ = 0) (hD : fderiv ℝ (f t) x₀ = 0)
    (hQ : ∀ w ≠ 0, Q w w ≠ 0) :
    ∃ R > 0, (∀ w, M w + (2⁻¹ : ℝ) • Q w w = 0 → ‖w‖ < R) ∧
      ∀ᶠ p : ℝ × E in 𝓝 (t, x₀), R * |p.1 - t| < ‖p.2 - x₀‖ → f p.1 p.2 ≠ 0 := by
  -- The definite quadratic map `w ↦ Q w w` is coercive: `c ‖w‖² ≤ ‖Q w w‖`.
  obtain ⟨c, hc, hcQ⟩ := QuadraticMap.Anisotropic.exists_pos_mul_norm_sq_le
    (Q := LinearMap.BilinMap.toQuadraticMap (ContinuousLinearMap.toLinearMap₁₂ Q))
    (fun w hw ↦ by_contra fun h ↦ hQ w h (by simpa using hw))
    (by
      convert (by fun_prop : Continuous fun w ↦ Q w w) using 1
      ext w
      simp [LinearMap.BilinMap.toQuadraticMap_apply])
  simp only [LinearMap.BilinMap.toQuadraticMap_apply,
    ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply] at hcQ
  have hM := norm_nonneg M
  refine ⟨4 * (‖M‖ + 1) / c, by positivity, fun w hw ↦ ?_, ?_⟩
  · -- A zero has `Q w w = -2 M w`, so `c ‖w‖² ≤ 2 ‖M‖ ‖w‖`.
    have hQw : Q w w = (-2 : ℝ) • M w := by linear_combination (norm := module) (2 : ℝ) • hw
    have h := (hcQ w).trans_eq (by rw [hQw, norm_smul])
    have h' := M.le_opNorm w
    rw [lt_div_iff₀ hc]
    norm_num at h
    nlinarith [norm_nonneg w]
  · set η := min 1 (c / 8)
    have hη : 0 < η := by positivity
    filter_upwards [eventually_norm_sub_le hdiff hA h0 hD hη] with p hp hR hfp
    set σ := p.1 - t
    set h := p.2 - x₀
    rw [hfp, zero_sub, norm_neg] at hp
    have hh : 0 < ‖h‖ := lt_of_le_of_lt (by positivity) hR
    -- `c ‖h‖² / 2 ≤ ‖Q h h / 2‖ ≤ ‖σ M h + Q h h / 2‖ + ‖σ M h‖`.
    have hlow : c / 2 * ‖h‖ ^ 2 ≤ η * (|σ| + ‖h‖) * ‖h‖ + |σ| * (‖M‖ * ‖h‖) := by
      have h1 := norm_sub_le (σ • M h + (2⁻¹ : ℝ) • Q h h) (σ • M h)
      rw [add_sub_cancel_left, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)] at h1
      nlinarith [hcQ h, M.le_opNorm h, abs_nonneg σ]
    have h4 : 4 * (‖M‖ + 1) * |σ| < c * ‖h‖ := by
      rwa [div_mul_eq_mul_div, div_lt_iff₀ hc, mul_comm ‖h‖] at hR
    have hη1 : η ≤ 1 := min_le_left _ _
    have hηc : η ≤ c / 8 := min_le_right _ _
    nlinarith [abs_nonneg σ, mul_le_mul_of_nonneg_right hη1 (abs_nonneg σ),
      mul_le_mul_of_nonneg_right hηc hh.le]

/-- A property holding near `(t, x₀)` holds at the points `(s, x₀ + (s - t) w)` for every `s` near
`t`, uniformly for `w` in a bounded ball. -/
private theorem eventually_forall_mem_closedBall {P : ℝ × E → Prop}
    (h : ∀ᶠ p in 𝓝 (t, x₀), P p) (R : ℝ) :
    ∀ᶠ s in 𝓝 t, ∀ w ∈ closedBall (0 : E) R, P (s, x₀ + (s - t) • w) := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 h
  have hlim : Tendsto (fun s : ℝ ↦ |s - t| * (|R| + 1)) (𝓝 t) (𝓝 0) := by
    have hc : Continuous fun s : ℝ ↦ |s - t| * (|R| + 1) := by fun_prop
    simpa using hc.tendsto t
  filter_upwards [hlim.eventually (gt_mem_nhds hr)] with s hs w hw
  apply hball
  have hw' : ‖w‖ ≤ |R| := (mem_closedBall_zero_iff.1 hw).trans (le_abs_self R)
  rw [mem_ball, Prod.dist_eq]
  dsimp only
  rw [Real.dist_eq, dist_eq_norm (x₀ + _) x₀, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs]
  exact max_lt (by nlinarith [abs_nonneg (s - t), abs_nonneg R])
    (by nlinarith [abs_nonneg (s - t), norm_nonneg w])

/-- **The rescaled estimates.** For `s` near `t` and `‖w‖ ≤ R`, the family at
`x₀ + (s - t) w` is `(s - t)² (M w + Q w w / 2)` up to `δ (s - t)²`, and its derivative is
`(s - t) (M + Q w)` up to `δ |s - t|`. -/
private theorem eventually_forall_mem_closedBall_norm_sub_le
    (hdiff : ∀ᶠ p in 𝓝 (t, x₀), DifferentiableAt ℝ (f p.1) p.2)
    (hA : HasFDerivAt (fun p : ℝ × E ↦ fderiv ℝ (f p.1) p.2)
      ((ContinuousLinearMap.fst ℝ ℝ E).smulRight M + Q.comp (ContinuousLinearMap.snd ℝ ℝ E))
      (t, x₀)) (h0 : ∀ᶠ s in 𝓝 t, f s x₀ = 0) (hD : fderiv ℝ (f t) x₀ = 0) {R δ : ℝ}
    (hR : 0 ≤ R) (hδ : 0 < δ) :
    ∀ᶠ s in 𝓝 t, ∀ w ∈ closedBall (0 : E) R,
      DifferentiableAt ℝ (f s) (x₀ + (s - t) • w) ∧
      ‖f s (x₀ + (s - t) • w) - (s - t) ^ 2 • (M w + (2⁻¹ : ℝ) • Q w w)‖ ≤ δ * (s - t) ^ 2 ∧
      ‖fderiv ℝ (f s) (x₀ + (s - t) • w) - (s - t) • (M + Q w)‖ ≤ δ * |s - t| := by
  set η := δ / ((1 + R) * (1 + R))
  have hη : 0 < η := by positivity
  have hηR : η * (1 + R) * (1 + R) = δ := by
    rw [mul_assoc, div_mul_cancel₀ _ (by positivity)]
  filter_upwards [eventually_forall_mem_closedBall
    ((hdiff.and (eventually_norm_sub_le hdiff hA h0 hD hη)).and
      (eventually_norm_fderiv_sub_le hA hD hη)) R] with s hs w hw
  obtain ⟨⟨hd, hv⟩, hder⟩ := hs w hw
  simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hd hv hder
  have hwR : ‖w‖ ≤ R := mem_closedBall_zero_iff.1 hw
  have hσ := abs_nonneg (s - t)
  refine ⟨hd, ?_, ?_⟩
  · have heq : (s - t) • M ((s - t) • w) + (2⁻¹ : ℝ) • Q ((s - t) • w) ((s - t) • w) =
        (s - t) ^ 2 • (M w + (2⁻¹ : ℝ) • Q w w) := by
      simp only [map_smul, smul_apply]
      module
    rw [heq] at hv
    refine hv.trans ?_
    rw [← sq_abs (s - t)]
    have hk : η * (1 + ‖w‖) * ‖w‖ ≤ δ := by
      rw [← hηR]
      gcongr
      linarith
    nlinarith [mul_le_mul_of_nonneg_right hk (sq_nonneg |s - t|)]
  · rw [map_smul, ← smul_add] at hder
    refine hder.trans ?_
    have hk : η * (1 + ‖w‖) ≤ δ := by
      rw [← hηR]
      have : 1 ≤ 1 + R := by linarith
      calc η * (1 + ‖w‖) ≤ η * (1 + R) := by gcongr
        _ ≤ η * (1 + R) * (1 + R) := le_mul_of_one_le_right (by positivity) this
    nlinarith [mul_le_mul_of_nonneg_right hk hσ]

/-- `w ↦ w - (M w + Q w w / 2)`, whose fixed points are the zeros of `M w + Q w w / 2`, has
derivative `1 - (M + Q w)`. -/
private theorem hasFDerivAt_sub_add_smul_apply_self (hQs : ∀ v w, Q v w = Q w v) (w : E) :
    HasFDerivAt (fun w ↦ w - (M w + (2⁻¹ : ℝ) • Q w w))
      (ContinuousLinearMap.id ℝ E - (M + Q w)) w :=
  (hasFDerivAt_id w).sub (hasFDerivAt_add_smul_apply_self hQs M w)

/-- The rescaled map `w ↦ w - σ⁻² g (x₀ + σ w)`, whose fixed points are the points `w` with
`g (x₀ + σ w) = 0`, has derivative `1 - σ⁻¹ Dg(x₀ + σ w)`. -/
private theorem hasFDerivAt_sub_smul_comp {g : E → E} {σ : ℝ} (hσ : σ ≠ 0) {w : E}
    (hg : DifferentiableAt ℝ g (x₀ + σ • w)) :
    HasFDerivAt (fun w ↦ w - (σ⁻¹ ^ 2) • g (x₀ + σ • w))
      (ContinuousLinearMap.id ℝ E - σ⁻¹ • fderiv ℝ g (x₀ + σ • w)) w := by
  have hc : HasFDerivAt (fun w : E ↦ x₀ + σ • w) (σ • ContinuousLinearMap.id ℝ E) w :=
    ((hasFDerivAt_id w).const_smul σ).const_add x₀
  refine ((hasFDerivAt_id w).sub ((hg.hasFDerivAt.comp w hc).const_smul (σ⁻¹ ^ 2))).congr_fderiv ?_
  ext v
  simp only [sub_apply, ContinuousLinearMap.id_apply, smul_apply, ContinuousLinearMap.comp_apply,
    map_smul, smul_smul]
  congr 2
  field_simp

/-- Where `g (x₀ + σ w)` and its derivative are `σ² (M w + Q w w / 2)` and `σ (M + Q w)` up to
`δ σ²` and `δ |σ|`, the rescaled map `w ↦ w - σ⁻² g (x₀ + σ w)` and its derivative are within `δ`
of `w ↦ w - (M w + Q w w / 2)` and its derivative. -/
private theorem norm_sub_le_of_norm_sub_le (hQs : ∀ v w, Q v w = Q w v) {g : E → E} {σ δ : ℝ}
    (hσ : σ ≠ 0) {w : E} (hest : DifferentiableAt ℝ g (x₀ + σ • w) ∧
      ‖g (x₀ + σ • w) - σ ^ 2 • (M w + (2⁻¹ : ℝ) • Q w w)‖ ≤ δ * σ ^ 2 ∧
      ‖fderiv ℝ g (x₀ + σ • w) - σ • (M + Q w)‖ ≤ δ * |σ|) :
    ‖w - σ⁻¹ ^ 2 • g (x₀ + σ • w) - (w - (M w + (2⁻¹ : ℝ) • Q w w))‖ ≤ δ ∧
      ‖fderiv ℝ (fun w ↦ w - σ⁻¹ ^ 2 • g (x₀ + σ • w)) w -
        fderiv ℝ (fun w ↦ w - (M w + (2⁻¹ : ℝ) • Q w w)) w‖ ≤ δ := by
  have hσ2 : 0 < σ ^ 2 := by positivity
  constructor
  · have heq : w - σ⁻¹ ^ 2 • g (x₀ + σ • w) - (w - (M w + (2⁻¹ : ℝ) • Q w w)) =
        -(σ⁻¹ ^ 2 • (g (x₀ + σ • w) - σ ^ 2 • (M w + (2⁻¹ : ℝ) • Q w w))) := by
      rw [smul_sub, smul_smul, inv_pow, inv_mul_cancel₀ hσ2.ne', one_smul]
      abel
    rw [heq, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), inv_pow]
    exact (inv_mul_le_iff₀ hσ2).2 (hest.2.1.trans_eq (mul_comm _ _))
  · have heq : ContinuousLinearMap.id ℝ E - σ⁻¹ • fderiv ℝ g (x₀ + σ • w) -
        (ContinuousLinearMap.id ℝ E - (M + Q w)) =
          -(σ⁻¹ • (fderiv ℝ g (x₀ + σ • w) - σ • (M + Q w))) := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hσ, one_smul]
      abel
    rw [(hasFDerivAt_sub_smul_comp hσ hest.1).fderiv,
      (hasFDerivAt_sub_add_smul_apply_self hQs w).fderiv, heq, norm_neg, norm_smul, norm_inv,
      Real.norm_eq_abs]
    exact (inv_mul_le_iff₀ (abs_pos.2 hσ)).2 (hest.2.2.trans_eq (mul_comm _ _))

/-- **The zeros at one parameter.** Let `g` have no zero `x` in `U` with `R |σ| < ‖x - x₀‖`, and
let `U` contain `x₀ + σ w` for `‖w‖ ≤ R`. If on that ball `g (x₀ + σ w)` and its derivative are
`σ² (M w + Q w w / 2)` and `σ (M + Q w)` up to `δ σ²` and `δ |σ|`, where `δ` is a threshold of the
persistence theorem for `w ↦ w - (M w + Q w w / 2)` on the ball, then the zeros of `g` in `U` are
the points `x₀ + σ e(w)` for the zeros `w` of `M w + Q w w / 2`, with `e(w)` within `ε` of `w`. -/
private theorem exists_bijOn_of_forall_norm_sub_le
    (hQs : ∀ v w, Q v w = Q w v) {g : E → E} {U : Set E} {R σ δ ε : ℝ} (hσ : σ ≠ 0)
    (hZR : ∀ w, M w + (2⁻¹ : ℝ) • Q w w = 0 → w ∈ closedBall (0 : E) R)
    (hpers : ∀ G : E → E, (∀ w ∈ closedBall (0 : E) R, DifferentiableAt ℝ G w) →
      (∀ w ∈ closedBall (0 : E) R, ‖G w - (w - (M w + (2⁻¹ : ℝ) • Q w w))‖ ≤ δ) →
      (∀ w ∈ closedBall (0 : E) R, ‖fderiv ℝ G w -
        fderiv ℝ (fun w ↦ w - (M w + (2⁻¹ : ℝ) • Q w w)) w‖ ≤ δ) →
      ∃ φ : E → E, BijOn φ
        (fixedPoints (fun w ↦ w - (M w + (2⁻¹ : ℝ) • Q w w)) ∩ closedBall 0 R)
        (fixedPoints G ∩ closedBall 0 R) ∧
        ∀ w ∈ fixedPoints (fun w ↦ w - (M w + (2⁻¹ : ℝ) • Q w w)) ∩ closedBall 0 R,
          dist (φ w) w ≤ ε ∧ IsNondegenerateFixedPt 𝓘(ℝ, E) G (φ w) ∧
          SignType.sign (LinearMap.det (LinearMap.id - (fderiv ℝ G (φ w) : E →ₗ[ℝ] E))) =
            SignType.sign (LinearMap.det (LinearMap.id - (fderiv ℝ
              (fun w ↦ w - (M w + (2⁻¹ : ℝ) • Q w w)) w : E →ₗ[ℝ] E))))
    (hU : ∀ x ∈ U, g x = 0 → ‖x - x₀‖ ≤ R * |σ|)
    (hUR : ∀ w ∈ closedBall (0 : E) R, x₀ + σ • w ∈ U)
    (hest : ∀ w ∈ closedBall (0 : E) R, DifferentiableAt ℝ g (x₀ + σ • w) ∧
      ‖g (x₀ + σ • w) - σ ^ 2 • (M w + (2⁻¹ : ℝ) • Q w w)‖ ≤ δ * σ ^ 2 ∧
      ‖fderiv ℝ g (x₀ + σ • w) - σ • (M + Q w)‖ ≤ δ * |σ|) :
    ∃ e : E → E, BijOn (fun w ↦ x₀ + σ • e w) {w | M w + (2⁻¹ : ℝ) • Q w w = 0}
      {x | x ∈ U ∧ g x = 0} ∧ ∀ w, M w + (2⁻¹ : ℝ) • Q w w = 0 → dist (e w) w ≤ ε ∧
        DifferentiableAt ℝ g (x₀ + σ • e w) ∧ SignType.sign (fderiv ℝ g (x₀ + σ • e w)).det =
          SignType.sign (σ ^ Module.finrank ℝ E) * SignType.sign (M + Q w).det := by
  set K := closedBall (0 : E) R
  have hG (w) (hw : w ∈ K) := hasFDerivAt_sub_smul_comp (x₀ := x₀) hσ (hest w hw).1
  have hval (w) (hw : w ∈ K) := (norm_sub_le_of_norm_sub_le hQs hσ (hest w hw)).1
  have hder (w) (hw : w ∈ K) := (norm_sub_le_of_norm_sub_le hQs hσ (hest w hw)).2
  obtain ⟨φ, hφ, hφw⟩ := hpers _ (fun w hw ↦ (hG w hw).differentiableAt) hval hder
  -- The fixed points of the model map are the zeros of `M w + Q w w / 2`, all in the ball.
  have hfix : fixedPoints (fun w ↦ w - (M w + (2⁻¹ : ℝ) • Q w w)) ∩ K =
      {w | M w + (2⁻¹ : ℝ) • Q w w = 0} := by
    ext w
    simp only [mem_inter_iff, mem_fixedPoints, IsFixedPt, sub_eq_self, mem_ofPred_eq]
    exact ⟨And.left, fun h ↦ ⟨h, hZR w h⟩⟩
  have hfixG (w : E) : w ∈ fixedPoints (fun w ↦ w - σ⁻¹ ^ 2 • g (x₀ + σ • w)) ∩ K ↔
      w ∈ K ∧ g (x₀ + σ • w) = 0 := by
    simp only [mem_inter_iff, mem_fixedPoints, IsFixedPt, sub_eq_self,
      smul_eq_zero, pow_eq_zero_iff two_ne_zero, inv_eq_zero, hσ, false_or]
    exact and_comm
  rw [hfix] at hφ hφw
  refine ⟨φ, ⟨fun w hw ↦ ?_, fun a ha b hb hab ↦ hφ.injOn ha hb ?_, fun x ⟨hx, hgx⟩ ↦ ?_⟩,
    fun w hw ↦ ⟨(hφw w hw).1, (hest _ (hφ.mapsTo hw).2).1, ?_⟩⟩
  · obtain ⟨hK, hg0⟩ := (hfixG _).1 (hφ.mapsTo hw)
    exact ⟨hUR _ hK, hg0⟩
  · exact smul_right_injective E hσ (add_left_cancel hab)
  · -- A zero `x` of `g` in `U` is `x₀ + σ w` for a fixed point `w = σ⁻¹ (x - x₀)` in the ball.
    have hx' : x₀ + σ • (σ⁻¹ • (x - x₀)) = x := by
      rw [smul_smul, mul_inv_cancel₀ hσ, one_smul, add_sub_cancel]
    have hK : σ⁻¹ • (x - x₀) ∈ K := by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_eq_abs,
        inv_mul_le_iff₀ (abs_pos.2 hσ), mul_comm]
      exact hU x hx hgx
    obtain ⟨w, hw, hφw'⟩ := hφ.surjOn ((hfixG _).2 ⟨hK, by rwa [hx']⟩)
    exact ⟨w, hw, by simp only [hφw', hx']⟩
  · -- The determinant of `1 - (1 - σ⁻¹ A)` is `σ⁻ⁿ det A`.
    have hK : φ w ∈ K := (hφ.mapsTo hw).2
    have hsign := (hφw w hw).2.2
    rw [(hG _ hK).fderiv, (hasFDerivAt_sub_add_smul_apply_self hQs w).fderiv] at hsign
    have hT (T : E →L[ℝ] E) : LinearMap.id - ((ContinuousLinearMap.id ℝ E - T : E →L[ℝ] E) :
        E →ₗ[ℝ] E) = (T : E →ₗ[ℝ] E) := by
      ext v
      simp
    have hsm : ((σ⁻¹ • fderiv ℝ g (x₀ + σ • φ w) : E →L[ℝ] E) : E →ₗ[ℝ] E) =
        σ⁻¹ • (fderiv ℝ g (x₀ + σ • φ w) : E →ₗ[ℝ] E) := by
      ext v
      simp
    rw [hT, hT, hsm, LinearMap.det_smul, sign_mul] at hsign
    rw [ContinuousLinearMap.det, ContinuousLinearMap.det, ← hsign, ← mul_assoc, ← sign_mul,
      ← mul_pow, mul_inv_cancel₀ hσ, one_pow, sign_one, one_mul]

/-- **Transcritical bifurcation at a zero with vanishing derivative.** Let `f s : E → E` be a
family of maps of a finite-dimensional real normed space with `f s x₀ = 0` for `s` near `t`,
differentiable near `(t, x₀)`, whose derivative `D(f t)_{x₀}` vanishes and whose derivative
`(s, x) ↦ D(f s)_x` has derivative `(σ, h) ↦ σ M + Q h` at `(t, x₀)`. Suppose that `Q w w ≠ 0`
for `w ≠ 0` and that `M + Q w` is injective at every zero `w` of `G w = M w + Q w w / 2`. Then
there is a neighbourhood `U` of `x₀` such that

* `x₀` is the only zero of `f t` in `U`;
* for every `ε > 0` and every `s ≠ t` near `t`, the zeros of `f s` in `U` are the points
  `x₀ + (s - t) e(w)`, `w` running over the zeros of `G` without repetition, where `e(w)` lies
  within `ε` of `w`, `f s` is differentiable, and
  `sign det D(f s) = sign ((s - t) ^ dim E) · sign det (M + Q w)`. -/
theorem exists_mem_nhds_setOf_apply_eq_zero_transcritical [FiniteDimensional ℝ E]
    (hdiff : ∀ᶠ p in 𝓝 (t, x₀), DifferentiableAt ℝ (f p.1) p.2)
    (hA : HasFDerivAt (fun p : ℝ × E ↦ fderiv ℝ (f p.1) p.2)
      ((ContinuousLinearMap.fst ℝ ℝ E).smulRight M + Q.comp (ContinuousLinearMap.snd ℝ ℝ E))
      (t, x₀)) (h0 : ∀ᶠ s in 𝓝 t, f s x₀ = 0) (hD : fderiv ℝ (f t) x₀ = 0)
    (hQ : ∀ w ≠ 0, Q w w ≠ 0) (hnd : ∀ w, M w + (2⁻¹ : ℝ) • Q w w = 0 → Injective (M + Q w)) :
    ∃ U ∈ 𝓝 x₀, {x | x ∈ U ∧ f t x = 0} = {x₀} ∧ ∀ ε > 0, ∀ᶠ s in 𝓝[≠] t, ∃ e : E → E,
      BijOn (fun w ↦ x₀ + (s - t) • e w) {w | M w + (2⁻¹ : ℝ) • Q w w = 0}
        {x | x ∈ U ∧ f s x = 0} ∧
      ∀ w, M w + (2⁻¹ : ℝ) • Q w w = 0 → dist (e w) w ≤ ε ∧
        DifferentiableAt ℝ (f s) (x₀ + (s - t) • e w) ∧
        SignType.sign (fderiv ℝ (f s) (x₀ + (s - t) • e w)).det =
          SignType.sign ((s - t) ^ Module.finrank ℝ E) * SignType.sign (M + Q w).det := by
  have hQs := apply_comm_of_hasFDerivAt hdiff hA
  obtain ⟨R, hR, hZR, hexcl⟩ := exists_pos_eventually_apply_ne_zero hdiff hA h0 hD hQ
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hexcl
  -- In `U = ball x₀ ρ`, for `|s - t| < ρ`, every zero of `f s` lies within `R |s - t|` of `x₀`.
  have hU (s : ℝ) (hs : |s - t| < ρ) (x : E) (hx : x ∈ ball x₀ ρ) (hfx : f s x = 0) :
      ‖x - x₀‖ ≤ R * |s - t| := by
    refine not_lt.1 fun hlt ↦ hball (s, x) ?_ hlt hfx
    rw [mem_ball, Prod.dist_eq, Real.dist_eq]
    exact max_lt hs hx
  refine ⟨ball x₀ ρ, ball_mem_nhds x₀ hρ, ?_, fun ε hε ↦ ?_⟩
  · ext x
    refine ⟨fun ⟨hx, hfx⟩ ↦ ?_, fun hx ↦ ⟨(mem_singleton_iff.1 hx) ▸ mem_ball_self hρ,
      (mem_singleton_iff.1 hx) ▸ h0.self_of_nhds⟩⟩
    have h := hU t (by simpa using hρ) x hx hfx
    rw [sub_self, abs_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at h
    exact h
  -- The persistence theorem for `w ↦ w - (M w + Q w w / 2)` on the ball of radius `R`.
  have hf₀ := hasFDerivAt_sub_add_smul_apply_self (M := M) hQs
  have hf₀' : fderiv ℝ (fun w ↦ w - (M w + (2⁻¹ : ℝ) • Q w w)) =
      fun w ↦ ContinuousLinearMap.id ℝ E - (M + Q w) := funext fun w ↦ (hf₀ w).fderiv
  have hfixed (w : E) : IsFixedPt (fun w ↦ w - (M w + (2⁻¹ : ℝ) • Q w w)) w ↔
      M w + (2⁻¹ : ℝ) • Q w w = 0 := sub_eq_self
  obtain ⟨δ, hδ, hpers⟩ :=
    (isCompact_closedBall (0 : E) R).exists_pos_forall_exists_bijOn_fixedPoints_inter
    (f := fun w ↦ w - (M w + (2⁻¹ : ℝ) • Q w w)) (by fun_prop)
    (fun w _ _ ↦ by rw [hf₀']; fun_prop)
    (fun w _ hw ↦ ((hf₀ w).isNondegenerateFixedPt_iff_injective_id_sub hw).2
      (by simpa using hnd w ((hfixed w).1 hw)))
    (fun w _ hw ↦ by
      rw [interior_closedBall _ hR.ne', mem_ball_zero_iff]
      exact hZR w ((hfixed w).1 hw)) hε
  have hsmall : ∀ᶠ s in 𝓝 t, |s - t| < ρ ∧ R * |s - t| < ρ := by
    have hc : Continuous fun s : ℝ ↦ |s - t| := by fun_prop
    have hlim := hc.tendsto t
    rw [sub_self, abs_zero] at hlim
    exact (hlim.eventually (gt_mem_nhds hρ)).and
      ((hlim.const_mul R).eventually (gt_mem_nhds (by simpa using hρ)))
  filter_upwards [nhdsWithin_le_nhds (eventually_forall_mem_closedBall_norm_sub_le hdiff hA h0
    hD hR.le hδ), nhdsWithin_le_nhds hsmall, self_mem_nhdsWithin] with s hest ⟨hs₁, hs₂⟩ hst
  refine exists_bijOn_of_forall_norm_sub_le hQs (sub_ne_zero.2 hst)
    (fun w hw ↦ mem_closedBall_zero_iff.2 (hZR w hw).le) hpers (hU s hs₁) (fun w hw ↦ ?_) hest
  have hwR := mem_closedBall_zero_iff.1 hw
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  nlinarith [abs_nonneg (s - t), norm_nonneg w]

end TauCeti
