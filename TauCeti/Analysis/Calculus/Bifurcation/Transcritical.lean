/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.Bilinear
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Dynamics.FixedPoints.Persistence
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Transcritical bifurcations of the zeros of a one-parameter family of maps

Let `f s : E → E` be a one-parameter family of maps of a finite-dimensional real normed space,
jointly `C²` near `(t, 0)`, with the trivial zero `f s 0 = 0` for every `s` near `t`, and suppose
that the derivative `D(f t)_0` vanishes. Write

`A = ∂ₛ D(f s)_0 |_{s = t}`, `B = D²(f t)_0`, `H w = A w + B (w, w) / 2`,

so that `f s y = (s - t) A y + B (y, y) / 2` up to terms of order three in `(s - t, y)`. Suppose
that `B (w, w) ≠ 0` for every `w ≠ 0`, and that `DH(w) = A + B (w, ·)` is invertible at every zero
`w` of `H`. Then the zeros of `f s` near `0` are, to first order, the points `(s - t) w` for the
zeros `w` of `H` (`TauCeti.exists_pos_setOf_apply_eq_zero_transcritical`): there is a radius
`r > 0`, inside any prescribed neighbourhood of `0`, and a constant `C` such that

* every zero `y` of `f s` with `‖y‖ ≤ r` satisfies `‖y‖ ≤ C |s - t|`; in particular `0` is the only
  zero of `f t` in the ball;
* for `s ≠ t` near `t`, the zeros of `f s` in the ball are in bijection with the zeros of `H`, the
  zero matched with `w` lies within `ε |s - t|` of `(s - t) w`, for any prescribed `ε > 0`, and
  `D(f s)` is invertible there.

Since `H` is the same on both sides of `t`, every zero of `H` other than `0` gives a branch of
zeros of `f s` that passes through the trivial zero at `s = t`, from one side to the other, along
the line through `w`: the branches *cross*. On the line `E = ℝ`, with `f s y = a (s - t) y + b y²`,
this is the classical transcritical bifurcation, in which the branch `y = -a (s - t) / b`
exchanges stability with the trivial branch.

This is the shape of the generic bifurcation of a fixed point of an area-preserving map of the
plane whose rotation number passes through `1 / 3`: the displacement `φ_s³ - id` of the third
iterate, read around the fixed point, has vanishing derivative at the resonance and a quadratic
term `c (conj w)²` in a complex coordinate, and its zeros other than the fixed point form one
orbit of period three, which shrinks onto the fixed point and re-emerges on the other side (Meyer).

**The proof.** The rescaled maps `K σ w = σ⁻² f (t + σ) (σ w)`, for `σ ≠ 0`, converge to `H` in
`C¹` on every ball as `σ → 0`: their derivatives are `σ⁻¹ D(f (t + σ))_{σ w}`, and the derivative
of `(s, y) ↦ D(f s)_y` at `(t, 0)` is `(σ, h) ↦ σ A + B h`
(`TauCeti.hasFDerivAt_fderiv_slice_right`).
The zeros of `H` are nondegenerate, and they lie in a bounded ball, so the zeros of `K σ` in a
slightly larger ball are in bijection with them, by the persistence of nondegenerate fixed points
under small `C¹` perturbations (`IsCompact.exists_pos_forall_exists_bijOn_fixedPoints_inter`,
applied to `w ↦ w - K σ w`). The positivity of `B (w, w)` away from `0` gives the a priori bound
`‖y‖ ≤ C |s - t|` on the zeros of `f s`, which places every zero of `f s` in the ball of radius `r`
at a point `σ w` with `w` in that larger ball.

## Main results

* `TauCeti.exists_pos_setOf_apply_eq_zero_transcritical`: the zeros of `f s` near a transcritical
  point are, to first order, `(s - t)` times the zeros of `H`.

## References

* M. Golubitsky and D. G. Schaeffer, *Singularities and Groups in Bifurcation Theory, Vol. I*,
  Applied Mathematical Sciences 51, Springer, 1985, Chapter II (the transcritical bifurcation).
* K. R. Meyer, *Generic bifurcation of periodic points*, Trans. Amer. Math. Soc. 149 (1970),
  95–107 (the bifurcation of a fixed point of an area-preserving map at a third root of unity).
-/

public section

open Filter Function Metric Set
open scoped Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Half the diagonal `w ↦ B (w, w) / 2` of a symmetric bounded bilinear map has derivative
`B (w, ·)` at `w`. -/
private theorem hasFDerivAt_half_smul_apply_apply {B : E →L[ℝ] E →L[ℝ] E}
    (hB : ∀ v w, B v w = B w v) (w : E) :
    HasFDerivAt (fun z ↦ (1 / 2 : ℝ) • B z z) (B w) w := by
  refine ((B.hasFDerivAt_apply_self w).const_smul (1 / 2 : ℝ)).congr_fderiv
    (ContinuousLinearMap.ext fun h ↦ ?_)
  rw [smul_apply, add_apply, ContinuousLinearMap.flip_apply, hB h w, ← two_smul ℝ (B w h),
    smul_smul]
  norm_num

/-- A bilinear map whose diagonal vanishes only at `0` grows quadratically on the diagonal, in
finite dimensions. -/
private theorem exists_pos_mul_norm_sq_le [FiniteDimensional ℝ E] {B : E →L[ℝ] E →L[ℝ] E}
    (hB : ∀ w ≠ 0, B w w ≠ 0) : ∃ μ > 0, ∀ w, μ * ‖w‖ ^ 2 ≤ ‖B w w‖ := by
  -- The minimum of `‖B w w‖` on the unit sphere is positive.
  obtain ⟨μ, hμ, hμS⟩ := (isCompact_sphere (0 : E) 1).exists_forall_le'
    (f := fun w ↦ ‖B w w‖) (Continuous.continuousOn (by fun_prop)) (a := 0) fun w hw ↦
      norm_pos_iff.2 (hB w (ne_zero_of_mem_unit_sphere ⟨w, hw⟩))
  refine ⟨μ, hμ, fun w ↦ ?_⟩
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  -- Scale `w` to the unit sphere.
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hu := hμS (‖w‖⁻¹ • w) (by simp [norm_smul, hn.ne'])
  have hBu : ‖B (‖w‖⁻¹ • w) (‖w‖⁻¹ • w)‖ = ‖B w w‖ / ‖w‖ ^ 2 := by
    simp only [map_smul]
    simp [norm_smul]
    field_simp
  rw [hBu, le_div_iff₀ (by positivity)] at hu
  exact hu

variable {f : ℝ → E → E} {t : ℝ}

/-- **The linearization of `(s, y) ↦ D(f s)_y` at a transcritical point.** If `(s, y) ↦ f s y` is
`C²` at `(t, 0)` and `D(f t)_0 = 0`, then for every `η > 0`, on a box around `(t, 0)`, the slice
`f s` is differentiable at `y` and `D(f s)_y` is within `η (|s - t| + ‖y‖)` of
`(s - t) A + B (y, ·)`. -/
private theorem exists_pos_norm_fderiv_sub_le (hf : ContDiffAt ℝ 2 (uncurry f) (t, 0))
    (h0 : ∀ᶠ s in 𝓝 t, f s 0 = 0) (hD : fderiv ℝ (f t) 0 = 0) {η : ℝ} (hη : 0 < η) :
    ∃ ρ > 0, ∀ s y, |s - t| < ρ → ‖y‖ < ρ → f s 0 = 0 ∧ DifferentiableAt ℝ (f s) y ∧
      ‖fderiv ℝ (f s) y - ((s - t) • deriv (fun s ↦ fderiv ℝ (f s) 0) t +
        fderiv ℝ (fderiv ℝ (f t)) 0 y)‖ ≤ η * (|s - t| + ‖y‖) := by
  set G : ℝ × E → E →L[ℝ] E := fun p ↦ fderiv ℝ (f p.1) p.2
  obtain ⟨G', hG⟩ : ∃ G', HasFDerivAt G G' (t, 0) := ⟨_, hasFDerivAt_fderiv_slice_right hf⟩
  -- The derivative of `G` along the parameter is `A`, and along `E` it is `B`.
  have hpath : HasDerivAt (fun s : ℝ ↦ (s, (0 : E))) ((1 : ℝ), (0 : E)) t :=
    HasDerivAt.prodMk (hasDerivAt_id' t) (hasDerivAt_const t (0 : E))
  have hGs : HasDerivAt (G ∘ fun s ↦ (s, (0 : E))) (G' (1, 0)) t := hG.comp_hasDerivAt t hpath
  have hGs' : deriv (fun s ↦ fderiv ℝ (f s) 0) t = G' (1, 0) := hGs.deriv
  have hGy : HasFDerivAt (fun y ↦ fderiv ℝ (f t) y) (G'.comp (ContinuousLinearMap.inr ℝ ℝ E)) 0 :=
    hG.comp (0 : E) (hasFDerivAt_prodMk_right t 0)
  have hG' (p : ℝ × E) : G' p = p.1 • deriv (fun s ↦ fderiv ℝ (f s) 0) t +
      fderiv ℝ (fderiv ℝ (f t)) 0 p.2 := by
    rw [hGs', hGy.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      ← G'.map_smul, ← map_add]
    simp
  -- The little-o estimate of the derivative of `G`, and the differentiability of the slices.
  have hdiff : ∀ᶠ p : ℝ × E in 𝓝 (t, 0), DifferentiableAt ℝ (f p.1) p.2 := by
    filter_upwards [hf.eventually (by simp)] with p hp
    have h := (hp.differentiableAt (by norm_num)).comp p.2
      (DifferentiableAt.prodMk (differentiableAt_const p.1) (differentiableAt_id (x := p.2)))
    exact h
  have hlo' : ∀ᶠ p : ℝ × E in 𝓝 (t, 0), ‖G p - G (t, 0) - G' (p - (t, 0))‖ ≤
      η * ‖p - (t, 0)‖ :=
    hG.isLittleO.def hη
  have h0' : ∀ᶠ p : ℝ × E in 𝓝 (t, 0), f p.1 0 = 0 :=
    (continuousAt_fst (p := ((t, (0 : E)) : ℝ × E))).tendsto.eventually h0
  obtain ⟨ρ, hρ, hρP⟩ := Metric.eventually_nhds_iff.1 (hdiff.and (hlo'.and h0'))
  refine ⟨ρ, hρ, fun s y hs hy ↦ ?_⟩
  have hd : dist (s, y) (t, 0) < ρ := by
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, dist_zero_right]
    exact ⟨hs, hy⟩
  obtain ⟨hd₁, hd₂, hd₃⟩ := hρP hd
  refine ⟨hd₃, hd₁, ?_⟩
  have hGt : G (t, 0) = 0 := hD
  have hnorm : ‖((s - t, y) : ℝ × E)‖ ≤ |s - t| + ‖y‖ := by
    rw [Prod.norm_def, Real.norm_eq_abs]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
  have := hd₂
  rw [hGt, sub_zero, Prod.mk_sub_mk, sub_zero, hG'] at this
  exact this.trans (mul_le_mul_of_nonneg_left hnorm hη.le)

/-- **The second-order Taylor expansion of `f s` at a transcritical point.** On a box around
`(t, 0)`, `f s y` is within `η (|s - t| + ‖y‖) ‖y‖` of `(s - t) A y + B (y, y) / 2`. -/
private theorem norm_apply_sub_le {B : E →L[ℝ] E →L[ℝ] E} {A : E →L[ℝ] E}
    (hB : ∀ v w, B v w = B w v) {η ρ s : ℝ} (hη : 0 ≤ η) {y : E} (hs : |s - t| < ρ) (hy : ‖y‖ < ρ)
    (hbox : ∀ s y, |s - t| < ρ → ‖y‖ < ρ → f s 0 = 0 ∧ DifferentiableAt ℝ (f s) y ∧
      ‖fderiv ℝ (f s) y - ((s - t) • A + B y)‖ ≤ η * (|s - t| + ‖y‖)) :
    ‖f s y - ((s - t) • A) y - (1 / 2 : ℝ) • B y y‖ ≤ η * (|s - t| + ‖y‖) * ‖y‖ := by
  -- The mean value inequality on the ball of radius `‖y‖`, where the derivative of the remainder
  -- is at most `η (|s - t| + ‖y‖)`.
  have hder (z : E) (hz : z ∈ closedBall (0 : E) ‖y‖) :
      HasFDerivWithinAt (fun z ↦ f s z - ((s - t) • A) z - (1 / 2 : ℝ) • B z z)
        (fderiv ℝ (f s) z - (s - t) • A - B z) (closedBall 0 ‖y‖) z := by
    have hz' : ‖z‖ < ρ := (mem_closedBall_zero_iff.1 hz).trans_lt hy
    exact ((((hbox s z hs hz').2.1.hasFDerivAt.sub ((s - t) • A).hasFDerivAt)).sub
      (hasFDerivAt_half_smul_apply_apply hB z)).hasFDerivWithinAt
  have hbound (z : E) (hz : z ∈ closedBall (0 : E) ‖y‖) :
      ‖fderiv ℝ (f s) z - (s - t) • A - B z‖ ≤ η * (|s - t| + ‖y‖) := by
    have hz' := mem_closedBall_zero_iff.1 hz
    have h := (hbox s z hs (hz'.trans_lt hy)).2.2
    rw [sub_sub]
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith) hη)
  have h := (convex_closedBall (0 : E) ‖y‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (x := 0) (y := y) hder hbound (mem_closedBall_self (norm_nonneg y))
    (mem_closedBall_zero_iff.2 le_rfl)
  have hf0 : f s 0 = 0 := (hbox s 0 hs (by simpa using (norm_nonneg y).trans_lt hy)).1
  simpa [hf0] using h

/-- **The rescaled maps.** On the box of `TauCeti.exists_pos_norm_fderiv_sub_le`, for `σ ≠ 0` with
`|σ| (R + 1) < ρ`, the map `K σ w = σ⁻² f (t + σ) (σ w)` has derivative
`σ⁻¹ D(f (t + σ))_{σ w}`, and
on the ball of radius `R` it is within `η (1 + R) R` of `H w = A w + B (w, w) / 2`, with derivative
within `η (1 + R)` of `A + B (w, ·)`. -/
private theorem rescale_estimates {B : E →L[ℝ] E →L[ℝ] E} {A : E →L[ℝ] E}
    (hB : ∀ v w, B v w = B w v) {η ρ R σ : ℝ} (hη : 0 ≤ η) (hR : 0 ≤ R) (hσ : σ ≠ 0)
    (hσρ : |σ| * (R + 1) < ρ)
    (hbox : ∀ s y, |s - t| < ρ → ‖y‖ < ρ → f s 0 = 0 ∧ DifferentiableAt ℝ (f s) y ∧
      ‖fderiv ℝ (f s) y - ((s - t) • A + B y)‖ ≤ η * (|s - t| + ‖y‖)) {w : E} (hw : ‖w‖ ≤ R) :
    HasFDerivAt (fun w ↦ (σ ^ 2)⁻¹ • f (t + σ) (σ • w))
        (σ⁻¹ • fderiv ℝ (f (t + σ)) (σ • w)) w ∧
      ‖σ⁻¹ • fderiv ℝ (f (t + σ)) (σ • w) - (A + B w)‖ ≤ η * (1 + R) ∧
      ‖(σ ^ 2)⁻¹ • f (t + σ) (σ • w) - (A w + (1 / 2 : ℝ) • B w w)‖ ≤ η * (1 + R) * R := by
  have hσ0 : 0 < |σ| := abs_pos.2 hσ
  have hs : |t + σ - t| < ρ := by
    rw [add_sub_cancel_left]
    nlinarith [norm_nonneg w]
  have hy : ‖σ • w‖ < ρ := by
    rw [norm_smul, Real.norm_eq_abs]
    nlinarith
  obtain ⟨-, hd, hD⟩ := hbox (t + σ) (σ • w) hs hy
  rw [add_sub_cancel_left, map_smul, norm_smul, Real.norm_eq_abs] at hD
  refine ⟨?_, ?_, ?_⟩
  · have h := (hd.hasFDerivAt.comp w ((hasFDerivAt_id w).const_smul σ)).const_smul (σ ^ 2)⁻¹
    refine h.congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
    simp only [smul_apply, ContinuousLinearMap.comp_apply, map_smul, smul_smul]
    simp only [ContinuousLinearMap.coe_id', id_eq]
    congr 1
    field_simp
  · -- The derivative of `K σ` is `σ⁻¹` times the derivative of `f (t + σ)`.
    have heq : σ⁻¹ • fderiv ℝ (f (t + σ)) (σ • w) - (A + B w) =
        σ⁻¹ • (fderiv ℝ (f (t + σ)) (σ • w) - (σ • A + σ • B w)) := by
      rw [smul_sub, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hσ, one_smul, one_smul]
    rw [heq, norm_smul, norm_inv, Real.norm_eq_abs]
    calc |σ|⁻¹ * ‖fderiv ℝ (f (t + σ)) (σ • w) - (σ • A + σ • B w)‖
        ≤ |σ|⁻¹ * (η * (|σ| + |σ| * ‖w‖)) := by gcongr
      _ = η * (1 + ‖w‖) := by field_simp
      _ ≤ η * (1 + R) := by gcongr
  · -- The value of `K σ` is `σ⁻²` times the Taylor remainder of `f (t + σ)` at `σ w`.
    have h := norm_apply_sub_le hB hη hs hy hbox
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at h
    have heq : (σ ^ 2)⁻¹ • f (t + σ) (σ • w) - (A w + (1 / 2 : ℝ) • B w w) =
        (σ ^ 2)⁻¹ • (f (t + σ) (σ • w) - (σ • A) (σ • w) - (1 / 2 : ℝ) • B (σ • w) (σ • w)) := by
      simp only [smul_apply, map_smul, smul_sub]
      match_scalars <;> field_simp
    rw [heq, norm_smul, norm_inv, norm_pow, Real.norm_eq_abs]
    calc (|σ| ^ 2)⁻¹ * ‖f (t + σ) (σ • w) - (σ • A) (σ • w) - (1 / 2 : ℝ) • B (σ • w) (σ • w)‖
        ≤ (|σ| ^ 2)⁻¹ * (η * (|σ| + |σ| * ‖w‖) * (|σ| * ‖w‖)) := by gcongr
      _ = η * (1 + ‖w‖) * ‖w‖ := by field_simp
      _ ≤ η * (1 + R) * R := by gcongr

/-- **The a priori bound.** If the diagonal of `B` grows like `μ ‖w‖²`, then on the box of
`TauCeti.exists_pos_norm_fderiv_sub_le` for `η = μ / 4`, every zero `y` of `f s` has
`‖y‖ ≤ (4 ‖A‖ / μ + 1) |s - t|`. -/
private theorem norm_le_of_apply_eq_zero {B : E →L[ℝ] E →L[ℝ] E} {A : E →L[ℝ] E}
    (hB : ∀ v w, B v w = B w v) {μ ρ s : ℝ} (hμ : 0 < μ) (hμB : ∀ w, μ * ‖w‖ ^ 2 ≤ ‖B w w‖)
    (hbox : ∀ s y, |s - t| < ρ → ‖y‖ < ρ → f s 0 = 0 ∧ DifferentiableAt ℝ (f s) y ∧
      ‖fderiv ℝ (f s) y - ((s - t) • A + B y)‖ ≤ μ / 4 * (|s - t| + ‖y‖))
    {y : E} (hs : |s - t| < ρ) (hy : ‖y‖ < ρ) (hfy : f s y = 0) :
    ‖y‖ ≤ (4 * ‖A‖ / μ + 1) * |s - t| := by
  have h := norm_apply_sub_le hB (by positivity) hs hy hbox
  rw [hfy, zero_sub] at h
  -- `μ ‖y‖² / 2 ≤ ‖B (y, y) / 2‖ ≤ ‖A‖ |s - t| ‖y‖ + μ (|s - t| + ‖y‖) ‖y‖ / 4`.
  have h₁ : ‖(1 / 2 : ℝ) • B y y‖ ≤ ‖A‖ * |s - t| * ‖y‖ + μ / 4 * (|s - t| + ‖y‖) * ‖y‖ := by
    have hA : ‖((s - t) • A) y‖ ≤ ‖A‖ * |s - t| * ‖y‖ := by
      rw [smul_apply, norm_smul, Real.norm_eq_abs]
      nlinarith [A.le_opNorm y, abs_nonneg (s - t)]
    have := norm_sub_le (-((s - t) • A) y - (1 / 2 : ℝ) • B y y) (-((s - t) • A) y)
    simp only [sub_sub_cancel_left, norm_neg] at this
    linarith
  have h₂ : μ / 2 * ‖y‖ ^ 2 ≤ ‖(1 / 2 : ℝ) • B y y‖ := by
    rw [norm_smul]
    norm_num
    linarith [hμB y]
  rcases (norm_nonneg y).eq_or_lt with hy0 | hy0
  · rw [← hy0]
    positivity
  have h₄ : ‖y‖ * μ ≤ 4 * ‖A‖ * |s - t| + μ * |s - t| := by nlinarith
  calc ‖y‖ = ‖y‖ * μ / μ := by field_simp
    _ ≤ (4 * ‖A‖ * |s - t| + μ * |s - t|) / μ := by gcongr
    _ = (4 * ‖A‖ / μ + 1) * |s - t| := by field_simp

/-- The zeros of `H w = A w + B (w, w) / 2` satisfy `‖w‖ ≤ 4 ‖A‖ / μ` when the diagonal of `B`
grows like `μ ‖w‖²`. -/
private theorem norm_le_of_add_eq_zero {B : E →L[ℝ] E →L[ℝ] E} {A : E →L[ℝ] E} {μ : ℝ}
    (hμ : 0 < μ) (hμB : ∀ w, μ * ‖w‖ ^ 2 ≤ ‖B w w‖) {w : E}
    (hw : A w + (1 / 2 : ℝ) • B w w = 0) : ‖w‖ ≤ 4 * ‖A‖ / μ := by
  have h₁ : ‖(1 / 2 : ℝ) • B w w‖ ≤ ‖A‖ * ‖w‖ := by
    rw [eq_neg_of_add_eq_zero_right hw, norm_neg]
    exact A.le_opNorm w
  have h₂ : μ / 2 * ‖w‖ ^ 2 ≤ ‖(1 / 2 : ℝ) • B w w‖ := by
    rw [norm_smul]
    norm_num
    linarith [hμB w]
  rcases (norm_nonneg w).eq_or_lt with hw0 | hw0
  · rw [← hw0]
    positivity
  rw [le_div_iff₀ hμ]
  nlinarith [norm_nonneg A]

/-- **Persistence of nondegenerate zeros.** Let `H` be a `C¹` map of a finite-dimensional space
whose zeros are nondegenerate and lie in the open ball of radius `R`. For every `ε > 0` there is
`δ > 0` such that the zeros in the closed ball of every map `K` that is `δ`-close to `H` in `C¹` on
the ball are matched bijectively with those of `H`, each within `ε` of its partner, with `DK`
invertible there. This is `IsCompact.exists_pos_forall_exists_bijOn_fixedPoints_inter` for the
maps `w ↦ w - H w` and `w ↦ w - K w`. -/
private theorem exists_pos_bijOn_setOf_eq_zero [FiniteDimensional ℝ E] {H : E → E}
    {DH : E → E →L[ℝ] E} (hHd : ∀ w, HasFDerivAt H (DH w) w) (hDH : Continuous DH)
    (hnd : ∀ w, H w = 0 → (DH w).IsInvertible) {R : ℝ} (hR : 0 < R)
    (hZR : ∀ w, H w = 0 → ‖w‖ < R) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ K : E → E, (∀ w ∈ closedBall (0 : E) R, DifferentiableAt ℝ K w) →
      (∀ w ∈ closedBall (0 : E) R, ‖K w - H w‖ ≤ δ) →
      (∀ w ∈ closedBall (0 : E) R, ‖fderiv ℝ K w - DH w‖ ≤ δ) →
      ∃ ψ : E → E, BijOn ψ {w | H w = 0} {w ∈ closedBall (0 : E) R | K w = 0} ∧
        ∀ w, H w = 0 → dist (ψ w) w ≤ ε ∧ (fderiv ℝ K (ψ w)).IsInvertible := by
  have hd (F : E → E) (w : E) (hF : DifferentiableAt ℝ F w) :
      HasFDerivAt (fun w ↦ w - F w) (ContinuousLinearMap.id ℝ E - fderiv ℝ F w) w :=
    (hasFDerivAt_id w).sub hF.hasFDerivAt
  have hfix (F : E → E) (w : E) : IsFixedPt (fun w ↦ w - F w) w ↔ F w = 0 := by
    simp only [IsFixedPt, sub_eq_self]
  have hset (F : E → E) : fixedPoints (fun w ↦ w - F w) ∩ closedBall 0 R =
      {w ∈ closedBall (0 : E) R | F w = 0} := by
    ext w
    simp only [mem_inter_iff, mem_fixedPoints, hfix, mem_ofPred_eq]
    exact and_comm
  have hHfd : fderiv ℝ H = DH := funext fun w ↦ (hHd w).fderiv
  obtain ⟨δ, hδ, hpers⟩ :=
    (isCompact_closedBall (0 : E) R).exists_pos_forall_exists_bijOn_fixedPoints_inter
      (f := fun w ↦ w - H w)
      (continuous_iff_continuousAt.2 fun w ↦
        (hd H w (hHd w).differentiableAt).continuousAt).continuousOn
      (fun x _ _ ↦ by
        rw [show fderiv ℝ (fun w ↦ w - H w) = fun w ↦ ContinuousLinearMap.id ℝ E - DH w from
          funext fun w ↦ by rw [(hd H w (hHd w).differentiableAt).fderiv, hHfd]]
        exact (continuous_const.sub hDH).continuousAt)
      (fun x _ hx ↦
        ((hd H x (hHd x).differentiableAt).isNondegenerateFixedPt_iff_isInvertible_id_sub hx).2
          (by rw [sub_sub_cancel, hHfd]; exact hnd x ((hfix H x).1 hx)))
      (fun x _ hx ↦ by
        rw [interior_closedBall _ hR.ne', mem_ball_zero_iff]
        exact hZR x ((hfix H x).1 hx)) hε
  refine ⟨δ, hδ, fun K hK hK₀ hK₁ ↦ ?_⟩
  obtain ⟨ψ, hψ, hψp⟩ := hpers (fun w ↦ w - K w) (fun w hw ↦ (hd K w (hK w hw)).differentiableAt)
    (fun w hw ↦ by simpa only [sub_sub_sub_cancel_left, norm_sub_rev] using hK₀ w hw)
    (fun w hw ↦ by
      rw [(hd K w (hK w hw)).fderiv, (hd H w (hHd w).differentiableAt).fderiv,
        sub_sub_sub_cancel_left, norm_sub_rev, hHfd]
      exact hK₁ w hw)
  have hZ : fixedPoints (fun w ↦ w - H w) ∩ closedBall 0 R = {w | H w = 0} := by
    rw [hset]
    exact Set.ext fun w ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨mem_closedBall_zero_iff.2 (hZR w h).le, h⟩⟩
  rw [hZ, hset] at hψ
  refine ⟨ψ, hψ, fun w hw ↦ ⟨(hψp w (hZ ▸ hw)).1, ?_⟩⟩
  -- At a nondegenerate fixed point of `w ↦ w - K w`, `DK` is invertible.
  have h := ((hd K (ψ w) (hK _ (hψ.mapsTo hw).1)).isNondegenerateFixedPt_iff_isInvertible_id_sub
    (hψp w (hZ ▸ hw)).2.1.isFixedPt).1 (hψp w (hZ ▸ hw)).2.1
  rwa [sub_sub_cancel] at h

/-- **Persistence of the zeros of `H` for the rescaled maps.** If the zeros of `H` are
nondegenerate and lie in the open ball of radius `R`, then for every `ε > 0` and every small
`σ ≠ 0`, the zeros of `w ↦ f (t + σ) (σ w)` in the closed ball of radius `R` are matched bijectively
with those of `H`, each within `ε` of its partner, with `D(f (t + σ))` invertible at `σ` times
it. -/
private theorem exists_pos_bijOn_rescale [FiniteDimensional ℝ E] {B : E →L[ℝ] E →L[ℝ] E}
    {A : E →L[ℝ] E} (hB : ∀ v w, B v w = B w v)
    (hH : ∀ w, A w + (1 / 2 : ℝ) • B w w = 0 → (A + B w).IsInvertible)
    (hbox : ∀ η > 0, ∃ ρ > 0, ∀ s y, |s - t| < ρ → ‖y‖ < ρ → f s 0 = 0 ∧
      DifferentiableAt ℝ (f s) y ∧ ‖fderiv ℝ (f s) y - ((s - t) • A + B y)‖ ≤ η * (|s - t| + ‖y‖))
    {R : ℝ} (hR : 0 < R) (hZR : ∀ w, A w + (1 / 2 : ℝ) • B w w = 0 → ‖w‖ < R) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ κ > 0, ∀ σ ≠ 0, |σ| < κ → ∃ ψ : E → E,
      BijOn ψ {w | A w + (1 / 2 : ℝ) • B w w = 0} {w ∈ closedBall 0 R | f (t + σ) (σ • w) = 0} ∧
      ∀ w, A w + (1 / 2 : ℝ) • B w w = 0 →
        dist (ψ w) w ≤ ε ∧ (fderiv ℝ (f (t + σ)) (σ • ψ w)).IsInvertible := by
  obtain ⟨δ, hδ, hpers⟩ := exists_pos_bijOn_setOf_eq_zero
    (fun w ↦ A.hasFDerivAt.add (hasFDerivAt_half_smul_apply_apply hB w))
    (continuous_const.add B.continuous) hH hR hZR hε
  -- The rescaled maps are `δ`-close to `H` in `C¹` on the ball, for `σ` small.
  obtain ⟨η, hη0, hηδ₁, hηδ₂⟩ : ∃ η > 0, η * (1 + R) ≤ δ ∧ η * (1 + R) * R ≤ δ := by
    refine ⟨δ / ((1 + R) * (R + 1)), by positivity, ?_, ?_⟩ <;>
      rw [div_mul_eq_mul_div] <;> try rw [div_mul_eq_mul_div]
    all_goals
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg (mul_nonneg hδ.le (by positivity : (0 : ℝ) ≤ 1 + R)) hR.le,
        mul_nonneg hδ.le (by positivity : (0 : ℝ) ≤ 1 + R)]
  obtain ⟨ρ, hρ, hboxρ⟩ := hbox η hη0
  refine ⟨ρ / (R + 1), by positivity, fun σ hσ hσκ ↦ ?_⟩
  have hσρ : |σ| * (R + 1) < ρ := by rwa [lt_div_iff₀ (by positivity)] at hσκ
  have hest (w : E) (hw : w ∈ closedBall (0 : E) R) :=
    rescale_estimates hB hη0.le hR.le hσ hσρ hboxρ (mem_closedBall_zero_iff.1 hw)
  obtain ⟨ψ, hψ, hψp⟩ := hpers (fun w ↦ (σ ^ 2)⁻¹ • f (t + σ) (σ • w))
    (fun w hw ↦ (hest w hw).1.differentiableAt) (fun w hw ↦ (hest w hw).2.2.trans hηδ₂)
    (fun w hw ↦ by rw [(hest w hw).1.fderiv]; exact (hest w hw).2.1.trans hηδ₁)
  -- The zeros of `σ⁻² f (t + σ) (σ w)` are those of `f (t + σ) (σ w)`.
  have hset : {w ∈ closedBall (0 : E) R | (σ ^ 2)⁻¹ • f (t + σ) (σ • w) = 0} =
      {w ∈ closedBall (0 : E) R | f (t + σ) (σ • w) = 0} := by
    simp only [smul_eq_zero, inv_eq_zero, pow_eq_zero_iff two_ne_zero, hσ, false_or]
  rw [hset] at hψ
  refine ⟨ψ, hψ, fun w hw ↦ ⟨(hψp w hw).1, ?_⟩⟩
  have h := (hψp w hw).2
  rwa [(hest _ (hψ.mapsTo hw).1).1.fderiv,
    ContinuousLinearMap.isInvertible_smul_iff (inv_ne_zero hσ)] at h

/-- **Scaling the rescaled zeros.** If every zero `y` of `f s` in the ball of radius `r` has
`‖y‖ ≤ C |σ|`, with `C ≤ R` and `|σ| R ≤ r`, then multiplication by `σ ≠ 0` maps the zeros of
`w ↦ f s (σ w)` in the ball of radius `R` bijectively onto the zeros of `f s` in the ball of
radius `r`. -/
private theorem bijOn_smul_setOf_apply_eq_zero {s σ r R C : ℝ} (hσ : σ ≠ 0) (hσR : |σ| * R ≤ r)
    (hCR : C ≤ R) (hprio : ∀ y ∈ closedBall (0 : E) r, f s y = 0 → ‖y‖ ≤ C * |σ|) :
    BijOn (σ • ·) {w ∈ closedBall (0 : E) R | f s (σ • w) = 0}
      {y ∈ closedBall (0 : E) r | f s y = 0} := by
  refine ⟨fun w ⟨hw, hfw⟩ ↦ ⟨?_, hfw⟩, fun w₁ _ w₂ _ h ↦ smul_right_injective E hσ h,
    fun y ⟨hy, hfy⟩ ↦ ⟨σ⁻¹ • y, ⟨?_, by simpa [smul_smul, hσ] using hfy⟩, by simp [smul_smul, hσ]⟩⟩
  · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs]
    nlinarith [mem_closedBall_zero_iff.1 hw, abs_nonneg σ]
  · -- The bound places `σ⁻¹ y` in the ball of radius `C ≤ R`.
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_eq_abs,
      inv_mul_le_iff₀ (abs_pos.2 hσ)]
    nlinarith [hprio y hy hfy, abs_nonneg σ]

/-- **The zeros near a transcritical point.** Let `f s` be a family of maps of a finite-dimensional
real normed space, jointly `C²` at `(t, 0)`, with `f s 0 = 0` for `s` near `t` and `D(f t)_0 = 0`.
Put `A = ∂ₛ D(f s)_0 |_{s = t}`, `B = D²(f t)_0` and `H w = A w + B (w, w) / 2`, and suppose that
`B (w, w) ≠ 0` for `w ≠ 0` and that `A + B (w, ·)` is invertible at every zero `w` of `H`.

Then there are `r > 0`, with the closed ball of radius `r` inside any prescribed neighbourhood `V`
of `0`, and `C` such that every zero `y` of `f s` in that ball satisfies `‖y‖ ≤ C |s - t|` for `s`
near `t`, so that `0` is the only zero of `f t` there. Moreover, for every `ε > 0` and every
`s ≠ t` near `t`, some `φ` maps the zeros of `H` bijectively onto the zeros of `f s` in the ball,
with `φ w` within `ε |s - t|` of `(s - t) w` and `D(f s)` invertible at `φ w`. -/
theorem exists_pos_setOf_apply_eq_zero_transcritical [FiniteDimensional ℝ E]
    (hf : ContDiffAt ℝ 2 (uncurry f) (t, 0)) (h0 : ∀ᶠ s in 𝓝 t, f s 0 = 0)
    (hD : fderiv ℝ (f t) 0 = 0) (hB : ∀ w ≠ 0, fderiv ℝ (fderiv ℝ (f t)) 0 w w ≠ 0)
    (hH : ∀ w, deriv (fun s ↦ fderiv ℝ (f s) 0) t w +
        (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ (f t)) 0 w w = 0 →
      (deriv (fun s ↦ fderiv ℝ (f s) 0) t + fderiv ℝ (fderiv ℝ (f t)) 0 w).IsInvertible)
    {V : Set E} (hV : V ∈ 𝓝 0) :
    ∃ r > 0, closedBall 0 r ⊆ V ∧ {y ∈ closedBall 0 r | f t y = 0} = {0} ∧
      ∃ C, (∀ᶠ s in 𝓝 t, ∀ y ∈ closedBall (0 : E) r, f s y = 0 → ‖y‖ ≤ C * |s - t|) ∧
      ∀ ε > 0, ∀ᶠ s in 𝓝[≠] t, ∃ φ : E → E,
        BijOn φ {w | deriv (fun s ↦ fderiv ℝ (f s) 0) t w +
            (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ (f t)) 0 w w = 0}
          {y ∈ closedBall 0 r | f s y = 0} ∧
        ∀ w, deriv (fun s ↦ fderiv ℝ (f s) 0) t w +
            (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ (f t)) 0 w w = 0 →
          ‖φ w - (s - t) • w‖ ≤ ε * |s - t| ∧ (fderiv ℝ (f s) (φ w)).IsInvertible := by
  set A := deriv (fun s ↦ fderiv ℝ (f s) 0) t
  set B := fderiv ℝ (fderiv ℝ (f t)) 0
  have hBs : ∀ v w, B v w = B w v := (hf.uncurry_left).isSymmSndFDerivAt (by simp)
  have hbox := fun η (hη : 0 < η) ↦ exists_pos_norm_fderiv_sub_le hf h0 hD hη
  obtain ⟨μ, hμ, hμB⟩ := exists_pos_mul_norm_sq_le hB
  obtain ⟨C, hC⟩ : ∃ C, C = 4 * ‖A‖ / μ + 1 := ⟨_, rfl⟩
  have hC1 : 1 ≤ C := by
    rw [hC]
    linarith [show 0 ≤ 4 * ‖A‖ / μ by positivity]
  -- The radius `r`, inside `V` and below the box of the a priori bound.
  obtain ⟨ρ₀, hρ₀, hbox₀⟩ := hbox (μ / 4) (by positivity)
  obtain ⟨r', hr', hr'V⟩ := Metric.mem_nhds_iff.1 hV
  obtain ⟨r, hr0, hrr', hrρ⟩ : ∃ r > 0, r < r' ∧ r < ρ₀ :=
    ⟨min (r' / 2) (ρ₀ / 2), lt_min (by positivity) (by positivity),
      (min_le_left _ _).trans_lt (by linarith), (min_le_right _ _).trans_lt (by linarith)⟩
  have hprio : ∀ s, |s - t| < ρ₀ → ∀ y ∈ closedBall (0 : E) r, f s y = 0 →
      ‖y‖ ≤ C * |s - t| := fun s hs y hy hfy ↦ hC ▸
    norm_le_of_apply_eq_zero hBs hμ hμB hbox₀ hs ((mem_closedBall_zero_iff.1 hy).trans_lt hrρ) hfy
  refine ⟨r, hr0, (closedBall_subset_ball hrr').trans hr'V, ?_, C, ?_, fun ε hε ↦ ?_⟩
  · -- At `s = t` the bound forces `y = 0`.
    ext y
    simp only [mem_ofPred_eq, mem_singleton_iff]
    refine ⟨fun ⟨hy, hfy⟩ ↦ by simpa using hprio t (by simpa using hρ₀) y hy hfy, ?_⟩
    rintro rfl
    exact ⟨mem_closedBall_self hr0.le, (hbox₀ t 0 (by simpa using hρ₀) (by simpa using hρ₀)).1⟩
  · filter_upwards [Metric.ball_mem_nhds t hρ₀] with s hs
    exact hprio s (by simpa [Real.dist_eq] using hs)
  -- Rescale by `σ = s - t`, on the ball of radius `C + 1` containing the zeros of `H`.
  obtain ⟨κ, hκ, hκψ⟩ := exists_pos_bijOn_rescale hBs hH hbox (R := C + 1) (by linarith)
    (fun w hw ↦ by linarith [norm_le_of_add_eq_zero hμ hμB hw, hC]) hε
  have hκ' : 0 < min (min κ (r / (C + 1))) ρ₀ := lt_min (lt_min hκ (by positivity)) hρ₀
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds t hκ')] with
    s hst hs
  have hσ : s - t ≠ 0 := sub_ne_zero.2 hst
  have hσκ : |s - t| < min (min κ (r / (C + 1))) ρ₀ := by simpa [Real.dist_eq] using hs
  simp only [lt_min_iff] at hσκ
  obtain ⟨ψ, hψ, hψp⟩ := hκψ (s - t) hσ hσκ.1.1
  rw [add_sub_cancel] at hψ hψp
  have hscale := bijOn_smul_setOf_apply_eq_zero (E := E) (f := f) (s := s) hσ
    (by rw [← le_div_iff₀ (by linarith)]; exact hσκ.1.2.le) (le_add_of_nonneg_right zero_le_one)
    (hprio s hσκ.2)
  refine ⟨((s - t) • ·) ∘ ψ, hscale.comp hψ, fun w hw ↦ ⟨?_, (hψp w hw).2⟩⟩
  rw [Function.comp_apply, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_comm, ← dist_eq_norm]
  exact mul_le_mul_of_nonneg_right (hψp w hw).1 (abs_nonneg _)

end TauCeti
