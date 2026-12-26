/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.Bilinear
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.InverseFunctionTheorem.Zeros
import TauCeti.Analysis.Normed.Module.Ball.Rescale.Basic
import TauCeti.Analysis.Normed.Module.QuadraticMap
import TauCeti.Dynamics.FixedPoints.Persistence
import TauCeti.Logic.Equiv.Set
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Transcritical bifurcations of the zeros of a one-parameter family of maps

Let `f s : E → F` be a one-parameter family of maps from a finite-dimensional real normed space
`E` to a real normed space `F`, jointly `C²` near `(t, 0)`, with the trivial zero `f s 0 = 0` for
every `s` near `t`, and suppose that the derivative `D(f t)_0` vanishes. Write

`A = ∂ₛ D(f s)_0 |_{s = t}`, `B = D²(f t)_0`, `H w = A w + B (w, w) / 2`,

so that `f s y = (s - t) A y + B (y, y) / 2` up to a remainder that is `o((|s - t| + ‖y‖) ‖y‖)`.
Suppose that `B (w, w) ≠ 0` for every `w ≠ 0`, and that `DH(w) = A + B (w, ·)` is invertible at
every zero `w` of `H`. Then the zeros of `f s` near `0` are, to first order, the points
`(s - t) w` for the zeros `w` of `H` (`TauCeti.exists_pos_setOf_apply_eq_zero_transcritical`):
there is a radius `r > 0`, inside any prescribed neighbourhood of `0`, and a constant `C` such that

* for `s` near `t`, every zero `y` of `f s` with `‖y‖ ≤ r` satisfies `‖y‖ ≤ C |s - t|`; in
  particular `0` is the only zero of `f t` in the ball;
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
slightly larger ball are in bijection with them, by the persistence of nondegenerate zeros under
small `C¹` perturbations (`IsCompact.exists_pos_forall_exists_equiv_sep_eq_zero`). The
nonvanishing of `B (w, w)` for `w ≠ 0`, which gives `‖B (w, w)‖ ≥ μ ‖w‖²` for some `μ > 0`, gives
the a priori bound `‖y‖ ≤ C |s - t|` on the zeros of `f s`, which places every zero of `f s` in
the ball of radius `r` at a point `σ w` with `w` in that larger ball.

## A trivial zero of an endomorphism family, with the signs of the Jacobians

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

* `TauCeti.exists_pos_setOf_apply_eq_zero_transcritical`: the zeros of `f s` near a transcritical
  point are, to first order, `(s - t)` times the zeros of `H`.
* `TauCeti.exists_mem_nhds_setOf_apply_eq_zero_transcritical`: the zeros of a family `f s : E → E`
  near a trivial zero `x₀` with vanishing derivative and definite quadratic part, with the signs of
  the Jacobians at them.

## References

* M. Golubitsky and D. G. Schaeffer, *Singularities and Groups in Bifurcation Theory, Vol. I*,
  Applied Mathematical Sciences 51, Springer, 1985, Chapter II (the transcritical bifurcation).
* K. R. Meyer, *Generic bifurcation of periodic points*, Trans. Amer. Math. Soc. 149 (1970),
  95–107 (the bifurcation of a fixed point of an area-preserving map at a third root of unity).
* M. G. Crandall and P. H. Rabinowitz, *Bifurcation from simple eigenvalues*, J. Funct. Anal. 8
  (1971), 321–340, for the transcritical bifurcation from a trivial branch of zeros.
-/

public section

section

open Filter Function Metric Set
open scoped Topology

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

variable {f : ℝ → E → F} {t : ℝ}

/-- **The linearization of `(s, y) ↦ D(f s)_y` at a transcritical point.** If `(s, y) ↦ f s y` is
`C²` at `(t, 0)` and `D(f t)_0 = 0`, then for every `η > 0`, on a box around `(t, 0)`, the slice
`f s` is differentiable at `y` and `D(f s)_y` is within `η (|s - t| + ‖y‖)` of
`(s - t) A + B (y, ·)`. -/
private theorem exists_pos_norm_fderiv_sub_le (hf : ContDiffAt ℝ 2 (uncurry f) (t, 0))
    (h0 : ∀ᶠ s in 𝓝 t, f s 0 = 0) (hD : fderiv ℝ (f t) 0 = 0) {η : ℝ} (hη : 0 < η) :
    ∃ ρ > 0, ∀ s y, |s - t| < ρ → ‖y‖ < ρ → f s 0 = 0 ∧ DifferentiableAt ℝ (f s) y ∧
      ‖fderiv ℝ (f s) y - ((s - t) • deriv (fun s ↦ fderiv ℝ (f s) 0) t +
        fderiv ℝ (fderiv ℝ (f t)) 0 y)‖ ≤ η * (|s - t| + ‖y‖) := by
  set G : ℝ × E → E →L[ℝ] F := fun p ↦ fderiv ℝ (f p.1) p.2
  -- The slices `fun y ↦ uncurry f (s, y)` of `uncurry f` are the maps `f s`.
  obtain ⟨G', hG⟩ : ∃ G', HasFDerivAt G G' (t, 0) := by
    have h := hasFDerivAt_fderiv_slice_right hf
    simp only [uncurry_apply_pair] at h
    exact ⟨_, h⟩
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
    simpa only [comp_def, uncurry_apply_pair, id_eq] using
      (hp.differentiableAt (by norm_num)).comp p.2
        (DifferentiableAt.prodMk (differentiableAt_const p.1) (differentiableAt_id (x := p.2)))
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
private theorem norm_apply_sub_le {B : E →L[ℝ] E →L[ℝ] F} {A : E →L[ℝ] F}
    (hB : ∀ v w, B v w = B w v) {η ρ s : ℝ} (hη : 0 ≤ η) {y : E} (hs : |s - t| < ρ) (hy : ‖y‖ < ρ)
    (hbox : ∀ s y, |s - t| < ρ → ‖y‖ < ρ → f s 0 = 0 ∧ DifferentiableAt ℝ (f s) y ∧
      ‖fderiv ℝ (f s) y - ((s - t) • A + B y)‖ ≤ η * (|s - t| + ‖y‖)) :
    ‖f s y - ((s - t) • A) y - (2⁻¹ : ℝ) • B y y‖ ≤ η * (|s - t| + ‖y‖) * ‖y‖ := by
  -- The mean value inequality on the ball of radius `‖y‖`, where the derivative of the remainder
  -- is at most `η (|s - t| + ‖y‖)`.
  have hder (z : E) (hz : z ∈ closedBall (0 : E) ‖y‖) :
      HasFDerivWithinAt (fun z ↦ f s z - ((s - t) • A) z - (2⁻¹ : ℝ) • B z z)
        (fderiv ℝ (f s) z - (s - t) • A - B z) (closedBall 0 ‖y‖) z := by
    have hz' : ‖z‖ < ρ := (mem_closedBall_zero_iff.1 hz).trans_lt hy
    exact ((((hbox s z hs hz').2.1.hasFDerivAt.sub ((s - t) • A).hasFDerivAt)).sub
      (B.hasFDerivAt_inv_two_smul_apply_self_of_symm hB z)).hasFDerivWithinAt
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
private theorem rescale_estimates {B : E →L[ℝ] E →L[ℝ] F} {A : E →L[ℝ] F}
    (hB : ∀ v w, B v w = B w v) {η ρ R σ : ℝ} (hη : 0 ≤ η) (hR : 0 ≤ R) (hσ : σ ≠ 0)
    (hσρ : |σ| * (R + 1) < ρ)
    (hbox : ∀ s y, |s - t| < ρ → ‖y‖ < ρ → f s 0 = 0 ∧ DifferentiableAt ℝ (f s) y ∧
      ‖fderiv ℝ (f s) y - ((s - t) • A + B y)‖ ≤ η * (|s - t| + ‖y‖)) {w : E} (hw : ‖w‖ ≤ R) :
    HasFDerivAt (fun w ↦ (σ ^ 2)⁻¹ • f (t + σ) (σ • w))
        (σ⁻¹ • fderiv ℝ (f (t + σ)) (σ • w)) w ∧
      ‖σ⁻¹ • fderiv ℝ (f (t + σ)) (σ • w) - (A + B w)‖ ≤ η * (1 + R) ∧
      ‖(σ ^ 2)⁻¹ • f (t + σ) (σ • w) - (A w + (2⁻¹ : ℝ) • B w w)‖ ≤ η * (1 + R) * R := by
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
    have heq : (σ ^ 2)⁻¹ • f (t + σ) (σ • w) - (A w + (2⁻¹ : ℝ) • B w w) =
        (σ ^ 2)⁻¹ • (f (t + σ) (σ • w) - (σ • A) (σ • w) - (2⁻¹ : ℝ) • B (σ • w) (σ • w)) := by
      simp only [smul_apply, map_smul, smul_sub]
      match_scalars <;> field_simp
    rw [heq, norm_smul, norm_inv, norm_pow, Real.norm_eq_abs]
    calc (|σ| ^ 2)⁻¹ * ‖f (t + σ) (σ • w) - (σ • A) (σ • w) - (2⁻¹ : ℝ) • B (σ • w) (σ • w)‖
        ≤ (|σ| ^ 2)⁻¹ * (η * (|σ| + |σ| * ‖w‖) * (|σ| * ‖w‖)) := by gcongr
      _ = η * (1 + ‖w‖) * ‖w‖ := by field_simp
      _ ≤ η * (1 + R) * R := by gcongr

/-- **The a priori bound.** If the diagonal of `B` grows like `μ ‖w‖²`, then on the box of
`TauCeti.exists_pos_norm_fderiv_sub_le` for `η = μ / 4`, every zero `y` of `f s` has
`‖y‖ ≤ (4 ‖A‖ / μ + 1) |s - t|`. -/
private theorem norm_le_of_apply_eq_zero {B : E →L[ℝ] E →L[ℝ] F} {A : E →L[ℝ] F}
    (hB : ∀ v w, B v w = B w v) {μ ρ s : ℝ} (hμ : 0 < μ) (hμB : ∀ w, μ * ‖w‖ ^ 2 ≤ ‖B w w‖)
    (hbox : ∀ s y, |s - t| < ρ → ‖y‖ < ρ → f s 0 = 0 ∧ DifferentiableAt ℝ (f s) y ∧
      ‖fderiv ℝ (f s) y - ((s - t) • A + B y)‖ ≤ μ / 4 * (|s - t| + ‖y‖))
    {y : E} (hs : |s - t| < ρ) (hy : ‖y‖ < ρ) (hfy : f s y = 0) :
    ‖y‖ ≤ (4 * ‖A‖ / μ + 1) * |s - t| := by
  have h := norm_apply_sub_le hB (by positivity) hs hy hbox
  rw [hfy, zero_sub] at h
  -- `μ ‖y‖² / 2 ≤ ‖B (y, y) / 2‖ ≤ ‖A‖ |s - t| ‖y‖ + μ (|s - t| + ‖y‖) ‖y‖ / 4`.
  have h₁ : ‖(2⁻¹ : ℝ) • B y y‖ ≤ ‖A‖ * |s - t| * ‖y‖ + μ / 4 * (|s - t| + ‖y‖) * ‖y‖ := by
    have hA : ‖((s - t) • A) y‖ ≤ ‖A‖ * |s - t| * ‖y‖ := by
      rw [smul_apply, norm_smul, Real.norm_eq_abs]
      nlinarith [A.le_opNorm y, abs_nonneg (s - t)]
    have := norm_sub_le (-((s - t) • A) y - (2⁻¹ : ℝ) • B y y) (-((s - t) • A) y)
    simp only [sub_sub_cancel_left, norm_neg] at this
    linarith
  have h₂ : μ / 2 * ‖y‖ ^ 2 ≤ ‖(2⁻¹ : ℝ) • B y y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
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
private theorem norm_le_of_add_eq_zero {B : E →L[ℝ] E →L[ℝ] F} {A : E →L[ℝ] F} {μ : ℝ}
    (hμ : 0 < μ) (hμB : ∀ w, μ * ‖w‖ ^ 2 ≤ ‖B w w‖) {w : E}
    (hw : A w + (2⁻¹ : ℝ) • B w w = 0) : ‖w‖ ≤ 4 * ‖A‖ / μ := by
  have h₁ : ‖(2⁻¹ : ℝ) • B w w‖ ≤ ‖A‖ * ‖w‖ := by
    rw [eq_neg_of_add_eq_zero_right hw, norm_neg]
    exact A.le_opNorm w
  have h₂ : μ / 2 * ‖w‖ ^ 2 ≤ ‖(2⁻¹ : ℝ) • B w w‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
    linarith [hμB w]
  rcases (norm_nonneg w).eq_or_lt with hw0 | hw0
  · rw [← hw0]
    positivity
  rw [le_div_iff₀ hμ]
  nlinarith [norm_nonneg A]

/-- **Persistence of the zeros of `H` for the rescaled maps.** If the zeros of `H` are
nondegenerate and lie in the open ball of radius `R`, then for every `ε > 0` and every small
`σ ≠ 0`, the zeros of `w ↦ f (t + σ) (σ w)` in the closed ball of radius `R` are matched bijectively
with those of `H`, each within `ε` of its partner, with `D(f (t + σ))` invertible at `σ` times
it. -/
private theorem exists_pos_bijOn_rescale [FiniteDimensional ℝ E] {B : E →L[ℝ] E →L[ℝ] F}
    {A : E →L[ℝ] F} (hB : ∀ v w, B v w = B w v)
    (hH : ∀ w, A w + (2⁻¹ : ℝ) • B w w = 0 → (A + B w).IsInvertible)
    (hbox : ∀ η > 0, ∃ ρ > 0, ∀ s y, |s - t| < ρ → ‖y‖ < ρ → f s 0 = 0 ∧
      DifferentiableAt ℝ (f s) y ∧ ‖fderiv ℝ (f s) y - ((s - t) • A + B y)‖ ≤ η * (|s - t| + ‖y‖))
    {R : ℝ} (hR : 0 < R) (hZR : ∀ w, A w + (2⁻¹ : ℝ) • B w w = 0 → ‖w‖ < R) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ κ > 0, ∀ σ ≠ 0, |σ| < κ → ∃ ψ : E → E,
      BijOn ψ {w | A w + (2⁻¹ : ℝ) • B w w = 0} {w ∈ closedBall 0 R | f (t + σ) (σ • w) = 0} ∧
      ∀ w, A w + (2⁻¹ : ℝ) • B w w = 0 →
        dist (ψ w) w ≤ ε ∧ (fderiv ℝ (f (t + σ)) (σ • ψ w)).IsInvertible := by
  -- The persistence of the zeros of `H` in the closed ball of radius `R`.
  have hHd (w : E) : HasFDerivAt (fun w ↦ A w + (2⁻¹ : ℝ) • B w w) (A + B w) w :=
    A.hasFDerivAt.add (B.hasFDerivAt_inv_two_smul_apply_self_of_symm hB w)
  have hHfd : fderiv ℝ (fun w ↦ A w + (2⁻¹ : ℝ) • B w w) = fun w ↦ A + B w :=
    funext fun w ↦ (hHd w).fderiv
  set Z := {w ∈ closedBall (0 : E) R | A w + (2⁻¹ : ℝ) • B w w = 0}
  have hwZ (w : E) (hw : A w + (2⁻¹ : ℝ) • B w w = 0) : w ∈ Z :=
    ⟨mem_closedBall_zero_iff.2 (hZR w hw).le, hw⟩
  have hZ : Z = {w | A w + (2⁻¹ : ℝ) • B w w = 0} :=
    Set.ext fun w ↦ ⟨fun h ↦ h.2, hwZ w⟩
  obtain ⟨δ, hδ, hpers⟩ :=
    (isCompact_closedBall (0 : E) R).exists_pos_forall_exists_equiv_sep_eq_zero
      (fun w _ ↦ (hHd w).continuousAt.continuousWithinAt)
      (fun w _ hw ↦ ⟨by rw [interior_closedBall _ hR.ne', mem_ball_zero_iff]; exact hZR w hw,
        by rw [hHfd]; exact (continuous_const.add B.continuous).continuousAt,
        by rw [hHfd]; exact hH w hw⟩) hε
  -- The rescaled maps are `δ`-close to `H` in `C¹` on the ball, for `σ` small.
  obtain ⟨η, hη0, hηδ₁, hηδ₂⟩ : ∃ η > 0, η * (1 + R) ≤ δ ∧ η * (1 + R) * R ≤ δ := by
    have h1R : 0 < 1 + R := by linarith
    have hη : 0 < δ / (1 + R) ^ 2 := by positivity
    -- `δ = η (1 + R) + η (1 + R) R` for `η = δ / (1 + R) ^ 2`, with both terms positive.
    have hδη : δ / (1 + R) ^ 2 * (1 + R) * (1 + R) = δ := by field_simp
    exact ⟨_, hη, by nlinarith [mul_pos (mul_pos hη h1R) hR], by nlinarith [mul_pos hη h1R]⟩
  obtain ⟨ρ, hρ, hboxρ⟩ := hbox η hη0
  refine ⟨ρ / (R + 1), by positivity, fun σ hσ hσκ ↦ ?_⟩
  have hσρ : |σ| * (R + 1) < ρ := by rwa [lt_div_iff₀ (by positivity)] at hσκ
  have hest (w : E) (hw : w ∈ closedBall (0 : E) R) :=
    rescale_estimates hB hη0.le hR.le hσ hσρ hboxρ (mem_closedBall_zero_iff.1 hw)
  obtain ⟨hnd, e, he⟩ := hpers (fun w ↦ (σ ^ 2)⁻¹ • f (t + σ) (σ • w))
    (fun w hw ↦ (hest w hw).1.differentiableAt) (fun w hw ↦ (hest w hw).2.2.trans hηδ₂)
    (fun w hw ↦ by rw [(hest w hw).1.fderiv, hHfd]; exact (hest w hw).2.1.trans hηδ₁)
  -- Extend the bijection `e` between the zeros to a map `ψ : E → E`.
  obtain ⟨ψ, hψe⟩ : ∃ ψ : E → E, ∀ w : Z, ψ w = e w :=
    ⟨Function.extend Subtype.val (fun w ↦ (e w : E)) id, Subtype.val_injective.extend_apply _ _⟩
  have hψ := Equiv.bijOn_of_coe_eq e fun w ↦ (hψe w).symm
  -- The zeros of `σ⁻² f (t + σ) (σ w)` are those of `f (t + σ) (σ w)`.
  have hset : {w ∈ closedBall (0 : E) R | (σ ^ 2)⁻¹ • f (t + σ) (σ • w) = 0} =
      {w ∈ closedBall (0 : E) R | f (t + σ) (σ • w) = 0} := by
    simp only [smul_eq_zero, inv_eq_zero, pow_eq_zero_iff two_ne_zero, hσ, false_or]
  rw [hset] at hψ
  rw [← hZ]
  refine ⟨ψ, hψ, fun w hw ↦ ?_⟩
  have hy := (e ⟨w, hwZ w hw⟩).property
  rw [hψe ⟨w, hwZ w hw⟩]
  refine ⟨he _, ?_⟩
  have h := (hnd _ hy.1 hy.2).2
  rwa [(hest _ hy.1).1.fderiv, ContinuousLinearMap.isInvertible_smul_iff (inv_ne_zero hσ)] at h

omit [NormedSpace ℝ F] in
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

/-- **The zeros near a transcritical point.** Let `f s : E → F` be a family of maps from a
finite-dimensional real normed space, jointly `C²` at `(t, 0)`, with `f s 0 = 0` for `s` near `t`
and `D(f t)_0 = 0`. Put `A = ∂ₛ D(f s)_0 |_{s = t}`, `B = D²(f t)_0` and
`H w = A w + B (w, w) / 2`, and suppose that `B (w, w) ≠ 0` for `w ≠ 0` and that `A + B (w, ·)` is
invertible at every zero `w` of `H`.

Then there are `r > 0`, with the closed ball of radius `r` inside any prescribed neighbourhood `V`
of `0`, and `C` such that every zero `y` of `f s` in that ball satisfies `‖y‖ ≤ C |s - t|` for `s`
near `t`, so that `0` is the only zero of `f t` there. Moreover, for every `ε > 0` and every
`s ≠ t` near `t`, some `φ` maps the zeros of `H` bijectively onto the zeros of `f s` in the ball,
with `φ w` within `ε |s - t|` of `(s - t) w` and `D(f s)` invertible at `φ w`. -/
theorem exists_pos_setOf_apply_eq_zero_transcritical [FiniteDimensional ℝ E]
    (hf : ContDiffAt ℝ 2 (uncurry f) (t, 0)) (h0 : ∀ᶠ s in 𝓝 t, f s 0 = 0)
    (hD : fderiv ℝ (f t) 0 = 0) (hB : ∀ w ≠ 0, fderiv ℝ (fderiv ℝ (f t)) 0 w w ≠ 0)
    (hH : ∀ w, deriv (fun s ↦ fderiv ℝ (f s) 0) t w +
        (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ (f t)) 0 w w = 0 →
      (deriv (fun s ↦ fderiv ℝ (f s) 0) t + fderiv ℝ (fderiv ℝ (f t)) 0 w).IsInvertible)
    {V : Set E} (hV : V ∈ 𝓝 0) :
    ∃ r > 0, closedBall 0 r ⊆ V ∧ {y ∈ closedBall 0 r | f t y = 0} = {0} ∧
      ∃ C, (∀ᶠ s in 𝓝 t, ∀ y ∈ closedBall (0 : E) r, f s y = 0 → ‖y‖ ≤ C * |s - t|) ∧
      ∀ ε > 0, ∀ᶠ s in 𝓝[≠] t, ∃ φ : E → E,
        BijOn φ {w | deriv (fun s ↦ fderiv ℝ (f s) 0) t w +
            (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ (f t)) 0 w w = 0}
          {y ∈ closedBall 0 r | f s y = 0} ∧
        ∀ w, deriv (fun s ↦ fderiv ℝ (f s) 0) t w +
            (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ (f t)) 0 w w = 0 →
          ‖φ w - (s - t) • w‖ ≤ ε * |s - t| ∧ (fderiv ℝ (f s) (φ w)).IsInvertible := by
  set A := deriv (fun s ↦ fderiv ℝ (f s) 0) t
  set B := fderiv ℝ (fderiv ℝ (f t)) 0
  have hBs : ∀ v w, B v w = B w v := (hf.uncurry_left).isSymmSndFDerivAt (by simp)
  have hbox := fun η (hη : 0 < η) ↦ exists_pos_norm_fderiv_sub_le hf h0 hD hη
  -- The diagonal of `B` grows quadratically, as an anisotropic quadratic map.
  obtain ⟨μ, hμ, hμB⟩ := QuadraticMap.Anisotropic.exists_pos_mul_norm_sq_le
    (Q := LinearMap.BilinMap.toQuadraticMap (ContinuousLinearMap.toLinearMap₁₂ B))
    (fun w hw ↦ by_contra fun h ↦ hB w h (by simpa using hw))
    ((show Continuous fun w ↦ B w w by fun_prop).congr fun w ↦ by simp)
  replace hμB (w : E) : μ * ‖w‖ ^ 2 ≤ ‖B w w‖ := by simpa using hμB w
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

end

open Filter Function Metric Set Topology
open scoped Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {f : ℝ → E → E} {t : ℝ} {x₀ : E} {M : E →L[ℝ] E} {Q : E →L[ℝ] E →L[ℝ] E}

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
    have hm := (((s - t) • M).hasFDerivAt.add
      (Q.hasFDerivAt_inv_two_smul_apply_self_of_symm hQs (y - x₀))).comp y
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
  filter_upwards [((hdiff.and (eventually_norm_sub_le hdiff hA h0 hD hη)).and
      (eventually_norm_fderiv_sub_le hA hD hη)).forall_mem_closedBall_add_smul R] with s hs w hw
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
  (hasFDerivAt_id w).sub (M.hasFDerivAt.add (Q.hasFDerivAt_inv_two_smul_apply_self_of_symm hQs w))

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
