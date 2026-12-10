/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Topology.OpenPartialHomeomorph.IsImage
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TauCeti.Analysis.Complex.LeviForm.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Complex.NegLogOneSubNormSq
import TauCeti.Analysis.Complex.QuadraticLeviForm
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
import TauCeti.Topology.Compactification.OnePoint.Nhds

/-!
# The Siegel domain and the Cayley transform of the ball

For a complex normed space `E`, the *Siegel domain* is the open set
`𝔖 = {(u, v) ∈ E × ℂ | ρ(u, v) > 0}` cut out by the height function `ρ(u, v) = Im v - ‖u‖²`.
The *Cayley transform*

`C(w', wₙ) = ((1 - wₙ)⁻¹ • w', i (1 + wₙ) / (1 - wₙ))`

is an analytic isomorphism from `{wₙ ≠ 1}` onto `{v ≠ -i}`, with inverse
`C⁻¹(u, v) = ((2 i / (v + i)) • u, (v - i) / (v + i))`. Here points `w = (w', wₙ)` of the source
live in `WithLp 2 (E × ℂ)`, whose norm is `‖w‖² = ‖w'‖² + ‖wₙ‖²`. The key identity is

`ρ(C(w)) = (1 - ‖w‖²) / ‖1 - wₙ‖²`,

so `C` maps the open unit ball onto `𝔖`, the unit sphere minus the point `b₀ = (0, 1)` onto the
boundary `{ρ = 0}`, and the closed ball minus `b₀` onto the closure `{ρ ≥ 0}`; the point `b₀` goes
to infinity. For finite-dimensional `E`, sending `b₀` to `∞` extends `C` to a homeomorphism from
the closed unit ball onto the closure of `𝔖` in the one-point compactification of `E × ℂ`.

For `E = ℂⁿ⁻¹` with its Euclidean norm, `WithLp 2 (E × ℂ)` is `ℂⁿ` and the open unit ball is the
bounded model of complex hyperbolic `n`-space; the Siegel domain is its unbounded model, in which
the stabiliser of the boundary point `b₀` acts by affine maps, including the Heisenberg
translations and the rotations `(u, v) ↦ (A u, v)` for unitary `A`, which preserve `ρ`, and the
dilations `(u, v) ↦ (s u, s² v)`, which multiply it by `s²`. For
`E = 0` the transform is the classical map `w ↦ i (1 + w) / (1 - w)` from the unit disc onto the
upper half-plane.

When `E` is a complex inner product space, `-log ρ` is a Kähler potential on `𝔖`. Since
`-log ρ(C(w)) = -log (1 - ‖w‖²) + log ‖1 - wₙ‖²` and `log ‖1 - wₙ‖²` is pluriharmonic, `C` carries
the Kähler form `i ∂\bar∂ (-log ρ)` of `𝔖` to the Kähler form `-i ∂\bar∂ log (1 - ‖w‖²)` of the
ball.

## Main definitions

* `TauCeti.siegelHeight`: the height function `ρ(u, v) = Im v - ‖u‖²`.
* `TauCeti.siegelDomain E`: the Siegel domain `{ρ > 0}` in `E × ℂ`.
* `TauCeti.siegelCayley`: the Cayley transform, as an open partial homeomorphism from
  `WithLp 2 (E × ℂ)` to `E × ℂ` with source `{wₙ ≠ 1}` and target `{v ≠ -i}`.
* `TauCeti.ballHomeomorphSiegelDomain`: its restriction, a homeomorphism from the open unit ball
  onto the Siegel domain.
* `TauCeti.siegelCayleyOnePoint`: the Cayley transform with values in the one-point
  compactification `OnePoint (E × ℂ)`, sending `b₀` to `∞`.
* `TauCeti.closedBallHomeomorphClosureSiegelDomain`: for finite-dimensional `E`, its restriction,
  a homeomorphism from the closed unit ball onto the closure of the Siegel domain in
  `OnePoint (E × ℂ)`.

## Main results

* `TauCeti.siegelHeight_siegelCayley`: `ρ(C(w)) = (1 - ‖w‖²) / ‖1 - wₙ‖²`.
* `TauCeti.one_sub_norm_sq_siegelCayley_symm`: `1 - ‖C⁻¹(p)‖² = 4 ρ(p) / ‖v + i‖²`.
* `TauCeti.siegelCayley_image_ball`, `TauCeti.siegelCayley_image_sphere_sdiff` and
  `TauCeti.siegelCayley_image_closedBall_sdiff`: the images of the open ball, of the sphere minus
  `b₀` and of the closed ball minus `b₀`.
* `TauCeti.closure_siegelDomain` and `TauCeti.frontier_siegelDomain`: the closure `{ρ ≥ 0}` and
  the boundary `{ρ = 0}` of the Siegel domain.
* `TauCeti.analyticOnNhd_siegelCayley` and `TauCeti.analyticOnNhd_siegelCayley_symm`: the
  transform and its inverse are analytic, so `C` is a biholomorphism from the ball onto `𝔖`.
* `TauCeti.tendsto_siegelCayley_nhdsWithin_source` and
  `TauCeti.tendsto_siegelCayley_symm_cobounded`: `C` sends `b₀` to infinity, and `C⁻¹` sends
  infinity in `{ρ ≥ 0}` to `b₀`.
* `TauCeti.continuousOn_siegelCayleyOnePoint`, `TauCeti.injOn_siegelCayleyOnePoint` and
  `TauCeti.siegelCayleyOnePoint_image_closedBall`: the extension to the closed ball is continuous
  and injective, with image the closure of the Siegel domain when `E` is finite-dimensional.
* `TauCeti.leviForm_neg_log_siegelHeight_apply`: for a complex inner product space `E`, the Levi
  form of `-log ρ`, the Hermitian metric of the Kähler form `i ∂\bar∂ (-log ρ)` of `𝔖`, in closed
  form.
* `TauCeti.leviForm_neg_log_siegelHeight_siegelCayley`: the Cayley transform pulls the Levi form
  of `-log ρ` back to the Levi form of `-log (1 - ‖w‖²)`, so the Kähler forms `i ∂\bar∂ (-log ρ)` on
  `𝔖` and `-i ∂\bar∂ log (1 - ‖w‖²)` on the ball correspond.

## References

* W. M. Goldman, *Complex Hyperbolic Geometry*, Oxford University Press, 1999.
* G. Baldi and E. Ullmo, *Special subvarieties of non-arithmetic ball quotients and Hodge theory*,
  Ann. of Math. (2) 197 (2023), §2.
* N. Mok, *Projective algebraicity of minimal compactifications of complex-hyperbolic space forms
  of finite volume*, in *Perspectives in Analysis, Geometry, and Topology*, Progr. Math. 296,
  Birkhäuser, 2012.
-/

public section

open Complex Filter Metric Set Topology WithLp
open scoped OnePoint

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E]

/-! ### The Siegel domain -/

/-- The height function `ρ(u, v) = Im v - ‖u‖²` of the Siegel domain. -/
def siegelHeight (p : E × ℂ) : ℝ := p.2.im - ‖p.1‖ ^ 2

@[simp]
theorem siegelHeight_mk (u : E) (v : ℂ) : siegelHeight (u, v) = v.im - ‖u‖ ^ 2 := (rfl)

theorem siegelHeight_def (p : E × ℂ) : siegelHeight p = p.2.im - ‖p.1‖ ^ 2 := (rfl)

@[fun_prop]
theorem continuous_siegelHeight : Continuous (siegelHeight : E × ℂ → ℝ) :=
  (continuous_im.comp continuous_snd).sub (continuous_fst.norm.pow 2)

variable (E) in
/-- The Siegel domain `{(u, v) ∈ E × ℂ | Im v > ‖u‖²}`, the unbounded model of the unit ball of
`WithLp 2 (E × ℂ)`. -/
def siegelDomain : Set (E × ℂ) := {p | 0 < siegelHeight p}

@[simp]
theorem mem_siegelDomain {p : E × ℂ} : p ∈ siegelDomain E ↔ 0 < siegelHeight p := Iff.rfl

theorem isOpen_siegelDomain : IsOpen (siegelDomain E) :=
  isOpen_lt continuous_const continuous_siegelHeight

/-- Moving up vertically raises the height: `ρ(u, v + i t) = ρ(u, v) + t`. -/
theorem siegelHeight_add_I_mul (p : E × ℂ) (t : ℝ) :
    siegelHeight (p + (0, I * t)) = siegelHeight p + t := by
  simp only [siegelHeight_def, Prod.fst_add, Prod.snd_add, add_zero, add_im, mul_im, I_re,
    ofReal_im, mul_zero, I_im, ofReal_re, one_mul, zero_add]
  ring

/-- The closure of the Siegel domain is `{ρ ≥ 0}`. -/
theorem closure_siegelDomain : closure (siegelDomain E) = {p | 0 ≤ siegelHeight p} := by
  refine subset_antisymm (closure_minimal (fun p (hp : 0 < siegelHeight p) ↦ hp.le)
    (isClosed_le continuous_const continuous_siegelHeight)) fun p hp ↦ ?_
  -- `p` is the limit of `p + (0, i t)` as `t → 0⁺`, which lie in the domain.
  have hlim : Tendsto (fun t : ℝ ↦ p + (0, I * t)) (𝓝 0) (𝓝 p) := by
    have : Continuous fun t : ℝ ↦ p + (0, I * t) := by fun_prop
    simpa [Prod.mk_zero_zero] using this.tendsto 0
  replace hlim := hlim.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  refine mem_closure_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ ?_)
  simp only [mem_siegelDomain, siegelHeight_add_I_mul]
  exact add_pos_of_nonneg_of_pos hp ht

private theorem setOf_siegelHeight_nonneg_sdiff_siegelDomain :
    {p : E × ℂ | 0 ≤ siegelHeight p} \ siegelDomain E = {p | siegelHeight p = 0} := by
  ext p
  simp only [Set.mem_sdiff, mem_ofPred_eq, mem_siegelDomain, not_lt]
  exact ⟨fun h ↦ le_antisymm h.2 h.1, fun h ↦ ⟨h.ge, h.le⟩⟩

/-- The boundary of the Siegel domain is `{ρ = 0}`. -/
theorem frontier_siegelDomain : frontier (siegelDomain E) = {p | siegelHeight p = 0} := by
  rw [frontier, closure_siegelDomain, isOpen_siegelDomain.interior_eq,
    setOf_siegelHeight_nonneg_sdiff_siegelDomain]

/-! ### The Cayley transform -/

variable [NormedSpace ℂ E]

/-- The denominator `v + i` of the inverse transform is nonzero on its target `{v ≠ -i}`. -/
private theorem add_I_ne_zero_of_ne_neg_I {v : ℂ} (hv : v ≠ -I) : v + I ≠ 0 :=
  add_eq_zero_iff_eq_neg.not.mpr hv

private theorem analyticAt_siegelCayley_toFun {w : WithLp 2 (E × ℂ)} (hw : w.snd ≠ 1) :
    AnalyticAt ℂ (fun w : WithLp 2 (E × ℂ) ↦
      ((1 - w.snd)⁻¹ • w.fst, I * (1 + w.snd) / (1 - w.snd))) w := by
  have hs : AnalyticAt ℂ (fun w : WithLp 2 (E × ℂ) ↦ w.snd) w := (sndL 2 ℂ E ℂ).analyticAt w
  have hf : AnalyticAt ℂ (fun w : WithLp 2 (E × ℂ) ↦ w.fst) w := (fstL 2 ℂ E ℂ).analyticAt w
  have h1 : 1 - w.snd ≠ 0 := sub_ne_zero_of_ne hw.symm
  exact (((analyticAt_const.sub hs).inv h1).smul hf).prod
    ((analyticAt_const.mul (analyticAt_const.add hs)).div (analyticAt_const.sub hs) h1)

private theorem analyticAt_siegelCayley_invFun {p : E × ℂ} (hp : p.2 ≠ -I) :
    AnalyticAt ℂ (fun p : E × ℂ ↦
      toLp 2 ((2 * I / (p.2 + I)) • p.1, (p.2 - I) / (p.2 + I))) p := by
  have hs : AnalyticAt ℂ (fun p : E × ℂ ↦ p.2) p := analyticAt_snd
  have hf : AnalyticAt ℂ (fun p : E × ℂ ↦ p.1) p := analyticAt_fst
  have h1 : p.2 + I ≠ 0 := add_I_ne_zero_of_ne_neg_I hp
  exact (prodContinuousLinearEquiv 2 ℂ E ℂ).symm.analyticAt _ |>.comp
    (((analyticAt_const.div (hs.add analyticAt_const) h1).smul hf).prod
      ((hs.sub analyticAt_const).div (hs.add analyticAt_const) h1))

/-- The Cayley transform `C(w', wₙ) = ((1 - wₙ)⁻¹ • w', i (1 + wₙ) / (1 - wₙ))` from
`WithLp 2 (E × ℂ)` to `E × ℂ`, as an open partial homeomorphism from `{wₙ ≠ 1}` onto
`{v ≠ -i}`, with inverse `C⁻¹(u, v) = ((2 i / (v + i)) • u, (v - i) / (v + i))`. It maps the open
unit ball onto the Siegel domain (`TauCeti.siegelCayley_image_ball`). -/
noncomputable def siegelCayley : OpenPartialHomeomorph (WithLp 2 (E × ℂ)) (E × ℂ) where
  toFun w := ((1 - w.snd)⁻¹ • w.fst, I * (1 + w.snd) / (1 - w.snd))
  invFun p := toLp 2 ((2 * I / (p.2 + I)) • p.1, (p.2 - I) / (p.2 + I))
  source := {w | w.snd ≠ 1}
  target := {p | p.2 ≠ -I}
  map_source' w hw := fun h ↦
    I_mul_one_add_div_one_sub_add_I_ne_zero hw (eq_neg_iff_add_eq_zero.mp h)
  map_target' p hp := by
    have h1 := add_I_ne_zero_of_ne_neg_I hp
    simp only [mem_ofPred_eq, toLp_snd]
    rw [ne_comm, ← sub_ne_zero, one_sub_sub_I_div_add_I h1]
    exact div_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) h1
  left_inv' w hw := by
    have h1 : 1 - w.snd ≠ 0 := sub_ne_zero_of_ne (Ne.symm hw)
    refine (WithLp.ext_iff 2).2 (Prod.ext ?_ (sub_I_div_add_I_I_mul_one_add_div_one_sub hw))
    simp only [ofLp_fst, I_mul_one_add_div_one_sub_add_I hw, smul_smul]
    rw [show 2 * I / (2 * I / (1 - w.snd)) * (1 - w.snd)⁻¹ = 1 by field_simp, one_smul]
  right_inv' p hp := by
    have h1 := add_I_ne_zero_of_ne_neg_I hp
    refine Prod.ext ?_ ?_
    · simp only [toLp_fst, toLp_snd, one_sub_sub_I_div_add_I h1, smul_smul]
      rw [inv_mul_cancel₀ (div_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) h1), one_smul]
    · exact I_mul_one_add_sub_I_div_add_I_div_one_sub h1
  open_source := isOpen_ne_fun (WithLp.continuous_snd 2 E ℂ) continuous_const
  open_target := isOpen_ne_fun continuous_snd continuous_const
  continuousOn_toFun := fun _ hw ↦
    (analyticAt_siegelCayley_toFun hw).continuousAt.continuousWithinAt
  continuousOn_invFun := fun _ hp ↦
    (analyticAt_siegelCayley_invFun hp).continuousAt.continuousWithinAt

@[simp]
theorem siegelCayley_apply (w : WithLp 2 (E × ℂ)) :
    siegelCayley w = ((1 - w.snd)⁻¹ • w.fst, I * (1 + w.snd) / (1 - w.snd)) := (rfl)

@[simp]
theorem siegelCayley_symm_apply (p : E × ℂ) :
    siegelCayley.symm p = toLp 2 ((2 * I / (p.2 + I)) • p.1, (p.2 - I) / (p.2 + I)) := (rfl)

@[simp]
theorem siegelCayley_source :
    (siegelCayley : OpenPartialHomeomorph (WithLp 2 (E × ℂ)) (E × ℂ)).source =
      {w | w.snd ≠ 1} := (rfl)

@[simp]
theorem siegelCayley_target :
    (siegelCayley : OpenPartialHomeomorph (WithLp 2 (E × ℂ)) (E × ℂ)).target =
      {p | p.2 ≠ -I} := (rfl)

/-- A point lies in the source of the Cayley transform exactly when `wₙ ≠ 1`. -/
theorem mem_siegelCayley_source {w : WithLp 2 (E × ℂ)} :
    w ∈ siegelCayley.source ↔ w.snd ≠ 1 := Iff.rfl

/-- A point lies in the target of the Cayley transform exactly when `v ≠ -i`. -/
theorem mem_siegelCayley_target {p : E × ℂ} : p ∈ siegelCayley.target ↔ p.2 ≠ -I := Iff.rfl

/-- The centre of the ball goes to the point `(0, i)` of height `1`. -/
theorem siegelCayley_zero : siegelCayley (0 : WithLp 2 (E × ℂ)) = (0, I) := by
  simp

/-- The point `(0, i)` of height `1` goes back to the centre of the ball. -/
theorem siegelCayley_symm_zero_I : siegelCayley.symm ((0 : E), I) = 0 := by
  simp

/-- **The height of the Cayley transform**: `ρ(C(w)) = (1 - ‖w‖²) / ‖1 - wₙ‖²`. Both sides vanish
when `wₙ = 1`. -/
theorem siegelHeight_siegelCayley (w : WithLp 2 (E × ℂ)) :
    siegelHeight (siegelCayley w) = (1 - ‖w‖ ^ 2) / ‖1 - w.snd‖ ^ 2 := by
  have him : (I * (1 + w.snd) / (1 - w.snd)).im = (1 - ‖w.snd‖ ^ 2) / ‖1 - w.snd‖ ^ 2 := by
    simpa [← sub_eq_add_neg, normSq_eq_norm_sq] using im_I_mul_sub_div_add 1 (-w.snd)
  rw [siegelCayley_apply, siegelHeight_mk, him, norm_smul, norm_inv, prod_norm_sq_eq_of_L2]
  field_simp
  ring

/-- The inverse Cayley transform scales the height: `1 - ‖C⁻¹(u, v)‖² = 4 ρ(u, v) / ‖v + i‖²`. -/
theorem one_sub_norm_sq_siegelCayley_symm {p : E × ℂ} (hp : p.2 ≠ -I) :
    1 - ‖siegelCayley.symm p‖ ^ 2 = 4 * siegelHeight p / ‖p.2 + I‖ ^ 2 := by
  have h1 := add_I_ne_zero_of_ne_neg_I hp
  have key := siegelHeight_siegelCayley (siegelCayley.symm p)
  rw [siegelCayley.right_inv (mem_siegelCayley_target.2 hp)] at key
  have hden : 1 - (siegelCayley.symm p).snd = 2 * I / (p.2 + I) := by
    rw [siegelCayley_symm_apply, toLp_snd, one_sub_sub_I_div_add_I h1]
  rw [hden, norm_div, norm_mul, Complex.norm_two, norm_I] at key
  have hn : ‖p.2 + I‖ ≠ 0 := norm_ne_zero_iff.mpr h1
  rw [key]
  field_simp
  ring

/-- The open unit ball lies in the source `{wₙ ≠ 1}` of the Cayley transform. -/
theorem ball_subset_siegelCayley_source :
    ball (0 : WithLp 2 (E × ℂ)) 1 ⊆ siegelCayley.source :=
  fun w hw ↦ mem_siegelCayley_source.2 fun h ↦ by
    have := (WithLp.norm_snd_le E w).trans_lt (mem_ball_zero_iff.mp hw)
    simp [h] at this

/-- The closed Siegel domain `{ρ ≥ 0}` lies in the target `{v ≠ -i}` of the Cayley transform. -/
theorem setOf_siegelHeight_nonneg_subset_siegelCayley_target :
    {p : E × ℂ | 0 ≤ siegelHeight p} ⊆ siegelCayley.target := fun p hp ↦ by
  rw [mem_ofPred_eq, siegelHeight_def, sub_nonneg] at hp
  exact mem_siegelCayley_target.2 fun h ↦
    add_I_ne_zero_of_im_nonneg ((sq_nonneg _).trans hp) (by rw [h, neg_add_cancel])

/-- The Siegel domain lies in the target `{v ≠ -i}` of the Cayley transform. -/
theorem siegelDomain_subset_siegelCayley_target : siegelDomain E ⊆ siegelCayley.target :=
  fun _ hp ↦ setOf_siegelHeight_nonneg_subset_siegelCayley_target (by
    rw [mem_ofPred_eq]
    exact le_of_lt hp)

/-- The denominator `‖1 - wₙ‖²` of the height identity is positive on the source. -/
private theorem norm_one_sub_snd_sq_pos {w : WithLp 2 (E × ℂ)} (hw : w ∈ siegelCayley.source) :
    0 < ‖1 - w.snd‖ ^ 2 := by
  have : 1 - w.snd ≠ 0 := sub_ne_zero_of_ne (mem_siegelCayley_source.1 hw).symm
  positivity

/-- The Cayley transform maps a point `w` of its source into the closed Siegel domain exactly
when `w` lies in the closed unit ball. -/
theorem siegelCayley_isImage_closedBall :
    siegelCayley.IsImage (closedBall (0 : WithLp 2 (E × ℂ)) 1) {p | 0 ≤ siegelHeight p} :=
  fun w hw ↦ by
    have h1 := norm_one_sub_snd_sq_pos hw
    simp only [mem_ofPred_eq, siegelHeight_siegelCayley, mem_closedBall_zero_iff]
    rw [le_div_iff₀ h1, zero_mul, sub_nonneg, sq_le_one_iff₀ (norm_nonneg w)]

/-- The Cayley transform maps a point `w` of its source into the Siegel domain exactly when `w`
lies in the open unit ball. -/
theorem siegelCayley_isImage_ball :
    siegelCayley.IsImage (ball (0 : WithLp 2 (E × ℂ)) 1) (siegelDomain E) :=
  fun w hw ↦ by
    have h1 := norm_one_sub_snd_sq_pos hw
    simp only [mem_siegelDomain, siegelHeight_siegelCayley, mem_ball_zero_iff,
      div_pos_iff_of_pos_right h1, sub_pos]
    rw [sq_lt_one_iff₀ (norm_nonneg w)]

/-- The Cayley transform maps a point `w` of its source to the boundary `{ρ = 0}` of the Siegel
domain exactly when `w` lies on the unit sphere. -/
theorem siegelCayley_isImage_sphere :
    siegelCayley.IsImage (sphere (0 : WithLp 2 (E × ℂ)) 1) {p | siegelHeight p = 0} := by
  have := (siegelCayley_isImage_closedBall (E := E)).diff siegelCayley_isImage_ball
  rwa [closedBall_sdiff_ball, setOf_siegelHeight_nonneg_sdiff_siegelDomain] at this

/-- **The Cayley transform maps the open unit ball onto the Siegel domain.** -/
theorem siegelCayley_image_ball :
    siegelCayley '' ball (0 : WithLp 2 (E × ℂ)) 1 = siegelDomain E := by
  have := (siegelCayley_isImage_ball (E := E)).image_eq
  rwa [inter_eq_right.mpr ball_subset_siegelCayley_source,
    inter_eq_right.mpr siegelDomain_subset_siegelCayley_target] at this

/-- The inverse Cayley transform maps the Siegel domain onto the open unit ball. -/
theorem siegelCayley_symm_image_siegelDomain :
    siegelCayley.symm '' siegelDomain E = ball (0 : WithLp 2 (E × ℂ)) 1 := by
  have := (siegelCayley_isImage_ball (E := E)).symm_image_eq
  rwa [inter_eq_right.mpr ball_subset_siegelCayley_source,
    inter_eq_right.mpr siegelDomain_subset_siegelCayley_target] at this

/-- A point of the closed unit ball lies in the source of the Cayley transform exactly when it is
not the boundary point `b₀ = (0, 1)`. -/
theorem mem_siegelCayley_source_iff_ne {w : WithLp 2 (E × ℂ)} (hw : ‖w‖ ≤ 1) :
    w ∈ siegelCayley.source ↔ w ≠ toLp 2 (0, 1) := by
  rw [mem_siegelCayley_source]
  refine ⟨fun h h' ↦ h (by simp [h']), fun h h' ↦ h ?_⟩
  have hw' := prod_norm_sq_eq_of_L2 w
  rw [h', norm_one] at hw'
  have : ‖w.fst‖ ^ 2 ≤ 0 := by nlinarith [norm_nonneg w]
  have hfst : w.fst = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg w.fst])
  exact (WithLp.ext_iff 2).2 (Prod.ext hfst h')

/-- On a subset `S` of the closed unit ball, the source of the Cayley transform is `S` minus
`b₀ = (0, 1)`. -/
private theorem siegelCayley_source_inter_of_subset_closedBall {S : Set (WithLp 2 (E × ℂ))}
    (hS : S ⊆ closedBall 0 1) : siegelCayley.source ∩ S = S \ {toLp 2 (0, 1)} := by
  ext w
  simp only [mem_inter_iff, Set.mem_sdiff, mem_singleton_iff]
  refine and_comm.trans (and_congr_right fun h ↦ ?_)
  exact mem_siegelCayley_source_iff_ne (mem_closedBall_zero_iff.mp (hS h))

/-- The Cayley transform maps the closed unit ball minus `b₀ = (0, 1)` onto the closed Siegel
domain `{ρ ≥ 0}`. -/
theorem siegelCayley_image_closedBall_sdiff :
    siegelCayley '' (closedBall (0 : WithLp 2 (E × ℂ)) 1 \ {toLp 2 (0, 1)}) =
      {p | 0 ≤ siegelHeight p} := by
  have := (siegelCayley_isImage_closedBall (E := E)).image_eq
  rwa [inter_eq_right.mpr setOf_siegelHeight_nonneg_subset_siegelCayley_target,
    siegelCayley_source_inter_of_subset_closedBall subset_rfl] at this

/-- The Cayley transform maps the unit sphere minus `b₀ = (0, 1)` onto the boundary `{ρ = 0}` of
the Siegel domain. -/
theorem siegelCayley_image_sphere_sdiff :
    siegelCayley '' (sphere (0 : WithLp 2 (E × ℂ)) 1 \ {toLp 2 (0, 1)}) =
      {p | siegelHeight p = 0} := by
  have := (siegelCayley_isImage_sphere (E := E)).image_eq
  rwa [inter_eq_right.mpr fun p hp ↦ setOf_siegelHeight_nonneg_subset_siegelCayley_target
      (le_of_eq (Eq.symm hp)),
    siegelCayley_source_inter_of_subset_closedBall sphere_subset_closedBall] at this

/-- The Cayley transform restricts to a homeomorphism from the open unit ball onto the Siegel
domain. -/
noncomputable def ballHomeomorphSiegelDomain :
    ball (0 : WithLp 2 (E × ℂ)) 1 ≃ₜ siegelDomain E :=
  siegelCayley.homeomorphOfImageSubsetSource ball_subset_siegelCayley_source
    siegelCayley_image_ball

@[simp]
theorem coe_ballHomeomorphSiegelDomain_apply (w : ball (0 : WithLp 2 (E × ℂ)) 1) :
    (ballHomeomorphSiegelDomain w : E × ℂ) = siegelCayley (w : WithLp 2 (E × ℂ)) := (rfl)

@[simp]
theorem coe_ballHomeomorphSiegelDomain_symm_apply (p : siegelDomain E) :
    (ballHomeomorphSiegelDomain.symm p : WithLp 2 (E × ℂ)) = siegelCayley.symm (p : E × ℂ) := (rfl)

/-! ### Analyticity -/

/-- The Cayley transform is analytic on its source `{wₙ ≠ 1}`. -/
theorem analyticOnNhd_siegelCayley :
    AnalyticOnNhd ℂ (siegelCayley : WithLp 2 (E × ℂ) → E × ℂ) siegelCayley.source :=
  fun _ hw ↦ analyticAt_siegelCayley_toFun (mem_siegelCayley_source.1 hw)

/-- The inverse Cayley transform is analytic on its source `{v ≠ -i}`. -/
theorem analyticOnNhd_siegelCayley_symm :
    AnalyticOnNhd ℂ (siegelCayley.symm : E × ℂ → WithLp 2 (E × ℂ)) siegelCayley.target :=
  fun _ hp ↦ analyticAt_siegelCayley_invFun (mem_siegelCayley_target.1 hp)

/-! ### Behaviour at the boundary point `b₀ = (0, 1)` -/

/-- The Cayley transform sends the boundary point `b₀ = (0, 1)` to infinity: it tends to infinity
as `w` approaches `b₀` within its source. -/
theorem tendsto_siegelCayley_nhdsWithin_source :
    Tendsto siegelCayley (𝓝[siegelCayley.source] (toLp 2 ((0 : E), (1 : ℂ))))
      (Bornology.cobounded (E × ℂ)) := by
  have hsnd : Tendsto (fun w : WithLp 2 (E × ℂ) ↦ w.snd)
      (𝓝[siegelCayley.source] (toLp 2 ((0 : E), (1 : ℂ)))) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun w hw ↦ hw⟩
    simpa using ((WithLp.continuous_snd 2 E ℂ).tendsto (toLp 2 ((0 : E), (1 : ℂ)))).mono_left
      nhdsWithin_le_nhds
  have h := tendsto_I_mul_one_add_div_one_sub_nhdsNE_one.comp hsnd
  rw [Bornology.cobounded_prod, coprod_eq_prod_top_sup_top_prod]
  exact (tendsto_prod_iff'.mpr ⟨tendsto_top, h⟩).mono_right le_sup_right

/-- The inverse Cayley transform sends infinity in the closed Siegel domain to the boundary
point `b₀ = (0, 1)`. -/
theorem tendsto_siegelCayley_symm_cobounded :
    Tendsto siegelCayley.symm (Bornology.cobounded (E × ℂ) ⊓ 𝓟 {p | 0 ≤ siegelHeight p})
      (𝓝 (toLp 2 ((0 : E), (1 : ℂ)))) := by
  set F := Bornology.cobounded (E × ℂ) ⊓ 𝓟 {p | 0 ≤ siegelHeight p}
  have hF : ∀ᶠ p in F, 0 ≤ siegelHeight p := eventually_inf_principal.mpr (.of_forall fun _ ↦ id)
  -- On `{ρ ≥ 0}` we have `‖u‖² ≤ Im v ≤ ‖v‖`, so `‖(u, v)‖ ≤ ‖v‖ + 1` and `v` tends to infinity.
  have hv : Tendsto (fun p : E × ℂ ↦ p.2) F (Bornology.cobounded ℂ) := by
    refine tendsto_norm_atTop_iff_cobounded.mp (tendsto_atTop_mono' F ?_
      ((tendsto_atTop_add_const_right _ (-1) tendsto_norm_cobounded_atTop).mono_left inf_le_left))
    filter_upwards [hF] with p hp
    rw [siegelHeight_def, sub_nonneg] at hp
    have hu : ‖p.1‖ ≤ ‖p.2‖ + 1 := by
      nlinarith [im_le_norm p.2, norm_nonneg p.1, norm_nonneg p.2]
    have := max_le hu (le_add_of_nonneg_right zero_le_one : ‖p.2‖ ≤ ‖p.2‖ + 1)
    rw [Prod.norm_def]
    linarith
  -- Hence the second coordinate `(v - i) / (v + i)` of `C⁻¹(u, v)` tends to `1`.
  have hsnd : Tendsto (fun p ↦ (siegelCayley.symm p).snd) F (𝓝 1) :=
    (tendsto_sub_I_div_add_I_cobounded.comp hv).congr fun p ↦ by
      simp
  -- Since `C⁻¹(u, v)` lies in the closed ball, `‖C⁻¹(u, v)'‖² ≤ 1 - ‖(v - i) / (v + i)‖² → 0`.
  have hfst : Tendsto (fun p ↦ (siegelCayley.symm p).fst) F (𝓝 0) := by
    have hlim : Tendsto (fun p ↦ 1 - ‖(siegelCayley.symm p).snd‖ ^ 2) F (𝓝 0) := by
      simpa [-siegelCayley_symm_apply] using (hsnd.norm.pow 2).const_sub 1
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ ↦ by positivity)
      ?_ (by simpa [-siegelCayley_symm_apply] using hlim.sqrt))
    filter_upwards [hF] with p hp
    refine Real.le_sqrt_of_sq_le ?_
    have hball := one_sub_norm_sq_siegelCayley_symm
      (setOf_siegelHeight_nonneg_subset_siegelCayley_target hp)
    have hnonneg : 0 ≤ 4 * siegelHeight p / ‖p.2 + I‖ ^ 2 := by positivity
    rw [prod_norm_sq_eq_of_L2] at hball
    linarith
  have := (prod_continuous_toLp 2 E ℂ).tendsto ((0 : E), (1 : ℂ)) |>.comp (hfst.prodMk_nhds hsnd)
  exact this.congr fun p ↦ by rw [Function.comp_apply, ← ofLp_fst, ← ofLp_snd, toLp_ofLp]

/-! ### The extension to the closed ball -/

open scoped Classical in
/-- The Cayley transform extended to all of `WithLp 2 (E × ℂ)` with values in the one-point
compactification of `E × ℂ`, sending the boundary point `b₀ = (0, 1)` to `∞`. On the closed unit
ball it is continuous and injective (`TauCeti.continuousOn_siegelCayleyOnePoint`,
`TauCeti.injOn_siegelCayleyOnePoint`), and for finite-dimensional `E` it is a homeomorphism onto
the closure of the Siegel domain (`TauCeti.closedBallHomeomorphClosureSiegelDomain`). -/
noncomputable def siegelCayleyOnePoint (w : WithLp 2 (E × ℂ)) : OnePoint (E × ℂ) :=
  if w = toLp 2 (0, 1) then ∞ else (siegelCayley w : OnePoint (E × ℂ))

@[simp]
theorem siegelCayleyOnePoint_toLp_zero_one :
    siegelCayleyOnePoint (toLp 2 ((0 : E), (1 : ℂ))) = ∞ := by
  simp [siegelCayleyOnePoint]

/-- Away from `b₀ = (0, 1)`, the extended Cayley transform is the Cayley transform. -/
theorem siegelCayleyOnePoint_of_ne {w : WithLp 2 (E × ℂ)} (hw : w ≠ toLp 2 (0, 1)) :
    siegelCayleyOnePoint w = (siegelCayley w : OnePoint (E × ℂ)) := by
  simp [siegelCayleyOnePoint, hw]

/-- The extended Cayley transform is continuous on the closed unit ball. -/
theorem continuousOn_siegelCayleyOnePoint :
    ContinuousOn siegelCayleyOnePoint (closedBall (0 : WithLp 2 (E × ℂ)) 1) := by
  intro w hw
  rcases eq_or_ne w (toLp 2 (0, 1)) with rfl | hne
  · -- At `b₀`, the transform tends to infinity from within its source.
    rw [← continuousWithinAt_sdiff_self, ContinuousWithinAt, siegelCayleyOnePoint_toLp_zero_one]
    have hsub : closedBall (0 : WithLp 2 (E × ℂ)) 1 \ {toLp 2 (0, 1)} ⊆ siegelCayley.source :=
      fun x hx ↦ (mem_siegelCayley_source_iff_ne (mem_closedBall_zero_iff.mp hx.1)).2 hx.2
    have hlim := (tendsto_siegelCayley_nhdsWithin_source (E := E)).mono_left
      (nhdsWithin_mono _ hsub)
    refine (tendsto_coe_infty_of_tendsto_cobounded hlim).congr'
      (eventually_nhdsWithin_of_forall fun x hx ↦ ?_)
    exact (siegelCayleyOnePoint_of_ne hx.2).symm
  · -- Away from `b₀`, it agrees near `w` with the continuous map `C`.
    have hsrc := (mem_siegelCayley_source_iff_ne (mem_closedBall_zero_iff.mp hw)).2 hne
    refine ContinuousAt.continuousWithinAt ?_
    refine ((OnePoint.continuous_coe.continuousAt).comp (siegelCayley.continuousAt hsrc)).congr ?_
    filter_upwards [isOpen_ne.mem_nhds hne] with x hx
    exact (siegelCayleyOnePoint_of_ne hx).symm

/-- The extended Cayley transform is injective on the closed unit ball. -/
theorem injOn_siegelCayleyOnePoint :
    InjOn siegelCayleyOnePoint (closedBall (0 : WithLp 2 (E × ℂ)) 1) := by
  intro x hx y hy h
  have hsrc {z : WithLp 2 (E × ℂ)} (hz : z ∈ closedBall 0 1) (hne : z ≠ toLp 2 (0, 1)) :=
    (mem_siegelCayley_source_iff_ne (mem_closedBall_zero_iff.mp hz)).2 hne
  rcases eq_or_ne x (toLp 2 (0, 1)) with rfl | hx'
  · by_contra hne
    rw [siegelCayleyOnePoint_toLp_zero_one, siegelCayleyOnePoint_of_ne (Ne.symm hne)] at h
    exact OnePoint.coe_ne_infty _ h.symm
  rcases eq_or_ne y (toLp 2 (0, 1)) with rfl | hy'
  · rw [siegelCayleyOnePoint_toLp_zero_one, siegelCayleyOnePoint_of_ne hx'] at h
    exact absurd h (OnePoint.coe_ne_infty _)
  rw [siegelCayleyOnePoint_of_ne hx', siegelCayleyOnePoint_of_ne hy'] at h
  exact siegelCayley.injOn (hsrc hx hx') (hsrc hy hy') (OnePoint.coe_injective h)

/-- On the open unit ball, the extended Cayley transform is the Cayley transform, so it maps the
ball onto the Siegel domain. -/
theorem siegelCayleyOnePoint_image_ball :
    siegelCayleyOnePoint '' ball (0 : WithLp 2 (E × ℂ)) 1 =
      ((↑) : E × ℂ → OnePoint (E × ℂ)) '' siegelDomain E := by
  rw [← siegelCayley_image_ball, image_image]
  refine image_congr fun w hw ↦ siegelCayleyOnePoint_of_ne fun h ↦ ?_
  have := mem_ball_zero_iff.mp hw
  simp [h] at this

private theorem isCompact_closedBall_withLp [FiniteDimensional ℂ E] :
    IsCompact (closedBall (0 : WithLp 2 (E × ℂ)) 1) := by
  have := FiniteDimensional.proper ℂ (WithLp 2 (E × ℂ))
  exact isCompact_closedBall 0 1

/-- For finite-dimensional `E`, the extended Cayley transform maps the closed unit ball onto the
closure of the Siegel domain in the one-point compactification of `E × ℂ`. -/
theorem siegelCayleyOnePoint_image_closedBall [FiniteDimensional ℂ E] :
    siegelCayleyOnePoint '' closedBall (0 : WithLp 2 (E × ℂ)) 1 =
      closure (((↑) : E × ℂ → OnePoint (E × ℂ)) '' siegelDomain E) := by
  have := FiniteDimensional.proper ℂ E
  have hcl := closure_ball (0 : WithLp 2 (E × ℂ)) one_ne_zero
  refine subset_antisymm ?_ (closure_minimal ?_ ?_)
  · rw [← siegelCayleyOnePoint_image_ball, ← hcl]
    exact (hcl ▸ continuousOn_siegelCayleyOnePoint).image_closure
  · rw [← siegelCayleyOnePoint_image_ball]
    exact image_mono ball_subset_closedBall
  · exact (isCompact_closedBall_withLp.image_of_continuousOn
      continuousOn_siegelCayleyOnePoint).isClosed

/-- **The Cayley transform extends to the closed ball.** For finite-dimensional `E`, the extended
Cayley transform is a homeomorphism from the closed unit ball of `WithLp 2 (E × ℂ)` onto the
closure of the Siegel domain in the one-point compactification of `E × ℂ`, sending `b₀ = (0, 1)`
to `∞`. -/
noncomputable def closedBallHomeomorphClosureSiegelDomain [FiniteDimensional ℂ E] :
    closedBall (0 : WithLp 2 (E × ℂ)) 1 ≃ₜ
      closure (((↑) : E × ℂ → OnePoint (E × ℂ)) '' siegelDomain E) :=
  haveI := FiniteDimensional.proper ℂ E
  haveI : CompactSpace (closedBall (0 : WithLp 2 (E × ℂ)) 1) :=
    isCompact_iff_compactSpace.mp isCompact_closedBall_withLp
  Continuous.homeoOfEquivCompactToT2 (f := BijOn.equiv siegelCayleyOnePoint
    ⟨(mapsTo_image _ _).mono_right siegelCayleyOnePoint_image_closedBall.subset,
      injOn_siegelCayleyOnePoint, siegelCayleyOnePoint_image_closedBall.symm.subset⟩)
    ((continuousOn_iff_continuous_domRestrict.mp continuousOn_siegelCayleyOnePoint).subtype_mk _)

@[simp]
theorem coe_closedBallHomeomorphClosureSiegelDomain_apply [FiniteDimensional ℂ E]
    (w : closedBall (0 : WithLp 2 (E × ℂ)) 1) :
    (closedBallHomeomorphClosureSiegelDomain w : OnePoint (E × ℂ)) =
      siegelCayleyOnePoint (w : WithLp 2 (E × ℂ)) := (rfl)

/-! ### The Kähler potential of the Siegel domain -/

section InnerProductSpace

open ComplexConjugate

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- The height function is smooth when `F` is a complex inner product space. -/
theorem contDiff_siegelHeight {n : WithTop ℕ∞} : ContDiff ℝ n (siegelHeight : F × ℂ → ℝ) := by
  rw [show (siegelHeight : F × ℂ → ℝ) = fun p ↦ p.2.im - ‖p.1‖ ^ 2 from funext siegelHeight_def]
  exact (imCLM.contDiff.comp contDiff_snd).sub ((contDiff_norm_sq ℂ).comp contDiff_fst)

/-- The complex-linear extension of the real differential of `ρ` at `(u, v)`, twice its
`(1, 0)`-part `∂ρ`, is `(a, s) ↦ -(i s + 2 ⟪u, a⟫)`. -/
private theorem extendRCLike_fderiv_siegelHeight (p x : F × ℂ) :
    StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ siegelHeight p) x =
      -(I * x.2 + 2 * inner ℂ p.1 x.1) := by
  -- The real inner product of the underlying real inner product space is `Re ⟪v, w⟫_ℂ`.
  let := InnerProductSpace.complexToReal (G := F)
  have h : HasFDerivAt (siegelHeight : F × ℂ → ℝ)
      (imCLM.comp (ContinuousLinearMap.snd ℝ F ℂ) -
        (2 • innerSL ℝ p.1).comp (ContinuousLinearMap.fst ℝ F ℂ)) p := by
    rw [show (siegelHeight : F × ℂ → ℝ) = fun p ↦ p.2.im - ‖p.1‖ ^ 2 from
      funext siegelHeight_def]
    exact (imCLM.hasFDerivAt.comp p hasFDerivAt_snd).sub
      ((hasStrictFDerivAt_norm_sq p.1).hasFDerivAt.comp p hasFDerivAt_fst)
  rw [StrongDual.extendRCLike_apply, h.fderiv]
  apply Complex.ext <;> simp [real_inner_eq_re_inner, inner_smul_right]
  ring

/-- **The Levi form of the height function** is minus the inner product of the `F`-components:
`Im v` is pluriharmonic and the Levi form of `‖u‖²` is the inner product. -/
theorem leviForm_siegelHeight_apply (p x y : F × ℂ) :
    leviForm siegelHeight p x y = -inner ℂ x.1 y.1 := by
  have hre : ContDiffAt ℂ 2 (fun p : F × ℂ ↦ -I * p.2) p :=
    contDiffAt_const.mul contDiffAt_snd
  have hre' : ContDiffAt ℝ 2 (fun p : F × ℂ ↦ (-I * p.2).re) p :=
    reCLM.contDiff.contDiffAt.comp p (hre.restrict_scalars ℝ)
  have hnorm : ContDiffAt ℝ 2 (-fun p : F × ℂ ↦ ‖p.1‖ ^ 2) p :=
    ((contDiff_norm_sq ℂ).comp contDiff_fst).contDiffAt.neg
  have hsplit : (siegelHeight : F × ℂ → ℝ) =
      (fun p : F × ℂ ↦ (-I * p.2).re) + -fun p : F × ℂ ↦ ‖p.1‖ ^ 2 := by
    ext p
    simp [siegelHeight_def, sub_eq_add_neg]
  have hfst : leviForm (fun p : F × ℂ ↦ ‖p.1‖ ^ 2) p x y = inner ℂ x.1 y.1 := by
    have := leviForm_comp_apply (f := fun z : F ↦ ‖z‖ ^ 2) (g := Prod.fst) (b := p)
      (contDiff_norm_sq ℂ).contDiffAt contDiffAt_fst x y
    simpa [Function.comp_def, fderiv_fst, leviForm_norm_sq, innerₛₗ_apply_apply] using this
  rw [hsplit, leviForm_add hre' hnorm, leviForm_re_eq_zero hre, leviForm_neg]
  simp [hfst]

/-- **The Levi form of `-log ρ`** on the Siegel domain: at a point `p = (u, v)` with `ρ(p) > 0`,
`L(x, y) = ⟪a, a'⟫ / ρ + conj (i s + 2 ⟪u, a⟫) (i s' + 2 ⟪u, a'⟫) / (4 ρ²)` for
`x = (a, s)` and `y = (a', s')`. For `F = 0`, where the Siegel domain is the upper half-plane,
this is `conj s s' / (4 (Im v)²)`: the Riemannian metric `2 Re L(x, x)` of `i ∂\bar∂ (-log ρ)` is
`(dx² + dy²) / (2 y²)`, half of the Poincaré metric. -/
theorem leviForm_neg_log_siegelHeight_apply {p : F × ℂ} (hp : 0 < siegelHeight p)
    (x y : F × ℂ) :
    leviForm (fun p ↦ -Real.log (siegelHeight p)) p x y =
      inner ℂ x.1 y.1 / (siegelHeight p : ℂ) +
        conj (I * x.2 + 2 * inner ℂ p.1 x.1) * (I * y.2 + 2 * inner ℂ p.1 y.1) /
          (4 * (siegelHeight p : ℂ) ^ 2) := by
  set ρ := siegelHeight p
  have hφ : HasDerivAt (fun t : ℝ ↦ -Real.log t) (-ρ⁻¹) ρ := (Real.hasDerivAt_log hp.ne').neg
  have hφ₂ : iteratedDeriv 2 (fun t : ℝ ↦ -Real.log t) ρ = (ρ ^ 2)⁻¹ := by
    have heq : deriv (fun t : ℝ ↦ -Real.log t) =ᶠ[𝓝 ρ] fun t ↦ -t⁻¹ :=
      (eventually_gt_nhds hp).mono fun t ht ↦ ((Real.hasDerivAt_log ht.ne').neg).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    refine HasDerivAt.deriv (HasDerivAt.congr_of_eventuallyEq ?_ heq)
    simpa [Pi.neg_def] using (hasDerivAt_inv hp.ne').neg
  have h := leviForm_scalar_comp_apply (f := siegelHeight) (x := p)
    (Real.contDiffAt_log.2 hp.ne').neg contDiff_siegelHeight.contDiffAt x y
  simp only [Function.comp_def] at h
  rw [h, hφ.deriv, hφ₂, leviForm_siegelHeight_apply, extendRCLike_fderiv_siegelHeight,
    extendRCLike_fderiv_siegelHeight, map_neg]
  push_cast
  ring

/-- **The Cayley transform pulls back the Kähler form of the Siegel domain to that of the ball.**
For a complex inner product space `F` and `w` in the open unit ball of `WithLp 2 (F × ℂ)`, the Levi
form of `-log ρ` at `C(w)`, evaluated on the images of `v` and `v'` under the derivative of `C` at
`w`, is the Levi form of `-log (1 - ‖z‖²)` at `w` evaluated on `v` and `v'`. The two potentials
differ by the pluriharmonic function `log ‖1 - wₙ‖²`. -/
theorem leviForm_neg_log_siegelHeight_siegelCayley {w : WithLp 2 (F × ℂ)} (hw : ‖w‖ < 1)
    (v v' : WithLp 2 (F × ℂ)) :
    leviForm (fun p ↦ -Real.log (siegelHeight p)) (siegelCayley w)
        (fderiv ℂ siegelCayley w v) (fderiv ℂ siegelCayley w v') =
      leviForm (fun z ↦ -Real.log (1 - ‖z‖ ^ 2)) w v v' := by
  have hsrc : w ∈ siegelCayley.source :=
    ball_subset_siegelCayley_source (mem_ball_zero_iff.2 hw)
  have hpos : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have hn : 1 - w.snd ≠ 0 := sub_ne_zero_of_ne (mem_siegelCayley_source.1 hsrc).symm
  have hρ : 0 < siegelHeight (siegelCayley w) := by
    rw [siegelHeight_siegelCayley]
    positivity
  have hsnd : ContDiffAt ℂ 2 (fun z : WithLp 2 (F × ℂ) ↦ 1 - z.snd) w :=
    contDiffAt_const.sub (sndL 2 ℂ F ℂ).contDiff.contDiffAt
  have hpot : ContDiffAt ℝ 2 (fun z : WithLp 2 (F × ℂ) ↦ -Real.log (1 - ‖z‖ ^ 2)) w :=
    contDiffAt_neg_log_one_sub_norm_sq ℂ contDiffAt_id hw
  have hlog : ContDiffAt ℝ 2 (fun z : WithLp 2 (F × ℂ) ↦ Real.log (‖1 - z.snd‖ ^ 2)) w :=
    ((hsnd.restrict_scalars ℝ).norm_sq ℂ).log (by positivity)
  -- On the ball, the pulled-back potential is the potential plus `log ‖1 - zₙ‖²`.
  have heq : (fun p ↦ -Real.log (siegelHeight p)) ∘ siegelCayley =ᶠ[𝓝 w]
      (fun z : WithLp 2 (F × ℂ) ↦ -Real.log (1 - ‖z‖ ^ 2)) +
        fun z ↦ Real.log (‖1 - z.snd‖ ^ 2) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hw)] with z hz
    have hz' : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z, mem_ball_zero_iff.1 hz]
    have hzn : 1 - z.snd ≠ 0 := sub_ne_zero_of_ne
      (mem_siegelCayley_source.1 (ball_subset_siegelCayley_source hz)).symm
    rw [Function.comp_apply, siegelHeight_siegelCayley,
      Real.log_div hz'.ne' (pow_ne_zero 2 (norm_ne_zero_iff.2 hzn)), Pi.add_apply]
    ring
  -- Smoothness of `C` read off its formula, so that `F` need not be complete.
  have hC : ContDiffAt ℂ 2 (siegelCayley : WithLp 2 (F × ℂ) → F × ℂ) w := by
    have hs := (sndL 2 ℂ F ℂ).contDiff.contDiffAt (n := 2) (x := w)
    rw [show (siegelCayley : WithLp 2 (F × ℂ) → F × ℂ) = fun z ↦
      ((1 - z.snd)⁻¹ • z.fst, I * (1 + z.snd) / (1 - z.snd)) from funext siegelCayley_apply]
    exact (((contDiffAt_const.sub hs).inv hn).smul (fstL 2 ℂ F ℂ).contDiff.contDiffAt).prodMk
      ((contDiffAt_const.mul (contDiffAt_const.add hs)).div (contDiffAt_const.sub hs) hn)
  rw [← leviForm_comp_apply ((contDiff_siegelHeight.contDiffAt).log hρ.ne').neg hC,
    leviForm_congr_of_eventuallyEq heq,
    leviForm_add hpot hlog,
    leviForm_log_norm_sq_eq_zero hsnd hn, add_zero]

end InnerProductSpace

end TauCeti
