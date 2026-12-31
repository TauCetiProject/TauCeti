/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.InnerProductSpace.Projection.OrthogonalVector

/-!
# Behaviour at infinity from the decay of the derivative

Let `f` be a map from a real normed space `E`, differentiable outside a bounded set, whose
derivative decays like a power of `‖x‖`. This file integrates such a bound out to infinity.

* If `Df(x) = O(‖x‖ ^ (-τ - 1))` with `τ > 0`, and `E` is an inner product space of rank at least
  two, then `f` has a limit `a` at infinity, and `f(x) - a = O(‖x‖ ^ (-τ))`
  (`TauCeti.exists_isBigO_sub_rpow_of_isBigO_fderiv`). Along each ray this is the convergence of
  `∫^∞ ρ ^ (-τ - 1) dρ`; two rays are joined along a sphere of radius `r`, which costs
  `O(r · r ^ (-τ - 1))`. In dimension one the exterior of a ball is disconnected and the statement
  fails: the sign function on `ℝ ∖ {0}` has zero derivative and no limit.
* If `Df(x) = O(‖x‖ ^ (σ - 1))` with `σ > 0`, and `E` is proper, then `f(x) = O(‖x‖ ^ σ)`
  (`TauCeti.isBigO_rpow_of_isBigO_fderiv`), by integrating along rays from a fixed sphere.

The first two are used for maps whose derivative is close to a constant at infinity, such as the
change of coordinates between two asymptotically Euclidean coordinate systems, to recover the map
itself from its derivative up to a constant.

In the other direction, if a function of a real variable and its derivative both have limits at
`-∞`, or both at `+∞`, the limit of the derivative is `0`.

## Main results

* `TauCeti.exists_forall_norm_fderiv_le_of_isBigO`: differentiability near infinity and
  `Df(x) = O(‖x‖ ^ β)` as explicit bounds `‖Df(z)‖ ≤ C ‖z‖ ^ β` outside a ball, the hypotheses of
  the quantitative statements below.
* `TauCeti.norm_image_sub_le_of_norm_fderiv_le_rpow_ray`: the increment of `f` along a ray.
* `TauCeti.norm_image_sub_le_of_norm_fderiv_le_rpow_radial`: for `Df = O(‖x‖ ^ (-τ - 1))`, the
  increment `‖f z - f ((r / ‖z‖) z)‖ ≤ C / τ r ^ (-τ)` from the sphere of radius `r` out to `z`.
* `TauCeti.norm_image_sub_le_of_norm_fderiv_le_rpow_chord`: the increment of `f` along a chord of
  the sphere of radius `r` whose endpoints make a nonobtuse angle, in an inner product space.
* `TauCeti.norm_image_sub_le_of_norm_fderiv_le_rpow`: the quantitative form of the first statement,
  `‖f x - f y‖ ≤ C (2 / τ + 2 ^ (3 + τ)) r ^ (-τ)` for `‖x‖, ‖y‖ ≥ r`.
* `TauCeti.exists_isBigO_sub_rpow_of_isBigO_fderiv`: `f` converges at infinity at rate
  `‖x‖ ^ (-τ)`.
* `TauCeti.isBigO_rpow_of_isBigO_fderiv`: `f` grows at most like `‖x‖ ^ σ`.
* `TauCeti.eq_zero_of_tendsto_atBot_of_hasDerivAt`,
  `TauCeti.eq_zero_of_tendsto_atTop_of_hasDerivAt`: the limit of the derivative is `0`.
-/

public section

open Set Filter Asymptotics Bornology Metric
open scoped Topology RealInnerProductSpace

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ F]

section RealVariable

/-- If a function on the real line has a limit at `-∞` and its derivative has a limit there, the
limit of the derivative is `0`. -/
theorem eq_zero_of_tendsto_atBot_of_hasDerivAt {f f' : ℝ → F} {a b : F}
    (hd : ∀ᶠ x in atBot, HasDerivAt f (f' x) x)
    (hf : Tendsto f atBot (𝓝 a)) (hf' : Tendsto f' atBot (𝓝 b)) : b = 0 := by
  -- the increment `f x - f (x - 1)` tends both to `0` and to `b`
  have h₀ : Tendsto (fun x ↦ f x - f (x - 1)) atBot (𝓝 0) := by
    simpa [Function.comp_def, ← sub_eq_add_neg] using
      hf.sub (hf.comp (tendsto_atBot_add_const_right atBot (-1) tendsto_id))
  refine tendsto_nhds_unique (Metric.tendsto_nhds.2 fun ε hε ↦ ?_) h₀
  obtain ⟨X, hX⟩ := eventually_atBot.1
    (hd.and (hf'.eventually (Metric.closedBall_mem_nhds b (half_pos hε))))
  filter_upwards [eventually_le_atBot X] with x hx
  have h := (convex_Icc (x - 1) x).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun y ↦ f y - y • b) (f' := fun y ↦ f' y - b) (C := ε / 2)
    (fun y hy ↦ by
      simpa using ((hX y (hy.2.trans hx)).1.fun_sub
        ((hasDerivAt_id y).smul_const b)).hasDerivWithinAt)
    (fun y hy ↦ by simpa [dist_eq_norm] using (hX y (hy.2.trans hx)).2)
    (Set.left_mem_Icc.2 (by linarith)) (Set.right_mem_Icc.2 (by linarith))
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (le_of_eq_of_le ?_ h) (by simpa using half_lt_self hε)
  congr 1
  module

/-- If a function on the real line has a limit at `+∞` and its derivative has a limit there, the
limit of the derivative is `0`. -/
theorem eq_zero_of_tendsto_atTop_of_hasDerivAt {f f' : ℝ → F} {a b : F}
    (hd : ∀ᶠ x in atTop, HasDerivAt f (f' x) x)
    (hf : Tendsto f atTop (𝓝 a)) (hf' : Tendsto f' atTop (𝓝 b)) : b = 0 := by
  refine neg_eq_zero.1 (eq_zero_of_tendsto_atBot_of_hasDerivAt (f := fun x ↦ f (-x))
    (f' := fun x ↦ -f' (-x)) ?_ (hf.comp tendsto_neg_atBot_atTop)
    (hf'.comp tendsto_neg_atBot_atTop).neg)
  filter_upwards [tendsto_neg_atBot_atTop.eventually hd] with x hx
  simpa [Function.comp_def] using hx.scomp x (hasDerivAt_neg x)

end RealVariable

section NormedSpace

variable [NormedSpace ℝ E]

/-- **The increment of `f` along a ray.** If `‖Df(z)‖ ≤ C ‖z‖ ^ β` for `‖z‖ > R ≥ 0`, with
`β ≠ -1`, then along a unit vector `θ` and for `R < a ≤ b`,
`‖f (b θ) - f (a θ)‖ ≤ C (b ^ (β + 1) - a ^ (β + 1)) / (β + 1)`, the integral of the bound. -/
theorem norm_image_sub_le_of_norm_fderiv_le_rpow_ray {f : E → F} {C R β : ℝ} (hR : 0 ≤ R)
    (hβ : β ≠ -1) (hf : ∀ z : E, R < ‖z‖ → DifferentiableAt ℝ f z)
    (hC : ∀ z : E, R < ‖z‖ → ‖fderiv ℝ f z‖ ≤ C * ‖z‖ ^ β) {θ : E} (hθ : ‖θ‖ = 1) {a b : ℝ}
    (ha : R < a) (hab : a ≤ b) :
    ‖f (b • θ) - f (a • θ)‖ ≤ C * (b ^ (β + 1) - a ^ (β + 1)) / (β + 1) := by
  have hnorm : ∀ ρ, a ≤ ρ → ‖ρ • θ‖ = ρ := fun ρ hρ ↦ by
    rw [norm_smul, hθ, mul_one, Real.norm_of_nonneg (by linarith)]
  have hβ1 : β + 1 ≠ 0 := fun h ↦ hβ (by linarith)
  -- `ρ ↦ f (ρ θ)` has derivative `Df(ρ θ) θ`, of norm at most `C ρ ^ β`, the derivative of the
  -- bound `B`.
  have hderiv : ∀ ρ ∈ Icc a b, HasDerivAt (fun s : ℝ ↦ f (s • θ) - f (a • θ))
      (fderiv ℝ f (ρ • θ) θ) ρ := fun ρ hρ ↦ by
    have h := ((hf (ρ • θ) (by rw [hnorm ρ hρ.1]; linarith [hρ.1])).hasFDerivAt.comp_hasDerivAt ρ
      ((hasDerivAt_id ρ).smul_const θ))
    simpa using h.sub_const (f (a • θ))
  have hB : ∀ ρ ∈ Icc a b, HasDerivAt (fun s : ℝ ↦ C * (s ^ (β + 1) - a ^ (β + 1)) / (β + 1))
      (C * ρ ^ β) ρ := fun ρ hρ ↦ by
    have h := ((Real.hasDerivAt_rpow_const (p := β + 1)
      (Or.inl (by linarith [hρ.1] : ρ ≠ 0))).sub_const (a ^ (β + 1))).const_mul C |>.div_const
        (β + 1)
    convert h using 1
    rw [add_sub_cancel_right]
    field_simp
  have := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a := a) (b := b)
    (f := fun s : ℝ ↦ f (s • θ) - f (a • θ))
    (B := fun s ↦ C * (s ^ (β + 1) - a ^ (β + 1)) / (β + 1))
    (fun ρ hρ ↦ (hderiv ρ hρ).continuousAt.continuousWithinAt)
    (fun ρ hρ ↦ (hderiv ρ (Ico_subset_Icc_self hρ)).hasDerivWithinAt) (by simp)
    (fun ρ hρ ↦ (hB ρ hρ).continuousAt.continuousWithinAt)
    (fun ρ hρ ↦ (hB ρ (Ico_subset_Icc_self hρ)).hasDerivWithinAt) (fun ρ hρ ↦ by
      refine ((fderiv ℝ f (ρ • θ)).le_opNorm θ).trans ?_
      rw [hθ, mul_one]
      exact (hC _ (by rw [hnorm ρ hρ.1]; linarith [hρ.1])).trans_eq (by rw [hnorm ρ hρ.1]))
    (right_mem_Icc.2 hab)
  simpa using this

/-- The unit vector `‖z‖⁻¹ • z` along a nonzero vector `z` has norm one, and `‖z‖` times it is
`z`. -/
private theorem norm_inv_norm_smul_eq_one_and_smul_eq {z : E} (hz : z ≠ 0) :
    ‖‖z‖⁻¹ • z‖ = 1 ∧ ‖z‖ • ‖z‖⁻¹ • z = z :=
  ⟨by simpa using norm_smul_inv_norm (𝕜 := ℝ) hz, smul_inv_smul₀ (norm_ne_zero_iff.2 hz) z⟩

/-- The increment of `f` along the ray from the sphere of radius `r` out to `z`: if
`‖Df(z)‖ ≤ C ‖z‖ ^ (-τ - 1)` for `‖z‖ > R`, with `0 ≤ R < r`, then
`‖f z - f ((r / ‖z‖) z)‖ ≤ C / τ r ^ (-τ)` for `‖z‖ ≥ r`. -/
theorem norm_image_sub_le_of_norm_fderiv_le_rpow_radial {f : E → F}
    {C R τ : ℝ} (hτ : 0 < τ) (hR : 0 ≤ R) (hf : ∀ z : E, R < ‖z‖ → DifferentiableAt ℝ f z)
    (hC : ∀ z : E, R < ‖z‖ → ‖fderiv ℝ f z‖ ≤ C * ‖z‖ ^ (-τ - 1)) {r : ℝ} (hRr : R < r) {z : E}
    (hz : r ≤ ‖z‖) : ‖f z - f ((r / ‖z‖) • z)‖ ≤ C / τ * r ^ (-τ) := by
  have hz0 : 0 < ‖z‖ := (hR.trans_lt hRr).trans_le hz
  have hC0 : 0 ≤ C := nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans (hC z (hRr.trans_le hz))) (Real.rpow_pos_of_pos hz0 _)
  obtain ⟨hθ, hzθ⟩ := norm_inv_norm_smul_eq_one_and_smul_eq (norm_pos_iff.1 hz0)
  set θ := ‖z‖⁻¹ • z
  have h :=
    norm_image_sub_le_of_norm_fderiv_le_rpow_ray hR (by linarith : -τ - 1 ≠ -1) hf hC hθ hRr hz
  have hrθ : r • θ = (r / ‖z‖) • z := by simp [θ, smul_smul, div_eq_mul_inv]
  rw [hzθ, hrθ, sub_add_cancel] at h
  refine h.trans ?_
  have heq : C * (‖z‖ ^ (-τ) - r ^ (-τ)) / -τ = C / τ * r ^ (-τ) - C / τ * ‖z‖ ^ (-τ) := by
    field_simp
    ring
  rw [heq]
  linarith [mul_nonneg (div_nonneg hC0 hτ.le) (Real.rpow_nonneg hz0.le (-τ))]

/-- **Explicit bounds from asymptotic ones.** Differentiability near infinity and
`Df(x) = O(‖x‖ ^ β)`, as explicit bounds outside a ball:
for some `R ≥ 0` and `C ≥ 0`, `f` is differentiable at every `z` with `‖z‖ > R`, and
`‖Df(z)‖ ≤ C ‖z‖ ^ β` there. -/
theorem exists_forall_norm_fderiv_le_of_isBigO {f : E → F} {β : ℝ}
    (hf : ∀ᶠ x in cobounded E, DifferentiableAt ℝ f x)
    (hdf : fderiv ℝ f =O[cobounded E] fun x ↦ ‖x‖ ^ β) :
    ∃ R ≥ 0, ∃ C ≥ 0, ∀ z : E, R < ‖z‖ →
      DifferentiableAt ℝ f z ∧ ‖fderiv ℝ f z‖ ≤ C * ‖z‖ ^ β := by
  obtain ⟨C, hC0, hC⟩ := hdf.exists_nonneg
  obtain ⟨R, -, hR⟩ := (hasBasis_cobounded_compl_closedBall (0 : E)).eventually_iff.1
    (hf.and hC.bound)
  refine ⟨max R 0, le_max_right _ _, C, hC0, fun z hz ↦ ?_⟩
  have hz' : z ∈ (closedBall (0 : E) R)ᶜ := by simpa using (le_max_left R 0).trans_lt hz
  exact ⟨(hR hz').1, by
    simpa [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _)] using (hR hz').2⟩

end NormedSpace

section InnerProductSpace

variable [InnerProductSpace ℝ E]

/-- The increment of `f` along the chord between two points `a`, `w` of the sphere of radius `r`
making a nonobtuse angle (`0 ≤ ⟪a, w⟫`): if `‖Df(z)‖ ≤ C ‖z‖ ^ β` for `‖z‖ > R` with `β ≤ 0`,
and `2 R < r`, then `‖f w - f a‖ ≤ 2 r C (r / 2) ^ β`. -/
theorem norm_image_sub_le_of_norm_fderiv_le_rpow_chord {f : E → F} {C R β : ℝ}
    (hβ : β ≤ 0) (hf : ∀ z : E, R < ‖z‖ → DifferentiableAt ℝ f z)
    (hC : ∀ z : E, R < ‖z‖ → ‖fderiv ℝ f z‖ ≤ C * ‖z‖ ^ β) {a w : E} {r : ℝ} (hRr : 2 * R < r)
    (ha : ‖a‖ = r) (hw : ‖w‖ = r) (haw : 0 ≤ ⟪a, w⟫) :
    ‖f w - f a‖ ≤ 2 * r * (C * (r / 2) ^ β) := by
  obtain rfl | hr := (ha ▸ norm_nonneg a : 0 ≤ r).eq_or_lt
  · simp [norm_eq_zero.1 ha, norm_eq_zero.1 hw]
  have hr2 : 0 < r / 2 := half_pos hr
  have hC0 : 0 ≤ C := nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans (hC a (by linarith))) (Real.rpow_pos_of_pos (ha ▸ hr) _)
  have hseg : ∀ z ∈ segment ℝ a w, R < ‖z‖ := fun z hz ↦
    (by linarith : R < r / 2).trans_le (half_le_norm_of_mem_segment ha hw haw hz)
  have h := (convex_segment a w).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun z hz ↦ hf z (hseg z hz)) (fun z hz ↦ (hC z (hseg z hz)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hr2
        (half_le_norm_of_mem_segment ha hw haw hz) hβ) hC0))
    (left_mem_segment ℝ a w) (right_mem_segment ℝ a w)
  have hwa : ‖w - a‖ ≤ 2 * r := by linarith [norm_sub_le w a]
  calc ‖f w - f a‖ ≤ C * (r / 2) ^ β * ‖w - a‖ := h
    _ ≤ C * (r / 2) ^ β * (2 * r) := by gcongr
    _ = 2 * r * (C * (r / 2) ^ β) := by ring

/-- **Increments of `f` at infinity from the decay of its derivative.** In a real inner product
space of rank at least two, if `‖Df(z)‖ ≤ C ‖z‖ ^ (-τ - 1)` for `‖z‖ > R ≥ 0`, with
`τ > 0`, then for `2 R < r` and `‖x‖, ‖y‖ ≥ r`,
`‖f x - f y‖ ≤ C (2 / τ + 2 ^ (3 + τ)) r ^ (-τ)`. -/
theorem norm_image_sub_le_of_norm_fderiv_le_rpow (hE : 1 < Module.rank ℝ E) {f : E → F}
    {C R τ : ℝ} (hτ : 0 < τ) (hR : 0 ≤ R) (hf : ∀ z : E, R < ‖z‖ → DifferentiableAt ℝ f z)
    (hC : ∀ z : E, R < ‖z‖ → ‖fderiv ℝ f z‖ ≤ C * ‖z‖ ^ (-τ - 1)) {r : ℝ} (hRr : 2 * R < r)
    {x y : E} (hx : r ≤ ‖x‖) (hy : r ≤ ‖y‖) :
    ‖f x - f y‖ ≤ C * (2 / τ + 2 ^ (3 + τ)) * r ^ (-τ) := by
  have hr : 0 < r := by linarith
  have hray := fun z (hz : r ≤ ‖z‖) ↦
    norm_image_sub_le_of_norm_fderiv_le_rpow_radial hτ hR hf hC (by linarith) hz
  have hsph : ∀ z : E, r ≤ ‖z‖ → ‖(r / ‖z‖) • z‖ = r := fun z hz ↦ by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr.le (norm_nonneg _)),
      div_mul_cancel₀ _ (hr.trans_le hz).ne']
  -- Move `x` and `y` radially onto the sphere of radius `r`, and join them there through a point
  -- `w` making nonobtuse angles with both.
  set x' := (r / ‖x‖) • x
  set y' := (r / ‖y‖) • y
  obtain ⟨w, hw, hxw, hyw, -⟩ := exists_norm_eq_inner_nonneg hE x' y' hr.le
  have hchord := fun z (hz : r ≤ ‖z‖) (hzw : 0 ≤ ⟪(r / ‖z‖) • z, w⟫) ↦
    norm_image_sub_le_of_norm_fderiv_le_rpow_chord (by linarith) hf hC hRr (hsph z hz) hw hzw
  have hpow : 2 * r * (C * (r / 2) ^ (-τ - 1)) = C * 2 ^ (2 + τ) * r ^ (-τ) := by
    rw [Real.div_rpow hr.le zero_le_two]
    simp [Real.rpow_add, Real.rpow_sub, Real.rpow_neg, hr]
    field_simp
  have h2 : (2 : ℝ) ^ (3 + τ) = 2 * 2 ^ (2 + τ) := by
    rw [← Real.rpow_one_add' zero_le_two (by linarith)]
    ring_nf
  calc ‖f x - f y‖ = ‖(f x - f x') - (f w - f x') + (f w - f y') + (f y' - f y)‖ := by
        congr 1; abel
    _ ≤ ‖f x - f x'‖ + ‖f w - f x'‖ + ‖f w - f y'‖ + ‖f y' - f y‖ := by
        refine (norm_add₃_le ..).trans ?_
        gcongr
        exact norm_sub_le _ _
    _ ≤ C / τ * r ^ (-τ) + C * 2 ^ (2 + τ) * r ^ (-τ) + C * 2 ^ (2 + τ) * r ^ (-τ) +
          C / τ * r ^ (-τ) := by
        gcongr
        · exact hray x hx
        · exact (hchord x hx hxw).trans_eq hpow
        · exact (hchord y hy hyw).trans_eq hpow
        · rw [norm_sub_rev]; exact hray y hy
    _ = C * (2 / τ + 2 ^ (3 + τ)) * r ^ (-τ) := by rw [h2]; ring

/-- **A map whose derivative decays faster than `‖x‖⁻¹` converges at infinity.** In a real inner
product space of rank at least two, if `f` is differentiable near infinity and
`Df(x) = O(‖x‖ ^ (-τ - 1))` with `τ > 0`, then `f` has a limit `a` at infinity, and
`f(x) - a = O(‖x‖ ^ (-τ))`. -/
theorem exists_isBigO_sub_rpow_of_isBigO_fderiv [CompleteSpace F] (hE : 1 < Module.rank ℝ E)
    {f : E → F} {τ : ℝ} (hτ : 0 < τ) (hf : ∀ᶠ x in cobounded E, DifferentiableAt ℝ f x)
    (hdf : fderiv ℝ f =O[cobounded E] fun x ↦ ‖x‖ ^ (-τ - 1)) :
    ∃ a : F, (fun x ↦ f x - a) =O[cobounded E] fun x ↦ ‖x‖ ^ (-τ) := by
  have : Nontrivial E := rank_pos_iff_nontrivial.1 (zero_lt_one.trans hE)
  obtain ⟨R, hR0, C, -, hRC⟩ := exists_forall_norm_fderiv_le_of_isBigO hf hdf
  set K := C * (2 / τ + 2 ^ (3 + τ))
  have hinc := fun r (hr : 2 * R < r) (x y : E) (hx : r ≤ ‖x‖) (hy : r ≤ ‖y‖) ↦
    norm_image_sub_le_of_norm_fderiv_le_rpow hE hτ hR0 (fun z hz ↦ (hRC z hz).1)
      (fun z hz ↦ (hRC z hz).2) hr hx hy
  -- The values of `f` form a Cauchy filter at infinity.
  have hcauchy : Cauchy (map f (cobounded E)) := by
    refine Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε ↦ ?_⟩
    have hlim : Tendsto (fun r : ℝ ↦ K * r ^ (-τ)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop hτ).const_mul K
    obtain ⟨r, hr⟩ := ((hlim.eventually (gt_mem_nhds hε)).and
      (eventually_gt_atTop (2 * R))).exists
    refine ⟨f '' {x | r ≤ ‖x‖}, image_mem_map (eventually_cobounded_le_norm r), ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [dist_eq_norm]
    exact (hinc r hr.2 x y hx hy).trans_lt hr.1
  obtain ⟨a, ha⟩ := cauchy_map_iff_exists_tendsto.1 hcauchy
  refine ⟨a, IsBigO.of_bound K ?_⟩
  filter_upwards [eventually_cobounded_le_norm (2 * R + 1)] with x hx
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
  -- Pass to the limit in `y` in the bound for `‖f x - f y‖`.
  refine le_of_tendsto ((continuous_const.sub continuous_id).norm.tendsto a |>.comp ha) ?_
  filter_upwards [eventually_cobounded_le_norm ‖x‖] with y hy
  exact hinc ‖x‖ (by linarith) x y le_rfl hy

end InnerProductSpace

/-- **A map whose derivative is `O(‖x‖ ^ (σ - 1))` is `O(‖x‖ ^ σ)`.** On a proper
real normed space, if `f` is differentiable near infinity and `Df(x) = O(‖x‖ ^ (σ - 1))` with
`σ > 0`, then `f(x) = O(‖x‖ ^ σ)`. -/
theorem isBigO_rpow_of_isBigO_fderiv [NormedSpace ℝ E] [ProperSpace E] {f : E → F} {σ : ℝ}
    (hσ : 0 < σ) (hf : ∀ᶠ x in cobounded E, DifferentiableAt ℝ f x)
    (hdf : fderiv ℝ f =O[cobounded E] fun x ↦ ‖x‖ ^ (σ - 1)) :
    f =O[cobounded E] fun x ↦ ‖x‖ ^ σ := by
  obtain ⟨R, hR0, C, hC0, hRC⟩ := exists_forall_norm_fderiv_le_of_isBigO hf hdf
  have hf' : ∀ z : E, R < ‖z‖ → DifferentiableAt ℝ f z := fun z hz ↦ (hRC z hz).1
  set R' := R + 1
  have hR' : 0 < R' := by linarith
  -- `f` is bounded on the sphere of radius `R'`, from which the rays are drawn.
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : E) R').exists_bound_of_continuousOn
    fun z hz ↦ (hf' z (by rw [mem_sphere_zero_iff_norm.1 hz]; linarith)).continuousAt
      |>.continuousWithinAt
  refine IsBigO.of_bound (M / R' ^ σ + C / σ) ?_
  filter_upwards [eventually_cobounded_le_norm R'] with x hx
  have hx0 : 0 < ‖x‖ := hR'.trans_le hx
  obtain ⟨hθ, hxθ⟩ := norm_inv_norm_smul_eq_one_and_smul_eq (norm_pos_iff.1 hx0)
  set θ := ‖x‖⁻¹ • x
  have h := norm_image_sub_le_of_norm_fderiv_le_rpow_ray hR0 (by linarith : σ - 1 ≠ -1) hf'
    (fun z hz ↦ (hRC z hz).2) hθ (by linarith : R < R') hx
  rw [hxθ, sub_add_cancel] at h
  have hMθ : ‖f (R' • θ)‖ ≤ M := hM _ (by simp [norm_smul, hθ, hR'.le])
  have hpow : R' ^ σ ≤ ‖x‖ ^ σ := Real.rpow_le_rpow hR'.le hx hσ.le
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hMθ
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
  have hR'σ : 0 < R' ^ σ := Real.rpow_pos_of_pos hR' σ
  calc ‖f x‖ ≤ ‖f (R' • θ)‖ + ‖f x - f (R' • θ)‖ := norm_le_insert' _ _
    _ ≤ M + C * (‖x‖ ^ σ - R' ^ σ) / σ := add_le_add hMθ h
    _ ≤ M / R' ^ σ * ‖x‖ ^ σ + C / σ * ‖x‖ ^ σ := by
        gcongr
        · rw [div_mul_eq_mul_div, le_div_iff₀ hR'σ]
          exact mul_le_mul_of_nonneg_left hpow hM0
        · rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hσ]
          nlinarith [Real.rpow_pos_of_pos hR' σ]
    _ = (M / R' ^ σ + C / σ) * ‖x‖ ^ σ := by ring

end TauCeti
