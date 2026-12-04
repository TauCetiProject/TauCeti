/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.InnerProductSpace.Projection.Basic

/-!
# Behaviour at infinity from the decay of the derivative

Let `f` be a map from a real normed space `E`, differentiable outside a bounded set, whose
derivative decays like a power of `‖x‖`. This file integrates such a bound out to infinity.

* If `Df(x) = O(‖x‖ ^ (-τ - 1))` with `τ > 0`, and `E` is an inner product space of finite
  dimension at least two, then `f` has a limit `a` at infinity, and `f(x) - a = O(‖x‖ ^ (-τ))`
  (`TauCeti.exists_isBigO_sub_rpow_of_isBigO_fderiv`). Along each ray this is the convergence of
  `∫^∞ ρ ^ (-τ - 1) dρ`; two rays are joined along a sphere of radius `r`, which costs
  `O(r · r ^ (-τ - 1))`. In dimension one the exterior of a ball is disconnected and the statement
  fails: the sign function on `ℝ ∖ {0}` has zero derivative and no limit.
* If `Df(x) = O(‖x‖ ^ (σ - 1))` with `σ > 0`, and `E` is proper, then `f(x) = O(‖x‖ ^ σ)`
  (`TauCeti.isBigO_rpow_of_isBigO_fderiv`), by integrating along rays from a fixed sphere.

Both are used for maps whose derivative is close to a constant at infinity, such as the change of
coordinates between two asymptotically Euclidean coordinate systems, to recover the map itself
from its derivative up to a constant.

## Main results

* `TauCeti.norm_sub_le_of_norm_fderiv_le_rpow`: the quantitative form of the first statement,
  `‖f x - f y‖ ≤ C (2 / τ + 2 ^ (3 + τ)) r ^ (-τ)` for `‖x‖, ‖y‖ ≥ r`.
* `TauCeti.exists_isBigO_sub_rpow_of_isBigO_fderiv`: `f` converges at infinity at rate
  `‖x‖ ^ (-τ)`.
* `TauCeti.isBigO_rpow_of_isBigO_fderiv`: `f` grows at most like `‖x‖ ^ σ`.
-/

public section

open Set Filter Asymptotics Bornology Metric
open scoped Topology RealInnerProductSpace

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ F]

section NormedSpace

variable [NormedSpace ℝ E]

/-- **The increment of `f` along a ray.** If `‖Df(z)‖ ≤ C ‖z‖ ^ β` for `‖z‖ > R ≥ 0`, with
`β ≠ -1`, then along a unit vector `θ` and for `R < a ≤ b`,
`‖f (b θ) - f (a θ)‖ ≤ C (b ^ (β + 1) - a ^ (β + 1)) / (β + 1)`, the integral of the bound. -/
theorem norm_sub_le_of_norm_fderiv_le_rpow_ray {f : E → F} {C R β : ℝ} (hR : 0 ≤ R)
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

/-- The increment of `f` along the ray from the sphere of radius `r` out to `z`: if
`‖Df(z)‖ ≤ C ‖z‖ ^ (-τ - 1)` for `‖z‖ > R`, with `0 ≤ R < r`, then
`‖f z - f ((r / ‖z‖) z)‖ ≤ C / τ r ^ (-τ)` for `‖z‖ ≥ r`. -/
private theorem norm_sub_le_of_norm_fderiv_le_rpow_radial {f : E → F}
    {C R τ : ℝ} (hτ : 0 < τ) (hR : 0 ≤ R) (hf : ∀ z : E, R < ‖z‖ → DifferentiableAt ℝ f z)
    (hC : ∀ z : E, R < ‖z‖ → ‖fderiv ℝ f z‖ ≤ C * ‖z‖ ^ (-τ - 1)) {r : ℝ} (hRr : R < r) {z : E}
    (hz : r ≤ ‖z‖) : ‖f z - f ((r / ‖z‖) • z)‖ ≤ C / τ * r ^ (-τ) := by
  have hz0 : 0 < ‖z‖ := (hR.trans_lt hRr).trans_le hz
  set θ := ‖z‖⁻¹ • z
  have hθ : ‖θ‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hz0.ne']
  have h := norm_sub_le_of_norm_fderiv_le_rpow_ray hR (by linarith : -τ - 1 ≠ -1) hf hC hθ hRr hz
  have hzθ : ‖z‖ • θ = z := by simp [θ, smul_smul, mul_inv_cancel₀ hz0.ne']
  have hrθ : r • θ = (r / ‖z‖) • z := by simp [θ, smul_smul, div_eq_mul_inv]
  rw [hzθ, hrθ, show -τ - 1 + 1 = -τ by ring] at h
  refine h.trans ?_
  have hC0 : 0 ≤ C := by
    have h := (norm_nonneg _).trans (hC z (by linarith))
    exact nonneg_of_mul_nonneg_left h (Real.rpow_pos_of_pos hz0 _)
  have heq : C * (‖z‖ ^ (-τ) - r ^ (-τ)) / -τ = C / τ * r ^ (-τ) - C / τ * ‖z‖ ^ (-τ) := by
    field_simp
    ring
  rw [heq]
  linarith [mul_nonneg (div_nonneg hC0 hτ.le) (Real.rpow_nonneg hz0.le (-τ))]

end NormedSpace

section InnerProductSpace

variable [InnerProductSpace ℝ E]

/-- The segment between two vectors of norm `r` making a nonacute angle stays outside the ball of
radius `r / 2`. -/
private theorem half_le_norm_of_mem_segment {a w z : E} {r : ℝ} (ha : ‖a‖ = r) (hw : ‖w‖ = r)
    (haw : 0 ≤ ⟪a, w⟫) (hz : z ∈ segment ℝ a w) : r / 2 ≤ ‖z‖ := by
  obtain ⟨s, u, hs, hu, hsu, rfl⟩ := hz
  have hr : 0 ≤ r := ha ▸ norm_nonneg a
  -- `‖s a + u w‖² ≥ (s² + u²) r² ≥ r² / 2`.
  have hsq : (r / 2) ^ 2 ≤ ‖s • a + u • w‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, ha, hw, real_inner_comm a w, RCLike.conj_to_real]
    have hu' : u = 1 - s := by linarith
    subst hu'
    nlinarith [mul_nonneg (mul_nonneg hs hu) haw, sq_nonneg (s - 1 / 2), sq_nonneg r]
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 hsq

/-- The increment of `f` along a nonacute chord of the sphere of radius `r`: if
`‖Df(z)‖ ≤ C ‖z‖ ^ β` for `‖z‖ > R` with `β ≤ 0`, and `2 R < r`, then
`‖f w - f a‖ ≤ 2 r C (r / 2) ^ β`. -/
private theorem norm_sub_le_of_norm_fderiv_le_rpow_chord {f : E → F} {C R β : ℝ}
    (hβ : β ≤ 0) (hf : ∀ z : E, R < ‖z‖ → DifferentiableAt ℝ f z)
    (hC : ∀ z : E, R < ‖z‖ → ‖fderiv ℝ f z‖ ≤ C * ‖z‖ ^ β) {a w : E} {r : ℝ} (hRr : 2 * R < r)
    (hR : 0 ≤ R) (ha : ‖a‖ = r) (hw : ‖w‖ = r) (haw : 0 ≤ ⟪a, w⟫) :
    ‖f w - f a‖ ≤ 2 * r * (C * (r / 2) ^ β) := by
  have hr2 : 0 < r / 2 := by linarith
  have hseg : ∀ z ∈ segment ℝ a w, R < ‖z‖ := fun z hz ↦
    (by linarith : R < r / 2).trans_le (half_le_norm_of_mem_segment ha hw haw hz)
  have hC0 : 0 ≤ C := by
    have h := (norm_nonneg _).trans (hC a (by rw [ha]; linarith))
    exact nonneg_of_mul_nonneg_left h (Real.rpow_pos_of_pos (by rw [ha]; linarith) _)
  have h := (convex_segment a w).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun z hz ↦ hf z (hseg z hz)) (fun z hz ↦ (hC z (hseg z hz)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hr2
        (half_le_norm_of_mem_segment ha hw haw hz) hβ) hC0))
    (left_mem_segment ℝ a w) (right_mem_segment ℝ a w)
  have hwa : ‖w - a‖ ≤ 2 * r := by linarith [norm_sub_le w a]
  calc ‖f w - f a‖ ≤ C * (r / 2) ^ β * ‖w - a‖ := h
    _ ≤ C * (r / 2) ^ β * (2 * r) := by gcongr
    _ = 2 * r * (C * (r / 2) ^ β) := by ring

/-- In dimension at least two, any two vectors make nonacute angles with a common vector of any
prescribed norm `r ≥ 0`, which may be taken orthogonal to their difference. -/
private theorem exists_norm_eq_inner_nonneg (hE : 1 < Module.finrank ℝ E) (x y : E) {r : ℝ}
    (hr : 0 ≤ r) : ∃ w : E, ‖w‖ = r ∧ 0 ≤ ⟪x, w⟫ ∧ 0 ≤ ⟪y, w⟫ := by
  obtain ⟨e, he, he'⟩ := exists_norm_eq_one_forall_inner_eq_zero_of_card_lt_finrank (𝕜 := ℝ)
    {x - y} (by simpa using hE)
  have hw₀ : ‖r • e‖ = r := by rw [norm_smul, he, mul_one, Real.norm_of_nonneg hr]
  have heq : ⟪x, r • e⟫ = ⟪y, r • e⟫ := by
    rw [← sub_eq_zero, ← inner_sub_left, inner_smul_right, he' _ (Finset.mem_singleton_self _),
      mul_zero]
  rcases le_total 0 ⟪x, r • e⟫ with h | h
  · exact ⟨r • e, hw₀, h, heq ▸ h⟩
  · refine ⟨-(r • e), by rw [norm_neg, hw₀], ?_, ?_⟩ <;> rw [inner_neg_right] <;> linarith

/-- **Increments of `f` at infinity from the decay of its derivative.** In a real inner product
space of finite dimension at least two, if `‖Df(z)‖ ≤ C ‖z‖ ^ (-τ - 1)` for `‖z‖ > R ≥ 0`, with
`τ > 0`, then for `2 R < r` and `‖x‖, ‖y‖ ≥ r`,
`‖f x - f y‖ ≤ C (2 / τ + 2 ^ (3 + τ)) r ^ (-τ)`. -/
theorem norm_sub_le_of_norm_fderiv_le_rpow (hE : 1 < Module.finrank ℝ E) {f : E → F} {C R τ : ℝ}
    (hτ : 0 < τ) (hR : 0 ≤ R) (hf : ∀ z : E, R < ‖z‖ → DifferentiableAt ℝ f z)
    (hC : ∀ z : E, R < ‖z‖ → ‖fderiv ℝ f z‖ ≤ C * ‖z‖ ^ (-τ - 1)) {r : ℝ} (hRr : 2 * R < r)
    {x y : E} (hx : r ≤ ‖x‖) (hy : r ≤ ‖y‖) :
    ‖f x - f y‖ ≤ C * (2 / τ + 2 ^ (3 + τ)) * r ^ (-τ) := by
  have hr : 0 < r := by linarith
  have hray := fun z (hz : r ≤ ‖z‖) ↦
    norm_sub_le_of_norm_fderiv_le_rpow_radial hτ hR hf hC (by linarith) hz
  have hsph : ∀ z : E, r ≤ ‖z‖ → ‖(r / ‖z‖) • z‖ = r := fun z hz ↦ by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr.le (norm_nonneg _)),
      div_mul_cancel₀ _ (hr.trans_le hz).ne']
  -- Move `x` and `y` radially onto the sphere of radius `r`, and join them there through a point
  -- `w` making nonacute angles with both.
  set x' := (r / ‖x‖) • x
  set y' := (r / ‖y‖) • y
  obtain ⟨w, hw, hxw, hyw⟩ := exists_norm_eq_inner_nonneg hE x' y' hr.le
  have hchord := fun z (hz : r ≤ ‖z‖) (hzw : 0 ≤ ⟪(r / ‖z‖) • z, w⟫) ↦
    norm_sub_le_of_norm_fderiv_le_rpow_chord (by linarith) hf hC hRr hR (hsph z hz) hw hzw
  have hpow : 2 * r * (C * (r / 2) ^ (-τ - 1)) = C * 2 ^ (2 + τ) * r ^ (-τ) := by
    rw [Real.div_rpow hr.le (by norm_num), Real.rpow_sub_one hr.ne', Real.rpow_sub_one two_ne_zero,
      Real.rpow_neg hr.le, Real.rpow_neg zero_le_two, Real.rpow_add two_pos, Real.rpow_two]
    field_simp
  have h2 : (2 : ℝ) ^ (3 + τ) = 2 * 2 ^ (2 + τ) := by
    rw [show (3 : ℝ) + τ = 1 + (2 + τ) by ring, Real.rpow_add two_pos, Real.rpow_one]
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
product space of finite dimension at least two, if `f` is differentiable near infinity and
`Df(x) = O(‖x‖ ^ (-τ - 1))` with `τ > 0`, then `f` has a limit `a` at infinity, and
`f(x) - a = O(‖x‖ ^ (-τ))`. -/
theorem exists_isBigO_sub_rpow_of_isBigO_fderiv [CompleteSpace F] (hE : 1 < Module.finrank ℝ E)
    {f : E → F} {τ : ℝ} (hτ : 0 < τ) (hf : ∀ᶠ x in cobounded E, DifferentiableAt ℝ f x)
    (hdf : fderiv ℝ f =O[cobounded E] fun x ↦ ‖x‖ ^ (-τ - 1)) :
    ∃ a : F, (fun x ↦ f x - a) =O[cobounded E] fun x ↦ ‖x‖ ^ (-τ) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨C, hC⟩ := hdf.bound
  obtain ⟨R, -, hR⟩ := (hasBasis_cobounded_compl_closedBall (0 : E)).eventually_iff.1
    (hf.and hC)
  have hR0 : 0 ≤ max R 0 := le_max_right _ _
  have hball : ∀ z : E, max R 0 < ‖z‖ → z ∈ (closedBall (0 : E) R)ᶜ := fun z hz ↦ by
    simpa using (le_max_left R 0).trans_lt hz
  have hf' : ∀ z : E, max R 0 < ‖z‖ → DifferentiableAt ℝ f z := fun z hz ↦ (hR (hball z hz)).1
  have hC' : ∀ z : E, max R 0 < ‖z‖ → ‖fderiv ℝ f z‖ ≤ C * ‖z‖ ^ (-τ - 1) := fun z hz ↦ by
    simpa [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _)] using (hR (hball z hz)).2
  set K := C * (2 / τ + 2 ^ (3 + τ))
  have hinc := fun r (hr : 2 * max R 0 < r) (x y : E) (hx : r ≤ ‖x‖) (hy : r ≤ ‖y‖) ↦
    norm_sub_le_of_norm_fderiv_le_rpow hE hτ hR0 hf' hC' hr hx hy
  -- The values of `f` form a Cauchy filter at infinity.
  have hcauchy : Cauchy (map f (cobounded E)) := by
    refine Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε ↦ ?_⟩
    have hlim : Tendsto (fun r : ℝ ↦ K * r ^ (-τ)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop hτ).const_mul K
    obtain ⟨r, hr⟩ := ((hlim.eventually (gt_mem_nhds hε)).and
      (eventually_gt_atTop (2 * max R 0))).exists
    refine ⟨f '' {x | r ≤ ‖x‖}, image_mem_map (eventually_cobounded_le_norm r), ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [dist_eq_norm]
    exact (hinc r hr.2 x y hx hy).trans_lt hr.1
  obtain ⟨a, ha⟩ := cauchy_map_iff_exists_tendsto.1 hcauchy
  refine ⟨a, IsBigO.of_bound K ?_⟩
  filter_upwards [eventually_cobounded_le_norm (2 * max R 0 + 1)] with x hx
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
  -- Pass to the limit in `y` in the bound for `‖f x - f y‖`.
  refine le_of_tendsto ((continuous_const.sub continuous_id).norm.tendsto a |>.comp ha) ?_
  filter_upwards [eventually_cobounded_le_norm ‖x‖] with y hy
  exact hinc ‖x‖ (by linarith) x y le_rfl hy

end InnerProductSpace

/-- **A map whose derivative grows slower than `‖x‖⁻¹ ‖x‖ ^ σ` grows like `‖x‖ ^ σ`.** On a proper
real normed space, if `f` is differentiable near infinity and `Df(x) = O(‖x‖ ^ (σ - 1))` with
`σ > 0`, then `f(x) = O(‖x‖ ^ σ)`. -/
theorem isBigO_rpow_of_isBigO_fderiv [NormedSpace ℝ E] [ProperSpace E] {f : E → F} {σ : ℝ}
    (hσ : 0 < σ) (hf : ∀ᶠ x in cobounded E, DifferentiableAt ℝ f x)
    (hdf : fderiv ℝ f =O[cobounded E] fun x ↦ ‖x‖ ^ (σ - 1)) :
    f =O[cobounded E] fun x ↦ ‖x‖ ^ σ := by
  obtain ⟨C, hC⟩ := hdf.bound
  obtain ⟨R, -, hR⟩ := (hasBasis_cobounded_compl_closedBall (0 : E)).eventually_iff.1
    (hf.and hC)
  set R' := max R 0 + 1
  have hR' : 0 < R' := by positivity
  have hball : ∀ z : E, max R 0 < ‖z‖ → z ∈ (closedBall (0 : E) R)ᶜ := fun z hz ↦ by
    simpa using (le_max_left R 0).trans_lt hz
  have hf' : ∀ z : E, max R 0 < ‖z‖ → DifferentiableAt ℝ f z := fun z hz ↦ (hR (hball z hz)).1
  have hC' : ∀ z : E, max R 0 < ‖z‖ → ‖fderiv ℝ f z‖ ≤ C * ‖z‖ ^ (σ - 1) := fun z hz ↦ by
    simpa [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _)] using (hR (hball z hz)).2
  -- `f` is bounded on the sphere of radius `R'`, from which the rays are drawn.
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : E) R').exists_bound_of_continuousOn
    fun z hz ↦ (hf' z (by rw [mem_sphere_zero_iff_norm.1 hz]; simp [R'])).continuousAt
      |>.continuousWithinAt
  refine IsBigO.of_bound (M / R' ^ σ + C / σ) ?_
  filter_upwards [eventually_cobounded_le_norm R'] with x hx
  have hx0 : 0 < ‖x‖ := hR'.trans_le hx
  set θ := ‖x‖⁻¹ • x
  have hθ : ‖θ‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx0.ne']
  have h := norm_sub_le_of_norm_fderiv_le_rpow_ray (le_max_right R 0)
    (by linarith : σ - 1 ≠ -1) hf' hC' hθ (by simp [R'] : max R 0 < R') hx
  have hxθ : ‖x‖ • θ = x := by simp [θ, smul_smul, mul_inv_cancel₀ hx0.ne']
  rw [hxθ, sub_add_cancel] at h
  have hMθ : ‖f (R' • θ)‖ ≤ M := hM _ (by simp [norm_smul, hθ, hR'.le])
  have hpow : R' ^ σ ≤ ‖x‖ ^ σ := Real.rpow_le_rpow hR'.le hx hσ.le
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hMθ
  have hC0 : 0 ≤ C := by
    have h := (norm_nonneg _).trans (hC' x (by linarith [le_max_right R 0]))
    exact nonneg_of_mul_nonneg_left h (Real.rpow_pos_of_pos hx0 _)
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
