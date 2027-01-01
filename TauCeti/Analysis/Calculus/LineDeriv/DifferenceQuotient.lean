/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Mathlib.Topology.MetricSpace.Thickening
public import TauCeti.Analysis.Calculus.MeanValue
public import TauCeti.Analysis.Normed.Module.Basic
public import TauCeti.Topology.MetricSpace.Holder

/-!
# Directional difference quotients

On a convex domain, a uniform bound on the derivative bounds every directional difference
quotient whose endpoints remain in the domain. Hölder continuity of the derivative gives a
Hölder bound for those quotients with constant independent of the step, including a zero step.

The algebraic and differentiation formulas hold over any nontrivially normed field.
Difference quotients commute with derivatives of order `m` when the map is `C^m` at both
endpoints. For a continuously differentiable map on an open domain in any real normed space,
they converge locally uniformly to the actual directional derivative. The proof uses local
derivative continuity and the mean value inequality.

## Main declarations

* `TauCeti.norm_differenceQuotient_le`: a uniform derivative bound controls the quotient.
* `LipschitzWith.norm_differenceQuotient_le`: a Lipschitz constant controls the quotient.
* `TauCeti.holderOnWith_differenceQuotient`: the derivative Hölder bound passes to the quotient.
* `TauCeti.iteratedFDeriv_differenceQuotient`: finite derivatives commute with the quotient.
* `TauCeti.tendstoLocallyUniformlyOn_differenceQuotient`: locally uniform convergence for C¹ maps.
-/

public noncomputable section

open Filter Metric Set
open scoped ContDiff NNReal Topology

namespace TauCeti

section General

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The difference quotient of a map in a fixed direction. -/
def differenceQuotient (f : E → F) (e : E) (t : 𝕜) (x : E) : F :=
  t⁻¹ • (f (x + t • e) - f x)

/-- The difference quotient is the normalized translated increment. -/
theorem differenceQuotient_apply (f : E → F) (e : E) (t : 𝕜) (x : E) :
    differenceQuotient f e t x = t⁻¹ • (f (x + t • e) - f x) := by rfl

/-- The difference quotient as a scalar multiple of the translated difference of functions. -/
theorem differenceQuotient_eq_smul_sub (f : E → F) (e : E) (t : 𝕜) :
    differenceQuotient f e t = t⁻¹ • ((fun y ↦ f (y + t • e)) - f) := by
  rfl

/-- The difference quotient at step zero is the zero function. -/
@[simp] theorem differenceQuotient_zero_step (f : E → F) (e : E) :
    differenceQuotient f e (0 : 𝕜) = 0 := by
  ext x
  simp [differenceQuotient_apply]

/-- Difference quotients preserve addition of maps. -/
@[simp] theorem differenceQuotient_add (f g : E → F) (e : E) (t : 𝕜) :
    differenceQuotient (f + g) e t = differenceQuotient f e t + differenceQuotient g e t := by
  ext x
  simp only [differenceQuotient_apply, Pi.add_apply]
  module

/-- Difference quotients preserve subtraction of maps. -/
@[simp] theorem differenceQuotient_sub (f g : E → F) (e : E) (t : 𝕜) :
    differenceQuotient (f - g) e t = differenceQuotient f e t - differenceQuotient g e t := by
  ext x
  simp only [differenceQuotient_apply, Pi.sub_apply]
  module

/-- Difference quotients commute with multiplication by a constant scalar. -/
@[simp] theorem differenceQuotient_const_smul (c : 𝕜) (f : E → F) (e : E) (t : 𝕜) :
    differenceQuotient (c • f) e t = c • differenceQuotient f e t := by
  ext x
  simp only [differenceQuotient_apply, Pi.smul_apply, smul_sub, smul_comm t⁻¹ c]

/-- Difference quotients preserve negation of maps. -/
@[simp] theorem differenceQuotient_neg (f : E → F) (e : E) (t : 𝕜) :
    differenceQuotient (-f) e t = -differenceQuotient f e t := by
  ext x
  simp only [differenceQuotient_apply, Pi.neg_apply]
  module

/-- The difference quotient of a constant map is zero. -/
@[simp] theorem differenceQuotient_const (c : F) (e : E) (t : 𝕜) :
    differenceQuotient (fun _ ↦ c) e t = 0 := by
  ext x
  simp [differenceQuotient_apply]

/-- The difference quotient in the zero direction is zero. -/
@[simp] theorem differenceQuotient_zero_dir (f : E → F) (t : 𝕜) :
    differenceQuotient f 0 t = 0 := by
  ext x
  simp [differenceQuotient_apply]

/-- The product rule for the difference quotient of a scalar function times a map. -/
theorem differenceQuotient_smul (φ : E → 𝕜) (f : E → F) (e : E) (t : 𝕜) (x : E) :
    differenceQuotient (φ • f) e t x =
      φ (x + t • e) • differenceQuotient f e t x + differenceQuotient φ e t x • f x := by
  simp only [differenceQuotient_apply, Pi.smul_apply', smul_eq_mul]
  module

/-- Difference quotients preserve `C^k` regularity, for any `k : ℕ∞ω`, where the translated
domain stays inside the original domain. -/
theorem contDiffOn_differenceQuotient {f : E → F} {U S : Set E} {k : ℕ∞ω}
    (hf : ContDiffOn 𝕜 k f U) {e : E} {t : 𝕜} (hS : S ⊆ U)
    (hshift : MapsTo (fun x ↦ x + t • e) S U) :
    ContDiffOn 𝕜 k (differenceQuotient f e t) S := by
  have htrans : ContDiffOn 𝕜 k (fun x ↦ f (x + t • e)) S :=
    hf.comp (contDiffOn_id.add contDiffOn_const) hshift
  exact (htrans.sub (hf.mono hS)).const_smul t⁻¹

/-- The derivative of a difference quotient is the quotient of the derivative field. -/
theorem fderiv_differenceQuotient {f : E → F} {e x : E} {t : 𝕜}
    (hf : DifferentiableAt 𝕜 f x) (hshift : DifferentiableAt 𝕜 f (x + t • e)) :
    fderiv 𝕜 (differenceQuotient f e t) x =
      t⁻¹ • (fderiv 𝕜 f (x + t • e) - fderiv 𝕜 f x) := by
  rw [differenceQuotient_eq_smul_sub]
  rw [fderiv_const_smul (((differentiableAt_comp_add_right _).2 hshift).sub hf),
    fderiv_sub ((differentiableAt_comp_add_right _).2 hshift) hf,
    fderiv_comp_add_right]

/-- If `f` is `C^m` at `x` and `x + t • e`, the `m`-th derivative of the difference quotient
at `x` is the difference quotient of the `m`-th derivative. -/
theorem iteratedFDeriv_differenceQuotient {f : E → F} {e x : E} {t : 𝕜} (m : ℕ)
    (hf : ContDiffAt 𝕜 m f x) (hshift : ContDiffAt 𝕜 m f (x + t • e)) :
    iteratedFDeriv 𝕜 m (differenceQuotient f e t) x =
      t⁻¹ • (iteratedFDeriv 𝕜 m f (x + t • e) - iteratedFDeriv 𝕜 m f x) := by
  have htrans : ContDiffAt 𝕜 m (fun y ↦ f (y + t • e)) x :=
    hshift.comp x (contDiffAt_id.add contDiffAt_const)
  unfold differenceQuotient
  rw [iteratedFDeriv_const_smul_apply' (htrans.sub hf),
    fun_iteratedFDeriv_sub_apply htrans hf, iteratedFDeriv_comp_add_right]

end General

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A derivative bound controls directional difference quotients between points of a convex set. -/
theorem norm_differenceQuotient_le {U : Set E} (hconv : Convex ℝ U)
    {f : E → F} (hf : ∀ z ∈ U, DifferentiableAt ℝ f z) {M : ℝ}
    (hDf : ∀ z ∈ U, ‖fderiv ℝ f z‖ ≤ M) {e x : E} {t : ℝ}
    (hx : x ∈ U) (hshift : x + t • e ∈ U) :
    ‖differenceQuotient f e t x‖ ≤ M * ‖e‖ := by
  by_cases ht : t = 0
  · have hM : 0 ≤ M := (norm_nonneg _).trans (hDf x hx)
    simp only [ht, differenceQuotient_zero_step, Pi.zero_apply, norm_zero]
    exact mul_nonneg hM (norm_nonneg _)
  · have hbound := hconv.norm_image_sub_le_of_norm_fderiv_le hf hDf hx hshift
    rw [add_sub_cancel_left] at hbound
    rw [differenceQuotient_apply]
    exact norm_inv_smul_le_of_le_mul_norm_smul ht hbound

/-- Difference quotients along a line of a Lipschitz map are uniformly bounded. -/
theorem _root_.LipschitzWith.norm_differenceQuotient_le {C : ℝ≥0} {u : E → F}
    (hu : LipschitzWith C u) (t : ℝ) (x v : E) :
    ‖differenceQuotient u v t x‖ ≤ C * ‖v‖ := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [differenceQuotient_zero_step, Pi.zero_apply, norm_zero]
    positivity
  have ht' : ‖t‖ ≠ 0 := norm_ne_zero_iff.2 ht
  have h := hu.dist_le_mul (x + t • v) x
  rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul] at h
  rw [differenceQuotient_apply, norm_smul, norm_inv]
  calc ‖t‖⁻¹ * ‖u (x + t • v) - u x‖ ≤ ‖t‖⁻¹ * (C * (‖t‖ * ‖v‖)) := by gcongr
    _ = C * ‖v‖ := by field_simp

/-- A difference of a function under a translation by `t • v` with `‖t‖ ≤ 1` vanishes outside
the closed `‖v‖`-thickening of its support. -/
theorem apply_add_smul_sub_apply_eq_zero_of_notMem_cthickening {M : Type*} [AddGroup M]
    {f : E → M} {t : ℝ} (ht : ‖t‖ ≤ 1) {x v : E}
    (hx : x ∉ cthickening ‖v‖ (tsupport f)) : f (x + t • v) - f x = 0 := by
  have h1 : f x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (self_subset_cthickening _ h)
  have h2 : f (x + t • v) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro h
    apply hx
    refine mem_cthickening_of_dist_le x (x + t • v) ‖v‖ _ h ?_
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg v) ht
  rw [h1, h2, sub_self]

/-- Hölder continuity of the derivative passes uniformly to directional difference quotients. -/
theorem holderOnWith_differenceQuotient {U S : Set E}
    (hconv : Convex ℝ U) {f : E → F} (hf : ∀ z ∈ U, DifferentiableAt ℝ f z)
    {K α : ℝ≥0} (hDf : HolderOnWith K α (fderiv ℝ f) U) {e : E} {t : ℝ}
    (hS : S ⊆ U) (hshift : ∀ x ∈ S, x + t • e ∈ U) :
    HolderOnWith (K * ‖e‖₊) α (differenceQuotient f e t) S := by
  by_cases ht : t = 0
  · subst t
    intro x _ y _
    simp
  · refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
    have h := hconv.norm_image_sub_sub_sub_le_of_holderOnWith hf hDf
      (hS hx) (hS hy) (hshift x hx) (hshift y hy)
    have heq : differenceQuotient f e t x - differenceQuotient f e t y =
        t⁻¹ • ((f (x + t • e) - f (y + t • e)) - (f x - f y)) := by
      simp only [differenceQuotient_apply, smul_sub]
      abel
    rw [dist_eq_norm, heq]
    have hbound := norm_inv_smul_le_of_le_mul_norm_smul ht h
    rw [NNReal.coe_mul, coe_nnNorm, mul_right_comm]
    exact hbound

private theorem norm_differenceQuotient_sub_le {f : E → F} {e x : E} {t c : ℝ}
    (ht : t ≠ 0)
    (hrem : ‖f (x + t • e) - f x - fderiv ℝ f x (t • e)‖ ≤ c * ‖t • e‖) :
    ‖differenceQuotient f e t x - fderiv ℝ f x e‖ ≤ c * ‖e‖ := by
  have heq : differenceQuotient f e t x - fderiv ℝ f x e =
      t⁻¹ • (f (x + t • e) - f x - fderiv ℝ f x (t • e)) := by
    simp only [differenceQuotient_apply, smul_sub, map_smul, smul_smul,
      inv_mul_cancel₀ ht, one_smul]
  rw [heq]
  exact norm_inv_smul_le_of_le_mul_norm_smul ht hrem

/-- On an open set, the difference quotients of a C¹ map between real normed spaces converge
locally uniformly to its actual directional derivative. -/
theorem tendstoLocallyUniformlyOn_differenceQuotient {f : E → F} {Ω : Set E}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 1 f Ω) (e : E) :
    TendstoLocallyUniformlyOn (differenceQuotient f e) (fun x ↦ fderiv ℝ f x e)
      (𝓝[≠] (0 : ℝ)) Ω := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x hx
  let c := ε / (‖e‖ + 1)
  have hc : 0 < c := div_pos hε (by positivity)
  have hDf := (hf.continuousOn_fderiv_of_isOpen hΩ le_rfl).continuousAt (hΩ.mem_nhds hx)
  obtain ⟨r, hr, hball⟩ := nhds_basis_ball.mem_iff.1
    (inter_mem (hΩ.mem_nhds hx)
      (hDf.preimage_mem_nhds (ball_mem_nhds _ (half_pos hc))))
  have hsmall : ∀ᶠ t : ℝ in 𝓝[≠] 0, ‖t • e‖ < r / 2 := by
    have hlim : Tendsto (fun t : ℝ ↦ ‖t • e‖) (𝓝[≠] 0) (𝓝 0) := by
      have hcont : Continuous (fun t : ℝ ↦ ‖t • e‖) := by fun_prop
      simpa using (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    exact hlim.eventually (gt_mem_nhds (half_pos hr))
  refine ⟨ball x (r / 2), nhdsWithin_le_nhds (ball_mem_nhds x (half_pos hr)), ?_⟩
  filter_upwards [hsmall, self_mem_nhdsWithin] with t ht ht0
  intro y hy
  have hyB : y ∈ ball x r := (ball_subset_ball (by linarith)) hy
  have hzB : y + t • e ∈ ball x r := by
    apply mem_ball.2
    have hs : dist (y + t • e) y = ‖t • e‖ := by
      rw [dist_eq_norm, add_sub_cancel_left]
    linarith [dist_triangle (y + t • e) y x, mem_ball.1 hy]
  have hder (z : E) (hz : z ∈ ball x r) :
      HasFDerivWithinAt f (fderiv ℝ f z) (ball x r) z :=
    ((hf.differentiableOn one_ne_zero z (hball hz).1).differentiableAt
      (hΩ.mem_nhds (hball hz).1)).hasFDerivAt.hasFDerivWithinAt
  have hb (z : E) (hz : z ∈ ball x r) : ‖fderiv ℝ f z - fderiv ℝ f y‖ ≤ c := by
    rw [← dist_eq_norm]
    linarith [dist_triangle_right (fderiv ℝ f z) (fderiv ℝ f y) (fderiv ℝ f x),
      mem_ball.1 (hball hz).2, mem_ball.1 (hball hyB).2]
  have key := (convex_ball x r).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    hder hb hyB hzB
  rw [add_sub_cancel_left] at key
  have hbound := norm_differenceQuotient_sub_le (by simpa using ht0) key
  rw [dist_eq_norm, norm_sub_rev]
  refine hbound.trans_lt ?_
  dsimp only [c]
  rw [div_mul_eq_mul_div]
  exact (div_lt_iff₀ (by positivity : 0 < ‖e‖ + 1)).2 (by nlinarith)


end TauCeti
