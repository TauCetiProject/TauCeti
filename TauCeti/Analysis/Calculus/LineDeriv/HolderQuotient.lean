/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import TauCeti.Analysis.Calculus.MeanValue
public import TauCeti.Topology.MetricSpace.Holder

/-!
# Hölder bounds for directional difference quotients

On a convex open domain, a uniform bound on the derivative bounds every directional difference
quotient whose endpoints remain in the domain. Hölder continuity of the derivative gives a
Hölder bound for those quotients with constant independent of the step, including a zero step.

Directional quotients commute with finite derivatives. For a continuously differentiable map
on an open domain in any real normed space, they converge locally uniformly to the actual
directional derivative. The proof uses local derivative continuity and the mean value inequality.

## Main declarations

* `TauCeti.norm_directionalQuotient_le`: a uniform derivative bound controls the quotient.
* `TauCeti.holderOnWith_directionalQuotient`: the derivative Hölder bound passes to the quotient.
* `TauCeti.iteratedFDeriv_directionalQuotient`: finite derivatives commute with the quotient.
* `TauCeti.tendstoLocallyUniformlyOn_directionalQuotient`: locally uniform convergence for C¹ maps.
-/

public noncomputable section

open Filter Metric Set
open scoped ContDiff NNReal Topology

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The difference quotient of a map in a fixed direction. -/
def directionalQuotient (f : E → F) (e : E) (t : ℝ) (x : E) : F :=
  t⁻¹ • (f (x + t • e) - f x)

/-- The directional quotient is the normalized translated increment. -/
theorem directionalQuotient_apply (f : E → F) (e : E) (t : ℝ) (x : E) :
    directionalQuotient f e t x = t⁻¹ • (f (x + t • e) - f x) := by rfl

/-- Directional quotients preserve finite differentiability where the translated domain stays
inside the original domain. -/
theorem contDiffOn_directionalQuotient {f : E → F} {U S : Set E} {k : ℕ∞ω}
    (hf : ContDiffOn ℝ k f U) {e : E} {t : ℝ} (hS : S ⊆ U)
    (hshift : MapsTo (fun x ↦ x + t • e) S U) :
    ContDiffOn ℝ k (directionalQuotient f e t) S := by
  have htrans : ContDiffOn ℝ k (fun x ↦ f (x + t • e)) S :=
    hf.comp (contDiffOn_id.add contDiffOn_const) hshift
  exact (htrans.sub (hf.mono hS)).const_smul t⁻¹

/-- A derivative bound controls directional difference quotients between points of a convex set. -/
theorem norm_directionalQuotient_le {U : Set E} (hU : IsOpen U) (hconv : Convex ℝ U)
    {f : E → F} (hf : DifferentiableOn ℝ f U) {M : ℝ}
    (hDf : ∀ z ∈ U, ‖fderiv ℝ f z‖ ≤ M) {e x : E} {t : ℝ}
    (hx : x ∈ U) (hshift : x + t • e ∈ U) :
    ‖directionalQuotient f e t x‖ ≤ M * ‖e‖ := by
  by_cases ht : t = 0
  · have hM : 0 ≤ M := (norm_nonneg _).trans (hDf x hx)
    simp only [directionalQuotient_apply, ht, inv_zero, zero_smul, norm_zero]
    exact mul_nonneg hM (norm_nonneg _)
  · have hbound := hconv.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz ↦ (hf z hz).differentiableAt (hU.mem_nhds hz))
      hDf hx hshift
    calc
      _ = |t|⁻¹ * ‖f (x + t • e) - f x‖ := by
        rw [directionalQuotient_apply, norm_smul, norm_inv, Real.norm_eq_abs]
      _ ≤ |t|⁻¹ * (M * ‖x + t • e - x‖) :=
        mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr (abs_nonneg _))
      _ = _ := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        field_simp

private theorem add_mem_of_mem_segment {U : Set E} (hconv : Convex ℝ U)
    {x v z : E} (hx : x ∈ U) (hshift : x + v ∈ U) (hz : z ∈ segment ℝ 0 v) :
    x + z ∈ U := by
  apply hconv.segment_subset hx hshift
  simpa only [add_zero] using (mem_segment_translate ℝ x).2 hz

private theorem norm_translated_increment_sub_le {U : Set E} (hU : IsOpen U)
    (hconv : Convex ℝ U) {f : E → F} (hf : DifferentiableOn ℝ f U)
    {K α : ℝ≥0} (hDf : HolderOnWith K α (fderiv ℝ f) U) {x y v : E}
    (hx : x ∈ U) (hy : y ∈ U) (hxv : x + v ∈ U) (hyv : y + v ∈ U) :
    ‖(f (x + v) - f (y + v)) - (f x - f y)‖ ≤
      (K : ℝ) * dist x y ^ (α : ℝ) * ‖v‖ := by
  have hmem (z : E) (hz : z ∈ segment ℝ 0 v) : x + z ∈ U ∧ y + z ∈ U :=
    ⟨add_mem_of_mem_segment hconv hx hxv hz, add_mem_of_mem_segment hconv hy hyv hz⟩
  have hder (z : E) (hz : z ∈ segment ℝ 0 v) :
      HasFDerivWithinAt (fun w ↦ f (x + w) - f (y + w))
        (fderiv ℝ f (x + z) - fderiv ℝ f (y + z)) (segment ℝ 0 v) z := by
    have hfx := (hf _ (hmem z hz).1).differentiableAt
      (hU.mem_nhds (hmem z hz).1)
    have hfy := (hf _ (hmem z hz).2).differentiableAt
      (hU.mem_nhds (hmem z hz).2)
    exact ((hasFDerivAt_comp_add_left x).2 hfx.hasFDerivAt |>.sub
      ((hasFDerivAt_comp_add_left y).2 hfy.hasFDerivAt)).hasFDerivWithinAt
  have hb (z : E) (hz : z ∈ segment ℝ 0 v) :
      ‖fderiv ℝ f (x + z) - fderiv ℝ f (y + z)‖ ≤ (K : ℝ) * dist x y ^ (α : ℝ) := by
    simpa only [← dist_eq_norm, dist_add_right] using
      hDf.dist_le (hmem z hz).1 (hmem z hz).2
  simpa only [add_zero, sub_zero] using
    (convex_segment (0 : E) v).norm_image_sub_le_of_norm_hasFDerivWithin_le hder hb
      (left_mem_segment ℝ (0 : E) v) (right_mem_segment ℝ (0 : E) v)

/-- Hölder continuity of the derivative passes uniformly to directional difference quotients. -/
theorem holderOnWith_directionalQuotient {U S : Set E} (hU : IsOpen U)
    (hconv : Convex ℝ U) {f : E → F} (hf : DifferentiableOn ℝ f U)
    {K α : ℝ≥0} (hDf : HolderOnWith K α (fderiv ℝ f) U) {e : E} {t : ℝ}
    (hS : S ⊆ U) (hshift : ∀ x ∈ S, x + t • e ∈ U) :
    HolderOnWith (K * ‖e‖₊) α (directionalQuotient f e t) S := by
  by_cases ht : t = 0
  · subst t
    intro x _ y _
    simp [directionalQuotient_apply]
  · refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
    have h := norm_translated_increment_sub_le hU hconv hf hDf
      (hS hx) (hS hy) (hshift x hx) (hshift y hy)
    have heq : directionalQuotient f e t x - directionalQuotient f e t y =
        t⁻¹ • ((f (x + t • e) - f (y + t • e)) - (f x - f y)) := by
      simp only [directionalQuotient_apply, smul_sub]
      abel
    rw [dist_eq_norm, heq, norm_smul, norm_inv, Real.norm_eq_abs]
    calc
      _ ≤ |t|⁻¹ * ((K : ℝ) * dist x y ^ (α : ℝ) * ‖t • e‖) :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (abs_nonneg _))
      _ = _ := by
        rw [norm_smul, Real.norm_eq_abs]
        push_cast
        field_simp


/-- The derivative of a directional quotient is the quotient of the derivative field. -/
theorem fderiv_directionalQuotient {f : E → F} {e x : E} {t : ℝ}
    (hf : DifferentiableAt ℝ f x) (hshift : DifferentiableAt ℝ f (x + t • e)) :
    fderiv ℝ (directionalQuotient f e t) x =
      t⁻¹ • (fderiv ℝ f (x + t • e) - fderiv ℝ f x) := by
  change fderiv ℝ (t⁻¹ • ((fun y ↦ f (y + t • e)) - f)) x = _
  rw [fderiv_const_smul (((differentiableAt_comp_add_right _).2 hshift).sub hf),
    fderiv_sub ((differentiableAt_comp_add_right _).2 hshift) hf,
    fderiv_comp_add_right]

/-- Every finite derivative commutes with the directional difference quotient. -/
theorem iteratedFDeriv_directionalQuotient {f : E → F} {e x : E} {t : ℝ} (m : ℕ)
    (hf : ContDiffAt ℝ m f x) (hshift : ContDiffAt ℝ m f (x + t • e)) :
    iteratedFDeriv ℝ m (directionalQuotient f e t) x =
      t⁻¹ • (iteratedFDeriv ℝ m f (x + t • e) - iteratedFDeriv ℝ m f x) := by
  have htrans : ContDiffAt ℝ m (fun y ↦ f (y + t • e)) x :=
    hshift.comp x (contDiffAt_id.add contDiffAt_const)
  change iteratedFDeriv ℝ m (fun y ↦ t⁻¹ • (f (y + t • e) - f y)) x = _
  rw [iteratedFDeriv_const_smul_apply' (htrans.sub hf),
    fun_iteratedFDeriv_sub_apply htrans hf, iteratedFDeriv_comp_add_right]

private theorem norm_directionalQuotient_sub_le {f : E → F} {e x : E} {t c : ℝ}
    (ht : t ≠ 0)
    (hrem : ‖f (x + t • e) - f x - fderiv ℝ f x (t • e)‖ ≤ c * ‖t • e‖) :
    ‖directionalQuotient f e t x - fderiv ℝ f x e‖ ≤ c * ‖e‖ := by
  have heq : directionalQuotient f e t x - fderiv ℝ f x e =
      t⁻¹ • (f (x + t • e) - f x - fderiv ℝ f x (t • e)) := by
    simp only [directionalQuotient, smul_sub, map_smul, smul_smul, inv_mul_cancel₀ ht, one_smul]
  rw [heq, norm_smul]
  calc
    _ ≤ ‖t⁻¹‖ * (c * ‖t • e‖) := mul_le_mul_of_nonneg_left hrem (norm_nonneg _)
    _ = c * ‖e‖ := by rw [norm_smul, norm_inv]; field_simp

/-- On an open set, the directional quotients of a C¹ map between real normed spaces converge
locally uniformly to its actual directional derivative. -/
theorem tendstoLocallyUniformlyOn_directionalQuotient {f : E → F} {Ω : Set E}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 1 f Ω) (e : E) :
    TendstoLocallyUniformlyOn (directionalQuotient f e) (fun x ↦ fderiv ℝ f x e)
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
    have hz' : dist (fderiv ℝ f z) (fderiv ℝ f x) < c / 2 := (hball hz).2
    have hy' : dist (fderiv ℝ f y) (fderiv ℝ f x) < c / 2 := (hball hyB).2
    rw [dist_eq_norm] at hz' hy'
    have htri := norm_sub_le_norm_sub_add_norm_sub (fderiv ℝ f z) (fderiv ℝ f x)
      (fderiv ℝ f y)
    rw [norm_sub_rev (fderiv ℝ f x) (fderiv ℝ f y)] at htri
    linarith
  have key := (convex_ball x r).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    hder hb hyB hzB
  rw [add_sub_cancel_left] at key
  have hbound := norm_directionalQuotient_sub_le (by simpa using ht0) key
  rw [dist_eq_norm, norm_sub_rev]
  refine hbound.trans_lt ?_
  dsimp only [c]
  rw [div_mul_eq_mul_div]
  exact (div_lt_iff₀ (by positivity : 0 < ‖e‖ + 1)).2 (by nlinarith)


end TauCeti
