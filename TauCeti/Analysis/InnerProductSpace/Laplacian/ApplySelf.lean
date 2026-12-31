/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic

/-!
# The Laplacian of the radial component of a one-form

Let `h` be a one-form on a finite-dimensional real inner product space `E`, with values in a real
normed space, and let `x ↦ h x x` be its contraction with the position vector field. Its Laplacian
is `Δ (x ↦ h x x) = (Δ h) x x + 2 div h`. In particular the contraction of a divergence-free
harmonic one-form with the position vector field is harmonic.

## Main statements

* `HasFDerivAt.apply_self`: the derivative of `x ↦ h x x`.
* `ContDiffAt.laplacian_apply_self`: its Laplacian.
* `InnerProductSpace.HarmonicOnNhd.apply_self`: harmonicity of `x ↦ h x x` for a harmonic one-form
  `h` with zero divergence.
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian Topology

variable {E F ι : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivative of the contraction `y ↦ h y y` of a one-form with the position vector field. -/
theorem HasFDerivAt.apply_self [NormedSpace ℝ E] {h : E → E →L[ℝ] F} {h' : E →L[ℝ] E →L[ℝ] F}
    {x : E} (hh : HasFDerivAt h h' x) :
    HasFDerivAt (fun y ↦ h y y) (h x + h'.flip x) x := by
  simpa using hh.clm_apply (hasFDerivAt_id x)

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι]

/-- **The Laplacian of the contraction of a one-form with the position vector field**:
`Δ (y ↦ h y y) = (Δ h) x x + 2 div h`. -/
theorem ContDiffAt.laplacian_apply_self {h : E → E →L[ℝ] F} {x : E} (hh : ContDiffAt ℝ 2 h x)
    (b : OrthonormalBasis ι ℝ E) :
    Δ (fun y ↦ h y y) x = Δ h x x + (2 : ℝ) • ∑ i, fderiv ℝ h x (b i) (b i) := by
  have hD : DifferentiableAt ℝ (fderiv ℝ h) x :=
    (hh.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd : DifferentiableAt ℝ h x := hh.differentiableAt two_ne_zero
  have hc : ContDiffAt ℝ 2 (fun y ↦ h y y) x := hh.clm_apply contDiffAt_id
  have hDc : DifferentiableAt ℝ (fderiv ℝ fun y ↦ h y y) x :=
    (hc.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hev : ∀ v, (fun y ↦ fderiv ℝ (fun z ↦ h z z) y v) =ᶠ[𝓝 x]
      fun y ↦ h y v + fderiv ℝ h y v y := fun v ↦ by
    filter_upwards [hh.eventually (by simp)] with y hy
    rw [(hy.differentiableAt two_ne_zero).hasFDerivAt.apply_self.fderiv]
    simp
  have hstep : ∀ v, fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ h z z) y v) x v =
      fderiv ℝ (fderiv ℝ h) x v v x + (2 : ℝ) • fderiv ℝ h x v v := fun v ↦ by
    have h1 : HasFDerivAt (fun y ↦ h y v) ((fderiv ℝ h x).flip v) x := by
      simpa using hd.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
    have h2 : HasFDerivAt (fun y ↦ fderiv ℝ h y v) ((fderiv ℝ (fderiv ℝ h) x).flip v) x := by
      simpa using hD.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
    rw [(hev v).fderiv_eq, (h1.fun_add h2.apply_self).fderiv]
    simp only [add_apply, ContinuousLinearMap.flip_apply, two_smul]
    abel
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hDc,
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hD]
  simp only [hstep, Finset.sum_add_distrib, Finset.smul_sum, FunLike.coe_sum,
    Finset.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fderiv_clm_apply hD (differentiableAt_const _)]
  simp

/-- **The radial component of a divergence-free harmonic one-form is harmonic.** -/
theorem InnerProductSpace.HarmonicOnNhd.apply_self {h : E → E →L[ℝ] F} {s : Set E}
    (hh : HarmonicOnNhd h s) (hs : IsOpen s) (b : OrthonormalBasis ι ℝ E)
    (hdiv : ∀ x ∈ s, ∑ i, fderiv ℝ h x (b i) (b i) = 0) :
    HarmonicOnNhd (fun x ↦ h x x) s := fun x hx ↦
  ⟨(hh x hx).1.clm_apply contDiffAt_id, by
    filter_upwards [hs.mem_nhds hx] with y hy
    rw [(hh y hy).1.laplacian_apply_self b, hdiv y hy, (hh y hy).2.self_of_nhds]
    simp⟩
