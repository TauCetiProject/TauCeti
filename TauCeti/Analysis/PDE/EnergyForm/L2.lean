/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.EnergyForm.Measurability
public import TauCeti.MeasureTheory.Function.Lp.BilinearMap

/-!
# Matrix energy forms on L² vector fields

An essentially bounded measurable matrix field acts on a trial field `u` and pairs with
a test field `v` by integrating `vᵀ a u`. The operator norm bound and the quadratic lower
bound pass to the integrated form with the same constants, without symmetry.
-/

public section

open MeasureTheory

namespace TauCeti.PDE

variable {X ι : Type*} [MeasurableSpace X] [Fintype ι] {μ : Measure X}
  {a : X → Matrix ι ι ℝ} {Lam : ℝ} (ha : AEStronglyMeasurable a μ)
  (hbd : ∀ᵐ x ∂μ, ‖matrixBilinearForm (a x)‖ ≤ Lam)

/-- The continuous bilinear form `(u, v) ↦ ∫ vᵀ a u` on L² vector fields, trial field first. -/
noncomputable def energyFormL2 :
    Lp (EuclideanSpace ℝ ι) 2 μ →L[ℝ] Lp (EuclideanSpace ℝ ι) 2 μ →L[ℝ] ℝ :=
  (lpBilinearMap (p := 2) (q := 2) μ
    ((memLp_top_matrixBilinearForm ha hbd).toLp fun x ↦ matrixBilinearForm (a x))).flip

/-- Evaluate the L² energy form by integrating the pointwise matrix pairing. -/
@[simp]
theorem energyFormL2_apply (u v : Lp (EuclideanSpace ℝ ι) 2 μ) :
    energyFormL2 ha hbd u v = ∫ x, matrixBilinearForm (a x) (v x) (u x) ∂μ := by
  rw [energyFormL2, ContinuousLinearMap.flip_apply, lpBilinearMap_apply]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (f := fun x ↦ matrixBilinearForm (a x))
    (memLp_top_matrixBilinearForm ha hbd)] with x hx
  rw [hx]

/-- An almost everywhere symmetric coefficient makes the L² energy form symmetric. -/
theorem energyFormL2_comm_of_isSymm_ae (hsymm : ∀ᵐ x ∂μ, (a x).IsSymm)
    (u v : Lp (EuclideanSpace ℝ ι) 2 μ) :
    energyFormL2 ha hbd u v = energyFormL2 ha hbd v u := by
  rw [energyFormL2_apply, energyFormL2_apply]
  refine integral_congr_ae ?_
  filter_upwards [hsymm] with x hx
  rw [← matrixBilinearForm_transpose_apply, hx.eq]

/-- The essential bound on the matrix forms controls the operator norm on L². -/
theorem norm_energyFormL2_le : ‖energyFormL2 ha hbd‖ ≤ |Lam| := by
  rw [energyFormL2, ContinuousLinearMap.opNorm_flip]
  refine (norm_lpBilinearMap_le μ _).trans (Lp.norm_le_of_ae_bound_top (abs_nonneg _) ?_)
  filter_upwards [hbd, MemLp.coeFn_toLp (f := fun x ↦ matrixBilinearForm (a x))
    (memLp_top_matrixBilinearForm ha hbd)] with x hx he
  rw [he]
  exact hx.trans (le_abs_self _)

/-- An almost everywhere quadratic lower bound gives the same lower bound on L². -/
theorem mul_norm_sq_le_energyFormL2 [DecidableEq ι] {lam : ℝ}
    (hl : ∀ᵐ x ∂μ, ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ)
    (u : Lp (EuclideanSpace ℝ ι) 2 μ) :
    lam * ‖u‖ ^ 2 ≤ energyFormL2 ha hbd u u := by
  rw [energyFormL2, ContinuousLinearMap.flip_apply]
  refine mul_norm_sq_le_lpBilinearMap _ ?_ u
  filter_upwards [hl, MemLp.coeFn_toLp (f := fun x ↦ matrixBilinearForm (a x))
    (memLp_top_matrixBilinearForm ha hbd)] with x hx he
  intro ξ
  rw [he, matrixBilinearForm_self]
  exact hx ξ

/-- For an almost everywhere positive definite matrix field, an L² field of zero
energy vanishes. Only the energy density of this field needs to be integrable. -/
theorem eq_zero_of_integral_matrixBilinearForm_self_eq_zero [DecidableEq ι]
    (hpos : ∀ᵐ x ∂μ, ∀ ξ : EuclideanSpace ℝ ι, ξ ≠ 0 → 0 < (a x).toQuadraticForm' ξ)
    {u : Lp (EuclideanSpace ℝ ι) 2 μ}
    (hi : Integrable (fun x ↦ matrixBilinearForm (a x) (u x) (u x)) μ)
    (he : ∫ x, matrixBilinearForm (a x) (u x) (u x) ∂μ = 0) : u = 0 := by
  have hn : 0 ≤ᵐ[μ] fun x ↦ matrixBilinearForm (a x) (u x) (u x) := by
    filter_upwards [hpos] with x hx
    by_cases hu : u x = 0
    · simp [hu]
    rw [Pi.zero_apply, matrixBilinearForm_self]
    exact (hx _ hu).le
  apply Lp.ext
  filter_upwards [hpos, (integral_eq_zero_iff_of_nonneg_ae hn hi).mp he,
    Lp.coeFn_zero (EuclideanSpace ℝ ι) 2 μ] with x hx hz h0
  rw [h0, Pi.zero_apply]
  rw [matrixBilinearForm_self, Pi.zero_apply] at hz
  exact by_contra fun hu ↦ (hx _ hu).ne' hz

end TauCeti.PDE
