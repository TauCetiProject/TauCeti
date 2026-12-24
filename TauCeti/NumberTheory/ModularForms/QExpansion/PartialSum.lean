/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import Mathlib.NumberTheory.ModularForms.QExpansion

/-!
# Partial sums of the `q`-expansion of a modular form

The partial-sum definition needs only a function-like carrier on the upper half-plane.
For `f` in a `ModularFormClass` of any integral weight on a subgroup `Γ` of `GL (Fin 2) ℝ`
and a positive strict period `h` of `Γ`, the partial sums `∑_{n < N} aₙ q_h(τ)^n` of its
`q`-expansion, read back on the upper half-plane, converge to `f` locally uniformly.

## Main definitions

* `ModularForm.qExpansionPartialSum h f N τ`: the `N`-th partial sum of the `q`-expansion
  of `f` at the cusp `∞` with width `h`, evaluated at `q_h(τ)`.

## Main results

* `ModularForm.tendstoLocallyUniformly_qExpansionPartialSum`: the partial sums converge
  to `f` locally uniformly on the upper half-plane.
-/

open scoped MatrixGroups Topology

noncomputable section

public section

namespace ModularForm

open UpperHalfPlane

/-- The `N`-th partial sum of the `q`-expansion of `f` at `∞` with width `h`, evaluated back on
the upper half-plane at `q_h(τ)`. -/
def qExpansionPartialSum {F : Type*} [FunLike F ℍ ℂ] (h : ℝ) (f : F) (N : ℕ)
    (τ : ℍ) : ℂ :=
  (qExpansionFormalMultilinearSeries h f).partialSum N (Function.Periodic.qParam h τ)

/-- The defining formula of `qExpansionPartialSum`. -/
theorem qExpansionPartialSum_apply {F : Type*} [FunLike F ℍ ℂ] (h : ℝ) (f : F)
    (N : ℕ) (τ : ℍ) :
    qExpansionPartialSum h f N τ =
      (qExpansionFormalMultilinearSeries h f).partialSum N (Function.Periodic.qParam h τ) :=
  (rfl)

/-- The partial sums of the `q`-expansion of a modular form converge to it locally uniformly on
the upper half-plane. -/
theorem tendstoLocallyUniformly_qExpansionPartialSum {F : Type*} [FunLike F ℍ ℂ]
    {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} [ModularFormClass F Γ k]
    (f : F) {h : ℝ} (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods) :
    TendstoLocallyUniformly (qExpansionPartialSum h f) f Filter.atTop := by
  have : Fact (IsCusp OnePoint.infty Γ) := ⟨Γ.isCusp_of_mem_strictPeriods hh hΓ⟩
  have hsum : ∀ τ : ℍ, HasSum (fun n ↦ (qExpansion h f).coeff n •
      Function.Periodic.qParam h τ ^ n) (f τ) := fun τ ↦ by
    simpa [smul_eq_mul] using ModularForm.hasSum_qExpansion (f := f) hh hΓ τ
  have hfps : HasFPowerSeriesOnBall (cuspFunction h f)
      (qExpansionFormalMultilinearSeries h f) 0 1 :=
    hasFPowerSeries_cuspFunction (h := h) (f := f) hh
      (ModularFormClass.analyticAt_cuspFunction_zero f hh hΓ) hsum
  have hqmaps : Set.MapsTo (fun τ : ℍ ↦ Function.Periodic.qParam h τ) Set.univ
      (Metric.eball (0 : ℂ) 1) := fun τ _ ↦ by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one]
    exact Function.Periodic.norm_qParam_lt_one hh τ.im_pos
  have hcomp := tendstoLocallyUniformlyOn_univ.mp (hfps.tendstoLocallyUniformlyOn.comp
    (fun τ : ℍ ↦ Function.Periodic.qParam h τ) hqmaps (by fun_prop))
  have hcusp : ∀ τ : ℍ, ((fun y ↦ cuspFunction h f (0 + y)) ∘
      fun z : ℍ ↦ Function.Periodic.qParam h z) τ = f τ := fun τ ↦ by
    simpa [Function.comp_def] using SlashInvariantFormClass.eq_cuspFunction (f := f) τ hΓ hh.ne'
  have hpartial : qExpansionPartialSum h f = fun N ↦
      (fun y ↦ (qExpansionFormalMultilinearSeries h f).partialSum N y) ∘
        fun z : ℍ ↦ Function.Periodic.qParam h z := by
    funext N τ
    simp [qExpansionPartialSum_apply]
  rw [hpartial]
  exact hcomp.congr_right hcusp

end ModularForm
