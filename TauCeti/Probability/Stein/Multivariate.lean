/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.Analysis.Calculus.MeanValue.Lipschitz
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp

/-!
# Multivariate Stein identities under independent shifts

Given a Stein identity for one coordinate of a random vector `X`, we can test it against
`φ (a • X + b • Y)` for an independent vector `Y`. Fixing `Y` and applying the chain rule
introduces a factor of `a` on the derivative side. Integrating over `Y` gives the identity
on the product space.
-/

public section

open TauCeti

namespace MeasureTheory.MemLp

variable {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {Q : Measure Ω'}
  [Fintype ι] [DecidableEq ι]
  {X : Ω → EuclideanSpace ℝ ι} {Y : Ω' → EuclideanSpace ℝ ι}
  {τ : ι → ι → Ω → ℝ}

/-- If the `i`th row of `τ` gives a Stein identity for `X`, then testing against a
`C¹` function with bounded derivative at `a • X + b • Y` on the product space multiplies
the derivative side by `a`. Both the coordinate product and the individual derivative
terms are integrable. -/
theorem integral_coord_mul_comp_smul_add_of_stein_identity [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hX : MemLp X 2 P) (hY : MemLp Y 2 Q)
    (i : ι) (hτ : ∀ j, Integrable (τ i j) P)
    (hS : ∀ φ : EuclideanSpace ℝ ι → ℝ, ContDiff ℝ 1 φ → (∃ B, ∀ x, ‖fderiv ℝ φ x‖ ≤ B) →
      ∫ ω, X ω i * φ (X ω) ∂P =
        ∑ j, ∫ ω, fderiv ℝ φ (X ω) (EuclideanSpace.single j 1) * τ i j ω ∂P)
    {φ : EuclideanSpace ℝ ι → ℝ} (hφ : ContDiff ℝ 1 φ) {B : ℝ}
    (hB : ∀ x, ‖fderiv ℝ φ x‖ ≤ B) (a b : ℝ) :
    Integrable (fun z ↦ X z.1 i * φ (a • X z.1 + b • Y z.2)) (P.prod Q) ∧
    (∀ j, Integrable (fun z ↦
      fderiv ℝ φ (a • X z.1 + b • Y z.2) (EuclideanSpace.single j 1) * τ i j z.1)
      (P.prod Q)) ∧
    (∫ z, X z.1 i * φ (a • X z.1 + b • Y z.2) ∂P.prod Q) =
      a * ∑ j, ∫ z, fderiv ℝ φ (a • X z.1 + b • Y z.2) (EuclideanSpace.single j 1) *
        τ i j z.1 ∂P.prod Q := by
  have hZ := ((hX.comp_fst Q).const_smul a).add ((hY.comp_snd P).const_smul b)
  have hlip := lipschitzWith_of_norm_fderiv_le (hφ.differentiable one_ne_zero) hB
  have hint : Integrable (fun z ↦ X z.1 i * φ (a • X z.1 + b • Y z.2)) (P.prod Q) :=
    ((memLp_piLp_iff.1 hX i).comp_fst Q).integrable_mul
      (hlip.comp_memLp_of_isFiniteMeasure hZ)
  have hj (j : ι) : Integrable (fun z ↦
      fderiv ℝ φ (a • X z.1 + b • Y z.2) (EuclideanSpace.single j 1) * τ i j z.1)
      (P.prod Q) := by
    refine ((hτ j).comp_fst Q).bdd_mul (c := B)
      (((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).comp_aestronglyMeasurable
        hZ.aestronglyMeasurable) (.of_forall fun z ↦ ?_)
    exact (ContinuousLinearMap.le_opNorm _ _).trans (by simpa using hB _)
  refine ⟨hint, hj, ?_⟩
  rw [integral_prod_symm _ hint]
  simp_rw [fun j ↦ integral_prod_symm _ (hj j)]
  rw [← integral_finsetSum _ fun j _ ↦ (hj j).integral_prod_right, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  have he := hS (fun x ↦ φ (b • Y y + a • x)) (by fun_prop) ⟨‖a‖ * B, fun x ↦ by
    rw [fderiv_comp_add_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)⟩
  simp_rw [fderiv_comp_add_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    add_comm (b • Y y), mul_assoc, integral_const_mul, ← Finset.mul_sum] at he
  exact he

end MeasureTheory.MemLp
