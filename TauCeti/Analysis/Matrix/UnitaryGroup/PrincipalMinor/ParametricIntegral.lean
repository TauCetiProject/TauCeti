/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Matrix.Accretive
public import TauCeti.LinearAlgebra.Matrix.PrincipalMinorProd
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy
import TauCeti.Analysis.Matrix.PrincipalMinorProd

/-!
# Integrals over `U(n)` of inverse products of principal minors

Let `m_w` be the product of principal minors of weight `w` (`Matrix.principalMinorProd`). If `A` is
strictly accretive, so is `uᴴ A u` for every unitary `u`, and `m_w(uᴴ A u)` does not vanish. The
integrals `∫ u, φ u / m_w(uᴴ A u) ∂ν` over the unitary group, for a measure `ν` and an
integrable function `φ`, are therefore complex analytic functions of `A`.

## Main results

* `Matrix.analyticAt_integral_mul_inv_principalMinorProd`: if the entries of `f` are complex
  analytic at `x` and `f x` is strictly accretive, `y ↦ ∫ u, φ u / m_w(uᴴ (f y) u) ∂ν` is complex
  analytic at `x`.

## Provenance

Adapted from the proof of `New.analyticAt_offOrbitIntegral` in
`src/Lib/DiscreteSeries/Character/OpenOrbitIntegral.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC; descended from https://github.com/lsernau/grh-lean), which treats one
integral of this kind.
-/

public section

open MeasureTheory Set
open scoped Topology

namespace Matrix

variable {n E : Type*} [Fintype n] [DecidableEq n] [NormedAddCommGroup E] [NormedSpace ℂ E]

omit [DecidableEq n] in
/-- The projection to an entry is analytic. -/
private theorem analyticAt_of_apply (M₀ : n → n → ℂ) (a c : n) :
    AnalyticAt ℂ (fun M : n → n → ℂ ↦ of M a c) M₀ :=
  ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : n ↦ ℂ) c).comp
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : n ↦ n → ℂ) a)).analyticAt _

/-- For `M` strictly accretive and `u` unitary, `uᴴ M u` is strictly accretive. -/
private theorem isStrictlyAccretive_conjTranspose_mul_mul_unitary {M : Matrix n n ℂ}
    (hM : M.IsStrictlyAccretive) (u : unitaryGroup n ℂ) :
    ((u : Matrix n n ℂ)ᴴ * M * u).IsStrictlyAccretive :=
  hM.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit (Unitary.toUnits u).isUnit)

/-- The inverse of `m_w(uᴴ M u)` is continuous in `M` strictly accretive and `u` unitary. -/
private theorem continuousOn_inv_principalMinorProd (w : n → ℤ) :
    ContinuousOn (fun p : (n → n → ℂ) × unitaryGroup n ℂ ↦
      (((p.2 : Matrix n n ℂ)ᴴ * of p.1 * p.2).principalMinorProd w)⁻¹)
      ({M | (of M).IsStrictlyAccretive} ×ˢ univ) := by
  rintro ⟨M, u⟩ ⟨hM, -⟩
  have hacc := isStrictlyAccretive_conjTranspose_mul_mul_unitary hM u
  have h : ContinuousAt (fun N : n → n → ℂ ↦ (of N).principalMinorProd w)
      ((u : Matrix n n ℂ)ᴴ * of M * u) :=
    (analyticAt_principalMinorProd (𝕜 := ℂ) (f := fun N : n → n → ℂ ↦ of N)
      (analyticAt_of_apply _) hacc.det_ne_zero w).continuousAt
  have hmul : Continuous fun p : (n → n → ℂ) × unitaryGroup n ℂ ↦
      ((p.2 : Matrix n n ℂ)ᴴ * of p.1 * p.2 : Matrix n n ℂ) :=
    ((continuous_subtypeVal.comp continuous_snd).matrix_conjTranspose.matrix_mul
      continuous_fst).matrix_mul (continuous_subtypeVal.comp continuous_snd)
  exact ((ContinuousAt.comp (f := fun p : (n → n → ℂ) × unitaryGroup n ℂ ↦
    ((p.2 : Matrix n n ℂ)ᴴ * of p.1 * p.2 : Matrix n n ℂ)) (x := (M, u)) h
      hmul.continuousAt).inv₀ (hacc.principalMinorProd_ne_zero w)).continuousWithinAt

/-- The analyticity of `analyticAt_integral_mul_inv_principalMinorProd` in the entries of the
matrix. -/
private theorem analyticOnNhd_integral_mul_inv_principalMinorProd
    (ν : Measure (unitaryGroup n ℂ)) {φ : unitaryGroup n ℂ → ℂ}
    (hφ : Integrable φ ν) (w : n → ℤ) :
    AnalyticOnNhd ℂ (fun M : n → n → ℂ ↦ ∫ u : unitaryGroup n ℂ,
      φ u * (((u : Matrix n n ℂ)ᴴ * of M * u).principalMinorProd w)⁻¹ ∂ν)
      {M | (of M).IsStrictlyAccretive} := by
  have hs : IsOpen {M : n → n → ℂ | (of M).IsStrictlyAccretive} :=
    TauCeti.isOpen_setOfPred_isStrictlyAccretive
  have hcont := continuousOn_inv_principalMinorProd w
  refine TauCeti.analyticOnNhd_integral_of_dominated hs (fun M hM ↦ ?_) (fun M hM ↦ ?_)
    (ae_of_all _ fun u M hM ↦ ?_)
  · exact hφ.aestronglyMeasurable.mul (continuousOn_univ.1
      (hcont.comp (by fun_prop : Continuous fun u ↦ (M, u)).continuousOn
        fun u _ ↦ ⟨hM, mem_univ u⟩)).aestronglyMeasurable
  · -- On a compact neighbourhood of `M` the inverse product is bounded.
    obtain ⟨t, ht, hts, htc⟩ := local_compact_nhds (hs.mem_nhds hM)
    obtain ⟨C, hC⟩ := (htc.prod isCompact_univ).exists_bound_of_continuousOn
      (hcont.mono (prod_mono_left hts))
    refine ⟨t, ht, fun u ↦ ‖φ u‖ * C, hφ.norm.mul_const C, ae_of_all _ fun u N hN ↦ ?_⟩
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC (N, u) ⟨hN, mem_univ u⟩) (norm_nonneg _)
  · have hacc := isStrictlyAccretive_conjTranspose_mul_mul_unitary hM u
    have hentry (a c : n) :
        AnalyticAt ℂ (fun N : n → n → ℂ ↦ ((u : Matrix n n ℂ)ᴴ * of N * u) a c) M :=
      AnalyticAt.matrix_mul_apply (M := fun N ↦ (u : Matrix n n ℂ)ᴴ * of N) (N := fun _ ↦ u)
        (AnalyticAt.matrix_mul_apply (M := fun _ ↦ (u : Matrix n n ℂ)ᴴ) (N := fun N ↦ of N)
          (fun _ _ ↦ analyticAt_const) (analyticAt_of_apply M))
        (fun _ _ ↦ analyticAt_const) a c
    exact (analyticAt_const.mul ((analyticAt_principalMinorProd hentry hacc.det_ne_zero w).inv
      (hacc.principalMinorProd_ne_zero w))).differentiableAt.differentiableWithinAt

/-- **Analytic dependence on a strictly accretive matrix.** Let `ν` be a measure on `U(n)`, `φ`
integrable and `w` a weight. If the entries of `f` are complex analytic at `x` and `f x` is
strictly accretive, then `y ↦ ∫ u, φ u / m_w(uᴴ (f y) u) ∂ν` is complex analytic at `x`. -/
theorem analyticAt_integral_mul_inv_principalMinorProd
    (ν : Measure (unitaryGroup n ℂ)) {φ : unitaryGroup n ℂ → ℂ}
    (hφ : Integrable φ ν) (w : n → ℤ) {f : E → Matrix n n ℂ} {x : E}
    (hf : ∀ a c, AnalyticAt ℂ (fun y ↦ f y a c) x) (hx : (f x).IsStrictlyAccretive) :
    AnalyticAt ℂ (fun y ↦ ∫ u : unitaryGroup n ℂ,
      φ u * (((u : Matrix n n ℂ)ᴴ * f y * u).principalMinorProd w)⁻¹ ∂ν) x :=
  (analyticOnNhd_integral_mul_inv_principalMinorProd ν hφ w (fun a c ↦ f x a c) hx).comp
    (f := fun y a c ↦ f y a c) (analyticAt_pi_iff.2 fun a ↦ analyticAt_pi_iff.2 fun c ↦ hf a c)

end Matrix
