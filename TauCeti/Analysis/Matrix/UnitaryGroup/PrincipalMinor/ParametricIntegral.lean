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
import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy
import TauCeti.Analysis.Matrix.PrincipalMinorProd
import TauCeti.Topology.Algebra.Star.Unitary

/-!
# Integrals over `U(n)` of inverse products of principal minors

Let `m_w` be the product of principal minors of weight `w` (`Matrix.principalMinorProd`). If `A` is
strictly accretive, so is `uᴴ A u` for every unitary `u`, and `m_w(uᴴ A u)` does not vanish. The
integrals `∫ u, φ u / m_w(uᴴ A u) ∂ν` over the unitary group, for a finite measure `ν` and a
continuous function `φ`, are therefore complex analytic functions of `A`.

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

/-- The analyticity of `analyticAt_integral_mul_inv_principalMinorProd` in the entries of the
matrix. -/
private theorem analyticOnNhd_integral_mul_inv_principalMinorProd
    (ν : Measure (unitaryGroup n ℂ)) [IsFiniteMeasure ν] {φ : unitaryGroup n ℂ → ℂ}
    (hφ : Continuous φ) (w : n → ℤ) :
    AnalyticOnNhd ℂ (fun M : n → n → ℂ ↦ ∫ u : unitaryGroup n ℂ,
      φ u * (((u : Matrix n n ℂ)ᴴ * of M * u).principalMinorProd w)⁻¹ ∂ν)
      {M | (of M).IsStrictlyAccretive} := by
  set s : Set (n → n → ℂ) := {M | (of M).IsStrictlyAccretive}
  have hs : IsOpen s := TauCeti.isOpen_setOfPred_isStrictlyAccretive
  -- `uᴴ M u` is strictly accretive for `M` in `s` and `u` unitary.
  have hacc {M : n → n → ℂ} (hM : M ∈ s) (u : unitaryGroup n ℂ) :
      ((u : Matrix n n ℂ)ᴴ * of M * u).IsStrictlyAccretive :=
    IsStrictlyAccretive.conjTranspose_mul_mul_same hM
      (mulVec_injective_of_isUnit (Unitary.toUnits u).isUnit)
  -- The entries of `uᴴ M u` are linear in `M`.
  have hentry (u : unitaryGroup n ℂ) (M₀ : n → n → ℂ) (a c : n) :
      AnalyticAt ℂ (fun M : n → n → ℂ ↦ ((u : Matrix n n ℂ)ᴴ * of M * u) a c) M₀ := by
    let L : (n → n → ℂ) →ₗ[ℂ] ℂ :=
      { toFun M := ((u : Matrix n n ℂ)ᴴ * of M * u) a c
        map_add' M M' := by simp [← of_add_of, Matrix.mul_add, Matrix.add_mul]
        map_smul' r M := by simp [← smul_of] }
    exact L.toContinuousLinearMap.analyticAt M₀
  -- The integrand is continuous in both variables.
  have hcont : ContinuousOn (fun p : (n → n → ℂ) × unitaryGroup n ℂ ↦
      φ p.2 * (((p.2 : Matrix n n ℂ)ᴴ * of p.1 * p.2).principalMinorProd w)⁻¹) (s ×ˢ univ) := by
    rintro ⟨M, u⟩ ⟨hM, -⟩
    have h : ContinuousAt (fun N : n → n → ℂ ↦ (of N).principalMinorProd w)
        ((u : Matrix n n ℂ)ᴴ * of M * u) :=
      (analyticAt_principalMinorProd (𝕜 := ℂ) (f := fun N : n → n → ℂ ↦ of N)
        (fun a c ↦ ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : n ↦ ℂ) c).comp
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : n ↦ n → ℂ) a)).analyticAt _)
        (hacc hM u).det_ne_zero w).continuousAt
    have hmul : Continuous fun p : (n → n → ℂ) × unitaryGroup n ℂ ↦
        ((p.2 : Matrix n n ℂ)ᴴ * of p.1 * p.2 : Matrix n n ℂ) :=
      ((continuous_subtypeVal.comp continuous_snd).matrix_conjTranspose.matrix_mul
        continuous_fst).matrix_mul (continuous_subtypeVal.comp continuous_snd)
    exact ((hφ.comp continuous_snd).continuousAt.mul
      ((ContinuousAt.comp (f := fun p : (n → n → ℂ) × unitaryGroup n ℂ ↦
        ((p.2 : Matrix n n ℂ)ᴴ * of p.1 * p.2 : Matrix n n ℂ)) (x := (M, u)) h
          hmul.continuousAt).inv₀ ((hacc hM u).principalMinorProd_ne_zero w))).continuousWithinAt
  refine TauCeti.analyticOnNhd_integral_of_dominated hs (fun M hM ↦ ?_) (fun M hM ↦ ?_)
    (ae_of_all _ ?_)
  · exact (continuousOn_univ.1 (hcont.comp (by fun_prop : Continuous fun u ↦ (M, u)).continuousOn
      fun u _ ↦ ⟨hM, mem_univ u⟩)).aestronglyMeasurable
  · -- On a compact neighbourhood of `M` the integrand is bounded.
    obtain ⟨t, ht, hts, htc⟩ := local_compact_nhds (hs.mem_nhds hM)
    obtain ⟨C, hC⟩ := (htc.prod isCompact_univ).exists_bound_of_continuousOn
      (hcont.mono (prod_mono_left hts))
    exact ⟨t, ht, fun _ ↦ C, integrable_const C,
      ae_of_all _ fun u N hN ↦ hC (N, u) ⟨hN, mem_univ u⟩⟩
  · intro u M hM
    exact (analyticAt_const.mul ((analyticAt_principalMinorProd (hentry u M)
      (hacc hM u).det_ne_zero w).inv
        ((hacc hM u).principalMinorProd_ne_zero w))).differentiableAt.differentiableWithinAt

/-- **Analytic dependence on a strictly accretive matrix.** Let `ν` be a finite measure on `U(n)`,
`φ` continuous and `w` a weight. If the entries of `f` are complex analytic at `x` and `f x` is
strictly accretive, then `y ↦ ∫ u, φ u / m_w(uᴴ (f y) u) ∂ν` is complex analytic at `x`. -/
theorem analyticAt_integral_mul_inv_principalMinorProd
    (ν : Measure (unitaryGroup n ℂ)) [IsFiniteMeasure ν] {φ : unitaryGroup n ℂ → ℂ}
    (hφ : Continuous φ) (w : n → ℤ) {f : E → Matrix n n ℂ} {x : E}
    (hf : ∀ a c, AnalyticAt ℂ (fun y ↦ f y a c) x) (hx : (f x).IsStrictlyAccretive) :
    AnalyticAt ℂ (fun y ↦ ∫ u : unitaryGroup n ℂ,
      φ u * (((u : Matrix n n ℂ)ᴴ * f y * u).principalMinorProd w)⁻¹ ∂ν) x :=
  (analyticOnNhd_integral_mul_inv_principalMinorProd ν hφ w (fun a c ↦ f x a c) hx).comp
    (f := fun y a c ↦ f y a c) (analyticAt_pi_iff.2 fun a ↦ analyticAt_pi_iff.2 fun c ↦ hf a c)

end Matrix
