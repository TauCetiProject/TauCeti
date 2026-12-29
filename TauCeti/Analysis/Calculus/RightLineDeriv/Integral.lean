/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.RightLineDeriv.Casimir
public import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.MeasureTheory.Function.L1Space.Integrable

/-!
# Right derivatives under the integral sign

Everything here is over `ℂ`. For a normed `ℂ`-algebra `A` and an integrand `f : A × Y → E` that is
jointly `ℂ`-analytic at every point of `{p} × K`, `K` compact, a continuous `φ : α → K` and an
integrable weight `g`, the right derivatives of `q ↦ ∫ a, g a • f (q, φ a)` at `p` are the
integrals of the right derivatives of the integrand, in first
(`TauCeti.rightLineDeriv_integral_smul`) and second order
(`TauCeti.rightLineDeriv_rightLineDeriv_integral_smul`). For matrices, the Casimir operator
`TauCeti.rightLineDerivCasimir` therefore also acts under the integral sign
(`TauCeti.rightLineDerivCasimir_integral_smul`). This rests on main's differentiation under
the integral sign for jointly analytic integrands, `hasFDerivAt_integral_smul_of_analyticAt`, and
its value at a direction, `integral_smul_fderiv_comp_inl_apply`.

## References

New; used for the Casimir eigenvalue of Flensted-Jensen's function `c_λ`, which
`casimir_dsCoeffSmooth` in `src/Lib/DiscreteSeries/FlenstedJensen/CasimirEigenfunction.lean` of
[leanprover-community/riemann-hypothesis][rh] at `bc0e48a9c6` (Apache 2.0, Copyright 2026
Anthropic, PBC) computes directly on `U(p, q)`. This file differentiates integrals of functions
on the whole algebra under the integral sign, which is easier there than on `U(p, q)`.

[rh]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c6
-/

public section

open Filter Topology MeasureTheory Set

namespace TauCeti

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
  {Y E α : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [MeasurableSpace α] [TopologicalSpace α] [OpensMeasurableSpace α]
  {μ : Measure α} {f : A × Y → E} {φ : α → Y} {g : α → ℂ} {K : Set Y} {p : A}

/-- **Right derivatives under the integral sign.** Let `f : A × Y → E` be jointly `ℂ`-analytic at
every point of `{p} × K` with `K` compact, let `φ` be continuous with values in `K`, and let `g` be
integrable. Then `T_X (q ↦ ∫ a, g a • f (q, φ a)) p = ∫ a, g a • T_X (q ↦ f (q, φ a)) p`. -/
theorem rightLineDeriv_integral_smul (X : A) (hK : IsCompact K)
    (hφ : Continuous φ) (hφK : ∀ a, φ a ∈ K) (hf : ∀ y ∈ K, AnalyticAt ℂ f (p, y))
    (hg : Integrable g μ) :
    rightLineDeriv ℂ X (fun q ↦ ∫ a, g a • f (q, φ a) ∂μ) p =
      ∫ a, g a • rightLineDeriv ℂ X (fun q ↦ f (q, φ a)) p ∂μ := by
  -- If `E` is not complete, all integrals vanish.
  by_cases hE : CompleteSpace E; swap
  · simp [integral_of_not_completeSpace hE]
  rw [rightLineDeriv_def, (hasFDerivAt_integral_smul_of_analyticAt hK hφ hφK hf hg).fderiv,
    integral_smul_fderiv_comp_inl_apply hK hφ hφK hf hg]
  refine integral_congr_ae (ae_of_all _ fun a ↦ ?_)
  dsimp only
  rw [rightLineDeriv_def, (hf _ (hφK a)).differentiableAt.fderiv_apply_mk_zero]

/-- **Second right derivatives under the integral sign.** Under the hypotheses of
`TauCeti.rightLineDeriv_integral_smul`,
`T_Z T_X (q ↦ ∫ a, g a • f (q, φ a)) p = ∫ a, g a • T_Z T_X (q ↦ f (q, φ a)) p`. -/
theorem rightLineDeriv_rightLineDeriv_integral_smul (X Z : A)
    (hK : IsCompact K) (hφ : Continuous φ) (hφK : ∀ a, φ a ∈ K)
    (hf : ∀ y ∈ K, AnalyticAt ℂ f (p, y)) (hg : Integrable g μ) :
    rightLineDeriv ℂ Z (rightLineDeriv ℂ X fun q ↦ ∫ a, g a • f (q, φ a) ∂μ) p =
      ∫ a, g a • rightLineDeriv ℂ Z (rightLineDeriv ℂ X fun q ↦ f (q, φ a)) p ∂μ := by
  -- If `E` is not complete, all integrals vanish.
  by_cases hE : CompleteSpace E; swap
  · simp [integral_of_not_completeSpace hE, rightLineDeriv_eq]
  have hev : ∀ᶠ q in 𝓝 p, ∀ y ∈ K, AnalyticAt ℂ f (q, y) :=
    hK.eventually_forall_of_forall_eventually fun y hy ↦ (hf y hy).eventually_analyticAt
  have h : rightLineDeriv ℂ X (fun q ↦ ∫ a, g a • f (q, φ a) ∂μ) =ᶠ[𝓝 p]
      fun q ↦ ∫ a, g a •
        (fun x : A × Y ↦ rightLineDeriv ℂ X (fun q ↦ f (q, x.2)) x.1) (q, φ a) ∂μ := by
    filter_upwards [hev] with q hq
    exact rightLineDeriv_integral_smul X hK hφ hφK hq hg
  rw [(rightLineDeriv_eventuallyEq Z h).self_of_nhds,
    rightLineDeriv_integral_smul Z hK hφ hφK (fun y hy ↦ analyticAt_rightLineDeriv_fst X (hf y hy))
      hg]

open scoped Matrix.Norms.Operator in
/-- **The Casimir operator under the integral sign.** Let `f` be jointly `ℂ`-analytic at every point
of `{p} × K` with `K` compact, let `φ` be continuous with values in `K`, and let `g` be integrable.
Then the Casimir operator of the right derivatives of `q ↦ ∫ a, g a • f (q, φ a)` at `p` is the
integral of `g a` times that of `q ↦ f (q, φ a)`. -/
theorem rightLineDerivCasimir_integral_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : Matrix ι ι ℂ × Y → E} {p : Matrix ι ι ℂ} (hK : IsCompact K) (hφ : Continuous φ)
    (hφK : ∀ a, φ a ∈ K) (hf : ∀ y ∈ K, AnalyticAt ℂ f (p, y)) (hg : Integrable g μ) :
    rightLineDerivCasimir ℂ (fun q ↦ ∫ a, g a • f (q, φ a) ∂μ) p =
      ∫ a, g a • rightLineDerivCasimir ℂ (fun q ↦ f (q, φ a)) p ∂μ := by
  -- If `E` is not complete, all integrals vanish.
  by_cases hE : CompleteSpace E; swap
  · simp [integral_of_not_completeSpace hE, rightLineDerivCasimir_def, rightLineDeriv_eq]
  have hint (X Z : Matrix ι ι ℂ) : Integrable (fun a ↦
      g a • rightLineDeriv ℂ Z (rightLineDeriv ℂ X fun q ↦ f (q, φ a)) p) μ :=
    hg.smul_comp_of_range_subset_isCompact hφ hK hφK
      (h := fun y ↦ rightLineDeriv ℂ Z (rightLineDeriv ℂ X fun q ↦ f (q, y)) p) fun y hy ↦
        ((analyticAt_rightLineDeriv_fst Z (analyticAt_rightLineDeriv_fst X (hf y hy))).continuousAt
          |>.comp (f := fun y ↦ (p, y)) (by fun_prop)).continuousWithinAt
  simp only [rightLineDerivCasimir_def, Finset.smul_sum,
    rightLineDeriv_rightLineDeriv_integral_smul _ _ hK hφ hφK hf hg]
  rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hint _ _]
  exact Finset.sum_congr rfl fun a _ ↦ (integral_finsetSum _ fun b _ ↦ hint _ _).symm

end TauCeti
